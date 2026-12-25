---------------------------- MODULE DeployWait ----------------------------
(***************************************************************************)
(* ecspresso v3.0.1: `deploy` (ECS deployment controller) and its wait.    *)
(*   deploy.go  Deploy L85-210, DeployByECS L212-235                       *)
(*   wait.go    WaitFunc L143, confirmPrimaryTD L209, WaitServiceStable    *)
(*              L279, findServiceDeploymentToWait L363, waitServiceDeployed*)
(*              L443, waitServiceDeployment L464, evaluateDeploymentStatus *)
(*              L573                                                       *)
(*   rollback.go findActiveECSDeploymentArn L456, findECSDeployment L478   *)
(*   create.go  createService L100-125 (Creating = TRUE)                   *)
(*                                                                         *)
(* One ecspresso process interleaves with AWS.  Eventual consistency and   *)
(* the asynchronous creation of the service deployment are nondeterminism. *)
(***************************************************************************)
EXTENDS Naturals

CONSTANTS
  Variant,      \* "v301" | "pre1090" | "pre1146"
  WaitUntil,    \* "deployed" | "stable" | "paused" | "stage"
  SameTD,       \* the TD to deploy equals the running one (refresh, --skip-task-definition --force-new-deployment, --revision=current)
  Creating,     \* the service does not exist yet (createService path)
  BG,           \* blue/green: service reads "stable" while the deployment is still IN_PROGRESS (#1146)
  Skew,         \* "none" | "ahead" (local clock ahead of AWS) | "behind"
  StaleSvc,     \* DescribeServices may return the pre-UpdateService view for a while
  DescribeLag,  \* DescribeServiceDeployments may return [] for an ARN that ListServiceDeployments already returned
  PrevInFlight, \* a previous deployment (sd0) is IN_PROGRESS when deploy starts
  StaleAfterRB, \* DescribeServices may still show the new TD as PRIMARY after the rollback (stale)
  K1, K2        \* poll budgets: findServiceDeploymentTimeout (10s) / findStartedServiceDeploymentTimeout (5m)

TargetTD == IF SameTD THEN "old" ELSE "new"
Active   == {"PENDING", "IN_PROGRESS"}
Terminal == {"SUCCESSFUL", "ROLLBACK_SUCCESSFUL", "STOPPED"}

VARIABLES
  \* AWS side
  updated,      \* UpdateService / CreateService has been accepted
  sd,           \* status of the service deployment created by this command ("NONE" = not created yet)
  sdVisible,    \* DescribeServiceDeployments returns sd
  sd0,          \* status of a previous in-flight deployment ("NONE" if none)
  primaryTD,    \* TD of the PRIMARY deployment in DescribeServices (true state)
  converged,    \* DescribeServices no longer returns the pre-update view
  rbConverged,  \* DescribeServices reflects the rollback
  stageReached, \* history: target lifecycle stage reached while IN_PROGRESS
  paused,       \* pause hook awaiting action
  pausedSeen,   \* history
  \* ecspresso side
  pc, arn, n1, n2, result, timedOut

vars == <<updated, sd, sdVisible, sd0, primaryTD, converged, rbConverged,
          stageReached, paused, pausedSeen, pc, arn, n1, n2, result, timedOut>>

\* created-after-startedAt as compared by ecspresso (server CreatedAt vs local clock)
NewAfter == Skew # "ahead"
OldAfter == Skew = "behind"

Init ==
  /\ updated = FALSE
  /\ sd = "NONE" /\ sdVisible = FALSE
  /\ sd0 = IF PrevInFlight /\ ~Creating THEN "IN_PROGRESS" ELSE "NONE"
  /\ primaryTD = IF Creating THEN "none" ELSE "old"
  /\ converged = FALSE /\ rbConverged = FALSE
  /\ stageReached = FALSE /\ paused = FALSE /\ pausedSeen = FALSE
  /\ pc = "update" /\ arn = "none" /\ n1 = 0 /\ n2 = 0
  /\ result = "none" /\ timedOut = FALSE

----------------------------------------------------------------------------
(* Reads of DescribeServices                                               *)
\* primary TD and "primary created after startedAt" as seen by a read
ReadPrimary(stale) ==
  IF stale THEN (IF Creating THEN "none" ELSE "old")
  ELSE primaryTD
RolledBackStaleTD(staleRB) ==
  IF staleRB THEN TargetTD ELSE primaryTD
CanBeStale == StaleSvc /\ ~converged
CanBeStaleRB == StaleAfterRB /\ ~rbConverged /\ sd \in {"ROLLBACK_IN_PROGRESS", "ROLLBACK_SUCCESSFUL"}

\* services-stable acceptor: one deployment and running == desired
TrueStable ==
  \/ sd \in Terminal
  \/ (BG /\ sd = "IN_PROGRESS" /\ stageReached)   \* #1146: BG service reads stable mid-deployment
  \/ (~updated /\ sd0 # "IN_PROGRESS")
StaleStable == sd0 # "IN_PROGRESS" /\ ~Creating

HasDone == WaitUntil \in {"stage", "paused"}

Finish(r) == /\ result' = r /\ pc' = "done"

----------------------------------------------------------------------------
(* ecspresso                                                               *)

\* DeployByECS: UpdateService, then sleep 3s (deploy.go L229-233)
Update ==
  /\ pc = "update"
  /\ updated' = TRUE
  /\ primaryTD' = TargetTD
  /\ pc' = IF Variant = "pre1146" /\ Creating THEN "stable_nc"
           ELSE IF WaitUntil = "stable" THEN "stable" ELSE "find1"
  /\ UNCHANGED <<sd, sdVisible, sd0, converged, rbConverged, stageReached, paused, pausedSeen, arn, n1, n2, result, timedOut>>

\* findActiveECSDeploymentArn(10s, afterStartedAt) (rollback.go L456/L478)
\* statuses PENDING/IN_PROGRESS (pre1090: IN_PROGRESS only); most recent wins
Cand1 ==
  LET act == IF Variant = "pre1090" THEN {"IN_PROGRESS"} ELSE Active IN
  (IF sd \in act /\ NewAfter THEN {"sd"} ELSE {}) \cup
  (IF sd0 \in act /\ OldAfter THEN {"sd0"} ELSE {})
Find1 ==
  /\ pc = "find1"
  /\ IF Cand1 # {}
       THEN /\ arn' = IF "sd" \in Cand1 THEN "sd" ELSE "sd0"
            /\ pc' = "poll" /\ UNCHANGED <<n1, result>>
       ELSE IF n1 < K1 THEN /\ n1' = n1 + 1 /\ UNCHANGED <<pc, arn, result>>
       ELSE IF Variant = "pre1090"
              \* pre-fix: ErrNotFound -> "No active deployment found" -> nil
              THEN IF HasDone THEN /\ Finish("success") /\ UNCHANGED <<arn, n1>>
                   ELSE /\ pc' = "confirm" /\ UNCHANGED <<arn, n1, result>>
              ELSE /\ pc' = "descSvc" /\ UNCHANGED <<arn, n1, result>>
  /\ UNCHANGED <<updated, sd, sdVisible, sd0, primaryTD, converged, rbConverged, stageReached, paused, pausedSeen, n2, timedOut>>

\* findServiceDeploymentToWait: DescribeService + primaryDeploymentStartedAfter (wait.go L368-374)
DescSvc ==
  /\ pc = "descSvc"
  /\ \E stale \in (IF CanBeStale THEN {TRUE, FALSE} ELSE {FALSE}):
       LET newPrimary == ~stale /\ updated /\ NewAfter IN
       IF newPrimary THEN /\ pc' = "find2" /\ UNCHANGED result
       ELSE \* ErrNotFound
         IF WaitUntil = "deployed"
           THEN /\ pc' = "stable" /\ UNCHANGED result        \* waitServiceDeployed L450-454
           ELSE /\ Finish("success")                         \* waitServiceDeployment L469-472 -> Deploy returns nil
  /\ UNCHANGED <<updated, sd, sdVisible, sd0, primaryTD, converged, rbConverged, stageReached, paused, pausedSeen, arn, n1, n2, timedOut>>

\* findECSDeploymentArn(5m, startedAt, any status) (wait.go L379-386)
Find2 ==
  /\ pc = "find2"
  /\ IF sd # "NONE" /\ NewAfter
       THEN /\ arn' = "sd" /\ pc' = "poll" /\ UNCHANGED <<n2, result>>
       ELSE IF sd0 # "NONE" /\ OldAfter
       THEN /\ arn' = "sd0" /\ pc' = "poll" /\ UNCHANGED <<n2, result>>
       ELSE IF n2 < K2 THEN /\ n2' = n2 + 1 /\ UNCHANGED <<pc, arn, result>>
       ELSE /\ Finish("error") /\ UNCHANGED <<arn, n2>>   \* not wrapped as ErrNotFound
  /\ UNCHANGED <<updated, sd, sdVisible, sd0, primaryTD, converged, rbConverged, stageReached, paused, pausedSeen, n1, timedOut>>

StatusOf(a) == IF a = "sd" THEN sd ELSE sd0
DoneCond(a) ==
  IF a = "sd" THEN (\/ WaitUntil = "stage" /\ stageReached
                    \/ WaitUntil = "paused" /\ paused)
  ELSE FALSE   \* sd0: not modelled as reaching stages

\* waitServiceDeployment poll loop (wait.go L495-558) + evaluateDeploymentStatus (L573)
Poll ==
  /\ pc = "poll"
  /\ IF arn = "sd" /\ ~sdVisible
       \* DescribeServiceDeployments returns [] -> ErrNotFound (L512-514);
       \* Deploy swallows ErrNotFound (deploy.go L197-202) and returns nil
       THEN Finish("success")
       ELSE LET st == StatusOf(arn) IN
         CASE st = "SUCCESSFUL" ->
                IF ~HasDone /\ Variant # "pre1146"
                  THEN /\ pc' = IF Creating THEN "done" ELSE "confirm"
                       /\ result' = IF Creating THEN "success" ELSE "none"
                  ELSE Finish("success")
           [] st = "ROLLBACK_SUCCESSFUL" ->
                IF HasDone THEN Finish("error")
                ELSE /\ pc' = IF Creating THEN "done" ELSE "confirm"
                     /\ result' = IF Creating THEN "success" ELSE "none"
           [] st = "STOPPED" -> Finish("error")
           [] st \in Active /\ HasDone /\ DoneCond(arn) -> Finish("success")
           [] OTHER -> UNCHANGED <<pc, result>>
  /\ UNCHANGED <<updated, sd, sdVisible, sd0, primaryTD, converged, rbConverged, stageReached, paused, pausedSeen, arn, n1, n2, timedOut>>

\* WaitServiceStable (wait.go L279) then confirm
Stable ==
  /\ pc \in {"stable", "stable_nc"}
  /\ \E stale \in (IF CanBeStale THEN {TRUE, FALSE} ELSE {FALSE}):
       IF (stale /\ StaleStable) \/ (~stale /\ TrueStable)
         THEN IF pc = "stable_nc" THEN Finish("success")      \* pre1146 createService: no confirm
              ELSE /\ pc' = "confirm" /\ UNCHANGED result
         ELSE UNCHANGED <<pc, result>>
  /\ UNCHANGED <<updated, sd, sdVisible, sd0, primaryTD, converged, rbConverged, stageReached, paused, pausedSeen, arn, n1, n2, timedOut>>

\* confirmPrimaryTD (wait.go L209-226): compares only the TD name of PRIMARY
Confirm ==
  /\ pc = "confirm"
  /\ \E stale \in (IF CanBeStale THEN {TRUE, FALSE} ELSE {FALSE}):
     \E staleRB \in (IF CanBeStaleRB THEN {TRUE, FALSE} ELSE {FALSE}):
       LET td == IF stale THEN ReadPrimary(TRUE) ELSE RolledBackStaleTD(staleRB) IN
       Finish(IF td = TargetTD THEN "success" ELSE "error")
  /\ UNCHANGED <<updated, sd, sdVisible, sd0, primaryTD, converged, rbConverged, stageReached, paused, pausedSeen, arn, n1, n2, timedOut>>

\* ctx deadline (App.Start, config timeout) or waiter max wait
Timeout ==
  /\ pc \in {"find1", "descSvc", "find2", "poll", "stable", "stable_nc"}
  /\ timedOut' = TRUE
  /\ Finish("error")
  /\ UNCHANGED <<updated, sd, sdVisible, sd0, primaryTD, converged, rbConverged, stageReached, paused, pausedSeen, arn, n1, n2>>

----------------------------------------------------------------------------
(* AWS                                                                     *)
ecsVars == <<pc, arn, n1, n2, result, timedOut>>

CreateSD ==      \* asynchronous, arbitrarily late
  /\ updated /\ sd = "NONE"
  /\ sd' = "PENDING"
  /\ sdVisible' = ~DescribeLag
  /\ UNCHANGED <<updated, sd0, primaryTD, converged, rbConverged, stageReached, paused, pausedSeen>> /\ UNCHANGED ecsVars
SDVisible ==
  /\ sd # "NONE" /\ ~sdVisible /\ sdVisible' = TRUE
  /\ UNCHANGED <<updated, sd, sd0, primaryTD, converged, rbConverged, stageReached, paused, pausedSeen>> /\ UNCHANGED ecsVars
Start ==
  /\ sd = "PENDING" /\ sd' = "IN_PROGRESS"
  /\ UNCHANGED <<updated, sdVisible, sd0, primaryTD, converged, rbConverged, stageReached, paused, pausedSeen>> /\ UNCHANGED ecsVars
ReachStage ==
  /\ sd = "IN_PROGRESS" /\ ~stageReached /\ ~paused /\ stageReached' = TRUE
  /\ UNCHANGED <<updated, sd, sdVisible, sd0, primaryTD, converged, rbConverged, paused, pausedSeen>> /\ UNCHANGED ecsVars
Pause ==
  /\ sd = "IN_PROGRESS" /\ ~pausedSeen /\ paused' = TRUE /\ pausedSeen' = TRUE
  /\ UNCHANGED <<updated, sd, sdVisible, sd0, primaryTD, converged, rbConverged, stageReached>> /\ UNCHANGED ecsVars
Resume ==
  /\ paused /\ paused' = FALSE
  /\ UNCHANGED <<updated, sd, sdVisible, sd0, primaryTD, converged, rbConverged, stageReached, pausedSeen>> /\ UNCHANGED ecsVars
Succeed ==
  /\ sd = "IN_PROGRESS" /\ ~paused /\ stageReached /\ sd' = "SUCCESSFUL"   \* every stage is passed before SUCCESSFUL
  /\ UNCHANGED <<updated, sdVisible, sd0, primaryTD, converged, rbConverged, stageReached, paused, pausedSeen>> /\ UNCHANGED ecsVars
\* circuit breaker / alarm rollback: ECS starts a new PRIMARY on the source revision
RollBack ==
  /\ ~Creating /\ sd = "IN_PROGRESS"
  /\ sd' = "ROLLBACK_IN_PROGRESS" /\ primaryTD' = "old" /\ paused' = FALSE
  /\ UNCHANGED <<updated, sdVisible, sd0, converged, rbConverged, stageReached, pausedSeen>> /\ UNCHANGED ecsVars
RollBackDone ==
  /\ sd = "ROLLBACK_IN_PROGRESS" /\ sd' = "ROLLBACK_SUCCESSFUL"
  /\ UNCHANGED <<updated, sdVisible, sd0, primaryTD, converged, rbConverged, stageReached, paused, pausedSeen>> /\ UNCHANGED ecsVars
\* the previous deployment ends after UpdateService (superseded, or finishes at the same time)
Sd0End ==
  /\ updated /\ sd0 = "IN_PROGRESS"
  /\ sd0' \in {"STOPPED", "SUCCESSFUL"}
  /\ UNCHANGED <<updated, sd, sdVisible, primaryTD, converged, rbConverged, stageReached, paused, pausedSeen>> /\ UNCHANGED ecsVars
Converge ==
  /\ updated /\ ~converged /\ converged' = TRUE
  /\ UNCHANGED <<updated, sd, sdVisible, sd0, primaryTD, rbConverged, stageReached, paused, pausedSeen>> /\ UNCHANGED ecsVars
ConvergeRB ==
  /\ sd \in {"ROLLBACK_IN_PROGRESS", "ROLLBACK_SUCCESSFUL"} /\ ~rbConverged /\ rbConverged' = TRUE
  /\ UNCHANGED <<updated, sd, sdVisible, sd0, primaryTD, converged, stageReached, paused, pausedSeen>> /\ UNCHANGED ecsVars

Ecspresso == Update \/ Find1 \/ DescSvc \/ Find2 \/ Poll \/ Stable \/ Confirm \/ Timeout
AWS == CreateSD \/ SDVisible \/ Start \/ ReachStage \/ Pause \/ Resume \/ Succeed
       \/ RollBack \/ RollBackDone \/ Sd0End \/ Converge \/ ConvergeRB

Next == Ecspresso \/ AWS \/ (pc = "done" /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars /\ WF_vars(Ecspresso)

----------------------------------------------------------------------------
(* Properties (README "Waiting for the deployment", L499-511)              *)

\* P1 "deployed": success only if this command's deployment completed (SUCCESSFUL).
\*    "stable": success only if the service is really stable on the target TD.
\*    "stage"/"paused": success only if the condition was met while progressing.
\*    New service: same, but nothing to compare with.
Good ==
  CASE WaitUntil = "deployed" -> sd = "SUCCESSFUL"
    [] WaitUntil = "stable"   -> TrueStable /\ primaryTD = TargetTD /\ sd \notin {"ROLLBACK_IN_PROGRESS", "ROLLBACK_SUCCESSFUL"}
    [] WaitUntil = "stage"    -> stageReached
    [] WaitUntil = "paused"   -> pausedSeen \/ sd = "SUCCESSFUL"   \* completing without a pause is accepted (wait.go L575)
SuccessIsReal == (result = "success") => Good

\* P2 "exits non-zero when the deployment ... is rolled back before the wait condition is met"
NoRolledBackSuccess ==
  (result = "success" /\ sd \in {"ROLLBACK_IN_PROGRESS", "ROLLBACK_SUCCESSFUL"})
     => (WaitUntil \in {"stage", "paused"} /\ (stageReached \/ pausedSeen))

\* P3 timeouts are errors
NoSuccessOnTimeout == timedOut => result = "error"

\* P4 wait terminates (success or error)
Terminates == <>(pc = "done")
=============================================================================
