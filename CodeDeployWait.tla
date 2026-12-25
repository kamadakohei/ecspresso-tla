-------------------------- MODULE CodeDeployWait --------------------------
(***************************************************************************)
(* ecspresso v3.0.1 `deploy` with the CODE_DEPLOY deployment controller.   *)
(*   deploy.go DeployByCodeDeploy L315, createDeployment L452,             *)
(*             Deploy L197-202 (ErrNotFound from wait => success)          *)
(*   wait.go   getCodeDeployDeploymentID L731, WaitForCodeDeploy L759,     *)
(*             WaitForCodeDeployLifecycle L778-849                          *)
(* Lifecycle events of an ECS deployment, in order:                        *)
(*   BeforeInstall, AfterInstall, AfterAllowTestTraffic,                   *)
(*   BeforeAllowTraffic, AfterAllowTraffic  (modelled as 1..NE)            *)
(***************************************************************************)
EXTENDS Naturals

CONSTANTS
  Mode,          \* "success" (WaitForCodeDeploy) | "lifecycle" (codedeploy:<event>)
  TargetEvent,   \* index of the awaited lifecycle event
  NE,            \* number of lifecycle events
  SkipOnFail,    \* on failure, the remaining events become Skipped (else stay Pending)
  ListLag,       \* ListDeployments may not show a just-created deployment
  AutoRollback,  \* --rollback-events: a failure creates a rollback deployment
  FastFail       \* the deployment may fail between CreateDeployment and the first ListDeployments

Events == 1..NE

VARIABLES
  cd,        \* status of the deployment created by this command: "NONE","Created","InProgress","Succeeded","Failed"
  listed,    \* ListDeployments shows it
  ev,        \* ev[i] \in {"Pending","InProgress","Succeeded","Failed","Skipped"}
  rb,        \* status of the auto rollback deployment ("NONE" if none)
  pc, watched, result

vars == <<cd, listed, ev, rb, pc, watched, result>>
InProgressStatuses == {"Created", "InProgress"}   \* + Queued, Ready (IncludeOnlyStatuses L741-746)

Init ==
  /\ cd = "NONE" /\ listed = FALSE /\ ev = [i \in Events |-> "Pending"] /\ rb = "NONE"
  /\ pc = "create" /\ watched = "none" /\ result = "none"

Finish(r) == result' = r /\ pc' = "done"

(* ecspresso *)
Create ==   \* UpdateService + CreateDeployment, no sleep afterwards
  /\ pc = "create" /\ cd' = "Created" /\ listed' = ~ListLag /\ pc' = "list"
  /\ UNCHANGED <<ev, rb, watched, result>>

\* getCodeDeployDeploymentID: ListDeployments(in-progress statuses)[0]
List ==
  /\ pc = "list"
  /\ LET mine == listed /\ cd \in InProgressStatuses
         rbIn == rb \in InProgressStatuses IN
     IF mine \/ rbIn
       THEN \E w \in (IF mine THEN {"cd"} ELSE {}) \cup (IF rbIn THEN {"rb"} ELSE {}):
              /\ watched' = w /\ pc' = IF Mode = "success" THEN "waiter" ELSE "lifecycle"
              /\ UNCHANGED result
       ELSE /\ Finish("success") /\ UNCHANGED watched   \* ErrNotFound => Deploy returns nil
  /\ UNCHANGED <<cd, listed, ev, rb>>

StatusOf(w) == IF w = "cd" THEN cd ELSE rb

\* DeploymentSuccessful waiter
Waiter ==
  /\ pc = "waiter"
  /\ CASE StatusOf(watched) = "Succeeded" -> Finish("success")
       [] StatusOf(watched) \in {"Failed", "Stopped"} -> Finish("error")
       [] OTHER -> UNCHANGED <<pc, result>>
  /\ UNCHANGED <<cd, listed, ev, rb, watched>>

\* WaitForCodeDeployLifecycle poll (only the watched deployment's events; rb has no events here)
Lifecycle ==
  /\ pc = "lifecycle"
  /\ IF watched = "cd"
       THEN CASE ev[TargetEvent] = "Succeeded" -> Finish("success")
              [] ev[TargetEvent] = "Failed"    -> Finish("error")
              [] ev[TargetEvent] = "Skipped"   -> Finish("success")       \* L829-831
              [] cd # "InProgress" /\ cd # "Created" -> Finish("success")   \* L840-845 "lifecycle event incomplete"
              [] OTHER -> UNCHANGED <<pc, result>>
       ELSE IF rb \notin InProgressStatuses THEN Finish("success") ELSE UNCHANGED <<pc, result>>
  /\ UNCHANGED <<cd, listed, ev, rb, watched>>

Timeout ==
  /\ pc \in {"waiter", "lifecycle"} /\ Finish("error")
  /\ UNCHANGED <<cd, listed, ev, rb, watched>>

(* AWS *)
ecs == <<pc, watched, result>>
BecomeListed == /\ cd # "NONE" /\ ~listed /\ listed' = TRUE /\ UNCHANGED <<cd, ev, rb>> /\ UNCHANGED ecs
StartCD == /\ cd = "Created" /\ cd' = "InProgress" /\ UNCHANGED <<listed, ev, rb>> /\ UNCHANGED ecs
NextEvent(i) == i \in Events /\ ev[i] = "Pending" /\ \A j \in 1..(i-1) : ev[j] = "Succeeded"
RunEvent ==
  /\ cd = "InProgress"
  /\ \E i \in Events : NextEvent(i) /\ ev' = [ev EXCEPT ![i] = "Succeeded"]
  /\ UNCHANGED <<cd, listed, rb>> /\ UNCHANGED ecs
SucceedCD ==
  /\ cd = "InProgress" /\ \A i \in Events : ev[i] = "Succeeded"
  /\ cd' = "Succeeded" /\ UNCHANGED <<listed, ev, rb>> /\ UNCHANGED ecs
FailCD ==   \* a hook fails (or alarm / timeout)
  /\ cd \in {"Created", "InProgress"}
  /\ (FastFail \/ pc # "list")
  /\ \E i \in Events :
       /\ NextEvent(i)
       /\ ev' = [j \in Events |-> IF j = i THEN "Failed"
                                   ELSE IF j > i THEN (IF SkipOnFail THEN "Skipped" ELSE "Pending")
                                   ELSE ev[j]]
  /\ cd' = "Failed"
  /\ rb' = IF AutoRollback THEN "Created" ELSE "NONE"
  /\ UNCHANGED listed /\ UNCHANGED ecs
RbProgress ==
  /\ rb \in {"Created", "InProgress"}
  /\ rb' = IF rb = "Created" THEN "InProgress" ELSE "Succeeded"
  /\ UNCHANGED <<cd, listed, ev>> /\ UNCHANGED ecs

Ecspresso == Create \/ List \/ Waiter \/ Lifecycle \/ Timeout
AWS == BecomeListed \/ StartCD \/ RunEvent \/ SucceedCD \/ FailCD \/ RbProgress
Next == Ecspresso \/ AWS \/ (pc = "done" /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars /\ WF_vars(Ecspresso)

(* README L506-511: "codedeploy:<event>: Waits until the specified CodeDeploy *)
(* lifecycle event completes"; "Other values wait until the CodeDeploy      *)
(* deployment succeeds"; "exits with a non-zero status when the deployment  *)
(* fails or is rolled back before the wait condition is met".               *)
Good ==
  IF Mode = "success" THEN cd = "Succeeded"
  ELSE \/ ev[TargetEvent] = "Succeeded"
       \/ (ev[TargetEvent] = "Skipped" /\ cd # "Failed")   \* a hook-less event may legitimately be skipped
SuccessIsReal == result = "success" => Good
Terminates == <>(pc = "done")
=============================================================================
