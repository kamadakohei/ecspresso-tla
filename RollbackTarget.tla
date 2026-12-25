--------------------------- MODULE RollbackTarget ---------------------------
(***************************************************************************)
(* Which task definition `rollback --with-previous-task-definition` (and   *)
(* the CodeDeploy "no deployment in progress" branch) picks.               *)
(*   rollback.go FindRollbackTarget L334-367: list ACTIVE revisions of the *)
(*   family in descending order and take the one right after the current.  *)
(*   rollbackTaskDefinition L193 deregisters the rolled-back revision.     *)
(* A history of deploys: each registers a new revision; it either becomes  *)
(* the running revision or fails (circuit breaker returns to the previous).*)
(***************************************************************************)
EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS MaxRev, MaxRollbacks

VARIABLES
  registered,   \* number of revisions registered (1..registered)
  inactive,     \* deregistered revisions
  running,      \* revision the service runs
  served,       \* history: revisions that ever ran as the result of a successful deploy
  prevGood,     \* revision that was running before the last successful deploy / rollback
  rollbacks, lastTarget, lastExpected

vars == <<registered, inactive, running, served, prevGood, rollbacks, lastTarget, lastExpected>>

Init ==
  /\ registered = 1 /\ inactive = {} /\ running = 1 /\ served = {1}
  /\ prevGood = 0 /\ rollbacks = 0 /\ lastTarget = 0 /\ lastExpected = 0

DeployOK ==
  /\ registered < MaxRev
  /\ registered' = registered + 1 /\ running' = registered + 1
  /\ served' = served \cup {registered + 1} /\ prevGood' = running
  /\ UNCHANGED <<inactive, rollbacks, lastTarget, lastExpected>>

DeployFail ==   \* registered, deployed, rolled back by the circuit breaker (or never deployed)
  /\ registered < MaxRev
  /\ registered' = registered + 1
  /\ UNCHANGED <<inactive, running, served, prevGood, rollbacks, lastTarget, lastExpected>>

\* FindRollbackTarget: first ACTIVE revision below the current one (desc order)
Below(r) == {x \in 1..(r-1) : x \notin inactive}
FindTarget(r) == IF Below(r) = {} THEN 0 ELSE CHOOSE x \in Below(r) : \A y \in Below(r) : y <= x

Rollback ==
  /\ rollbacks < MaxRollbacks
  /\ running \notin inactive
  /\ LET t == FindTarget(running) IN
       /\ t # 0
       /\ lastTarget' = t /\ lastExpected' = prevGood
       /\ inactive' = inactive \cup {running}      \* --deregister-task-definition (default true)
       /\ prevGood' = 0                             \* unknown after a rollback
       /\ running' = t
       /\ rollbacks' = rollbacks + 1
  /\ UNCHANGED <<registered, served>>

Next == DeployOK \/ DeployFail \/ Rollback \/ UNCHANGED vars
Spec == Init /\ [][Next]_vars

\* README L742: "finds the previous revision by listing the task definition family
\* in descending order". Intended (user expectation, issue scope): go back to the
\* revision that was running before the last successful deploy.
RollbackToPrevGood == (lastTarget # 0 /\ lastExpected # 0) => lastTarget = lastExpected
\* weaker: never roll back to a revision that never ran successfully
RollbackToServed == lastTarget # 0 => lastTarget \in served
=============================================================================
