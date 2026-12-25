# TLA+ models of ecspresso v3.0.1 deploy / wait (for kayac/ecspresso#1165)

These models were written with AI assistance (Claude) from the v3.0.1 source.
Each counterexample was then checked against unmodified v3.0.1 code with a Go test that fakes the AWS responses.
#1165 was also reproduced on a real ECS service.
The models describe the code as written, not as it should be.

## Files

| File | What it models |
|---|---|
| `DeployWait.tla` | `deploy` with the ECS deployment controller, and its wait (`deploy.go` Deploy / DeployByECS, `wait.go` WaitFunc, confirmPrimaryTD, WaitServiceStable, findServiceDeploymentToWait, waitServiceDeployed, waitServiceDeployment, evaluateDeploymentStatus, `create.go` createService) |
| `CodeDeployWait.tla` | `deploy` with the CODE_DEPLOY controller (getCodeDeployDeploymentID, WaitForCodeDeploy, WaitForCodeDeployLifecycle) |
| `RollbackTarget.tla` | Which task definition `rollback` picks (FindRollbackTarget). It does not model the wait after `rollback` |
| `cfg/*.cfg` | One TLC configuration per combination |
| `run.sh` | Runs TLC on the configurations and prints one result line for each |

## How to run

You need Java and `tla2tools.jar` from the [TLA+ releases](https://github.com/tlaplus/tlaplus/releases).

```sh
export TLA2TOOLS=/path/to/tla2tools.jar   # or put tla2tools.jar in this directory
./run.sh                                  # all 34 configurations, about 15 seconds
./run.sh sametd_deployed                  # one configuration: the #1165 counterexample
```

Each line shows the configuration, the model and the TLC result:

```
sametd_deployed                DeployWait       Error: Invariant SuccessIsReal is violated. | 567 distinct states found
base_deployed                  DeployWait       No error has been found | 1621 distinct states found
```

The full TLC output, including the counterexample trace, is written to `out/<config>.log`.

## DeployWait.tla

### Paths covered

Constants select the combination:

| Constant | Values | Meaning |
|---|---|---|
| `WaitUntil` | `deployed`, `stable`, `paused`, `stage` | `--wait-until` |
| `SameTD` | TRUE / FALSE | The task definition does not change: `refresh`, `--skip-task-definition --force-new-deployment`, `--revision` or `--latest-task-definition` pointing at the current revision |
| `Creating` | TRUE / FALSE | The service does not exist yet (createService path) |
| `BG` | TRUE / FALSE | Blue/green: the service reads stable while the deployment is still IN_PROGRESS (#1146) |
| `Skew` | `none`, `ahead`, `behind` | Local clock vs AWS `CreatedAt` |
| `StaleSvc`, `StaleAfterRB` | TRUE / FALSE | DescribeServices may return an older view |
| `DescribeLag` | TRUE / FALSE | DescribeServiceDeployments may return `[]` for an ARN that ListServiceDeployments returned |
| `PrevInFlight` | TRUE / FALSE | A previous deployment is IN_PROGRESS when deploy starts |
| `Variant` | `v301`, `pre1090`, `pre1146` | The v3.0.1 code, or the code before the #1090 / #1146 fixes (calibration) |

AWS behaviour is nondeterministic: the service deployment is created asynchronously and arbitrarily late, and it may succeed, be rolled back by the circuit breaker, or stop.

Not covered: the wait inside `ecspresso rollback`, `continue`, `wait`, Express mode.
`ecspresso rollback` also calls `confirmPrimaryTD`. With `--with-previous-task-definition` the target differs from the current revision, so the name check should still see a rollback of the rollback. In the other rollback path the target can be the same task definition, so the same hole may exist. Neither case is modelled or tested.

### Invariants (from README "Waiting for the deployment")

```tla
Good ==
  CASE WaitUntil = "deployed" -> sd = "SUCCESSFUL"
    [] WaitUntil = "stable"   -> TrueStable /\ primaryTD = TargetTD /\ sd \notin {"ROLLBACK_IN_PROGRESS", "ROLLBACK_SUCCESSFUL"}
    [] WaitUntil = "stage"    -> stageReached
    [] WaitUntil = "paused"   -> pausedSeen \/ sd = "SUCCESSFUL"
SuccessIsReal       == (result = "success") => Good
NoRolledBackSuccess == (result = "success" /\ sd \in {"ROLLBACK_IN_PROGRESS", "ROLLBACK_SUCCESSFUL"})
                         => (WaitUntil \in {"stage", "paused"} /\ (stageReached \/ pausedSeen))
NoSuccessOnTimeout  == timedOut => result = "error"
Terminates          == <>(pc = "done")
```

### Results

Calibration first: with `Variant = pre1090` and `pre1146`, TLC finds the #1090 and #1146 failures; with `v301` it does not.

| Config | Result | Status in real code |
|---|---|---|
| `base_*` (no faults; deployed, deployed+BG, stable, stage, paused, create+BG, previous deployment in flight) | no error | — |
| `pre1090_*`, `pre1146_create_bg` | SuccessIsReal violated | the old bugs, as expected |
| `sametd_deployed`, `sametd_deployed_bg` | SuccessIsReal violated | **#1165**. Go test and real ECS |
| `sametd_stable_bgFALSE`, `sametd_stable_bgTRUE` | SuccessIsReal violated | **`--wait-until=stable` has the same hole.** Model only so far: service stable, then `confirmPrimaryTD` passes because the rolled-back revision has the same name |
| `describelag_deployed` | SuccessIsReal violated | Go test: `[]` from DescribeServiceDeployments gives ErrNotFound, which Deploy treats as success. Not known whether AWS returns `[]` here |
| `skewahead_stage`, `skewahead_paused`, `skewahead_deployed_bg` | SuccessIsReal violated | Go test for `stage`: with the local clock ahead of AWS, the wait returns at once. Requires clock skew larger than a few seconds |
| `skewahead_deployed_rolling` | no error | saved by the stable wait plus `confirmPrimaryTD` |
| `stalesvc_*`, `staleRB_deployed`, `skewbehind_prev_deployed` | SuccessIsReal violated | model only; needs DescribeServices to stay stale for a long time, which I consider unrealistic |

`NoSuccessOnTimeout` and `Terminates` hold in every configuration.

## CodeDeployWait.tla

| Config | Result | Status in real code |
|---|---|---|
| `cd_base_success`, `cd_base_success_autorb`, `cd_lifecycle_first` | no error | — |
| `cd_lifecycle_skip`, `cd_lifecycle_noskip` | SuccessIsReal violated | Go test: with `--wait-until=codedeploy:<event>`, a deployment that fails at an earlier hook returns success, whether the later events become Skipped (`wait.go` L829-831) or stay Pending (L840-845) |
| `cd_listlag_*`, `cd_fastfail*` | SuccessIsReal violated | Go test: if ListDeployments right after CreateDeployment does not return the deployment, Deploy treats ErrNotFound as success. Likelihood low |

## RollbackTarget.tla

`rb_prevgood` and `rb_served` fail: after a failed deploy of revision 2 and a successful deploy of 3, `rollback --with-previous-task-definition` picks 2, which never ran.
README says it takes the previous revision in descending order, so this is the documented behaviour.

## Other counterexamples (separate models, not included here)

Each was confirmed with a Go test against v3.0.1 unless noted.

- `diff` vs `deploy` for omitted fields, the same class as #1121:
  - `earlySuccessCriteria` omitted in the file: `diff` shows it removed, `deploy` keeps it (README L537 says omitting keeps the current setting).
  - `placementStrategy` / `placementConstraints` omitted: `diff` shows them removed, `deploy` sends nil and ECS keeps them.
  - `healthCheckGracePeriodSeconds` and `propagateTags`: a service created by ecspresso itself keeps showing a diff for these. Seen on real ECS with v3.0.1 and v2.8.8.
- `verify`:
  - HEAD answered with 429 three times ends as NG, while the same on GET ends as SKIP.
  - `registry/client.go` L281 compares `arch` with `p.OS` and `os` with `p.Architecture`.
  - A 429 from the token endpoint is not treated as a rate limit.

## A note for an exhaustive Go test

The dimensions that mattered in the model: command (deploy, refresh / skip-task-definition, create, rollback) × wait condition (deployed, stable, paused, stage, codedeploy:X) × final deployment status (SUCCESSFUL, ROLLBACK_SUCCESSFUL, STOPPED, never found) × whether the task definition changes × blue/green or not.
The property to check for each combination: if the deployment is rolled back or stopped before the wait condition is met, the command fails.
