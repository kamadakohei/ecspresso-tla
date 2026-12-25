#!/bin/bash
# usage:
#   ./run.sh                       run every configuration in cfg/
#   ./run.sh <config>...           e.g. ./run.sh sametd_deployed sametd_stable_bgFALSE
# The model is chosen from the config name: cd_* -> CodeDeployWait, rb_* -> RollbackTarget, others -> DeployWait.
# Needs Java and tla2tools.jar (https://github.com/tlaplus/tlaplus/releases).
# Set TLA2TOOLS to its path, or put it in this directory.
cd "$(dirname "$0")" || exit 1
J=${TLA2TOOLS:-tla2tools.jar}
[ -f "$J" ] || { echo "tla2tools.jar not found: $J" >&2; exit 1; }
[ $# -eq 0 ] && set -- $(ls cfg | sed 's/\.cfg$//')
mkdir -p out
for r in "$@"; do
  case $r in cd_*) spec=CodeDeployWait ;; rb_*) spec=RollbackTarget ;; *) spec=DeployWait ;; esac
  java -XX:+UseParallelGC -cp "$J" tlc2.TLC -workers auto -deadlock -metadir "out/states_$r" -config "cfg/$r.cfg" "$spec.tla" > "out/$r.log" 2>&1
  printf "%-30s %-16s %s | %s\n" "$r" "$spec" \
    "$(grep -E -o 'Invariant [A-Za-z]+ is violated|Temporal properties were violated|No error has been found|Error: .*' "out/$r.log" | head -1)" \
    "$(grep -E -o '[0-9,]+ distinct states found' "out/$r.log" | tail -1)"
done
