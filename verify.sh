#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake update
lake build Gerzon
lake env lean FixedDimension.lean > fixed-dimension-run.txt
lake env lean ReplayCheck.lean > kernel-replay-run.txt
tail -3 kernel-replay-run.txt
lake env lean Statements.lean > statements-run.txt
lake env lean Audit.lean > axioms-run.txt
tail -28 axioms-run.txt
if grep -Eq 'sorryAx|ofReduceBool|Lean.ofReduce|admit' axioms-run.txt; then
  echo "Unexpected dependency" >&2
  exit 1
fi
