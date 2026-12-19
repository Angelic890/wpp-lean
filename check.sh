#!/usr/bin/env bash
# Execute at the repository root with the pinned Lean toolchain and Mathlib.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p logs
lake env lean --version | tee logs/version.txt
lake build WPP 2>&1 | tee logs/build.txt
lake env lean -t0 review/MainClaim.lean 2>&1 | tee logs/claims.txt
grep -F "'WPP.Paper.guarantee' depends on axioms: [propext, Classical.choice, Quot.sound]" logs/claims.txt
if grep -Eq 'sorryAx|Lean\.ofReduceBool|Lean\.ofReduceNat|admitAx|declaration uses .sorry.' logs/{build,claims}.txt; then
  echo 'Rejected placeholder or compiler-assisted axiom' >&2
  exit 1
fi
lake env lean -t0 -j1 -s65536 --run review/Replay.lean 2>&1 | tee logs/replay.txt
lake env lean -t0 --run review/Smoke.lean 2>&1 | tee logs/smoke.txt
