#!/usr/bin/env bash
# Run from the extracted source folder, with Lean 4.36.0 on PATH or via elan.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
lean --version
python3 -B generate.py --check
python3 -B certificate-data/replay.py
python3 -B certificate-data/tests.py
lake exe cache get Mathlib.MeasureTheory.Integral.Bochner.Basic \
  Mathlib.MeasureTheory.Integral.Bochner.Set Mathlib.MeasureTheory.Integral.Bochner.L1 \
  Mathlib.MeasureTheory.Measure.Lebesgue.Basic Mathlib.Algebra.Order.Floor.Ring \
  Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.FieldSimp Mathlib.Tactic.NormNum
lake build Challenge Solution
lake env lean Controls.lean
echo 'Lean peak and corruption controls passed.'
lake env lean Audit.lean
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lake env leanexport Solution -- Nightfall.continuous Nightfall.upper_bound > "$tmp/proof.ndjson"
sha256sum "$tmp/proof.ndjson"
lake env leanchecker --from-export "$tmp/proof.ndjson"
lake env nanoda_bin nanoda.json < "$tmp/proof.ndjson"
echo 'Both checkers accepted the export.'
