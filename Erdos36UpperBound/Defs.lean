/-
Copyright 2026 J. P. Samar. Apache-2.0.
Modified by NIGHTFALL. The prior numerical targets are omitted.
Definitions for Erdős Problem #36 (C_{1b}) Upper Bound, matching Challenge.lean verbatim.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace Erdos36UB

open MeasureTheory Set

/-- Exact continuous admissibility for Erdős #36 (`C_{1b}` on `teorth/optimizationproblems/constants/1b.html`):
    measurable `f : ℝ → ℝ`, `0 ≤ f ≤ 1`, supported on `[-1, 1]`, with `∫_{-1}^1 f = 1`. -/
def IsValidWitness (f : ℝ → ℝ) : Prop :=
  Measurable f ∧
  (∀ t : ℝ, 0 ≤ f t ∧ f t ≤ 1) ∧
  (∀ t : ℝ, t ∉ Icc (-1 : ℝ) 1 → f t = 0) ∧
  (∫ t in Icc (-1 : ℝ) 1, f t = 1)

/-- Complement `g(y) = (1 - f(y)) * 1_{[-1, 1]}(y)`. -/
noncomputable def complement (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  if y ∈ Icc (-1 : ℝ) 1 then 1 - f y else 0

/-- Continuous overlap integral `M(f, x) = ∫_{-1}^1 f(t) g(t + x) dt`. -/
noncomputable def OverlapInt (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Icc (-1 : ℝ) 1, f t * complement f (t + x)

end Erdos36UB

end
