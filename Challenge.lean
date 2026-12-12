/-
Copyright 2026 J. P. Samar. Apache-2.0.
Adapted by NIGHTFALL from J. P. Samar. New statements and witness.
Definitions for Erdős Problem #36 (C_{1b}) Upper Bound.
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

namespace Nightfall

open Erdos36UB Set MeasureTheory

/-- There is one admissible pair with overlap at most the stated fraction
    simultaneously for every real shift. -/
theorem continuous :
    ∃ f g : ℝ → ℝ, Measurable f ∧ Measurable g ∧
      (∀ t : ℝ, 0 ≤ f t ∧ f t ≤ 1 ∧ 0 ≤ g t ∧ g t ≤ 1) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, f t + g t = 1) ∧
      (∀ t ∉ Icc (-1 : ℝ) 1, f t = 0 ∧ g t = 0) ∧
      (∫ t : ℝ, f t) = 1 ∧
      ∀ x : ℝ, (∫ t in Icc (-1 : ℝ) 1, f t * g (t+x)) ≤
        (13224609343046821613071484119988683 : ℝ) /
        34723485241451659765797694201659392 := by
  sorry

/-- Every universal lower guarantee for the overlap supremum on [-2,2]
    satisfies the rational bound and is strictly below the displayed decimal. -/
theorem upper_bound (C : ℝ)
    (hC : ∀ f : ℝ → ℝ, IsValidWitness f →
      C ≤ sSup (OverlapInt f '' Icc (-2 : ℝ) 2)) :
    C ≤ (13224609343046821613071484119988683 : ℝ) /
      34723485241451659765797694201659392 ∧
    C < (380854895500517157 : ℝ) / 1000000000000000000 := by
  sorry

end Nightfall
end
