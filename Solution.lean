/- NIGHTFALL · Erdős minimum overlap · 12 December 2026. -/
module
public import Certificate.Verify
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace Nightfall

open Erdos36UB Set MeasureTheory

/-- The actual step function is measurable, admissible and satisfies the
    rational bound simultaneously at every real shift. -/
theorem exact_witness :
    IsValidWitness witness ∧
    ∀ x : ℝ, OverlapInt witness x ≤
      (13224609343046821613071484119988683 : ℝ) /
      34723485241451659765797694201659392 := by
  refine ⟨certified.1, fun x => (certified.2 x).trans ?_⟩
  norm_num [cap, scale]

/-- The decimal is a strict upward rounding of the rational bound. -/
theorem rounded :
    (13224609343046821613071484119988683 : ℝ) /
      34723485241451659765797694201659392 <
    (380854895500517157 : ℝ) / 1000000000000000000 := by
  norm_num

/-- Existence in the original integral formulation with no packed-data
    definitions or project-specific symbols in the statement. -/
theorem continuous :
    ∃ f g : ℝ → ℝ, Measurable f ∧ Measurable g ∧
      (∀ t : ℝ, 0 ≤ f t ∧ f t ≤ 1 ∧ 0 ≤ g t ∧ g t ≤ 1) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, f t + g t = 1) ∧
      (∀ t ∉ Icc (-1 : ℝ) 1, f t = 0 ∧ g t = 0) ∧
      (∫ t : ℝ, f t) = 1 ∧
      ∀ x : ℝ, (∫ t in Icc (-1 : ℝ) 1, f t * g (t+x)) ≤
        (13224609343046821613071484119988683 : ℝ) /
        34723485241451659765797694201659392 := by
  obtain ⟨hm, hb, hz, hi⟩ := exact_witness.1
  refine ⟨witness, complement witness, hm, ?_, ?_, ?_, ?_, ?_, exact_witness.2⟩
  · exact Measurable.ite measurableSet_Icc (measurable_const.sub hm) measurable_const
  · intro t
    obtain ⟨hl, hu⟩ := hb t
    refine ⟨hl, hu, ?_⟩
    unfold complement
    split <;> constructor <;> linarith
  · intro t ht
    rw [complement, ite_eq_left ht]
    ring
  · intro t ht
    exact ⟨hz t ht, by rw [complement, ite_eq_right ht]⟩
  · have heq : (Icc (-1 : ℝ) 1).indicator witness = witness := by
      funext t
      by_cases ht : t ∈ Icc (-1 : ℝ) 1
      · exact indicator_of_mem ht _
      · rw [indicator_of_notMem ht, hz t ht]
    rw [← integral_indicator measurableSet_Icc, heq] at hi
    exact hi

/-- Every universal lower guarantee in the definition of 1b is bounded
    by the exact rational. In particular this applies to the largest one. -/
theorem upper_bound (C : ℝ)
    (hC : ∀ f : ℝ → ℝ, IsValidWitness f →
      C ≤ sSup (OverlapInt f '' Icc (-2 : ℝ) 2)) :
    C ≤ (13224609343046821613071484119988683 : ℝ) /
      34723485241451659765797694201659392 ∧
    C < (380854895500517157 : ℝ) / 1000000000000000000 := by
  have h := hC witness exact_witness.1
  have hle := h.trans (csSup_le
    (Set.Nonempty.image _ (Set.nonempty_Icc.mpr (by norm_num : (-2 : ℝ) ≤ 2)))
    (by rintro _ ⟨x, _, rfl⟩; exact exact_witness.2 x) :
    sSup (OverlapInt witness '' Icc (-2 : ℝ) 2) ≤
    (13224609343046821613071484119988683 : ℝ) / 34723485241451659765797694201659392)
  exact ⟨hle, lt_of_le_of_lt hle rounded⟩

end Nightfall
end
