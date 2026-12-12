/- NIGHTFALL. Instantiate J. P. Samar's direct convolution theorem
   with 107 blocks of 64 cells and 128 bits per coefficient. -/
module
public import Certificate.Data
public import Erdos36UpperBound.DirectConvZip

@[expose] public section
namespace Nightfall

open Erdos36UB Erdos36UpperBound Erdos36UpperBound.Direct

set_option maxRecDepth 8192
set_option exponentiation.threshold 8192
set_option maxHeartbeats 0

theorem lenL : leftBlocks.length = 107 := by decide +kernel
theorem lenR : rightBlocks.length = 107 := by decide +kernel
theorem lenM : masses.length = 107 := by decide +kernel

theorem pairs : ∀ i : Fin 107,
    verifyBlockPair
      (leftBlocks[i.val]'(by rw [lenL]; exact i.isLt))
      (rightBlocks[107 - 1 - i.val]'(by rw [lenR]; omega))
      128 scale 6 = some (masses[i.val]'(by rw [lenM]; exact i.isLt)) := by
  decide +kernel

theorem total : 2 * masses.sum = 107 * 2 ^ 6 * scale := by decide +kernel

theorem slices : ∀ i : Fin 214,
    checkTree (sliceBlockZip 8192 leftBlocks rightBlocks i.val) 128 cap 6 = true := by
  decide +kernel

noncomputable def witness : ℝ → ℝ :=
  stepFun 6848 scale (fun i => limb (2 ^ 128) (polyEval (2 ^ 8192) leftBlocks) i.val)

theorem certified : IsValidWitness witness ∧
    ∀ x : ℝ, OverlapInt witness x ≤ 2 * (cap : ℝ) / (6848 * (scale : ℝ) ^ 2) := by
  have h := master_direct_certificate 128 6 107 scale cap
    (by decide) (by decide) (by decide) (by decide)
    leftBlocks rightBlocks masses lenL lenR lenM
    (fun r hr => pairs ⟨r,hr⟩) total
    (fun t ht => checkSliceZip_sound 8192 128 cap 6 leftBlocks rightBlocks t rfl
      (slices ⟨t,ht⟩))
  have hn : ((↑(107 * 2 ^ 6 : ℕ)) : ℝ) = 6848 := by norm_num
  refine ⟨h.1, fun x => ?_⟩
  rw [← hn]
  exact h.2 x

end Nightfall
end
