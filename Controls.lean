module
import Certificate.Verify
open Nightfall Erdos36UpperBound Erdos36UpperBound.Direct

-- Two packed coefficients hit the integer limit exactly.
-- The two convolution indices are (6848 - 1) ± 336.
def entryAt (i : Nat) : Nat :=
  limb (2 ^ 128) (sliceBlockZip 8192 leftBlocks rightBlocks (i / 64)) (i % 64)

example : entryAt (6847 - 336) = cap ∧ entryAt (6847 + 336) = cap := by
  decide +kernel

-- Dropping the allowed peak by one integer unit fails in both blocks.
example : checkTree (sliceBlockZip 8192 leftBlocks rightBlocks 101) 128 (cap-1) 6 = false ∧
          checkTree (sliceBlockZip 8192 leftBlocks rightBlocks 112) 128 (cap-1) 6 = false := by
  decide +kernel

-- A one-unit change in the initial height breaks the complementary pair.
example : verifyBlockPair (leftBlocks[0]! + 1) rightBlocks[106]! 128 scale 6 = none := by
  decide +kernel
