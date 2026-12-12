/-
Copyright 2026 J. P. Samar. Apache-2.0.
Modified by NIGHTFALL. Only block verification, limb and polynomial identities are retained.
Discrete-to-Kronecker Bridge for Erdos Problem #36 (C_{1b}) Upper Bound.
Connects `verifyBlockPair` + `fermatMul` + `overlapAdd` + `checkAllBlocks`
directly to `stepFun_isValid` and `stepFun_overlap_le` in `StepBridge.lean`.
-/
module

public import Erdos36UpperBound.Kronecker
public import Erdos36UpperBound.StepBridge

@[expose] public section

namespace Erdos36UpperBound

open Erdos36UB

/-- Single-pass structural-recursion tree verifier for a pair of `2^d`-slot blocks `(x, y)`
    at slot width `b` bits: checks `x_k ≤ D` and `y_{2^d - 1 - k} = D - x_k`, returning `some (∑ x_k)`. -/
def verifyBlockPair (x y b D : Nat) : Nat → Option Nat
  | 0 => if x ≤ D && x + y == D then some x else none
  | d + 1 =>
    let s := b * 2 ^ d
    let xhi := x >>> s
    let xlo := x - (xhi <<< s)
    let yhi := y >>> s
    let ylo := y - (yhi <<< s)
    match verifyBlockPair xlo yhi b D d, verifyBlockPair xhi ylo b D d with
    | some s1, some s2 => some (s1 + s2)
    | _, _ => none

theorem verifyBlockPair_sound (b D : Nat) (hD : D < 2 ^ b) :
    ∀ (d x y S : Nat), verifyBlockPair x y b D d = some S →
      x < 2 ^ (b * 2 ^ d) ∧
      y < 2 ^ (b * 2 ^ d) ∧
      (∀ k < 2 ^ d, limb (2 ^ b) x k ≤ D) ∧
      (∀ k < 2 ^ d, limb (2 ^ b) y (2 ^ d - 1 - k) = D - limb (2 ^ b) x k) ∧
      (∑ k ∈ Finset.range (2 ^ d), limb (2 ^ b) x k) = S := by
  intro d
  induction d with
  | zero =>
    intro x y S h
    simp only [verifyBlockPair] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      injection h with hS
      have hx_lt : x < 2 ^ b := by omega
      have hy_lt : y < 2 ^ b := by omega
      refine ⟨by simpa using hx_lt, by simpa using hy_lt, ?_, ?_, ?_⟩
      · intro k hk
        have hk0 : k = 0 := by omega
        subst hk0
        simp only [limb, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hx_lt]
        exact hcond.1
      · intro k hk
        have hk0 : k = 0 := by omega
        subst hk0
        simp only [Nat.pow_zero, Nat.sub_self, limb, Nat.div_one,
                   Nat.mod_eq_of_lt hx_lt, Nat.mod_eq_of_lt hy_lt]
        omega
      · simp only [Nat.pow_zero, Finset.range_one, Finset.sum_singleton, limb,
                   Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hx_lt]
        exact hS
    · simp at h
  | succ d ih =>
    intro x y S h
    simp only [verifyBlockPair] at h
    let s := b * 2 ^ d
    let m := 2 ^ s
    have hm_pos : 0 < m := Nat.pow_pos (by omega)
    have hxlo_eq : x - (x >>> s) <<< s = x % m := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
      have hdm : 2 ^ s * (x / 2 ^ s) + x % 2 ^ s = x := Nat.div_add_mod x (2 ^ s)
      rw [Nat.mul_comm] at hdm; dsimp only [m]; omega
    have hylo_eq : y - (y >>> s) <<< s = y % m := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
      have hdm : 2 ^ s * (y / 2 ^ s) + y % 2 ^ s = y := Nat.div_add_mod y (2 ^ s)
      rw [Nat.mul_comm] at hdm; dsimp only [m]; omega
    have hxhi_eq : x >>> s = x / m := Nat.shiftRight_eq_div_pow x s
    have hyhi_eq : y >>> s = y / m := Nat.shiftRight_eq_div_pow y s
    cases h1 : verifyBlockPair (x - (x >>> s) <<< s) (y >>> s) b D d with
    | none => simp [s, h1] at h
    | some s1 =>
      cases h2 : verifyBlockPair (x >>> s) (y - (y >>> s) <<< s) b D d with
      | none => simp [s, h1, h2] at h
      | some s2 =>
        simp [s, h1, h2] at h
        rw [hxlo_eq, hyhi_eq] at h1
        rw [hxhi_eq, hylo_eq] at h2
        rcases ih (x % m) (y / m) s1 h1 with ⟨hxlo_lt, hyhi_lt, hxlo_le, hrev1, hsum1⟩
        rcases ih (x / m) (y % m) s2 h2 with ⟨hxhi_lt, hylo_lt, hxhi_le, hrev2, hsum2⟩
        have hpow : m * m = 2 ^ (b * 2 ^ (d + 1)) := by
          show 2 ^ (b * 2 ^ d) * 2 ^ (b * 2 ^ d) = _
          rw [← Nat.pow_add]; congr 1
          have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
          rw [this, Nat.mul_add]
        have hx_lt : x < 2 ^ (b * 2 ^ (d + 1)) := by
          rw [← hpow]
          have hdm : x = m * (x / m) + x % m := (Nat.div_add_mod x m).symm
          have ha : m * (x / m) + x % m < m * (x / m) + m := Nat.add_lt_add_left (Nat.mod_lt x hm_pos) _
          have hb : m * (x / m) + m = m * (x / m + 1) := by rw [Nat.mul_succ]
          have hc : m * (x / m + 1) ≤ m * m := Nat.mul_le_mul_left m hxhi_lt
          omega
        have hy_lt : y < 2 ^ (b * 2 ^ (d + 1)) := by
          rw [← hpow]
          have hdm : y = m * (y / m) + y % m := (Nat.div_add_mod y m).symm
          have ha : m * (y / m) + y % m < m * (y / m) + m := Nat.add_lt_add_left (Nat.mod_lt y hm_pos) _
          have hb : m * (y / m) + m = m * (y / m + 1) := by rw [Nat.mul_succ]
          have hc : m * (y / m + 1) ≤ m * m := Nat.mul_le_mul_left m hyhi_lt
          omega
        have hlimb_lo : ∀ z k, k < 2 ^ d → limb (2 ^ b) z k = limb (2 ^ b) (z % m) k := by
          intro z k hk
          simp only [limb]
          have hbk_le : b * (k + 1) ≤ b * 2 ^ d := Nat.mul_le_mul_left b hk
          let q := 2 ^ b * 2 ^ (b * 2 ^ d - b * (k + 1))
          have hm_split : m = (2 ^ b) ^ k * q := by
            show 2 ^ (b * 2 ^ d) = (2 ^ b) ^ k * (2 ^ b * 2 ^ (b * 2 ^ d - b * (k + 1)))
            rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]; congr 1
            have hms : b * (k + 1) = b * k + b := Nat.mul_succ b k
            omega
          rw [hm_split, Nat.mod_mul_right_div_self]
          exact (Nat.mod_mod_of_dvd _ ⟨2 ^ (b * 2 ^ d - b * (k + 1)), rfl⟩).symm
        have hlimb_hi : ∀ z k, 2 ^ d ≤ k → limb (2 ^ b) z k = limb (2 ^ b) (z / m) (k - 2 ^ d) := by
          intro z k hk
          simp only [limb]
          have hk_eq : k = 2 ^ d + (k - 2 ^ d) := by omega
          conv_lhs => rw [hk_eq]
          rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
          have hm_eq : (2 ^ b) ^ (2 ^ d) = m := by
            show (2 ^ b) ^ (2 ^ d) = 2 ^ (b * 2 ^ d); rw [← Nat.pow_mul]
          rw [hm_eq]
        have h2d : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
        refine ⟨hx_lt, hy_lt, ?_, ?_, ?_⟩
        · intro k hk
          by_cases hkd : k < 2 ^ d
          · rw [hlimb_lo x k hkd]; exact hxlo_le k hkd
          · rw [hlimb_hi x k (by omega)]; exact hxhi_le (k - 2 ^ d) (by omega)
        · intro k hk
          by_cases hkd : k < 2 ^ d
          · rw [hlimb_lo x k hkd]
            have hhi_idx : 2 ^ d ≤ 2 ^ (d + 1) - 1 - k := by omega
            rw [hlimb_hi y (2 ^ (d + 1) - 1 - k) hhi_idx]
            have hsub : 2 ^ (d + 1) - 1 - k - 2 ^ d = 2 ^ d - 1 - k := by omega
            rw [hsub]; exact hrev1 k hkd
          · rw [hlimb_hi x k (by omega)]
            have hlo_idx : 2 ^ (d + 1) - 1 - k < 2 ^ d := by omega
            rw [hlimb_lo y (2 ^ (d + 1) - 1 - k) hlo_idx]
            have hsub : 2 ^ (d + 1) - 1 - k = 2 ^ d - 1 - (k - 2 ^ d) := by omega
            rw [hsub]; exact hrev2 (k - 2 ^ d) (by omega)
        · rw [h2d, Finset.sum_range_add, ← h]
          congr 1
          · rw [← hsum1]
            apply Finset.sum_congr rfl; intro k hk
            exact hlimb_lo x k (Finset.mem_range.mp hk)
          · rw [← hsum2]
            apply Finset.sum_congr rfl; intro k hk
            rw [hlimb_hi x (2 ^ d + k) (by omega), Nat.add_sub_cancel_left]

/-- Base-`B` polynomial reconstruction: if `x < B^n`, then `x = ∑ k ∈ range n, limb B x k * B^k`. -/
theorem eq_sum_limbs (B : Nat) (_hB : 0 < B) :
    ∀ n x, x < B ^ n → x = ∑ k ∈ Finset.range n, limb B x k * B ^ k := by
  intro n
  induction n with
  | zero =>
    intro x hx
    simp only [Nat.pow_zero] at hx
    have hx0 : x = 0 := by omega
    simp [hx0]
  | succ n ih =>
    intro x hx
    rw [Finset.sum_range_succ']
    simp only [limb, Nat.pow_zero, Nat.div_one, Nat.mul_one]
    have hdiv_lt : x / B < B ^ n := by
      rw [Nat.pow_succ'] at hx
      exact Nat.div_lt_of_lt_mul hx
    have hrec := ih (x / B) hdiv_lt
    have hsum_eq : (∑ k ∈ Finset.range n, (x / B ^ (k + 1) % B) * B ^ (k + 1)) =
        B * (∑ k ∈ Finset.range n, limb B (x / B) k * B ^ k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      simp only [limb, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      ring
    rw [hsum_eq, ← hrec]
    exact (Nat.div_add_mod x B).symm

/-- Extract the `t`-th base-`B` limb from a no-carry base-`B` sum `∑ j ∈ range m, c j * B^j`. -/
theorem limb_sum_eq (B m : Nat) (hB : 0 < B) (c : Nat → Nat)
    (hc : ∀ j < m, c j < B) (t : Nat) (ht : t < m) :
    limb B (∑ j ∈ Finset.range m, c j * B ^ j) t = c t := by
  have hlt : ∀ n, n ≤ m → (∑ j ∈ Finset.range n, c j * B ^ j) < B ^ n := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, Nat.pow_succ]
      have h1 := ih (by omega)
      have h2 := hc n (by omega)
      have h3 : c n * B ^ n + B ^ n = (c n + 1) * B ^ n := by ring
      have h4 : (c n + 1) * B ^ n ≤ B * B ^ n := Nat.mul_le_mul_right _ h2
      have h5 : B ^ n * B = B * B ^ n := Nat.mul_comm _ _
      omega
  have hsplit : (∑ j ∈ Finset.range m, c j * B ^ j) =
      (∑ j ∈ Finset.range t, c j * B ^ j) +
      B ^ t * (c t + B * (∑ j ∈ Finset.range (m - (t + 1)), c (t + 1 + j) * B ^ j)) := by
    have hm_eq : m = (t + 1) + (m - (t + 1)) := by omega
    conv_lhs => rw [hm_eq, Finset.sum_range_add, Finset.sum_range_succ]
    have hhi : (∑ x ∈ Finset.range (m - (t + 1)), c (t + 1 + x) * B ^ (t + 1 + x)) =
        B ^ t * (B * ∑ x ∈ Finset.range (m - (t + 1)), c (t + 1 + x) * B ^ x) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _
      rw [Nat.pow_add, Nat.pow_succ]; ring
    rw [hhi]; ring
  simp only [limb]
  rw [hsplit]
  have hlo_lt : (∑ j ∈ Finset.range t, c j * B ^ j) < B ^ t := hlt t (by omega)
  have hBt_pos : 0 < B ^ t := Nat.pow_pos hB
  rw [Nat.add_mul_div_left _ _ hBt_pos, Nat.div_eq_of_lt hlo_lt, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc t ht)]

/-- Product of two `N`-term base-`B` polynomials equals the discrete convolution polynomial. -/
theorem poly_mul_eq_conv_sum (B N : Nat) (a b : Fin N → Nat) :
    (∑ i : Fin N, a i * B ^ i.val) * (∑ j : Fin N, b j * B ^ j.val) =
    ∑ t ∈ Finset.range (2 * N),
      (∑ i : Fin N, ∑ j : Fin N, if i.val + j.val = t then a i * b j else 0) * B ^ t := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hinner : ∀ i : Fin N, ∀ j : Fin N,
      a i * B ^ i.val * (b j * B ^ j.val) =
      ∑ t ∈ Finset.range (2 * N), (if i.val + j.val = t then a i * b j else 0) * B ^ t := by
    intro i j
    have hij : i.val + j.val ∈ Finset.range (2 * N) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (i.val + j.val)]
    · simp only [↓reduceIte, Nat.pow_add]; ring
    · intro t _ hne; simp [Ne.symm hne]
    · intro h; exact absurd hij h
  simp_rw [hinner]
  have hswap : ∀ i : Fin N,
      (∑ j : Fin N, ∑ t ∈ Finset.range (2 * N), (if i.val + j.val = t then a i * b j else 0) * B ^ t) =
      ∑ t ∈ Finset.range (2 * N), ∑ j : Fin N, (if i.val + j.val = t then a i * b j else 0) * B ^ t :=
    fun i => Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro t _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_mul]

end Erdos36UpperBound

end
