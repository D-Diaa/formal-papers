module

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Arithmetic Bounds for the Cherkashin–Kulikov–Raigorodskii Theorem

This module provides the explicit piecewise-linear upper bound
`ckrFormula n = max (6n - 28) (4n - 4c(n))` (where `c(n) = 0` for `n ≡ 0 (mod 4)`,
`c(n) = 1` for `n ≡ 1 (mod 4)`, and `c(n) = 2` for `n ≡ 2, 3 (mod 4)`), together with its
superadditivity, monotonicity, and recurrence inequalities, as well as the linear-programming
arithmetic bounds for the zero-`3`-core and single-`3`-core cases in the
Cherkashin–Kulikov–Raigorodskii inductive argument.

All theorems in this module are proved under standard Lean axioms.
-/

namespace Combinatorics.CKR

public section

/-- Explicit arithmetic form of the Cherkashin–Kulikov–Raigorodskii upper bound
`max (6n - 28) (4n - 4c(n))`. -/
def ckrFormula (n : ℕ) : ℤ :=
  max (6 * (n : ℤ) - 28)
    (4 * (n : ℤ) - 4 * (if n % 4 = 0 then (0 : ℤ) else if n % 4 = 1 then 1 else 2))

/-- Definitional unfolding lemma for `ckrFormula`. -/
theorem ckrFormula_def (n : ℕ) :
    ckrFormula n = max (6 * (n : ℤ) - 28)
      (4 * (n : ℤ) - 4 * (if n % 4 = 0 then (0 : ℤ) else if n % 4 = 1 then 1 else 2)) := by
  unfold ckrFormula
  rfl

/-! ### Superadditivity and recurrence inequalities for `ckrFormula` -/

/-- The affine lower bound `6n - 28 ≤ ckrFormula n`. -/
theorem six_mul_sub_twentyeight_le_ckrFormula (n : ℕ) : 6 * (n : ℤ) - 28 ≤ ckrFormula n := by
  rw [ckrFormula_def]; exact le_max_left _ _

/-- The affine lower bound `4n - 8 ≤ ckrFormula n`. -/
theorem four_mul_sub_eight_le_ckrFormula (n : ℕ) :
    4 * (n : ℤ) - 8 ≤ ckrFormula n := by
  rw [ckrFormula_def]; split_ifs <;> omega

/-- The affine lower bound `5n - 21 ≤ ckrFormula n`. -/
theorem five_mul_sub_twentyone_le_ckrFormula (n : ℕ) :
    5 * (n : ℤ) - 21 ≤ ckrFormula n := by
  rw [ckrFormula_def]; split_ifs <;> omega

/-- Monotonicity of `ckrFormula` on `ℕ`. -/
theorem ckrFormula_mono {m n : ℕ} (hmn : m ≤ n) : ckrFormula m ≤ ckrFormula n := by
  simp only [ckrFormula_def]; split_ifs <;> omega

/-- Step-`4` recurrence inequality `ckrFormula (n - 4) + 16 ≤ ckrFormula n` for `n ≥ 5`. -/
theorem ckrFormula_add_sixteen_le {n : ℕ} (hn : 5 ≤ n) :
    ckrFormula (n - 4) + 16 ≤ ckrFormula n := by
  simp only [ckrFormula_def]; split_ifs <;> omega

/-- Step-`3` recurrence inequality `ckrFormula (n - 3) + 10 ≤ ckrFormula n` for
`n ≥ 6`, `n ≠ 7`, `n ≠ 11`. -/
theorem ckrFormula_add_ten_le {n : ℕ} (hn : 6 ≤ n) (hn7 : n ≠ 7) (hn11 : n ≠ 11) :
    ckrFormula (n - 3) + 10 ≤ ckrFormula n := by
  simp only [ckrFormula_def]; split_ifs <;> omega

/-- Superadditivity of `ckrFormula` on positive integers. -/
theorem ckrFormula_add_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ckrFormula a + ckrFormula b ≤ ckrFormula (a + b) := by
  simp only [ckrFormula_def]; split_ifs <;> omega

/-! ### Auxiliary arithmetic helpers -/

private theorem ofNat_le_ckrFormula_of_le_four_mul {n m : ℕ} (hn : 12 ≤ n) (hm : m + 3 ≤ 4 * n) :
    (m : ℤ) ≤ ckrFormula n := by rw [ckrFormula_def]; split_ifs <;> omega

private theorem ofNat_le_ckrFormula_of_le_five_mul {n m : ℕ}
    (hn : 5 ≤ n) (hnot : ¬ (n = 6 ∨ n = 7 ∨ n = 10 ∨ n = 11 ∨ n = 13 ∨ n = 14))
    (hm : m + 13 ≤ 5 * n) : (m : ℤ) ≤ ckrFormula n := by rw [ckrFormula_def]; split_ifs <;> omega

private theorem sub_two_le_sub_five {n0 n1 n2 n : ℕ} (h : 3 + n0 + n1 + n2 = n) :
    n0 + n1 - 2 ≤ n - 5 := by omega

/-- Dual elimination of `x3, y1, y2, z2, z3, G, H, t1, t0` into two subtraction-free
linear inequalities for `rem = x3 + y1 + y2 + z2 + z3`. -/
private theorem lp_rem_bounds {x1 x3 y1 y2 z2 z3 G H s t t2 t1 t0 y3 lossA lossB : ℕ}
    (ht_sum : t2 + t1 + t0 = t) (hy3_eq : y3 = 2 * t2 + t1)
    (hG : x1 + 3 * x3 + y1 ≤ G) (hH : z2 + 2 * y2 ≤ 2 * H) (hGH : G + H + lossA ≤ 2 * s)
    (hB : 3 * z3 + 2 * z2 + y1 + y2 + lossB ≤ t2 + 3 * t1 + 4 * t0) :
    3 * (x3 + y1 + y2 + z2 + z3) + 2 * lossA + 2 * x1 + lossB + y3 + t2 ≤ 4 * s + 4 * t ∧
      3 * (x3 + y1 + y2 + z2 + z3) + lossA + x1 + 2 * lossB + 2 * y3 + 2 * t2 ≤
        2 * s + 8 * t := by
  constructor <;> linarith only [ht_sum, hy3_eq, hG, hH, hGH, hB]

/-! ### Private single-`3`-core LP helpers -/

private theorem lp_one_core_le_five_mul {n n0 n1 n2 s t c2 s0_loss t0_loss t2 x1 y3 rem : ℕ}
    (hsplit : 3 + n0 + n1 + n2 = n) (hn0 : 1 ≤ n0)
    (hst : s + t ≤ 2 * n0 + n1) (hu0 : n0 = 1 → s0_loss + t0_loss = 2)
    (hy3_2t : y3 ≤ 2 * t) (hy3_cap : y3 ≤ 3 * c2) (hy3_n0_one : n0 = 1 → y3 = 0)
    (hA : x1 + 2 * c2 + (if n0 = 1 then s0_loss + 2 * (c2 - s0_loss) else 0) ≤ 2 * s)
    (hR1 : 3 * rem + 2 * (2 * c2 + (if n0 = 1 then s0_loss + 2 * (c2 - s0_loss) else 0)) +
      2 * x1 + (if n0 = 1 then t0_loss else 0) + y3 + t2 ≤ 4 * s + 4 * t) :
    4 + 3 * n1 + 3 * n2 + x1 + y3 + rem + 13 ≤ 5 * n := by
  by_cases h1 : n0 = 1
  · have hu := hu0 h1; have hy := hy3_n0_one h1
    simp only [h1, ↓reduceIte] at hA hR1
    by_cases hcs : c2 ≤ s0_loss
    · rw [Nat.sub_eq_zero_of_le hcs] at hR1
      linarith only [hsplit, hst, h1, hu, hy, hR1]
    · have hle : s0_loss ≤ c2 := Nat.le_of_not_le hcs
      have hR1' : 3 * rem + 8 * c2 + 2 * x1 + t0_loss + y3 + t2 ≤
          4 * s + 4 * t + 2 * s0_loss := by
        linarith only [hR1, Nat.mul_sub_left_distrib 2 c2 s0_loss,
          Nat.sub_add_cancel (show 2 * s0_loss ≤ 2 * c2 by linarith only [hle])]
      linarith only [hsplit, hst, h1, hu, hy, hle, hR1']
  · simp only [h1, ↓reduceIte] at hA hR1
    by_cases h2 : n0 = 2
    · linarith only [hsplit, hst, hy3_2t, hy3_cap, h2, hA, hR1]
    · have h3 : 3 ≤ n0 := by
        clear hsplit hst hu0 hy3_2t hy3_cap hy3_n0_one hA hR1; omega
      linarith only [hsplit, hst, hy3_cap, h3, hR1]

private theorem lp_one_core_small_step {n n0 n1 n2 s t c2 s0_loss t0_loss t2 x1 y3 rem : ℕ}
    (hsplit : 3 + n0 + n1 + n2 = n) (hn0 : 1 ≤ n0) (hn1 : 1 ≤ n1)
    (hst : s + t ≤ 2 * n0 + n1) (hc2s : 2 * c2 ≤ s)
    (hu0 : n0 = 1 → s0_loss + t0_loss = 2)
    (hy3_hi : y3 ≤ t + t2) (hy3_cap : y3 ≤ 3 * c2)
    (hy3_n0_one : n0 = 1 → y3 = 0) (hy3_n0_two : n0 = 2 → y3 ≤ 3)
    (hcap : x1 + y3 ≤ c2 * (n - 5))
    (hR1 : 3 * rem + 2 * (2 * c2 + (if n0 = 1 then s0_loss + 2 * (c2 - s0_loss) else 0)) +
      2 * x1 + (if n0 = 1 then t0_loss else 0) + y3 + t2 ≤ 4 * s + 4 * t)
    (hsmall : n = 6 ∨ n = 7 ∨ n = 10 ∨ n = 11 ∨ n = 13 ∨ n = 14) :
    4 + 3 * n1 + 3 * n2 + x1 + y3 + rem ≤
      if n = 6 then 16 else if n = 7 then 20 else if n = 10 then 32 else
        if n = 11 then 38 else if n = 13 then 50 else 56 := by
  rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte] at hcap ⊢
    by_cases h1 : n0 = 1
    · have hu := hu0 h1; have hy := hy3_n0_one h1
      simp only [h1, ↓reduceIte] at hR1
      by_cases hcs : c2 ≤ s0_loss
      · rw [Nat.sub_eq_zero_of_le hcs] at hR1
        exact Nat.le_of_lt_succ (by linarith only [hsplit, hst, hcap, h1, hu, hy, hcs, hR1])
      · have hle : s0_loss ≤ c2 := Nat.le_of_not_le hcs
        have hR1' : 3 * rem + 8 * c2 + 2 * x1 + t0_loss + y3 + t2 ≤
            4 * s + 4 * t + 2 * s0_loss := by
          linarith only [hR1, Nat.mul_sub_left_distrib 2 c2 s0_loss,
            Nat.sub_add_cancel (show 2 * s0_loss ≤ 2 * c2 by linarith only [hle])]
        exact Nat.le_of_lt_succ (by linarith only [hsplit, hst, hcap, h1, hu, hy, hle, hR1'])
    · simp only [h1, ↓reduceIte] at hR1
      by_cases h2 : n0 = 2
      · have hy := hy3_n0_two h2
        exact Nat.le_of_lt_succ (by linarith only [hsplit, hst, hy3_cap, hcap, h2, hy, hR1])
      · have h3 : 3 ≤ n0 := by
          clear hsplit hn1 hst hc2s hu0 hy3_hi hy3_cap hy3_n0_one hy3_n0_two hcap hR1; omega
        exact Nat.le_of_lt_succ
          (by linarith only [hsplit, hn1, hst, hc2s, hy3_hi, hy3_cap, hcap, h3, hR1])

/-! ### Universal, split-`k₃`, and twin-`2`-cycle LP bounds -/

/-- Universal linear upper bound `|V| ≤ 2(s + t)` in any zero-`3`-core configuration (allowing
cycles and twin `2`-cycles). -/
theorem lp_universal_no_core
    {s t c2s d2s ptw t2 t1 t0 x1_in x1_out y3 x3 y1 y2 z2 z3 G H dead : ℕ}
    (hd2 : d2s ≤ c2s) (ht2d : t2 ≤ 2 * d2s) (ht_sum : t2 + t1 + t0 = t)
    (hy3_eq : y3 = 2 * t2 + t1) (hx1_in : x1_in ≤ d2s + 2 * ptw)
    (hx1_out : x1_out + 4 * c2s + 6 * ptw ≤ 2 * s)
    (hG : x1_in + x1_out + 3 * x3 + y1 ≤ G) (hH : z2 + 2 * y2 ≤ 2 * H)
    (hGH : G + H + dead + 2 * c2s + 4 * ptw ≤ 2 * s)
    (hB : 3 * z3 + 2 * z2 + y1 + y2 ≤ t2 + 3 * t1 + 4 * t0) :
    x1_in + x1_out + y3 + x3 + y1 + y2 + z2 + z3 ≤ 2 * (s + t) := by
  have ⟨hR1, _⟩ := lp_rem_bounds (z3 := z3) (s := s) (lossA := dead + 2 * c2s + 4 * ptw)
    (lossB := 0) ht_sum hy3_eq hG hH (by linarith only [hGH]) (by linarith only [hB])
  have hy3_hi : y3 ≤ t + t2 := by linarith only [ht_sum, hy3_eq]
  linarith only [hd2, ht2d, hy3_hi, hx1_in, hx1_out, hR1]

private theorem lp_no_core_split_mid {n s t c2 d2 k3a k3b t2 x1_in x1_out y3 rem dead : ℕ}
    (hst : s + t ≤ 2 * n)
    (hd2 : if c2 = 0 then d2 = 0 else d2 < c2)
    (hy3_k3 : y3 ≤ 2 * c2 + k3a + k3b) (hy3_hi : y3 + 2 * k3a ≤ t + t2)
    (hx1_in : x1_in ≤ d2) (hx1_out : x1_out + 4 * c2 ≤ 2 * s)
    (hcap : x1_in + x1_out + y3 ≤ c2 * (n - 2))
    (hR1 : 3 * rem + 2 * (dead + 2 * c2) + 2 * (x1_in + x1_out) + 2 * (k3a + k3b) + y3 + t2 ≤
      4 * s + 4 * t)
    (hmid : n = 5 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11) :
    x1_in + x1_out + y3 + rem ≤ if n = 5 then 16 else if n = 8 then 28 else
      if n = 9 then 32 else if n = 10 then 32 else 38 := by
  by_cases hc0 : c2 = 0
  · subst hc0; simp only [zero_mul] at hcap
    rcases hmid with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Nat.reduceEqDiff, ↓reduceIte]
       exact Nat.le_of_lt_succ (by linarith only [hst, hcap, hR1]))
  · simp only [hc0, ↓reduceIte] at hd2
    have hx1 : x1_in + x1_out + 3 * c2 + 1 ≤ 2 * s := by linarith only [hx1_in, hx1_out, hd2]
    rcases hmid with rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reduceSub, Nat.reduceEqDiff,
      ↓reduceIte] at hcap ⊢
    · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 8 hR1)
        (Nat.add_le_add (Nat.mul_le_mul_left 7 hcap)
          (Nat.add_le_add (Nat.mul_le_mul_left 7 hy3_k3)
            (Nat.add_le_add (Nat.mul_le_mul_left 2 hy3_hi) hx1)))
      exact Nat.le_of_lt_succ (by linarith only [hcomb, hst])
    · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 11 hR1)
        (Nat.add_le_add (Nat.mul_le_mul_left 7 hcap)
          (Nat.add_le_add (Nat.mul_le_mul_left 7 hy3_k3)
            (Nat.add_le_add (Nat.mul_le_mul_left 8 hy3_hi) (Nat.mul_le_mul_left 4 hx1))))
      exact Nat.le_of_lt_succ (by linarith only [hcomb, hst])
    · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 12 hR1)
        (Nat.add_le_add (Nat.mul_le_mul_left 7 hcap)
          (Nat.add_le_add (Nat.mul_le_mul_left 7 hy3_k3)
            (Nat.add_le_add (Nat.mul_le_mul_left 10 hy3_hi) (Nat.mul_le_mul_left 5 hx1))))
      exact Nat.le_of_lt_succ (by linarith only [hcomb, hst])
    · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 13 hR1)
        (Nat.add_le_add (Nat.mul_le_mul_left 7 hcap)
          (Nat.add_le_add (Nat.mul_le_mul_left 7 hy3_k3)
            (Nat.add_le_add (Nat.mul_le_mul_left 12 hy3_hi) (Nat.mul_le_mul_left 6 hx1))))
      exact Nat.le_of_lt_succ (by linarith only [hcomb, hst])
    · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 2 hR1)
        (Nat.add_le_add hcap (Nat.add_le_add hy3_k3
          (Nat.add_le_add (Nat.mul_le_mul_left 2 hy3_hi) hx1)))
      exact Nat.le_of_lt_succ (by linarith only [hcomb, hst])

private theorem lp_no_core_split_six {s t c2 k3a k3b x1_in x1_out y3 rem dead : ℕ}
    (hst : s + t ≤ 12) (hvert : 2 * c2 ≤ 6)
    (hy3_k3 : y3 ≤ 2 * c2 + k3a + k3b) (hy3_hi : y3 + 2 * k3a ≤ t)
    (hx1_in : x1_in = 0) (hx1_out : x1_out + 4 * c2 ≤ 2 * s)
    (hcap : x1_in + x1_out + y3 ≤ c2 * 4)
    (hdead_six : c2 = 2 →
      (x1_in + x1_out + y3 = 8 → 4 ≤ dead) ∧ (x1_in + x1_out + y3 = 7 → 2 ≤ dead))
    (hR1 : 3 * rem + 2 * (dead + 2 * c2) + 2 * (x1_in + x1_out) + 2 * (k3a + k3b) + y3 ≤
      4 * s + 4 * t) :
    x1_in + x1_out + y3 + rem ≤ 16 := by
  have hc2_le : c2 ≤ 3 := by linarith only [hvert]
  interval_cases c2
  · exact Nat.le_of_lt_succ (by linarith only [hst, hcap, hR1])
  · exact Nat.le_of_lt_succ (by linarith only [hst, hy3_k3, hcap, hR1])
  · have ⟨h8, h7⟩ := hdead_six rfl
    by_cases hsum8 : x1_in + x1_out + y3 = 8
    · have hd := h8 hsum8
      exact Nat.le_of_lt_succ (by linarith only [hst, hsum8, hR1, hd])
    · by_cases hsum7 : x1_in + x1_out + y3 = 7
      · have hd := h7 hsum7
        exact Nat.le_of_lt_succ (by linarith only [hst, hsum7, hR1, hd])
      · have hle6 : x1_in + x1_out + y3 ≤ 6 := by
          have : x1_in + x1_out + y3 ≤ 8 := hcap
          clear hst hvert hy3_k3 hy3_hi hx1_in hx1_out hcap hdead_six hR1 h8 h7
          omega
        exact Nat.le_of_lt_succ (by linarith only [hst, hy3_k3, hle6, hR1])
  · exact Nat.le_of_lt_succ (by linarith only [hst, hy3_hi, hx1_in, hx1_out, hR1])

private theorem lp_no_core_split_seven {s t c2 d2 k3a k3b t2 x1_in x1_out y3 rem dead : ℕ}
    (hst : s + t ≤ 14) (hc2s : 2 * c2 + 2 * k3b ≤ s)
    (hd2 : if c2 = 0 then d2 = 0 else d2 < c2) (hvert : 2 * c2 ≤ 7 + d2)
    (ht2d : t2 ≤ 2 * d2) (hy3_k3 : y3 ≤ 2 * c2 + k3a + k3b)
    (hy3_hi : y3 + 2 * k3a ≤ t + t2)
    (hx1_in : x1_in ≤ d2) (hx1_out : x1_out + 4 * c2 ≤ 2 * s)
    (h2cyc_cap : x1_in + x1_out + y3 + (if c2 = 3 ∧ d2 = 1 then 1 else 0) ≤ c2 * 5)
    (hcap_path3 : (c2 = 3 ∧ d2 = 2) → x1_in + x1_out + y3 + 2 ≤ 15 + dead)
    (hR1 : 3 * rem + 2 * (dead + 2 * c2) + 2 * (x1_in + x1_out) + 2 * (k3a + k3b) + y3 + t2 ≤
      4 * s + 4 * t)
    (hR2 : 3 * rem + (dead + 2 * c2) + (x1_in + x1_out) + 4 * (k3a + k3b) + 2 * y3 + 2 * t2 ≤
      2 * s + 8 * t) :
    x1_in + x1_out + y3 + rem ≤ 20 := by
  have hc2_le : c2 ≤ 6 := by
    by_cases hc0 : c2 = 0
    · linarith only [hc0]
    · simp only [hc0, ↓reduceIte] at hd2; linarith only [hvert, hd2]
  have hcap : x1_in + x1_out + y3 ≤ c2 * 5 := le_trans (Nat.le_add_right _ _) h2cyc_cap
  interval_cases c2
  · exact Nat.le_of_lt_succ (by linarith only [hst, hcap, hR1])
  · exact Nat.le_of_lt_succ (by linarith only [hst, hy3_k3, hcap, hR1])
  · simp only [OfNat.ofNat_ne_zero, ↓reduceIte] at hd2
    interval_cases d2 <;>
      exact Nat.le_of_lt_succ (by linarith only [hst, hy3_k3, hcap, hR1])
  · simp only [OfNat.ofNat_ne_zero, ↓reduceIte] at hd2
    interval_cases d2
    · exact Nat.le_of_lt_succ (by linarith only [hst, ht2d, hy3_hi, hx1_in, hx1_out, hR1])
    · simp only [and_self, ↓reduceIte] at h2cyc_cap
      have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 2 hR1)
        (Nat.add_le_add h2cyc_cap (Nat.add_le_add hy3_k3
          (Nat.add_le_add (Nat.mul_le_mul_left 2 hy3_hi) (Nat.add_le_add hx1_in hx1_out))))
      exact Nat.le_of_lt_succ (by linarith only [hcomb, hst])
    · have hp3 := hcap_path3 ⟨rfl, rfl⟩
      have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 2 hR1)
        (Nat.add_le_add hp3 (Nat.add_le_add hy3_k3
          (Nat.add_le_add (Nat.mul_le_mul_left 2 hy3_hi) (Nat.add_le_add hx1_in hx1_out))))
      exact Nat.le_of_lt_succ (by linarith only [hcomb, hst])
  · simp only [OfNat.ofNat_ne_zero, ↓reduceIte] at hd2
    have hd_cases : d2 = 1 ∨ d2 = 2 ∨ d2 = 3 := by
      clear hst hc2s ht2d hy3_k3 hy3_hi hx1_in hx1_out h2cyc_cap hcap hcap_path3 hR1 hR2; omega
    rcases hd_cases with rfl | rfl | rfl
    · exact Nat.le_of_lt_succ (by linarith only [hst, ht2d, hy3_hi, hx1_in, hx1_out, hR1])
    · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 4 hR1)
        (Nat.add_le_add hR2 (Nat.add_le_add (Nat.mul_le_mul_left 3 hy3_k3)
          (Nat.add_le_add (Nat.mul_le_mul_left 6 hy3_hi)
            (Nat.mul_le_mul_left 6 (Nat.add_le_add hx1_in hx1_out)))))
      exact Nat.le_of_lt_succ (by linarith only [hcomb, hst])
    · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 4 hR1)
        (Nat.add_le_add hR2 (Nat.add_le_add (Nat.mul_le_mul_left 3 hy3_k3)
          (Nat.add_le_add (Nat.mul_le_mul_left 6 hy3_hi)
            (Nat.mul_le_mul_left 6 (Nat.add_le_add hx1_in hx1_out)))))
      exact Nat.le_of_lt_succ (by linarith only [hcomb, hst])
  · simp only [OfNat.ofNat_ne_zero, ↓reduceIte] at hd2
    have hd_cases : d2 = 3 ∨ d2 = 4 := by
      clear hst hc2s ht2d hy3_k3 hy3_hi hx1_in hx1_out h2cyc_cap hcap hcap_path3 hR1 hR2; omega
    rcases hd_cases with rfl | rfl <;>
    · have hcomb := Nat.add_le_add hR1
        (Nat.add_le_add hR2 (Nat.add_le_add (Nat.mul_le_mul_left 3 hc2s)
          (Nat.add_le_add (Nat.mul_le_mul_left 3 hy3_hi)
            (Nat.mul_le_mul_left 3 (Nat.add_le_add hx1_in hx1_out)))))
      exact Nat.le_of_lt_succ (by linarith only [hcomb, hst])
  · simp only [OfNat.ofNat_ne_zero, ↓reduceIte] at hd2
    have hd5 : d2 = 5 := by linarith only [hvert, hd2]
    subst hd5
    have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 2 hR2)
      (Nat.add_le_add (Nat.mul_le_mul_left 2 hy3_hi)
        (Nat.add_le_add (Nat.mul_le_mul_left 4 hx1_in) (Nat.mul_le_mul_left 7 hx1_out)))
    exact Nat.le_of_lt_succ (by linarith only [hcomb, hst])

/-- Zero-`3`-core LP bound with split `k₃ = k₃a + k₃b` and no twin `2`-cycles, proving both
`≤ ckrFormula n` for all `n ≥ 5` and `≤ 28` at `n = 8`. -/
theorem lp_no_core_split_bound
    {n s t c2 d2 k3a k3b t2 t1 t0 x1_in x1_out y3 x3 y1 y2 z2 z3 G H dead : ℕ}
    (hn : 5 ≤ n) (hst : s + t ≤ 2 * n) (hc2s : 2 * c2 + 2 * k3b ≤ s)
    (hd2 : if c2 = 0 then d2 = 0 else d2 < c2) (hvert : 2 * c2 - d2 ≤ n)
    (ht2d : t2 ≤ 2 * d2) (ht_sum : t2 + t1 + t0 = t)
    (hy3_eq : y3 = 2 * t2 + t1) (hy3_k3 : y3 ≤ 2 * c2 + k3a + k3b)
    (ht0_k3a : 2 * k3a ≤ t0)
    (hx1_in : x1_in ≤ d2) (hx1_out : x1_out + 4 * c2 ≤ 2 * s)
    (h2cyc_cap : x1_in + x1_out + y3 + (if c2 = 3 ∧ d2 = 1 then 1 else 0) ≤ c2 * (n - 2))
    (hcap_path3 : (n = 7 ∧ c2 = 3 ∧ d2 = 2) → x1_in + x1_out + y3 + 2 ≤ 15 + dead)
    (hdead_six : (n = 6 ∧ c2 = 2 ∧ d2 = 0) →
      (x1_in + x1_out + y3 = 8 → 4 ≤ dead) ∧ (x1_in + x1_out + y3 = 7 → 2 ≤ dead))
    (hG : x1_in + x1_out + 3 * x3 + y1 ≤ G) (hH : z2 + 2 * y2 ≤ 2 * H)
    (hGH : G + H + dead + 2 * c2 ≤ 2 * s)
    (hB : 3 * z3 + 2 * z2 + y1 + y2 + 2 * (k3a + k3b) ≤ t2 + 3 * t1 + 4 * t0)
    (h6 : ¬ (n = 6 ∧ 1 ≤ d2)) :
    ((x1_in + x1_out + y3 + x3 + y1 + y2 + z2 + z3 : ℕ) : ℤ) ≤ ckrFormula n ∧
      (n = 8 → x1_in + x1_out + y3 + x3 + y1 + y2 + z2 + z3 ≤ 28) := by
  have ⟨hR1, hR2⟩ := lp_rem_bounds (z3 := z3) (s := s) (lossA := dead + 2 * c2)
    (lossB := 2 * (k3a + k3b)) ht_sum hy3_eq hG hH (by linarith only [hGH]) hB
  have hy3_hi : y3 + 2 * k3a ≤ t + t2 := by linarith only [ht_sum, hy3_eq, ht0_k3a]
  have hvert' : 2 * c2 ≤ n + d2 := Nat.le_add_of_sub_le hvert
  have hcap : x1_in + x1_out + y3 ≤ c2 * (n - 2) := le_trans (Nat.le_add_right _ _) h2cyc_cap
  have h8 : n = 8 → x1_in + x1_out + y3 + x3 + y1 + y2 + z2 + z3 ≤ 28 := fun hn8 ↦ by
    have hle := lp_no_core_split_mid hst hd2 hy3_k3 hy3_hi hx1_in hx1_out hcap
      hR1 (Or.inr (Or.inl hn8))
    subst hn8; simpa [add_assoc] using hle
  refine ⟨?_, h8⟩
  by_cases h12 : 12 ≤ n
  · have hx0 : c2 = 0 → x1_in + x1_out + y3 = 0 := fun hc0 ↦ by
      subst hc0; simp only [zero_mul] at hcap; exact Nat.eq_zero_of_le_zero hcap
    have hle : x1_in + x1_out + y3 + (x3 + y1 + y2 + z2 + z3) + 3 ≤ 4 * n := by
      by_cases hc0 : c2 = 0
      · have h0 := hx0 hc0
        exact Nat.le_of_lt_succ (by linarith only [hn, hst, h0, hR1])
      · simp only [hc0, ↓reduceIte] at hd2
        exact Nat.le_of_lt_succ
          (by linarith only [hst, ht2d, hy3_hi, hx1_in, hx1_out, hR1, hd2])
    exact ofNat_le_ckrFormula_of_le_four_mul h12 (by simpa [add_assoc] using hle)
  · by_cases hmid : n = 5 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11
    · have hle := lp_no_core_split_mid hst hd2 hy3_k3 hy3_hi hx1_in hx1_out hcap hR1 hmid
      rcases hmid with rfl | rfl | rfl | rfl | rfl <;>
        (rw [ckrFormula_def]
         exact le_trans (Int.ofNat_le.mpr (by simpa [add_assoc] using hle)) (by decide))
    · have h67 : n = 6 ∨ n = 7 := by
        clear hst hc2s hd2 hvert ht2d ht_sum hy3_eq hy3_k3 ht0_k3a hx1_in hx1_out
          h2cyc_cap hcap_path3 hdead_six hG hH hGH hB h6 hR1 hR2 hy3_hi hvert' hcap h8
        omega
      rcases h67 with rfl | rfl
      · have hd0 : d2 = 0 := by
          have : ¬ (1 ≤ d2) := fun h ↦ h6 ⟨rfl, h⟩
          clear hst hc2s hd2 hvert ht2d ht_sum hy3_eq hy3_k3 ht0_k3a hx1_in hx1_out
            h2cyc_cap hcap_path3 hdead_six hG hH hGH hB h6 hR1 hR2 hy3_hi hvert' hcap h8 h12 hmid
          omega
        subst hd0
        have ht20 : t2 = 0 := by linarith only [ht2d]
        subst ht20
        have hle := lp_no_core_split_six (rem := x3 + y1 + y2 + z2 + z3) hst
          (by linarith only [hvert']) hy3_k3 (by linarith only [hy3_hi]) (by linarith only [hx1_in])
          hx1_out hcap (fun hc ↦ hdead_six ⟨rfl, hc, rfl⟩) (by linarith only [hR1])
        rw [ckrFormula_def]
        exact le_trans (Int.ofNat_le.mpr (by simpa [add_assoc] using hle)) (by decide)
      · have hle := lp_no_core_split_seven hst hc2s hd2 hvert' ht2d hy3_k3 hy3_hi
          hx1_in hx1_out h2cyc_cap (fun h ↦ hcap_path3 ⟨rfl, h⟩) hR1 (by linarith only [hR2])
        rw [ckrFormula_def]
        exact le_trans (Int.ofNat_le.mpr (by simpa [add_assoc] using hle)) (by decide)

private theorem lp_no_core_twin_small
    {n s t c2s d2s ptw k3a k3b t2 x1_in x1_out y3 rem dead : ℕ}
    (hst : s + t ≤ 2 * n) (hptw : 1 ≤ ptw)
    (hd2 : if c2s = 0 then d2s = 0 else d2s < c2s)
    (hy3_k3 : y3 ≤ 2 * c2s + k3a + k3b) (hy3_hi : y3 + 2 * k3a ≤ t + t2)
    (hx1_in : x1_in ≤ d2s + 2 * ptw) (hx1_out : x1_out + 4 * c2s + 6 * ptw ≤ 2 * s)
    (hcap : x1_in + x1_out + y3 ≤ (c2s + 2 * ptw) * (n - 2))
    (hR1 : 3 * rem + 2 * (dead + 2 * c2s + 4 * ptw) + 2 * (x1_in + x1_out) +
      2 * (k3a + k3b) + y3 + t2 ≤ 4 * s + 4 * t)
    (hsmall : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11) :
    x1_in + x1_out + y3 + rem ≤ if n = 5 then 16 else if n = 6 then 16 else
      if n = 7 then 20 else if n = 8 then 28 else if n = 9 then 32 else
        if n = 10 then 32 else 38 := by
  by_cases hc0 : c2s = 0
  · subst hc0
    rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, zero_add] at hcap ⊢
    · exact Nat.le_of_lt_succ (by linarith only [hst, hptw, hy3_k3, hcap, hR1])
    · exact Nat.le_of_lt_succ (by linarith only [hst, hy3_k3, hcap, hR1])
    · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 5 hR1)
        (Nat.add_le_add (Nat.mul_le_mul_left 4 hcap) (Nat.mul_le_mul_left 5 hy3_k3))
      exact Nat.le_of_lt_succ (by linarith only [hcomb, hst])
    · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 3 hR1)
        (Nat.add_le_add (Nat.mul_le_mul_left 2 hcap) (Nat.mul_le_mul_left 3 hy3_k3))
      exact Nat.le_of_lt_succ (by linarith only [hcomb, hst])
    · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 7 hR1)
        (Nat.add_le_add (Nat.mul_le_mul_left 4 hcap) (Nat.mul_le_mul_left 7 hy3_k3))
      exact Nat.le_of_lt_succ (by linarith only [hcomb, hst])
    · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 2 hR1)
        (Nat.add_le_add hcap (Nat.mul_le_mul_left 2 hy3_k3))
      exact Nat.le_of_lt_succ (by linarith only [hcomb, hst])
    · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 9 hR1)
        (Nat.add_le_add (Nat.mul_le_mul_left 4 hcap) (Nat.mul_le_mul_left 9 hy3_k3))
      exact Nat.le_of_lt_succ (by linarith only [hcomb, hst])
  · simp only [hc0, ↓reduceIte] at hd2
    have hx1 : x1_in + x1_out + 3 * c2s + 4 * ptw + 1 ≤ 2 * s := by
      linarith only [hx1_in, hx1_out, hd2]
    rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte] at hcap ⊢
    · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 8 hR1)
        (Nat.add_le_add (Nat.mul_le_mul_left 7 hcap)
          (Nat.add_le_add (Nat.mul_le_mul_left 7 hy3_k3)
            (Nat.add_le_add (Nat.mul_le_mul_left 2 hy3_hi) hx1)))
      exact Nat.le_of_lt_succ (by linarith only [hcomb, hst, hptw])
    · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 9 hR1)
        (Nat.add_le_add (Nat.mul_le_mul_left 7 hcap)
          (Nat.add_le_add (Nat.mul_le_mul_left 7 hy3_k3)
            (Nat.add_le_add (Nat.mul_le_mul_left 4 hy3_hi) (Nat.mul_le_mul_left 2 hx1))))
      exact Nat.le_of_lt_succ (by linarith only [hcomb, hst, hptw])
    · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 10 hR1)
        (Nat.add_le_add (Nat.mul_le_mul_left 7 hcap)
          (Nat.add_le_add (Nat.mul_le_mul_left 7 hy3_k3)
            (Nat.add_le_add (Nat.mul_le_mul_left 6 hy3_hi) (Nat.mul_le_mul_left 3 hx1))))
      exact Nat.le_of_lt_succ (by linarith only [hcomb, hst, hptw])
    · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 11 hR1)
        (Nat.add_le_add (Nat.mul_le_mul_left 7 hcap)
          (Nat.add_le_add (Nat.mul_le_mul_left 7 hy3_k3)
            (Nat.add_le_add (Nat.mul_le_mul_left 8 hy3_hi) (Nat.mul_le_mul_left 4 hx1))))
      exact Nat.le_of_lt_succ (by linarith only [hcomb, hst, hptw])
    · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 12 hR1)
        (Nat.add_le_add (Nat.mul_le_mul_left 7 hcap)
          (Nat.add_le_add (Nat.mul_le_mul_left 7 hy3_k3)
            (Nat.add_le_add (Nat.mul_le_mul_left 10 hy3_hi) (Nat.mul_le_mul_left 5 hx1))))
      exact Nat.le_of_lt_succ (by linarith only [hcomb, hst, hptw])
    · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 13 hR1)
        (Nat.add_le_add (Nat.mul_le_mul_left 7 hcap)
          (Nat.add_le_add (Nat.mul_le_mul_left 7 hy3_k3)
            (Nat.add_le_add (Nat.mul_le_mul_left 12 hy3_hi) (Nat.mul_le_mul_left 6 hx1))))
      exact Nat.le_of_lt_succ (by linarith only [hcomb, hst, hptw])
    · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 2 hR1)
        (Nat.add_le_add hcap (Nat.add_le_add hy3_k3
          (Nat.add_le_add (Nat.mul_le_mul_left 2 hy3_hi) hx1)))
      exact Nat.le_of_lt_succ (by linarith only [hcomb, hst, hptw])

/-- Zero-`3`-core LP bound with at least one twin `2`-cycle (`1 ≤ ptw`), proving both
`≤ ckrFormula n` for all `n ≥ 5` and `≤ 28` at `n = 8`. -/
theorem lp_no_core_twin_bound
    {n s t c2s d2s ptw k3a k3b t2 t1 t0 x1_in x1_out y3 x3 y1 y2 z2 z3 G H dead : ℕ}
    (hn : 5 ≤ n) (hst : s + t ≤ 2 * n) (hptw : 1 ≤ ptw)
    (hd2 : if c2s = 0 then d2s = 0 else d2s < c2s)
    (ht2d : t2 ≤ 2 * d2s) (ht_sum : t2 + t1 + t0 = t)
    (hy3_eq : y3 = 2 * t2 + t1) (hy3_k3 : y3 ≤ 2 * c2s + k3a + k3b)
    (ht0_k3a : 2 * k3a ≤ t0)
    (hx1_in : x1_in ≤ d2s + 2 * ptw) (hx1_out : x1_out + 4 * c2s + 6 * ptw ≤ 2 * s)
    (hcap : x1_in + x1_out + y3 ≤ (c2s + 2 * ptw) * (n - 2))
    (hG : x1_in + x1_out + 3 * x3 + y1 ≤ G) (hH : z2 + 2 * y2 ≤ 2 * H)
    (hGH : G + H + dead + 2 * c2s + 4 * ptw ≤ 2 * s)
    (hB : 3 * z3 + 2 * z2 + y1 + y2 + 2 * (k3a + k3b) ≤ t2 + 3 * t1 + 4 * t0) :
    ((x1_in + x1_out + y3 + x3 + y1 + y2 + z2 + z3 : ℕ) : ℤ) ≤ ckrFormula n ∧
      (n = 8 → x1_in + x1_out + y3 + x3 + y1 + y2 + z2 + z3 ≤ 28) := by
  have ⟨hR1, _⟩ := lp_rem_bounds (z3 := z3) (s := s) (lossA := dead + 2 * c2s + 4 * ptw)
    (lossB := 2 * (k3a + k3b)) ht_sum hy3_eq hG hH (by linarith only [hGH]) hB
  have hy3_hi : y3 + 2 * k3a ≤ t + t2 := by linarith only [ht_sum, hy3_eq, ht0_k3a]
  have h8 : n = 8 → x1_in + x1_out + y3 + x3 + y1 + y2 + z2 + z3 ≤ 28 := fun hn8 ↦ by
    have hle := lp_no_core_twin_small hst hptw hd2 hy3_k3 hy3_hi
      hx1_in hx1_out hcap hR1 (Or.inr (Or.inr (Or.inr (Or.inl hn8))))
    subst hn8; simpa [add_assoc] using hle
  refine ⟨?_, h8⟩
  by_cases h12 : 12 ≤ n
  · have hd_le : d2s ≤ c2s := by
      by_cases hc0 : c2s = 0
      · simp only [hc0, ↓reduceIte] at hd2; linarith only [hc0, hd2]
      · simp only [hc0, ↓reduceIte] at hd2; linarith only [hd2]
    have hle : x1_in + x1_out + y3 + (x3 + y1 + y2 + z2 + z3) + 3 ≤ 4 * n :=
      Nat.le_of_lt_succ (by linarith only [hst, hptw, hd_le, ht2d, hy3_hi, hx1_in, hx1_out, hR1])
    exact ofNat_le_ckrFormula_of_le_four_mul h12 (by simpa [add_assoc] using hle)
  · have hsmall : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by
      clear hst hptw hd2 ht2d ht_sum hy3_eq hy3_k3 ht0_k3a hx1_in
        hx1_out hcap hG hH hGH hB hR1 hy3_hi h8
      omega
    have hle := lp_no_core_twin_small hst hptw hd2 hy3_k3 hy3_hi
      hx1_in hx1_out hcap hR1 hsmall
    rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [ckrFormula_def]
       exact le_trans (Int.ofNat_le.mpr (by simpa [add_assoc] using hle)) (by decide))

/-- Clean single-`3`-core LP bound (no twin `2`-cycles), proving both `≤ ckrFormula n` and
`≤ 28` at `n = 8`. -/
theorem lp_one_core_clean
    {n n0 n1 n2 s t c2 s0_loss t0_loss t2 t1 t0 x1 y3 x3 y1 y2 z2 z3 G H : ℕ}
    (hsplit : 3 + n0 + n1 + n2 = n) (hn0 : 1 ≤ n0) (hn1 : 1 ≤ n1)
    (hst : s + t ≤ 2 * n0 + n1) (hc2s : 2 * c2 ≤ s)
    (hu0 : n0 = 1 → s0_loss + t0_loss = 2) (ht_sum : t2 + t1 + t0 = t)
    (hy3_eq : y3 = 2 * t2 + t1) (hy3_cap : y3 ≤ 3 * c2)
    (hy3_n0_one : n0 = 1 → y3 = 0) (hy3_n0_two : n0 = 2 → y3 ≤ 3)
    (h2cyc_cap : x1 + y3 ≤ c2 * (n0 + n1 - 2))
    (hG : x1 + 3 * x3 + y1 ≤ G) (hH : z2 + 2 * y2 ≤ 2 * H)
    (hGH : G + H + 2 * c2 + (if n0 = 1 then s0_loss + 2 * (c2 - s0_loss) else 0) ≤ 2 * s)
    (hB : 3 * z3 + 2 * z2 + y1 + y2 + (if n0 = 1 then t0_loss else 0) ≤ t2 + 3 * t1 + 4 * t0) :
    ((4 + 3 * n1 + 3 * n2 + x1 + y3 + x3 + y1 + y2 + z2 + z3 : ℕ) : ℤ) ≤ ckrFormula n ∧
      (n = 8 → 4 + 3 * n1 + 3 * n2 + x1 + y3 + x3 + y1 + y2 + z2 + z3 ≤ 28) := by
  have ⟨hR1, _⟩ := lp_rem_bounds (s := s)
    (lossA := 2 * c2 + (if n0 = 1 then s0_loss + 2 * (c2 - s0_loss) else 0))
    (lossB := if n0 = 1 then t0_loss else 0) ht_sum hy3_eq hG hH (by linarith only [hGH]) hB
  have hfive := lp_one_core_le_five_mul hsplit hn0 hst hu0
    (by linarith only [ht_sum, hy3_eq]) hy3_cap hy3_n0_one (by linarith only [hG, hGH]) hR1
  refine ⟨?_, fun hn8 ↦ by linarith only [hfive, hn8]⟩
  by_cases hsmall : n = 6 ∨ n = 7 ∨ n = 10 ∨ n = 11 ∨ n = 13 ∨ n = 14
  · have hcap : x1 + y3 ≤ c2 * (n - 5) :=
      le_trans h2cyc_cap (Nat.mul_le_mul_left c2 (sub_two_le_sub_five hsplit))
    have hle := lp_one_core_small_step hsplit hn0 hn1 hst hc2s hu0
      (by linarith only [ht_sum, hy3_eq]) hy3_cap hy3_n0_one hy3_n0_two hcap hR1 hsmall
    rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [ckrFormula_def]
       exact le_trans (Int.ofNat_le.mpr (by simpa [add_assoc] using hle)) (by decide))
  · exact ofNat_le_ckrFormula_of_le_five_mul (by linarith only [hsplit, hn0, hn1]) hsmall
      (by simpa [add_assoc] using hfive)

private theorem ofNat_le_ckrFormula_of_le_five_mul_17 {n m : ℕ}
    (hn : 6 ≤ n) (hn10 : n ≠ 10) (hm : m + 17 ≤ 5 * n) : (m : ℤ) ≤ ckrFormula n := by
  rw [ckrFormula_def]; split_ifs <;> omega

/-- Single-`3`-core LP bound with at least one twin `2`-cycle (`1 ≤ ptw`), proving both
`≤ ckrFormula n` (where `3 + n0 + n1 + n2 = n`, `2 ≤ n0`, `1 ≤ n1` imply `n ≥ 6`) and `≤ 28`
at `n = 8`. -/
theorem lp_one_core_twin
    {n n0 n1 n2 s t c2s ptw t2 t1 t0 x1 y3 x3 y1 y2 z2 z3 G H dead lossB : ℕ}
    (hsplit : 3 + n0 + n1 + n2 = n) (hn0 : 2 ≤ n0) (hn1 : 1 ≤ n1) (hptw : 1 ≤ ptw)
    (hst : s + t ≤ 2 * n0 + n1)
    (ht_sum : t2 + t1 + t0 = t) (hy3_eq : y3 = 2 * t2 + t1) (hy3_cap : y3 ≤ 3 * c2s)
    (hn0_two : n0 = 2 → y3 = 0 ∧ ptw = 1 ∧ 1 ≤ dead + lossB)
    (hG : x1 + 3 * x3 + y1 ≤ G) (hH : z2 + 2 * y2 ≤ 2 * H)
    (hGH : G + H + dead + 2 * c2s + 4 * ptw ≤ 2 * s)
    (hB : 3 * z3 + 2 * z2 + y1 + y2 + lossB ≤ t2 + 3 * t1 + 4 * t0) :
    ((4 + 3 * n1 + 3 * n2 + x1 + y3 + x3 + y1 + y2 + z2 + z3 : ℕ) : ℤ) ≤ ckrFormula n ∧
      (n = 8 → 4 + 3 * n1 + 3 * n2 + x1 + y3 + x3 + y1 + y2 + z2 + z3 ≤ 28) := by
  have ⟨hR1, _⟩ := lp_rem_bounds (s := s) (lossA := dead + 2 * c2s + 4 * ptw) (lossB := lossB)
    ht_sum hy3_eq hG hH (by linarith only [hGH]) hB
  have hy3_2t : y3 ≤ 2 * t := by linarith only [ht_sum, hy3_eq]
  have hA : x1 + dead + 2 * c2s + 4 * ptw ≤ 2 * s := by linarith only [hG, hGH]
  have hbase : 4 + 3 * n1 + 3 * n2 + x1 + y3 + (x3 + y1 + y2 + z2 + z3) + 17 ≤ 5 * n := by
    by_cases h2 : n0 = 2
    · obtain ⟨hy0, _, _⟩ := hn0_two h2
      exact Nat.le_of_lt_succ (by linarith only [hsplit, hptw, hst, h2, hy0, hA, hR1])
    · have h3 : 3 ≤ n0 := by
        clear hsplit hn1 hptw hst ht_sum hy3_eq hy3_cap hn0_two hG hH hGH hB hR1 hy3_2t hA
        omega
      exact Nat.le_of_lt_succ
        (by linarith only [hsplit, hptw, hst, hy3_2t, hy3_cap, h3, hA, hR1])
  refine ⟨?_, fun hn8 ↦ by linarith only [hbase, hn8]⟩
  by_cases h10 : n = 10
  · subst h10
    have hle : 4 + 3 * n1 + 3 * n2 + x1 + y3 + (x3 + y1 + y2 + z2 + z3) ≤ 32 := by
      by_cases h2 : n0 = 2
      · obtain ⟨hy0, _, hloss⟩ := hn0_two h2
        exact Nat.le_of_lt_succ
          (by linarith only [hsplit, hptw, hst, h2, hy0, hloss, hA, hR1])
      · have h3 : 3 ≤ n0 := by
          clear hsplit hn1 hptw hst ht_sum hy3_eq hy3_cap hn0_two hG hH hGH hB hR1 hy3_2t hA
            hbase
          omega
        exact Nat.le_of_lt_succ
          (by linarith only [hsplit, hptw, hst, hy3_2t, hy3_cap, h3, hA, hR1])
    rw [ckrFormula_def]
    exact le_trans (Int.ofNat_le.mpr (by simpa [add_assoc] using hle)) (by decide)
  · exact ofNat_le_ckrFormula_of_le_five_mul_17 (by linarith only [hsplit, hn0, hn1]) h10
      (by simpa [add_assoc] using hbase)

end

end Combinatorics.CKR
