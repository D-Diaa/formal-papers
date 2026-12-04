module

public import PaperLib.InformationTheory.Coding.CyclicBCHDuality

import PaperLib.InformationTheory.Coding.BCHCode.Bounds

/-!
# Consecutive Zero Runs in Hermitian Duals of Narrow-Sense Primitive BCH Codes

Exact determination of the consecutive zero run starting at `0` in the defining set of the
Hermitian dual `Submodule.hermitianDual q₁ hq (bchCode F n β δ 1)` of a narrow-sense primitive
BCH code of length `n = q₁ ^ (2 * m) - 1` (`m ≥ 2`, `2 ≤ δ ≤ n`) over a finite field `F` of
cardinality `q₁ ^ 2`, proved under standard Lean axioms on canonical `Coding.bchCode`,
`Submodule.hermitianDual`, and `Coding.definingSet` carriers:

1. **Modular congruence criterion and reductions (`Coding`)**:
   `Coding.mem_definingSet_hermitianDual_bchCode_one_iff`,
   `Coding.dvd_add_mul_pow_symm_of_eq_pow_sub_one`, and
   `Coding.dvd_add_mul_pow_rem_of_eq_pow_sub_one`.
2. **Consecutive zero run function and exact branch formulas (`Coding`)**:
   `Coding.hermitianDualBchRun`, `Coding.hermitianDualBchRun_m_two_def`,
   `Coding.one_le_hermitianDualBchRun`, `Coding.hermitianDualBchRun_m_ge_three_case1` through
   `Coding.hermitianDualBchRun_m_ge_three_case9`, and
   `Coding.hermitianDualBchRun_m_two_case1` through `Coding.hermitianDualBchRun_m_two_case4b`
   (incorporating the sharp `m = 2` range thresholds `1 ≤ s ≤ q₁ ^ 2 - q₁ - 1` for `t = 1` and
   `1 ≤ s ≤ q₁ - 1` for `t = 2`).
3. **Consecutive zero run theorem, BCH distance bound, and sharpness witness (`Coding`)**:
   `Coding.definingSet_hermitianDual_bchCode_one_consecutive`,
   `Coding.bch_bound_hermitianDual_bchCode_of_run`,
   `Coding.hermitianDualBchRun_two_two_seven`, and
   `Coding.hermitianDual_bchCode_fifteen_seven_witness`.

## Main declarations

* `Coding.mem_definingSet_hermitianDual_bchCode_one_iff`,
  `Coding.dvd_add_mul_pow_symm_of_eq_pow_sub_one`,
  `Coding.dvd_add_mul_pow_rem_of_eq_pow_sub_one`.
* `Coding.hermitianDualBchRun`, `Coding.hermitianDualBchRun_m_two_def`,
  `Coding.one_le_hermitianDualBchRun`,
  `Coding.hermitianDualBchRun_m_ge_three_case1`, ...,
  `Coding.hermitianDualBchRun_m_ge_three_case9`,
  `Coding.hermitianDualBchRun_m_two_case1`, ..., `Coding.hermitianDualBchRun_m_two_case4b`.
* `Coding.definingSet_hermitianDual_bchCode_one_consecutive`,
  `Coding.bch_bound_hermitianDual_bchCode_of_run`,
  `Coding.hermitianDualBchRun_two_two_seven`,
  `Coding.hermitianDual_bchCode_fifteen_seven_witness`.
-/

public section

open Finset Polynomial TauCeti

namespace Coding

/-! ### 1. Modular Congruence Criterion, Symmetry, and Remainder Reduction -/

section ModularCriterion

private lemma one_le_m_of_neZero_eq_pow_sub_one {q₁ m n : ℕ} [NeZero n]
    (hn : n = q₁ ^ (2 * m) - 1) : 1 ≤ m := by
  by_contra hm
  have hm0 : m = 0 := by omega
  subst hm0
  rw [mul_zero, pow_zero, Nat.sub_self] at hn
  exact NeZero.ne n hn

private lemma two_le_q_of_neZero_eq_pow_sub_one {q₁ m n : ℕ} [NeZero n]
    (hn : n = q₁ ^ (2 * m) - 1) : 2 ≤ q₁ := by
  have hm : 1 ≤ m := one_le_m_of_neZero_eq_pow_sub_one hn
  by_contra hq1
  have hpow : q₁ ^ (2 * m) ≤ 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : q₁ ≤ 1) with rfl | rfl
    · rw [zero_pow (by omega)]; omega
    · simp
  exact NeZero.ne n (by omega)

private lemma zmod_pow_two_mul_eq_one {q₁ m n : ℕ} [NeZero n]
    (hn : n = q₁ ^ (2 * m) - 1) : (q₁ : ZMod n) ^ (2 * m) = 1 := by
  have hq1 : 2 ≤ q₁ := two_le_q_of_neZero_eq_pow_sub_one hn
  have hm : 1 ≤ m := one_le_m_of_neZero_eq_pow_sub_one hn
  have h1 : 1 ≤ q₁ ^ (2 * m) := Nat.one_le_pow (2 * m) q₁ (by omega)
  have hqm : q₁ ^ (2 * m) = n + 1 := by omega
  rw [← Nat.cast_pow, hqm, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

/-- **Modular congruence criterion for Hermitian dual BCH defining sets**: over a finite field
`F` of cardinality `q₁ ^ 2` with block length `n = q₁ ^ (2 * m) - 1` (`n ≠ 0`) and a primitive
`n`-th root of unity `β : E`, `j : ZMod n` lies in the defining set of the Hermitian dual of
`bchCode F n β δ 1` if and only if no `1 ≤ x < δ` and `k < m` satisfies
`n ∣ x * q₁ ^ (2 * k + 1) + j.val`. -/
theorem mem_definingSet_hermitianDual_bchCode_one_iff {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {q₁ : ℕ} (hq : Nat.card F = q₁ ^ 2) {n m : ℕ} [NeZero n]
    (hn : n = q₁ ^ (2 * m) - 1) {β : E} (hβ : IsPrimitiveRoot β n) (δ : ℕ) (j : ZMod n) :
    j ∈ definingSet β (Submodule.hermitianDual q₁ hq (bchCode F n β δ 1)) ↔
      ∀ x : ℕ, 1 ≤ x → x < δ → ∀ k < m, ¬ (n ∣ x * q₁ ^ (2 * k + 1) + j.val) := by
  have hm : 1 ≤ m := one_le_m_of_neZero_eq_pow_sub_one hn
  have hqm : (q₁ : ZMod n) ^ (2 * m) = 1 := zmod_pow_two_mul_eq_one hn
  rw [bchCode_def,
    mem_definingSet_hermitianDual_cyclicCodeOfGenPoly_iff hq hβ
      (bchGenPoly_dvd_X_pow_sub_one F hβ δ 1),
    ← bchCode_def, definingSet_bchCode F hβ δ 1, ← Nat.card_eq_fintype_card, hq]
  simp only [mem_bchDefiningSet, ZMod.mem_cyclotomicCoset, not_exists, not_and]
  constructor
  · intro hnot x hx1 hxδ k hkm hdvd
    apply hnot (x - 1) (by omega) (k + 1)
    have hcong : (x : ZMod n) * (q₁ : ZMod n) ^ (2 * k + 1) + j = 0 := by
      rw [← ZMod.natCast_zmod_val j]
      have h0 : ((x * q₁ ^ (2 * k + 1) + j.val : ℕ) : ZMod n) = 0 :=
        (ZMod.natCast_eq_zero_iff _ n).mpr hdvd
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using h0
    have hj_eq : j = -((x : ZMod n) * (q₁ : ZMod n) ^ (2 * k + 1)) :=
      eq_neg_of_add_eq_zero_right hcong
    have hx_cast : ((1 + ((x - 1 : ℕ) : ℤ) : ℤ) : ZMod n) = (x : ZMod n) := by
      have hx_eq : (1 + ((x - 1 : ℕ) : ℤ)) = (x : ℤ) := by omega
      rw [hx_eq, Int.cast_natCast]
    calc
      -(q₁ : ZMod n) * j
          = -(q₁ : ZMod n) * -((x : ZMod n) * (q₁ : ZMod n) ^ (2 * k + 1)) := by rw [hj_eq]
      _ = (x : ZMod n) * (q₁ : ZMod n) ^ (2 * (k + 1)) := by rw [neg_mul_neg]; ring
      _ = ((1 + (x - 1 : ℕ) : ℤ) : ZMod n) * ((q₁ ^ 2 : ℕ) : ZMod n) ^ (k + 1) := by
          rw [hx_cast, Nat.cast_pow, ← pow_mul]
  · intro hfor t ht a hmul
    have hx1 : 1 ≤ t + 1 := by omega
    have hxδ : t + 1 < δ := by omega
    let k : ℕ := (a + m - 1) % m
    have hkm : k < m := Nat.mod_lt _ hm
    apply hfor (t + 1) hx1 hxδ k hkm
    rw [← ZMod.natCast_eq_zero_iff]
    have hcast : ((1 + (t : ℤ) : ℤ) : ZMod n) = ((t + 1 : ℕ) : ZMod n) := by
      push_cast; ring
    rw [hcast] at hmul
    have hpow2a : ((q₁ ^ 2 : ℕ) : ZMod n) ^ a = (q₁ : ZMod n) ^ (2 * a) := by
      push_cast; rw [← pow_mul]
    rw [hpow2a] at hmul
    have hmul' : (q₁ : ZMod n) ^ (2 * m - 1) * (-(q₁ : ZMod n) * j) =
        (q₁ : ZMod n) ^ (2 * m - 1) * (((t + 1 : ℕ) : ZMod n) * (q₁ : ZMod n) ^ (2 * a)) :=
      congrArg ((q₁ : ZMod n) ^ (2 * m - 1) * ·) hmul
    have hlhs : (q₁ : ZMod n) ^ (2 * m - 1) * (-(q₁ : ZMod n) * j) = -j := by
      calc
        (q₁ : ZMod n) ^ (2 * m - 1) * (-(q₁ : ZMod n) * j)
            = -((q₁ : ZMod n) ^ (2 * m - 1 + 1) * j) := by rw [pow_add, pow_one]; ring
        _ = -((q₁ : ZMod n) ^ (2 * m) * j) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)]
        _ = -j := by rw [hqm, one_mul]
    have hexp : 2 * m - 1 + 2 * a = (2 * m) * ((a + m - 1) / m) + (2 * k + 1) := by
      have hdiv := Nat.div_add_mod (a + m - 1) m
      have hmul2 : (2 * m) * ((a + m - 1) / m) = 2 * (m * ((a + m - 1) / m)) := by ring
      dsimp only [k]
      omega
    have hpow_red : (q₁ : ZMod n) ^ (2 * m - 1) * (q₁ : ZMod n) ^ (2 * a) =
        (q₁ : ZMod n) ^ (2 * k + 1) := by
      rw [← pow_add, hexp, pow_add, pow_mul, hqm, one_pow, one_mul]
    have hrhs : (q₁ : ZMod n) ^ (2 * m - 1) * (((t + 1 : ℕ) : ZMod n) * (q₁ : ZMod n) ^ (2 * a)) =
        ((t + 1 : ℕ) : ZMod n) * (q₁ : ZMod n) ^ (2 * k + 1) := by
      calc
        (q₁ : ZMod n) ^ (2 * m - 1) * (((t + 1 : ℕ) : ZMod n) * (q₁ : ZMod n) ^ (2 * a))
            = ((t + 1 : ℕ) : ZMod n) * ((q₁ : ZMod n) ^ (2 * m - 1) * (q₁ : ZMod n) ^ (2 * a)) := by
              ring
        _ = ((t + 1 : ℕ) : ZMod n) * (q₁ : ZMod n) ^ (2 * k + 1) := by rw [hpow_red]
    rw [hlhs, hrhs] at hmul'
    have hgoal : ((t + 1 : ℕ) : ZMod n) * (q₁ : ZMod n) ^ (2 * k + 1) + j = 0 := by
      linear_combination -hmul'
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val] using hgoal

/-- **Exponent-reversal symmetry**: if `n = q₁ ^ (2 * m) - 1` (`n ≠ 0`) and `k < m`, then
`n ∣ x * q₁ ^ (2 * k + 1) + j` implies `n ∣ j * q₁ ^ (2 * (m - 1 - k) + 1) + x`. -/
theorem dvd_add_mul_pow_symm_of_eq_pow_sub_one {q₁ m n x j k : ℕ} [NeZero n]
    (hn : n = q₁ ^ (2 * m) - 1) (hk : k < m) (hdvd : n ∣ x * q₁ ^ (2 * k + 1) + j) :
    n ∣ j * q₁ ^ (2 * (m - 1 - k) + 1) + x := by
  have hqm : (q₁ : ZMod n) ^ (2 * m) = 1 := zmod_pow_two_mul_eq_one hn
  rw [← ZMod.natCast_eq_zero_iff] at hdvd ⊢
  push_cast at hdvd ⊢
  have hexp : (2 * k + 1) + (2 * (m - 1 - k) + 1) = 2 * m := by omega
  have hmul : (q₁ : ZMod n) ^ (2 * (m - 1 - k) + 1) *
      ((x : ZMod n) * (q₁ : ZMod n) ^ (2 * k + 1) + (j : ZMod n)) = 0 := by
    rw [hdvd, mul_zero]
  calc
    (j : ZMod n) * (q₁ : ZMod n) ^ (2 * (m - 1 - k) + 1) + (x : ZMod n)
        = (x : ZMod n) * ((q₁ : ZMod n) ^ (2 * k + 1) * (q₁ : ZMod n) ^ (2 * (m - 1 - k) + 1)) +
          (j : ZMod n) * (q₁ : ZMod n) ^ (2 * (m - 1 - k) + 1) := by
          rw [← pow_add, hexp, hqm, mul_one, add_comm]
    _ = (q₁ : ZMod n) ^ (2 * (m - 1 - k) + 1) *
          ((x : ZMod n) * (q₁ : ZMod n) ^ (2 * k + 1) + (j : ZMod n)) := by ring
    _ = 0 := hmul

/-- **Remainder-reduction modulo `q₁ ^ (2 * m) - 1`**: if `n = q₁ ^ (2 * m) - 1` (`n ≠ 0`),
`e + e' = 2 * m`, and `j = c * q₁ ^ e + r`, then `n ∣ j * q₁ ^ e' + x` implies
`n ∣ r * q₁ ^ e' + x + c`. -/
theorem dvd_add_mul_pow_rem_of_eq_pow_sub_one {q₁ m n e e' c r x j : ℕ} [NeZero n]
    (hn : n = q₁ ^ (2 * m) - 1) (hee' : e + e' = 2 * m) (hj : j = c * q₁ ^ e + r)
    (hdvd : n ∣ j * q₁ ^ e' + x) :
    n ∣ r * q₁ ^ e' + x + c := by
  have hq1 : 2 ≤ q₁ := two_le_q_of_neZero_eq_pow_sub_one hn
  have hm : 1 ≤ m := one_le_m_of_neZero_eq_pow_sub_one hn
  have h1 : 1 ≤ q₁ ^ (2 * m) := Nat.one_le_pow (2 * m) q₁ (by omega)
  have hqm : q₁ ^ (2 * m) = n + 1 := by omega
  have heq : j * q₁ ^ e' + x = c * n + (r * q₁ ^ e' + x + c) := by
    calc
      j * q₁ ^ e' + x = (c * q₁ ^ e + r) * q₁ ^ e' + x := by rw [hj]
      _ = c * (q₁ ^ e * q₁ ^ e') + (r * q₁ ^ e' + x) := by ring
      _ = c * q₁ ^ (2 * m) + (r * q₁ ^ e' + x) := by rw [← pow_add, hee']
      _ = c * (n + 1) + (r * q₁ ^ e' + x) := by rw [hqm]
      _ = c * n + (r * q₁ ^ e' + x + c) := by ring
  rw [heq] at hdvd
  exact (Nat.dvd_add_right (dvd_mul_left n c)).mp hdvd

end ModularCriterion

/-! ### 2. Consecutive Zero Run Function and Case Evaluations -/

section RunDefinition

private def hermitianDualBchRunAux (q₁ m δ : ℕ) : ℕ → ℕ
  | 0 | 1 =>
    if δ < q₁ then (q₁ - δ + 1) * q₁ ^ (2 * m - 1) - 1
    else if δ < q₁ ^ 3 - q₁ ^ 2 then q₁ ^ (2 * m - 1) - δ / q₁
    else q₁ ^ (2 * m - 1) - q₁ ^ 2 + q₁
  | t + 2 =>
    if q₁ ^ (2 * (t + 2) - 1) - q₁ ^ 2 + 2 ≤ δ then
      if δ < q₁ ^ (2 * (t + 2) - 1) then
        (q₁ ^ (2 * (t + 2) - 1) - δ + 1) * q₁ ^ (2 * (m - (t + 2)) + 1) - 1
      else q₁ ^ (2 * (m - (t + 2)) + 1) - δ / q₁ ^ (2 * (t + 2) - 1)
    else hermitianDualBchRunAux q₁ m δ (t + 1)

/-- Consecutive zero run `I(q₁, m, δ)` (starting at `0`) in the defining set of the Hermitian
dual `Submodule.hermitianDual q₁ hq (bchCode F n β δ 1)` of a narrow-sense primitive BCH code of
length `n = q₁ ^ (2 * m) - 1` (`m ≥ 2`, `2 ≤ δ ≤ n`) over a finite field of cardinality
`q₁ ^ 2`. -/
def hermitianDualBchRun (q₁ m δ : ℕ) : ℕ :=
  if m = 2 then
    if δ < q₁ then (q₁ - δ + 1) * q₁ ^ 3 - 1
    else if δ < q₁ ^ 3 - q₁ ^ 2 then q₁ ^ 3 - δ / q₁
    else if δ < q₁ ^ 3 - q₁ ^ 2 + q₁ then q₁ ^ 3 - q₁ ^ 2 + q₁
    else if δ < q₁ ^ 3 then (q₁ ^ 3 - δ + 1) * q₁ - 1
    else q₁ - δ / q₁ ^ 3
  else
    if q₁ ^ (2 * m - 1) ≤ δ then q₁ - δ / q₁ ^ (2 * m - 1)
    else if q₁ ^ (2 * m - 1) - q₁ ^ 2 + q₁ + 1 ≤ δ then (q₁ ^ (2 * m - 1) - δ + 1) * q₁ - 1
    else if q₁ ^ (2 * m - 1) - q₁ ^ 2 + 2 ≤ δ then q₁ ^ 3 - q₁ ^ 2 + 1
    else hermitianDualBchRunAux q₁ m δ (m - 1)

/-- Definitional unfolding of `Coding.hermitianDualBchRun` for `m = 2`. -/
theorem hermitianDualBchRun_m_two_def (q₁ δ : ℕ) :
    hermitianDualBchRun q₁ 2 δ =
      if δ < q₁ then (q₁ - δ + 1) * q₁ ^ 3 - 1
      else if δ < q₁ ^ 3 - q₁ ^ 2 then q₁ ^ 3 - δ / q₁
      else if δ < q₁ ^ 3 - q₁ ^ 2 + q₁ then q₁ ^ 3 - q₁ ^ 2 + q₁
      else if δ < q₁ ^ 3 then (q₁ ^ 3 - δ + 1) * q₁ - 1
      else q₁ - δ / q₁ ^ 3 := by
  rw [hermitianDualBchRun, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

private lemma pow_add_eq {q a b c : ℕ} (h : a + b = c) : q ^ a * q ^ b = q ^ c := by
  rw [← pow_add, h]

private lemma two_mul_pow_le_pow {q a b : ℕ} (hq : 2 ≤ q) (hab : a + 1 ≤ b) :
    2 * q ^ a ≤ q ^ b :=
  le_trans (by rw [pow_succ']; exact Nat.mul_le_mul_right (q ^ a) hq)
    (Nat.pow_le_pow_right (by omega) hab)

private lemma two_le_pow_of_pos {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) : 2 ≤ q ^ k := by
  have h1 : q ^ 1 ≤ q ^ k := Nat.pow_le_pow_right (by omega) hk
  rw [pow_one] at h1
  omega

private lemma sq_sub_self_mul_self (q₁ : ℕ) : (q₁ ^ 2 - q₁) * q₁ = q₁ ^ 3 - q₁ ^ 2 := by
  rw [Nat.sub_mul, ← pow_succ, ← sq]

private lemma nat_div_eq_of_bounds {δ A s : ℕ} (hA : 0 < A) (hlo : s * A ≤ δ)
    (hhi : δ ≤ (s + 1) * A - 1) : δ / A = s := by
  have hmul : (s + 1) * A = s * A + A := by ring
  have hlt : δ - s * A < A := by omega
  have heq : δ = (δ - s * A) + A * s := by rw [mul_comm A s]; omega
  rw [heq, Nat.add_mul_div_left _ _ hA, Nat.div_eq_of_lt hlt, zero_add]

private lemma div_le_of_lt_succ_mul {x A K : ℕ} (hA : 0 < A) (hx : x < (K + 1) * A) :
    x / A ≤ K :=
  Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hA).mpr (by rwa [Nat.succ_eq_add_one]))

private lemma le_succ_div_mul_sub_one {δ A : ℕ} (hA : 0 < A) :
    δ ≤ (δ / A + 1) * A - 1 := by
  have h := Nat.lt_mul_div_succ δ hA
  rw [mul_comm] at h
  have hpos : 1 ≤ (δ / A + 1) * A := Nat.mul_pos (Nat.succ_pos _) hA
  omega

private lemma hermitianDualBchRunAux_eq_of_le {q₁ m δ t k : ℕ} (hq1 : 2 ≤ q₁)
    (ht : 1 ≤ t) (htk : t ≤ k) (hδ : δ ≤ q₁ ^ (2 * t + 1) - q₁ ^ 2 + 1) :
    hermitianDualBchRunAux q₁ m δ k = hermitianDualBchRunAux q₁ m δ t := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le htk with rfl | hlt
    · rfl
    · have hk1 : 1 ≤ k := by omega
      have hpow_le : q₁ ^ (2 * t + 1) ≤ q₁ ^ (2 * (k + 1) - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hq2_le : q₁ ^ 2 ≤ q₁ ^ (2 * t + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hlt_thresh : δ < q₁ ^ (2 * (k + 1) - 1) - q₁ ^ 2 + 2 := by omega
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hk1
      rw [show u + 1 + 1 = u + 2 by omega, hermitianDualBchRunAux,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hlt_thresh))]
      exact ih (by omega)

private lemma hermitianDualBchRun_m_ge_three_low {q₁ m δ : ℕ} (hq1 : 2 ≤ q₁) (hm : 3 ≤ m)
    (hδ : δ ≤ q₁ ^ (2 * m - 1) - q₁ ^ 2 + 1) :
    hermitianDualBchRun q₁ m δ = hermitianDualBchRunAux q₁ m δ (m - 1) := by
  have hq2_le : q₁ ^ 2 ≤ q₁ ^ (2 * m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hq_sq : q₁ + 2 ≤ q₁ ^ 2 := by nlinarith
  rw [hermitianDualBchRun, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  split_ifs <;> omega

/-- Case 1 (`m ≥ 3`): `δ = q₁ - b` (`1 ≤ b ≤ q₁ - 2`). -/
theorem hermitianDualBchRun_m_ge_three_case1 {q₁ m b δ : ℕ} (hm : 3 ≤ m)
    (hb1 : 1 ≤ b) (hb2 : b ≤ q₁ - 2) (hδ : δ = q₁ - b) :
    hermitianDualBchRun q₁ m δ = (b + 1) * q₁ ^ (2 * m - 1) - 1 := by
  have hq1 : 3 ≤ q₁ := by omega
  have hq3_le : q₁ ^ 3 ≤ q₁ ^ (2 * m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hq_sub : q₁ ^ 2 + q₁ ≤ q₁ ^ 3 := by nlinarith
  have hstep : δ ≤ q₁ ^ (2 * 1 + 1) - q₁ ^ 2 + 1 := by rw [show 2 * 1 + 1 = 3 by rfl]; omega
  rw [hermitianDualBchRun_m_ge_three_low (by omega) hm (by omega),
    hermitianDualBchRunAux_eq_of_le (by omega) le_rfl (by omega) hstep,
    hermitianDualBchRunAux, ite_eq_left_iff.mpr (fun h ↦ by omega),
    show q₁ - δ = b by omega]

/-- Case 2 (`m ≥ 3`): `δ = q₁ ^ 3 - q₁ ^ 2` or `δ = q₁ ^ 3 - q₁ ^ 2 + 1`. -/
theorem hermitianDualBchRun_m_ge_three_case2 {q₁ m δ : ℕ} (hq1 : 2 ≤ q₁) (hm : 3 ≤ m)
    (hδ : δ = q₁ ^ 3 - q₁ ^ 2 ∨ δ = q₁ ^ 3 - q₁ ^ 2 + 1) :
    hermitianDualBchRun q₁ m δ = q₁ ^ (2 * m - 1) - q₁ ^ 2 + q₁ := by
  have hq2_le : q₁ ^ 2 ≤ q₁ ^ 3 := by nlinarith
  have hq3_le : q₁ ^ 3 ≤ q₁ ^ (2 * m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hq_lt_q32 : q₁ ^ 2 + q₁ ≤ q₁ ^ 3 := by nlinarith
  have hδ_le : δ ≤ q₁ ^ (2 * 1 + 1) - q₁ ^ 2 + 1 := by
    rw [show 2 * 1 + 1 = 3 by rfl]; rcases hδ with rfl | rfl <;> omega
  have hδ_ge : q₁ ^ 3 - q₁ ^ 2 ≤ δ := by rcases hδ with rfl | rfl <;> omega
  rw [hermitianDualBchRun_m_ge_three_low hq1 hm (by omega),
    hermitianDualBchRunAux_eq_of_le hq1 le_rfl (by omega) hδ_le, hermitianDualBchRunAux]
  split_ifs <;> omega

/-- Case 3 (`m ≥ 3`): `2 ≤ t ≤ m - 1`, `1 ≤ b ≤ q₁ ^ 2 - 2`, `δ = q₁ ^ (2 * t - 1) - b`. -/
theorem hermitianDualBchRun_m_ge_three_case3 {q₁ m t b δ : ℕ} (hq1 : 2 ≤ q₁) (hm : 3 ≤ m)
    (ht1 : 2 ≤ t) (ht2 : t ≤ m - 1) (hb1 : 1 ≤ b) (hb2 : b ≤ q₁ ^ 2 - 2)
    (hδ : δ = q₁ ^ (2 * t - 1) - b) :
    hermitianDualBchRun q₁ m δ = (b + 1) * q₁ ^ (2 * (m - t) + 1) - 1 := by
  have hq2_le : q₁ ^ 2 ≤ q₁ ^ (2 * t - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hq3_le : q₁ ^ 3 ≤ q₁ ^ (2 * t - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h8 : 8 ≤ q₁ ^ (2 * t - 1) := le_trans (by nlinarith) hq3_le
  have hmul : q₁ ^ (2 * t - 1) * 4 ≤ q₁ ^ (2 * t + 1) := by
    rw [← pow_add_eq (by omega : (2 * t - 1) + 2 = 2 * t + 1)]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  have hq_step : q₁ ^ (2 * t + 1) ≤ q₁ ^ (2 * m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hstep_le : δ ≤ q₁ ^ (2 * t + 1) - q₁ ^ 2 + 1 := by omega
  obtain ⟨u, hu⟩ : ∃ u, t = u + 2 := ⟨t - 2, by omega⟩
  rw [hermitianDualBchRun_m_ge_three_low hq1 hm (by omega),
    hermitianDualBchRunAux_eq_of_le hq1 (by omega : 1 ≤ t) (by omega) hstep_le,
    hu, hermitianDualBchRunAux, ← hu]
  split_ifs <;> try omega
  rw [show q₁ ^ (2 * t - 1) - δ = b by omega]

private lemma hermitianDualBchRun_m_ge_three_mid_div {q₁ m t δ : ℕ} (hq1 : 2 ≤ q₁) (hm : 3 ≤ m)
    (ht1 : 2 ≤ t) (ht2 : t ≤ m - 1) (hlo : q₁ ^ (2 * t - 1) ≤ δ)
    (hhi : δ ≤ q₁ ^ (2 * t + 1) - q₁ ^ 2 + 1) :
    hermitianDualBchRun q₁ m δ = q₁ ^ (2 * (m - t) + 1) - δ / q₁ ^ (2 * t - 1) := by
  have hq4 : 4 ≤ q₁ ^ 2 := by nlinarith
  have hq2_le : q₁ ^ 2 ≤ q₁ ^ (2 * t - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_step : q₁ ^ (2 * t + 1) ≤ q₁ ^ (2 * m - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hq2_step : q₁ ^ 2 ≤ q₁ ^ (2 * t + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨u, hu⟩ : ∃ u, t = u + 2 := ⟨t - 2, by omega⟩
  rw [hermitianDualBchRun_m_ge_three_low hq1 hm (by omega),
    hermitianDualBchRunAux_eq_of_le hq1 (by omega : 1 ≤ t) (by omega) hhi,
    hu, hermitianDualBchRunAux, ← hu]
  split_ifs <;> omega

/-- Case 4 (`m ≥ 3`): `1 ≤ t ≤ m`, `1 ≤ s ≤ q₁ - 1`,
`s * q₁ ^ (2 * t - 1) ≤ δ ≤ (s + 1) * q₁ ^ (2 * t - 1) - 1`. -/
theorem hermitianDualBchRun_m_ge_three_case4 {q₁ m t s δ : ℕ} (hq1 : 2 ≤ q₁) (hm : 3 ≤ m)
    (ht1 : 1 ≤ t) (ht2 : t ≤ m) (hs1 : 1 ≤ s) (hs2 : s ≤ q₁ - 1)
    (hδ1 : s * q₁ ^ (2 * t - 1) ≤ δ) (hδ2 : δ ≤ (s + 1) * q₁ ^ (2 * t - 1) - 1) :
    hermitianDualBchRun q₁ m δ = q₁ ^ (2 * (m - t) + 1) - s := by
  have hpow_pos : 0 < q₁ ^ (2 * t - 1) := Nat.pow_pos (by omega)
  have hdiv : δ / q₁ ^ (2 * t - 1) = s := nat_div_eq_of_bounds hpow_pos hδ1 hδ2
  have hmul_le : (s + 1) * q₁ ^ (2 * t - 1) ≤ q₁ ^ (2 * t) := by
    have hq_mul : q₁ * q₁ ^ (2 * t - 1) = q₁ ^ (2 * t) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * t)]
    rw [← hq_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have h1 : 1 ≤ (s + 1) * q₁ ^ (2 * t - 1) := Nat.mul_pos (Nat.succ_pos _) hpow_pos
  have hδ_lt_pow : δ < q₁ ^ (2 * t) := by omega
  rcases eq_or_lt_of_le ht2 with rfl | ht_lt
  · rw [hermitianDualBchRun, ite_eq_right_iff.mpr (fun h ↦ by omega),
      ite_eq_left_iff.mpr (fun h ↦ absurd (le_trans (Nat.le_mul_of_pos_left _ hs1) hδ1) h)]
    rw [Nat.sub_self, mul_zero, zero_add, pow_one, hdiv]
  · have ht_le : t ≤ m - 1 := by omega
    have hpow2 : 2 * q₁ ^ (2 * t) ≤ q₁ ^ (2 * t + 1) := two_mul_pow_le_pow hq1 le_rfl
    have hq2_le : q₁ ^ 2 ≤ q₁ ^ (2 * t) := Nat.pow_le_pow_right (by omega) (by omega)
    rcases eq_or_lt_of_le ht1 with rfl | ht2'
    · rw [show 2 * 1 - 1 = 1 by rfl, pow_one] at hpow_pos hdiv hδ1 hδ2
      rw [show 2 * 1 = 2 by rfl] at hδ_lt_pow
      have hq23 : 2 * q₁ ^ 2 ≤ q₁ ^ 3 := two_mul_pow_le_pow hq1 (by omega)
      have hq3_le : q₁ ^ 3 ≤ q₁ ^ (2 * m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hq_lo : q₁ ≤ δ := le_trans (Nat.le_mul_of_pos_left q₁ hs1) hδ1
      have hstep : δ ≤ q₁ ^ (2 * 1 + 1) - q₁ ^ 2 + 1 := by
        rw [show 2 * 1 + 1 = 3 by rfl]; omega
      rw [hermitianDualBchRun_m_ge_three_low hq1 hm (by omega),
        hermitianDualBchRunAux_eq_of_le hq1 le_rfl (by omega) hstep, hermitianDualBchRunAux,
        ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ by omega),
        show 2 * (m - 1) + 1 = 2 * m - 1 by omega, hdiv]
    · rw [hermitianDualBchRun_m_ge_three_mid_div hq1 hm ht2' ht_le
        (le_trans (Nat.le_mul_of_pos_left _ hs1) hδ1) (by omega), hdiv]

/-- Case 5 (`m ≥ 3`): `1 ≤ t ≤ m - 1`, `1 ≤ a ≤ q₁ - 2`, `s ≤ q₁ - 1`,
`(a * q₁ + s) * q₁ ^ (2 * t - 1) ≤ δ ≤ (a * q₁ + s + 1) * q₁ ^ (2 * t - 1) - 1`. -/
theorem hermitianDualBchRun_m_ge_three_case5 {q₁ m t a s δ : ℕ} (hq1 : 2 ≤ q₁) (hm : 3 ≤ m)
    (ht1 : 1 ≤ t) (ht2 : t ≤ m - 1) (ha1 : 1 ≤ a) (ha2 : a ≤ q₁ - 2) (hs2 : s ≤ q₁ - 1)
    (hδ1 : (a * q₁ + s) * q₁ ^ (2 * t - 1) ≤ δ)
    (hδ2 : δ ≤ (a * q₁ + s + 1) * q₁ ^ (2 * t - 1) - 1) :
    hermitianDualBchRun q₁ m δ = q₁ ^ (2 * (m - t) + 1) - a * q₁ - s := by
  have hpow_pos : 0 < q₁ ^ (2 * t - 1) := Nat.pow_pos (by omega)
  have hdiv : δ / q₁ ^ (2 * t - 1) = a * q₁ + s := nat_div_eq_of_bounds hpow_pos hδ1 hδ2
  have haqs_le : a * q₁ + s + 1 ≤ q₁ ^ 2 - q₁ := by
    have h1 : a * q₁ ≤ (q₁ - 2) * q₁ := Nat.mul_le_mul_right q₁ ha2
    have h2 : (q₁ - 2) * q₁ + 2 * q₁ = q₁ ^ 2 := by rw [← add_mul, Nat.sub_add_cancel hq1, sq]
    omega
  have hmul_hi : (a * q₁ + s + 1) * q₁ ^ (2 * t - 1) ≤ q₁ ^ (2 * t + 1) - q₁ ^ (2 * t) := by
    refine le_trans (Nat.mul_le_mul_right _ haqs_le) ?_
    rw [Nat.sub_mul, pow_add_eq (by omega : 2 + (2 * t - 1) = 2 * t + 1),
      ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * t)]
  have h1 : 1 ≤ (a * q₁ + s + 1) * q₁ ^ (2 * t - 1) := Nat.mul_pos (Nat.succ_pos _) hpow_pos
  have hq2_le : q₁ ^ 2 ≤ q₁ ^ (2 * t) := Nat.pow_le_pow_right (by omega) (by omega)
  have hqt_le : q₁ ^ (2 * t) ≤ q₁ ^ (2 * t + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hq_lo_c : q₁ ≤ a * q₁ + s := le_trans (Nat.le_mul_of_pos_left q₁ ha1) (by omega)
  rcases eq_or_lt_of_le ht1 with rfl | ht2'
  · rw [show 2 * 1 - 1 = 1 by rfl, pow_one] at hpow_pos hdiv hδ1 hδ2 hmul_hi h1
    rw [show 2 * 1 + 1 = 3 by rfl] at hmul_hi hqt_le
    rw [show 2 * 1 = 2 by rfl] at hmul_hi hq2_le hqt_le
    have hq3_le : q₁ ^ 3 ≤ q₁ ^ (2 * m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hq_lo : q₁ ≤ δ := le_trans (le_trans hq_lo_c (Nat.le_mul_of_pos_right _ hpow_pos)) hδ1
    have hδ_lt : δ < q₁ ^ 3 - q₁ ^ 2 := by omega
    have hstep : δ ≤ q₁ ^ (2 * 1 + 1) - q₁ ^ 2 + 1 := by
      rw [show 2 * 1 + 1 = 3 by rfl]; omega
    rw [hermitianDualBchRun_m_ge_three_low hq1 hm (by omega),
      hermitianDualBchRunAux_eq_of_le hq1 le_rfl (by omega) hstep, hermitianDualBchRunAux,
      ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ absurd hδ_lt h),
      show 2 * (m - 1) + 1 = 2 * m - 1 by omega, hdiv, Nat.sub_sub]
  · have h1' : q₁ ^ (2 * t - 1) ≤ δ := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hδ1
    rw [hermitianDualBchRun_m_ge_three_mid_div hq1 hm ht2' ht2 h1' (by omega), hdiv, Nat.sub_sub]

/-- Case 6 (`m ≥ 3`): `2 ≤ t ≤ m - 1`, `s ≤ q₁ - 2`,
`(q₁ ^ 2 - q₁ + s) * q₁ ^ (2 * t - 1) ≤ δ ≤ (q₁ ^ 2 - q₁ + s + 1) * q₁ ^ (2 * t - 1) - 1`. -/
theorem hermitianDualBchRun_m_ge_three_case6 {q₁ m t s δ : ℕ} (hq1 : 2 ≤ q₁) (hm : 3 ≤ m)
    (ht1 : 2 ≤ t) (ht2 : t ≤ m - 1) (hs2 : s ≤ q₁ - 2)
    (hδ1 : (q₁ ^ 2 - q₁ + s) * q₁ ^ (2 * t - 1) ≤ δ)
    (hδ2 : δ ≤ (q₁ ^ 2 - q₁ + s + 1) * q₁ ^ (2 * t - 1) - 1) :
    hermitianDualBchRun q₁ m δ = q₁ ^ (2 * (m - t) + 1) - q₁ ^ 2 + q₁ - s := by
  have hpow_pos : 0 < q₁ ^ (2 * t - 1) := Nat.pow_pos (by omega)
  have hdiv : δ / q₁ ^ (2 * t - 1) = q₁ ^ 2 - q₁ + s := nat_div_eq_of_bounds hpow_pos hδ1 hδ2
  have hq_sq : q₁ + 2 ≤ q₁ ^ 2 := by nlinarith
  have hlo_c : 1 ≤ q₁ ^ 2 - q₁ + s := by omega
  have hmul_hi : (q₁ ^ 2 - q₁ + s + 1) * q₁ ^ (2 * t - 1) ≤
      q₁ ^ (2 * t + 1) - q₁ ^ (2 * t - 1) := by
    refine le_trans
      (Nat.mul_le_mul_right (q₁ ^ (2 * t - 1)) (by omega : q₁ ^ 2 - q₁ + s + 1 ≤ q₁ ^ 2 - 1)) ?_
    rw [Nat.sub_mul, one_mul, pow_add_eq (by omega : 2 + (2 * t - 1) = 2 * t + 1)]
  have h1 : 1 ≤ (q₁ ^ 2 - q₁ + s + 1) * q₁ ^ (2 * t - 1) := Nat.mul_pos (Nat.succ_pos _) hpow_pos
  have hq2_le : q₁ ^ 2 ≤ q₁ ^ (2 * t - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hqt_le : q₁ ^ (2 * t - 1) ≤ q₁ ^ (2 * t + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hq2_le' : q₁ ^ 2 ≤ q₁ ^ (2 * (m - t) + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [hermitianDualBchRun_m_ge_three_mid_div hq1 hm ht1 ht2
    (le_trans (Nat.le_mul_of_pos_left _ hlo_c) hδ1) (by omega), hdiv]
  omega

/-- Case 7 (`m ≥ 3`): `2 ≤ t ≤ m - 1`,
`(q₁ ^ 2 - 1) * q₁ ^ (2 * t - 1) ≤ δ ≤ q₁ ^ (2 * t + 1) - q₁ ^ 2 + 1`. -/
theorem hermitianDualBchRun_m_ge_three_case7 {q₁ m t δ : ℕ} (hq1 : 2 ≤ q₁) (hm : 3 ≤ m)
    (ht1 : 2 ≤ t) (ht2 : t ≤ m - 1) (hδ1 : (q₁ ^ 2 - 1) * q₁ ^ (2 * t - 1) ≤ δ)
    (hδ2 : δ ≤ q₁ ^ (2 * t + 1) - q₁ ^ 2 + 1) :
    hermitianDualBchRun q₁ m δ = q₁ ^ (2 * (m - t) + 1) - q₁ ^ 2 + 1 := by
  have hpow_pos : 0 < q₁ ^ (2 * t - 1) := Nat.pow_pos (by omega)
  have hmul_hi : q₁ ^ 2 * q₁ ^ (2 * t - 1) = q₁ ^ (2 * t + 1) := pow_add_eq (by omega)
  have hq2_ge4 : 4 ≤ q₁ ^ 2 := by nlinarith
  have hq2_le : q₁ ^ 2 ≤ q₁ ^ (2 * t + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hdiv : δ / q₁ ^ (2 * t - 1) = q₁ ^ 2 - 1 := by
    refine nat_div_eq_of_bounds hpow_pos hδ1 ?_
    rw [Nat.sub_add_cancel (by omega : 1 ≤ q₁ ^ 2), hmul_hi]
    omega
  have hlo : q₁ ^ (2 * t - 1) ≤ δ := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hδ1
  have hq2_le' : q₁ ^ 2 ≤ q₁ ^ (2 * (m - t) + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [hermitianDualBchRun_m_ge_three_mid_div hq1 hm ht1 ht2 hlo hδ2, hdiv]
  omega

/-- Case 8 (`m ≥ 3`): `q₁ ^ 2 - q₁ ≤ b ≤ q₁ ^ 2 - 2`, `δ = q₁ ^ (2 * m - 1) - b`. -/
theorem hermitianDualBchRun_m_ge_three_case8 {q₁ m b δ : ℕ} (hq1 : 2 ≤ q₁) (hm : 3 ≤ m)
    (hb1 : q₁ ^ 2 - q₁ ≤ b) (hb2 : b ≤ q₁ ^ 2 - 2) (hδ : δ = q₁ ^ (2 * m - 1) - b) :
    hermitianDualBchRun q₁ m δ = q₁ ^ 3 - q₁ ^ 2 + 1 := by
  have hq2_le : q₁ ^ 2 ≤ q₁ ^ (2 * m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hq_sq : q₁ + 2 ≤ q₁ ^ 2 := by nlinarith
  rw [hermitianDualBchRun, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  split_ifs <;> omega

/-- Case 9 (`m ≥ 3`): `1 ≤ b ≤ q₁ ^ 2 - q₁ - 1`, `δ = q₁ ^ (2 * m - 1) - b`. -/
theorem hermitianDualBchRun_m_ge_three_case9 {q₁ m b δ : ℕ} (hq1 : 2 ≤ q₁) (hm : 3 ≤ m)
    (hb1 : 1 ≤ b) (hb2 : b ≤ q₁ ^ 2 - q₁ - 1) (hδ : δ = q₁ ^ (2 * m - 1) - b) :
    hermitianDualBchRun q₁ m δ = (b + 1) * q₁ - 1 := by
  have hq2_le : q₁ ^ 2 ≤ q₁ ^ (2 * m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hq_sq : q₁ + 2 ≤ q₁ ^ 2 := by nlinarith
  rw [hermitianDualBchRun, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  split_ifs <;> try omega
  rw [show q₁ ^ (2 * m - 1) - δ = b by omega]

/-- Case 1 (`m = 2`): `δ = q₁ - b` (`1 ≤ b ≤ q₁ - 2`). -/
theorem hermitianDualBchRun_m_two_case1 {q₁ b δ : ℕ} (hb1 : 1 ≤ b) (hb2 : b ≤ q₁ - 2)
    (hδ : δ = q₁ - b) :
    hermitianDualBchRun q₁ 2 δ = (b + 1) * q₁ ^ 3 - 1 := by
  rw [hermitianDualBchRun_m_two_def]
  split_ifs <;> try omega
  rw [show q₁ - δ = b by omega]

/-- Case 2 (`m = 2`): `1 ≤ b ≤ q₁ ^ 2 - q₁`, `δ = q₁ ^ 3 - b`. -/
theorem hermitianDualBchRun_m_two_case2 {q₁ b δ : ℕ} (hq1 : 2 ≤ q₁) (hb1 : 1 ≤ b)
    (hb2 : b ≤ q₁ ^ 2 - q₁) (hδ : δ = q₁ ^ 3 - b) :
    hermitianDualBchRun q₁ 2 δ = (b + 1) * q₁ - 1 := by
  have hq_lt : q₁ ^ 2 + q₁ ≤ q₁ ^ 3 := by nlinarith
  rw [hermitianDualBchRun_m_two_def]
  split_ifs <;> try omega
  rw [show q₁ ^ 3 - δ = b by omega]

/-- Case 3 (`m = 2`): `q₁ ^ 2 - q₁ + 1 ≤ b ≤ q₁ ^ 2`, `δ = q₁ ^ 3 - b`. -/
theorem hermitianDualBchRun_m_two_case3 {q₁ b δ : ℕ} (hq1 : 2 ≤ q₁) (hb1 : q₁ ^ 2 - q₁ + 1 ≤ b)
    (hb2 : b ≤ q₁ ^ 2) (hδ : δ = q₁ ^ 3 - b) :
    hermitianDualBchRun q₁ 2 δ = q₁ ^ 3 - q₁ ^ 2 + q₁ := by
  have hq_lt : q₁ ^ 2 + q₁ ≤ q₁ ^ 3 := by nlinarith
  rw [hermitianDualBchRun_m_two_def]
  split_ifs <;> omega

/-- Case 4a (`m = 2`, `t = 1`, sharp range `1 ≤ s ≤ q₁ ^ 2 - q₁ - 1`):
`s * q₁ ≤ δ ≤ (s + 1) * q₁ - 1`. -/
theorem hermitianDualBchRun_m_two_case4a {q₁ s δ : ℕ} (hq1 : 2 ≤ q₁) (hs1 : 1 ≤ s)
    (hs2 : s ≤ q₁ ^ 2 - q₁ - 1) (hδ1 : s * q₁ ≤ δ) (hδ2 : δ ≤ (s + 1) * q₁ - 1) :
    hermitianDualBchRun q₁ 2 δ = q₁ ^ 3 - s := by
  have hq_sq : q₁ + 2 ≤ q₁ ^ 2 := by nlinarith
  have hmul_hi : (s + 1) * q₁ ≤ q₁ ^ 3 - q₁ ^ 2 :=
    le_trans (Nat.mul_le_mul_right q₁ (by omega : s + 1 ≤ q₁ ^ 2 - q₁))
      (by rw [sq_sub_self_mul_self])
  have h1 : 1 ≤ (s + 1) * q₁ := by nlinarith
  have hq_lo : q₁ ≤ δ := le_trans (Nat.le_mul_of_pos_left q₁ hs1) hδ1
  have hdiv : δ / q₁ = s := nat_div_eq_of_bounds (by omega) hδ1 hδ2
  rw [hermitianDualBchRun_m_two_def]
  split_ifs <;> omega

/-- Case 4b (`m = 2`, `t = 2`, sharp range `1 ≤ s ≤ q₁ - 1`):
`s * q₁ ^ 3 ≤ δ ≤ (s + 1) * q₁ ^ 3 - 1`. -/
theorem hermitianDualBchRun_m_two_case4b {q₁ s δ : ℕ} (hq1 : 2 ≤ q₁) (hs1 : 1 ≤ s)
    (hs2 : s ≤ q₁ - 1) (hδ1 : s * q₁ ^ 3 ≤ δ) (hδ2 : δ ≤ (s + 1) * q₁ ^ 3 - 1) :
    hermitianDualBchRun q₁ 2 δ = q₁ - s := by
  have hq3_pos : 0 < q₁ ^ 3 := Nat.pow_pos (by omega)
  have hdiv : δ / q₁ ^ 3 = s := nat_div_eq_of_bounds hq3_pos hδ1 hδ2
  have hlt : q₁ ^ 3 ≤ δ := le_trans (Nat.le_mul_of_pos_left _ hs1) hδ1
  have hq_2 : q₁ ≤ q₁ ^ 2 := by nlinarith
  have hq23 : q₁ ^ 2 ≤ q₁ ^ 3 := by nlinarith
  rw [hermitianDualBchRun_m_two_def,
    ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
    ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
  have hle : δ / q₁ ^ 3 ≤ q₁ := by rw [hdiv]; omega
  rw [Nat.sub_eq_iff_eq_add hle, hdiv]
  omega

end RunDefinition

/-! ### 3. Unified Modular Arithmetic Core for Consecutive Zero Runs -/

section ModularCore

private def IsConsecutiveRun (q₁ m n δ I : ℕ) : Prop :=
  1 ≤ I ∧ I < n ∧
    (∀ j < I, ∀ x : ℕ, 1 ≤ x → x < δ → ∀ k < m, ¬ (n ∣ x * q₁ ^ (2 * k + 1) + j)) ∧
    (∃ x : ℕ, 1 ≤ x ∧ x < δ ∧ ∃ k < m, n ∣ x * q₁ ^ (2 * k + 1) + I)

private lemma coprime_pow_sub_one {q₁ m : ℕ} (hq1 : 2 ≤ q₁) (hm : 1 ≤ m) :
    (q₁ ^ (2 * m) - 1).Coprime q₁ := by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.eq_one_of_dvd_one
  have hd_n := Nat.gcd_dvd_left (q₁ ^ (2 * m) - 1) q₁
  have hd_q := Nat.gcd_dvd_right (q₁ ^ (2 * m) - 1) q₁
  have hd_pow : (q₁ ^ (2 * m) - 1).gcd q₁ ∣ q₁ ^ (2 * m) :=
    dvd_trans hd_q (dvd_pow_self q₁ (by omega))
  have h1 : 1 ≤ q₁ ^ (2 * m) := Nat.one_le_pow (2 * m) q₁ (by omega)
  have hsub := Nat.dvd_sub hd_pow hd_n
  rwa [show q₁ ^ (2 * m) - (q₁ ^ (2 * m) - 1) = 1 by omega] at hsub

private lemma not_dvd_mul_pow_of_lt {q₁ m n x k : ℕ} (hq1 : 2 ≤ q₁) (hm : 1 ≤ m)
    (hn : n = q₁ ^ (2 * m) - 1) (hx1 : 1 ≤ x) (hxn : x < n) :
    ¬ (n ∣ x * q₁ ^ (2 * k + 1)) := by
  intro hdvd
  have hcop : n.Coprime (q₁ ^ (2 * k + 1)) := by
    rw [hn]; exact (coprime_pow_sub_one hq1 hm).pow_right _
  have hle : n ≤ x := Nat.le_of_dvd hx1 (hcop.dvd_of_dvd_mul_right hdvd)
  omega

private lemma not_dvd_of_pos_lt {n a : ℕ} (ha1 : 0 < a) (han : a < n) : ¬ (n ∣ a) := by
  intro hdvd
  have := Nat.le_of_dvd ha1 hdvd
  omega

/-- **Shared Lemma A**: handles all cases with `δ = q₁ ^ e - b` and
`I = (b + 1) * q₁ ^ e' - 1` (`e + e' = 2 * m`, `e` odd):
`m ≥ 3` Cases 1, 3, 9 and `m = 2` Cases 1, 2. -/
private lemma modular_run_shapeA {q₁ m n e e' b δ : ℕ} [NeZero n] (hq1 : 2 ≤ q₁) (hm : 2 ≤ m)
    (hn : n = q₁ ^ (2 * m) - 1) (hee' : e + e' = 2 * m) (he_odd : Odd e)
    (hb1 : 1 ≤ b) (hb_hi : b + 2 ≤ q₁ ^ e) (hδ : δ = q₁ ^ e - b)
    (he'_bound : 3 ≤ e' → (e = 1 → b + 1 ≤ q₁ - 1) ∧ (3 ≤ e → b + 1 ≤ q₁ ^ 2 - 1))
    (he_bound : 3 ≤ e → (3 ≤ e' → b + 1 ≤ q₁ ^ 2 - 1) ∧
      (e' = 1 → b ≤ q₁ ^ 2 - q₁ - 1 ∨ (m = 2 ∧ b = q₁ ^ 2 - q₁))) :
    IsConsecutiveRun q₁ m n δ ((b + 1) * q₁ ^ e' - 1) := by
  subst hδ
  have he_ge1 : 1 ≤ e := he_odd.pos
  have he_lt_2m : e < 2 * m := by
    by_contra hge
    have he_eq : e = 2 * m := by omega
    exact (Nat.not_even_iff_odd.mpr he_odd) (he_eq ▸ ⟨m, by omega⟩)
  have he'_ge1 : 1 ≤ e' := by omega
  have he'_odd : Odd e' := by rcases he_odd with ⟨u, rfl⟩; exact ⟨m - u - 1, by omega⟩
  have hqe_pos : 1 ≤ q₁ ^ e := Nat.one_le_pow e q₁ (by omega)
  have hqe'_2 : 2 ≤ q₁ ^ e' := two_le_pow_of_pos hq1 he'_ge1
  have hq2m_pos : 1 ≤ q₁ ^ (2 * m) := Nat.one_le_pow (2 * m) q₁ (by omega)
  have hprod : q₁ ^ e * q₁ ^ e' = q₁ ^ (2 * m) := pow_add_eq hee'
  have hI_ge1 : 1 ≤ (b + 1) * q₁ ^ e' - 1 := by
    have : 2 ≤ (b + 1) * q₁ ^ e' := by nlinarith
    omega
  have hI_lt : (b + 1) * q₁ ^ e' - 1 < n := by
    have hmul : (b + 1) * q₁ ^ e' ≤ (q₁ ^ e - 1) * q₁ ^ e' := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.sub_mul, one_mul, hprod] at hmul
    rw [hn]; omega
  have hδ_le_n : q₁ ^ e - b ≤ n := by
    have : q₁ ^ e ≤ q₁ ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [hn]; omega
  have h2_2m2 : 2 * q₁ ^ (2 * m - 2) ≤ q₁ ^ (2 * m - 1) := two_mul_pow_le_pow hq1 (by omega)
  have h2_2m1 : 2 * q₁ ^ (2 * m - 1) ≤ q₁ ^ (2 * m) := two_mul_pow_le_pow hq1 (by omega)
  have h2m2_le : q₁ ^ (2 * m - 2) ≤ q₁ ^ (2 * m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨hI_ge1, hI_lt, ?_, ?_⟩
  · intro j hjI x hx1 hxδ k hkm hdvd
    by_cases hj0 : j = 0
    · subst hj0
      exact not_dvd_mul_pow_of_lt hq1 (by omega) hn hx1 (lt_of_lt_of_le hxδ hδ_le_n) hdvd
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      rcases lt_trichotomy (2 * k + 1) e' with hlt | heq | hgt
      · have he'3 : 3 ≤ e' := by rcases he'_odd with ⟨u, rfl⟩; omega
        have hk_le : 2 * k + 1 ≤ e' - 2 := by rcases he'_odd with ⟨u, rfl⟩; omega
        have hsum_le : x * q₁ ^ (2 * k + 1) + j ≤
            (q₁ ^ e - b - 1) * q₁ ^ (e' - 2) + ((b + 1) * q₁ ^ e' - 2) :=
          Nat.add_le_add (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) hk_le))
            (by omega)
        have hmul_ee' : q₁ ^ e * q₁ ^ (e' - 2) = q₁ ^ (2 * m - 2) := pow_add_eq (by omega)
        have hb_cases := he'_bound he'3
        have hsum_lt : (q₁ ^ e - b - 1) * q₁ ^ (e' - 2) + ((b + 1) * q₁ ^ e' - 2) < n := by
          rcases eq_or_lt_of_le he_ge1 with he1 | he3
          · have hb_le : b + 1 ≤ q₁ - 1 := hb_cases.1 he1.symm
            have he'eq : e' = 2 * m - 1 := by omega
            have hx_ub : q₁ ^ e - b - 1 ≤ q₁ - 2 := by rw [← he1, pow_one]; omega
            have h1 : (q₁ ^ e - b - 1) * q₁ ^ (e' - 2) ≤
                q₁ ^ (2 * m - 2) - 2 * q₁ ^ (2 * m - 3) :=
              le_trans (by
                  rw [he'eq, show 2 * m - 1 - 2 = 2 * m - 3 by omega]
                  exact Nat.mul_le_mul_right _ hx_ub)
                (by rw [Nat.sub_mul, ← pow_succ', show 2 * m - 3 + 1 = 2 * m - 2 by omega] :
                  (q₁ - 2) * q₁ ^ (2 * m - 3) = _).le
            have h2 : (b + 1) * q₁ ^ e' ≤ q₁ ^ (2 * m) - q₁ ^ (2 * m - 1) :=
              le_trans (by rw [he'eq]; exact Nat.mul_le_mul_right _ hb_le)
                (by rw [Nat.sub_mul, one_mul, ← pow_succ',
                  Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)] :
                  (q₁ - 1) * q₁ ^ (2 * m - 1) = _).le
            have h2_2m3 : 2 * q₁ ^ (2 * m - 3) ≤ q₁ ^ (2 * m - 2) :=
              two_mul_pow_le_pow hq1 (by omega)
            have hpos_2m3 : 1 ≤ q₁ ^ (2 * m - 3) := Nat.one_le_pow _ q₁ (by omega)
            rw [hn]; omega
          · have he3' : 3 ≤ e := by rcases he_odd with ⟨u, rfl⟩; omega
            have hb_le : b + 1 ≤ q₁ ^ 2 - 1 := hb_cases.2 he3'
            have h1 : (q₁ ^ e - b - 1) * q₁ ^ (e' - 2) ≤
                q₁ ^ (2 * m - 2) - 2 * q₁ ^ (e' - 2) :=
              le_trans (Nat.mul_le_mul_right _ (by omega : q₁ ^ e - b - 1 ≤ q₁ ^ e - 2))
                (by rw [Nat.sub_mul, hmul_ee'] : (q₁ ^ e - 2) * q₁ ^ (e' - 2) = _).le
            have h2 : (b + 1) * q₁ ^ e' ≤ q₁ ^ (e' + 2) - q₁ ^ e' :=
              le_trans (Nat.mul_le_mul_right _ hb_le)
                (by rw [Nat.sub_mul, one_mul, pow_add_eq (by omega : 2 + e' = e' + 2)] :
                  (q₁ ^ 2 - 1) * q₁ ^ e' = _).le
            have hqe'_le_2 : q₁ ^ e' ≤ q₁ ^ (e' + 2) := Nat.pow_le_pow_right (by omega) (by omega)
            have hqe'2_le : q₁ ^ (e' + 2) ≤ q₁ ^ (2 * m - 1) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            have h2_e'2 : 2 * q₁ ^ (e' - 2) ≤ q₁ ^ (2 * m - 2) :=
              two_mul_pow_le_pow hq1 (by omega)
            have hpos_sub2 : 1 ≤ q₁ ^ (e' - 2) := Nat.one_le_pow _ q₁ (by omega)
            rw [hn]; omega
        exact not_dvd_of_pos_lt (by omega) (lt_of_le_of_lt hsum_le hsum_lt) hdvd
      · have hsum_le : x * q₁ ^ (2 * k + 1) + j ≤
            (q₁ ^ e - b - 1) * q₁ ^ e' + ((b + 1) * q₁ ^ e' - 2) :=
          Nat.add_le_add (Nat.mul_le_mul (by omega) (by rw [heq])) (by omega)
        have hsum_lt : (q₁ ^ e - b - 1) * q₁ ^ e' + ((b + 1) * q₁ ^ e' - 2) < n := by
          have h1 : (q₁ ^ e - b - 1) * q₁ ^ e' + (b + 1) * q₁ ^ e' = q₁ ^ (2 * m) := by
            rw [← Nat.add_mul, show q₁ ^ e - b - 1 + (b + 1) = q₁ ^ e by omega, hprod]
          rw [hn]; omega
        exact not_dvd_of_pos_lt (by omega) (lt_of_le_of_lt hsum_le hsum_lt) hdvd
      · have hsymm := dvd_add_mul_pow_symm_of_eq_pow_sub_one hn hkm hdvd
        have he3 : 3 ≤ e := by rcases he_odd with ⟨u, rfl⟩; omega
        have hk'_le : 2 * (m - 1 - k) + 1 ≤ e - 2 := by rcases he'_odd with ⟨v, hv⟩; omega
        have hsum_le : j * q₁ ^ (2 * (m - 1 - k) + 1) + x ≤
            ((b + 1) * q₁ ^ e' - 2) * q₁ ^ (e - 2) + (q₁ ^ e - b - 1) :=
          Nat.add_le_add
            (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) hk'_le)) (by omega)
        have hb_cases := he_bound he3
        have hmul_ee' : q₁ ^ e' * q₁ ^ (e - 2) = q₁ ^ (2 * m - 2) := pow_add_eq (by omega)
        have hsum_lt : ((b + 1) * q₁ ^ e' - 2) * q₁ ^ (e - 2) + (q₁ ^ e - b - 1) < n := by
          rcases eq_or_lt_of_le he'_ge1 with he'1 | he'3
          · have he_eq : e = 2 * m - 1 := by omega
            rcases hb_cases.2 he'1.symm with hble | ⟨hm2, hbeq⟩
            · have hb_le : b + 1 ≤ q₁ ^ 2 - q₁ := by omega
              have hq_sq : q₁ ≤ q₁ ^ 2 := by nlinarith
              have h1 : (b + 1) * q₁ ^ e' ≤ q₁ ^ 3 - q₁ ^ 2 :=
                le_trans (by rw [← he'1, pow_one]; exact Nat.mul_le_mul_right q₁ hb_le)
                  (sq_sub_self_mul_self q₁).le
              rw [he_eq, show 2 * m - 1 - 2 = 2 * m - 3 by omega, hn]
              have h2 : ((b + 1) * q₁ ^ e' - 2) * q₁ ^ (2 * m - 3) ≤
                  q₁ ^ (2 * m) - q₁ ^ (2 * m - 1) - 2 * q₁ ^ (2 * m - 3) :=
                le_trans (Nat.mul_le_mul_right _
                    (by omega : (b + 1) * q₁ ^ e' - 2 ≤ q₁ ^ 3 - q₁ ^ 2 - 2))
                  (by rw [Nat.sub_mul, Nat.sub_mul,
                    pow_add_eq (by omega : 3 + (2 * m - 3) = 2 * m),
                    pow_add_eq (by omega : 2 + (2 * m - 3) = 2 * m - 1)] :
                    (q₁ ^ 3 - q₁ ^ 2 - 2) * q₁ ^ (2 * m - 3) = _).le
              have h2_2m3 : 2 * q₁ ^ (2 * m - 3) ≤ q₁ ^ (2 * m - 2) :=
                two_mul_pow_le_pow hq1 (by omega)
              have hpos_2m3 : 1 ≤ q₁ ^ (2 * m - 3) := Nat.one_le_pow _ q₁ (by omega)
              have hpos_2m1 : 1 ≤ q₁ ^ (2 * m - 1) := Nat.one_le_pow _ q₁ (by omega)
              omega
            · subst hm2 hbeq
              have he_eq3 : e = 3 := by omega
              have hq_2 : q₁ ≤ q₁ ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right q₁ (by omega)
              have hq2_3 : q₁ ^ 2 ≤ q₁ ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
              have hq3_4 : q₁ ^ 3 ≤ q₁ ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
              have hq4_pos : 1 ≤ q₁ ^ 4 := Nat.one_le_pow 4 q₁ (by omega)
              have hq2_ge4 : 4 ≤ q₁ ^ 2 := by rw [sq]; exact Nat.mul_le_mul hq1 hq1
              have hq3_ge : q₁ ^ 2 + q₁ ^ 2 ≤ q₁ ^ 3 := by
                rw [← two_mul, mul_comm, pow_succ]; exact Nat.mul_le_mul_left _ hq1
              have hpos3 : 2 ≤ q₁ ^ 3 - q₁ ^ 2 + q₁ := by omega
              have hq_sub3' : q₁ ^ 2 - q₁ ≤ q₁ ^ 3 := by omega
              have hq_sub3'' : 1 ≤ q₁ ^ 3 - (q₁ ^ 2 - q₁) := by omega
              have hmul_sub : (q₁ ^ 2 - q₁ + 1) * q₁ = q₁ ^ 3 - q₁ ^ 2 + q₁ := by
                rw [add_mul, one_mul, sq_sub_self_mul_self]
              rw [he_eq3, ← he'1, pow_one, hn, show 2 * 2 = 4 by rfl, hmul_sub]
              zify [hq_2, hq2_3, hq3_4, hq4_pos, hpos3, hq_sub3', hq_sub3'']
              have hq1z : (2 : ℤ) ≤ q₁ := by exact_mod_cast hq1
              have hid : (((q₁ : ℤ) ^ 3 - q₁ ^ 2 + q₁ - 2) * q₁ +
                  ((q₁ : ℤ) ^ 3 - (q₁ ^ 2 - q₁) - 1)) = (q₁ : ℤ) ^ 4 - q₁ - 1 := by ring
              rw [hid]; linarith only [hq1z]
          · have he'3' : 3 ≤ e' := by rcases he'_odd with ⟨u, rfl⟩; omega
            have hb_le : b + 1 ≤ q₁ ^ 2 - 1 := hb_cases.1 he'3'
            have h1 : (b + 1) * q₁ ^ e' ≤ q₁ ^ (e' + 2) - q₁ ^ e' :=
              le_trans (Nat.mul_le_mul_right _ hb_le)
                (by rw [Nat.sub_mul, one_mul, pow_add_eq (by omega : 2 + e' = e' + 2)] :
                  (q₁ ^ 2 - 1) * q₁ ^ e' = _).le
            have h2 : ((b + 1) * q₁ ^ e' - 2) * q₁ ^ (e - 2) ≤
                q₁ ^ (2 * m) - q₁ ^ (2 * m - 2) - 2 * q₁ ^ (e - 2) :=
              le_trans (Nat.mul_le_mul_right _
                  (by omega : (b + 1) * q₁ ^ e' - 2 ≤ q₁ ^ (e' + 2) - q₁ ^ e' - 2))
                (by rw [Nat.sub_mul, Nat.sub_mul,
                  pow_add_eq (by omega : e' + 2 + (e - 2) = 2 * m), hmul_ee'] :
                  (q₁ ^ (e' + 2) - q₁ ^ e' - 2) * q₁ ^ (e - 2) = _).le
            have hqe_le : q₁ ^ e ≤ q₁ ^ (2 * m - 3) := Nat.pow_le_pow_right (by omega) (by omega)
            have hqe_2m1 : q₁ ^ e ≤ q₁ ^ (2 * m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
            have hqe'_2 : q₁ ^ e' ≤ q₁ ^ (e' + 2) := Nat.pow_le_pow_right (by omega) (by omega)
            have h2_2m3 : 2 * q₁ ^ (2 * m - 3) ≤ q₁ ^ (2 * m - 2) :=
              two_mul_pow_le_pow hq1 (by omega)
            have hpos_e2 : 1 ≤ q₁ ^ (e - 2) := Nat.one_le_pow _ q₁ (by omega)
            rw [hn]; omega
        exact not_dvd_of_pos_lt (by omega) (lt_of_le_of_lt hsum_le hsum_lt) hsymm
  · refine ⟨q₁ ^ e - b - 1, by omega, by omega, e' / 2, ?_, ?_⟩
    · rcases he'_odd with ⟨u, hu⟩; omega
    · have hexp : 2 * (e' / 2) + 1 = e' := by rcases he'_odd with ⟨u, rfl⟩; omega
      rw [hexp]
      refine ⟨1, ?_⟩
      have h1 : (q₁ ^ e - b - 1) * q₁ ^ e' + (b + 1) * q₁ ^ e' = q₁ ^ (2 * m) := by
        rw [← Nat.add_mul, show q₁ ^ e - b - 1 + (b + 1) = q₁ ^ e by omega, hprod]
      rw [hn, mul_one]; omega

/-- **Shared Lemma B**: handles all cases with `K * q₁ ^ e ≤ δ ≤ (K + 1) * q₁ ^ e - 1` and
`I = q₁ ^ e' - K` (`e = 2 * t - 1`, `e' = 2 * (m - t) + 1`):
`m ≥ 3` Cases 4, 5, 6, 7 and `m = 2` Cases 4a, 4b. -/
private lemma modular_run_shapeB {q₁ m n t K δ : ℕ} [NeZero n] (hq1 : 2 ≤ q₁) (hm : 2 ≤ m)
    (hn : n = q₁ ^ (2 * m) - 1) (ht1 : 1 ≤ t) (htm : t ≤ m)
    (hK1 : 1 ≤ K) (hK_lt : K < q₁ ^ (2 * (m - t) + 1))
    (hδ_lo : K * q₁ ^ (2 * t - 1) ≤ δ) (hδ_hi : δ ≤ (K + 1) * q₁ ^ (2 * t - 1) - 1)
    (hδ_mid : t ≤ m - 1 → δ ≤ q₁ ^ (2 * t + 1) - q₁ ^ 2 + 1)
    (hK_top : t = m → K + 1 ≤ q₁) :
    IsConsecutiveRun q₁ m n δ (q₁ ^ (2 * (m - t) + 1) - K) := by
  have hee' : (2 * t - 1) + (2 * (m - t) + 1) = 2 * m := by omega
  have hqe_pos : 1 ≤ q₁ ^ (2 * t - 1) := Nat.one_le_pow _ q₁ (by omega)
  have hqe_2 : 2 ≤ q₁ ^ (2 * t - 1) := two_le_pow_of_pos hq1 (by omega)
  have hqe'_2 : 2 ≤ q₁ ^ (2 * (m - t) + 1) := two_le_pow_of_pos hq1 (by omega)
  have hq2m_pos : 1 ≤ q₁ ^ (2 * m) := Nat.one_le_pow (2 * m) q₁ (by omega)
  have hprod : q₁ ^ (2 * t - 1) * q₁ ^ (2 * (m - t) + 1) = q₁ ^ (2 * m) := pow_add_eq hee'
  have hI_ge1 : 1 ≤ q₁ ^ (2 * (m - t) + 1) - K := by omega
  have hI_lt : q₁ ^ (2 * (m - t) + 1) - K < n := by
    have he'_lt : q₁ ^ (2 * (m - t) + 1) ≤ q₁ ^ (2 * m - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hq_2m : 2 * q₁ ^ (2 * m - 1) ≤ q₁ ^ (2 * m) := two_mul_pow_le_pow hq1 (by omega)
    have h2m_pos : 2 ≤ q₁ ^ (2 * m - 1) := two_le_pow_of_pos hq1 (by omega)
    rw [hn]; omega
  have hδ_le_n : δ ≤ n := by
    rcases eq_or_lt_of_le htm with rfl | htm_lt
    · have h1 : (K + 1) * q₁ ^ (2 * t - 1) ≤ q₁ ^ (2 * t) := by
        have hq_mul : q₁ * q₁ ^ (2 * t - 1) = q₁ ^ (2 * t) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * t)]
        rw [← hq_mul]
        exact Nat.mul_le_mul_right _ (hK_top rfl)
      have hpos : 1 ≤ (K + 1) * q₁ ^ (2 * t - 1) := Nat.mul_pos (Nat.succ_pos _) hqe_pos
      rw [hn]; omega
    · have hmid := hδ_mid (by omega)
      have h1 : q₁ ^ (2 * t + 1) ≤ q₁ ^ (2 * m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hq2_le : q₁ ^ 2 ≤ q₁ ^ (2 * t + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : q₁ ^ (2 * m - 1) ≤ q₁ ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
      have h4 : 4 ≤ q₁ ^ 2 := by nlinarith
      rw [hn]; omega
  have h2_2m2 : 2 * q₁ ^ (2 * m - 2) ≤ q₁ ^ (2 * m - 1) := two_mul_pow_le_pow hq1 (by omega)
  have h2_2m1 : 2 * q₁ ^ (2 * m - 1) ≤ q₁ ^ (2 * m) := two_mul_pow_le_pow hq1 (by omega)
  have h2m2_le : q₁ ^ (2 * m - 2) ≤ q₁ ^ (2 * m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨hI_ge1, hI_lt, ?_, ?_⟩
  · intro j hjI x hx1 hxδ k hkm hdvd
    by_cases hj0 : j = 0
    · subst hj0
      exact not_dvd_mul_pow_of_lt hq1 (by omega) hn hx1 (lt_of_lt_of_le hxδ hδ_le_n) hdvd
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      rcases lt_trichotomy (2 * k + 1) (2 * (m - t) + 1) with hlt | heq | hgt
      · have htm_lt : t ≤ m - 1 := by omega
        have he'3 : 3 ≤ 2 * (m - t) + 1 := by omega
        have hmid := hδ_mid htm_lt
        have hk_le : 2 * k + 1 ≤ 2 * (m - t) - 1 := by omega
        have hx_ub : x ≤ q₁ ^ (2 * t + 1) - q₁ ^ 2 := by omega
        have h1 : x * q₁ ^ (2 * k + 1) ≤ q₁ ^ (2 * m) - q₁ ^ (2 * (m - t) + 1) := by
          have ha := Nat.mul_le_mul hx_ub (@Nat.pow_le_pow_right q₁ (by omega) _ _ hk_le)
          rwa [Nat.sub_mul, pow_add_eq (by omega : (2 * t + 1) + (2 * (m - t) - 1) = 2 * m),
            pow_add_eq (by omega : 2 + (2 * (m - t) - 1) = 2 * (m - t) + 1)] at ha
        have hsum_lt : x * q₁ ^ (2 * k + 1) + j < n := by rw [hn]; omega
        exact not_dvd_of_pos_lt (by omega) hsum_lt hdvd
      · rw [heq] at hdvd
        let u := x / q₁ ^ (2 * t - 1)
        let r := x % q₁ ^ (2 * t - 1)
        have hx_eq : x = u * q₁ ^ (2 * t - 1) + r := (Nat.div_add_mod' x (q₁ ^ (2 * t - 1))).symm
        have hr_lt : r < q₁ ^ (2 * t - 1) := Nat.mod_lt x hqe_pos
        have hpos_mul : 1 ≤ (K + 1) * q₁ ^ (2 * t - 1) := Nat.mul_pos (Nat.succ_pos _) hqe_pos
        have hu_le : u ≤ K := div_le_of_lt_succ_mul hqe_pos (by omega)
        have hred := dvd_add_mul_pow_rem_of_eq_pow_sub_one hn hee' hx_eq hdvd
        have hpos : 0 < r * q₁ ^ (2 * (m - t) + 1) + j + u :=
          Nat.lt_of_lt_of_le hj1 (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
        have hqe'_le : q₁ ^ (2 * (m - t) + 1) ≤ q₁ ^ (2 * m) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hlt_n : r * q₁ ^ (2 * (m - t) + 1) + j + u < n := by
          rw [hn]
          rcases lt_or_eq_of_le hu_le with hu_lt | hu_eq
          · have h1 : r * q₁ ^ (2 * (m - t) + 1) ≤ q₁ ^ (2 * m) - q₁ ^ (2 * (m - t) + 1) := by
              have ha := Nat.mul_le_mul_right (q₁ ^ (2 * (m - t) + 1))
                (by omega : r ≤ q₁ ^ (2 * t - 1) - 1)
              rwa [Nat.sub_mul, one_mul, hprod] at ha
            omega
          · have hadd : (K + 1) * q₁ ^ (2 * t - 1) =
                K * q₁ ^ (2 * t - 1) + q₁ ^ (2 * t - 1) := by ring
            have hr_le : r ≤ q₁ ^ (2 * t - 1) - 2 := by
              have hku : K * q₁ ^ (2 * t - 1) + r = x := by rw [← hu_eq]; exact hx_eq.symm
              omega
            have h1 : r * q₁ ^ (2 * (m - t) + 1) ≤
                q₁ ^ (2 * m) - 2 * q₁ ^ (2 * (m - t) + 1) := by
              have ha := Nat.mul_le_mul_right (q₁ ^ (2 * (m - t) + 1)) hr_le
              rwa [Nat.sub_mul, hprod] at ha
            have h2qe'_le : 2 * q₁ ^ (2 * (m - t) + 1) ≤ q₁ ^ (2 * m) :=
              hprod ▸ Nat.mul_le_mul_right (q₁ ^ (2 * (m - t) + 1)) hqe_2
            omega
        exact not_dvd_of_pos_lt hpos hlt_n hred
      · have hsymm := dvd_add_mul_pow_symm_of_eq_pow_sub_one hn hkm hdvd
        have he3 : 3 ≤ 2 * t - 1 := by omega
        have hk'_le : 2 * (m - 1 - k) + 1 ≤ 2 * t - 3 := by omega
        have hpow_k' : q₁ ^ (2 * (m - 1 - k) + 1) ≤ q₁ ^ (2 * t - 3) :=
          Nat.pow_le_pow_right (by omega) hk'_le
        have hsum_lt : j * q₁ ^ (2 * (m - 1 - k) + 1) + x < n := by
          rcases eq_or_lt_of_le htm with htm_eq | htm_lt
          · rcases htm_eq.symm with rfl
            rw [Nat.sub_self, mul_zero, zero_add, pow_one] at hjI
            have hK_le : K ≤ q₁ - 2 := by omega
            have hj_le : j ≤ q₁ - 2 := by omega
            have hq_mul : q₁ * q₁ ^ (2 * m - 1) = q₁ ^ (2 * m) := by
              rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)]
            have hmul_le : (K + 1) * q₁ ^ (2 * m - 1) ≤ q₁ ^ (2 * m) - q₁ ^ (2 * m - 1) :=
              le_trans (Nat.mul_le_mul_right _ (by omega : K + 1 ≤ q₁ - 1))
                (by rw [Nat.sub_mul, one_mul, hq_mul] : (q₁ - 1) * q₁ ^ (2 * m - 1) = _).le
            have hx_le : x ≤ q₁ ^ (2 * m) - q₁ ^ (2 * m - 1) - 2 := by omega
            have h1 : j * q₁ ^ (2 * (m - 1 - k) + 1) ≤
                q₁ ^ (2 * m - 2) - 2 * q₁ ^ (2 * m - 3) :=
              le_trans (Nat.mul_le_mul hj_le hpow_k')
                (by rw [Nat.sub_mul, ← pow_succ', show 2 * m - 3 + 1 = 2 * m - 2 by omega] :
                  (q₁ - 2) * q₁ ^ (2 * m - 3) = _).le
            have h2_2m3 : 2 * q₁ ^ (2 * m - 3) ≤ q₁ ^ (2 * m - 2) :=
              two_mul_pow_le_pow hq1 (by omega)
            have hpos_2m3 : 1 ≤ q₁ ^ (2 * m - 3) := Nat.one_le_pow _ q₁ (by omega)
            rw [hn]; omega
          · have hmid := hδ_mid (by omega)
            have hle_2m1 : q₁ ^ (2 * t + 1) ≤ q₁ ^ (2 * m - 1) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            have hq2_le : q₁ ^ 2 ≤ q₁ ^ (2 * t + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            have hx_ub : x ≤ q₁ ^ (2 * m - 1) - q₁ ^ 2 := by omega
            have h1 : j * q₁ ^ (2 * (m - 1 - k) + 1) ≤
                q₁ ^ (2 * m - 2) - 2 * q₁ ^ (2 * t - 3) := by
              have ha := Nat.mul_le_mul (by omega : j ≤ q₁ ^ (2 * (m - t) + 1) - 2) hpow_k'
              rwa [Nat.sub_mul,
                pow_add_eq (by omega : (2 * (m - t) + 1) + (2 * t - 3) = 2 * m - 2)] at ha
            have hpos_e2 : 1 ≤ q₁ ^ (2 * t - 3) := Nat.one_le_pow _ q₁ (by omega)
            have hq2_le' : q₁ ^ 2 ≤ q₁ ^ (2 * m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
            rw [hn]; omega
        exact not_dvd_of_pos_lt (by omega) hsum_lt hsymm
  · have hKx2 : 2 ≤ K * q₁ ^ (2 * t - 1) := le_trans hqe_2 (Nat.le_mul_of_pos_left _ hK1)
    refine ⟨K * q₁ ^ (2 * t - 1) - 1, by omega, by omega, m - t, by omega, ⟨K, ?_⟩⟩
    have h1 : q₁ ^ (2 * (m - t) + 1) ≤ q₁ ^ (2 * m) * K :=
      le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.le_mul_of_pos_right _ hK1)
    have hK_le_prod : K ≤ q₁ ^ (2 * m) * K := Nat.le_mul_of_pos_left K hq2m_pos
    rw [hn, Nat.sub_mul, one_mul, mul_assoc, hprod, Nat.sub_mul, one_mul,
      mul_comm K (q₁ ^ (2 * m))]
    omega

private lemma modular_run_m_ge_three_case2 {q₁ m n δ : ℕ} [NeZero n] (hq1 : 2 ≤ q₁) (hm : 3 ≤ m)
    (hn : n = q₁ ^ (2 * m) - 1) (hδ1 : q₁ ^ 3 - q₁ ^ 2 ≤ δ) (hδ2 : δ ≤ q₁ ^ 3 - q₁ ^ 2 + 1) :
    IsConsecutiveRun q₁ m n δ (q₁ ^ (2 * m - 1) - q₁ ^ 2 + q₁) := by
  have hq_2 : q₁ ≤ q₁ ^ 2 := by nlinarith
  have hq3_pos : q₁ ^ 2 ≤ q₁ ^ 3 := by nlinarith
  have hq5_le : q₁ ^ 5 ≤ q₁ ^ (2 * m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hq2_2m1 : q₁ ^ 2 ≤ q₁ ^ (2 * m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hq2m1_0 : q₁ * q₁ ^ (2 * m - 1) = q₁ ^ (2 * m) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)]
  have hq2m3_2 : q₁ ^ 3 * q₁ ^ (2 * m - 3) = q₁ ^ (2 * m) := pow_add_eq (by omega)
  have hq2m3_1 : q₁ ^ 2 * q₁ ^ (2 * m - 3) = q₁ ^ (2 * m - 1) := pow_add_eq (by omega)
  have hq2m_pos : 1 ≤ q₁ ^ (2 * m) := Nat.one_le_pow (2 * m) q₁ (by omega)
  have h2_2m1 : 2 * q₁ ^ (2 * m - 1) ≤ q₁ ^ (2 * m) := two_mul_pow_le_pow hq1 (by omega)
  have hI_ge1 : 1 ≤ q₁ ^ (2 * m - 1) - q₁ ^ 2 + q₁ := by omega
  have hI_lt : q₁ ^ (2 * m - 1) - q₁ ^ 2 + q₁ < n := by
    have : q₁ + 4 < q₁ ^ 5 := by nlinarith
    rw [hn]; omega
  have hδ_le_n : δ ≤ n := by
    have : q₁ ^ 3 ≤ q₁ ^ (2 * m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [hn]; omega
  refine ⟨hI_ge1, hI_lt, ?_, ?_⟩
  · intro j hjI x hx1 hxδ k hkm hdvd
    by_cases hj0 : j = 0
    · subst hj0
      exact not_dvd_mul_pow_of_lt hq1 (by omega) hn hx1 (lt_of_lt_of_le hxδ hδ_le_n) hdvd
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      by_cases hkm1 : k = m - 1
      · rw [hkm1, show 2 * (m - 1) + 1 = 2 * m - 1 by omega] at hdvd
        let c := x / q₁
        let r := x % q₁
        have hx_eq : x = c * q₁ + r := (Nat.div_add_mod' x q₁).symm
        have hr_lt : r < q₁ := Nat.mod_lt x (by omega)
        have hc_le : c ≤ q₁ ^ 2 - q₁ :=
          (Nat.div_le_iff_le_mul (by omega)).mpr (by rw [sq_sub_self_mul_self]; omega)
        have hred := dvd_add_mul_pow_rem_of_eq_pow_sub_one hn (by omega : 1 + (2 * m - 1) = 2 * m)
          (by simpa only [pow_one] using hx_eq) hdvd
        have hlt_n : r * q₁ ^ (2 * m - 1) + j + c < n := by
          rw [hn]
          rcases lt_or_eq_of_le hc_le with hc_lt | hc_eq
          · have h1 : r * q₁ ^ (2 * m - 1) ≤ q₁ ^ (2 * m) - q₁ ^ (2 * m - 1) := by
              have ha : r * q₁ ^ (2 * m - 1) ≤ (q₁ - 1) * q₁ ^ (2 * m - 1) :=
                Nat.mul_le_mul_right _ (by omega)
              rwa [Nat.sub_mul, one_mul, hq2m1_0] at ha
            omega
          · have hr0 : r = 0 := by
              have : (q₁ ^ 2 - q₁) * q₁ + r = x := by rw [← hc_eq]; exact hx_eq.symm
              rw [sq_sub_self_mul_self] at this; omega
            rw [hr0, zero_mul, zero_add]; omega
        exact not_dvd_of_pos_lt (Nat.lt_of_lt_of_le hj1
          (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))) hlt_n hred
      · have hk_le : 2 * k + 1 ≤ 2 * m - 3 := by omega
        have h1 : x * q₁ ^ (2 * k + 1) ≤ q₁ ^ (2 * m) - q₁ ^ (2 * m - 1) := by
          have ha : x * q₁ ^ (2 * k + 1) ≤ (q₁ ^ 3 - q₁ ^ 2) * q₁ ^ (2 * m - 3) :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) hk_le)
          rwa [Nat.sub_mul, hq2m3_2, hq2m3_1] at ha
        have hsum_lt : x * q₁ ^ (2 * k + 1) + j < n := by
          have hq12 : q₁ + 2 ≤ q₁ ^ 2 := by nlinarith
          have : 2 ≤ q₁ ^ 2 - q₁ := by omega
          rw [hn]; omega
        exact not_dvd_of_pos_lt (by omega) hsum_lt hdvd
  · have hq32_4 : q₁ ^ 2 + 4 ≤ q₁ ^ 3 := by nlinarith
    refine ⟨q₁ ^ 3 - q₁ ^ 2 - 1, by omega, by omega, m - 1, by omega, ⟨q₁ ^ 2 - q₁, ?_⟩⟩
    rw [show 2 * (m - 1) + 1 = 2 * m - 1 by omega, hn]
    have hq3_2m1 : q₁ ^ 3 * q₁ ^ (2 * m - 1) = q₁ ^ (2 * m + 2) := pow_add_eq (by omega)
    have hq2_2m1' : q₁ ^ 2 * q₁ ^ (2 * m - 1) = q₁ ^ (2 * m + 1) := pow_add_eq (by omega)
    have hq2_2m : q₁ ^ 2 * q₁ ^ (2 * m) = q₁ ^ (2 * m + 2) := pow_add_eq (by omega)
    have hq1_2m : q₁ * q₁ ^ (2 * m) = q₁ ^ (2 * m + 1) := by rw [← pow_succ']
    have h2_pow : 2 * q₁ ^ (2 * m + 1) ≤ q₁ ^ (2 * m + 2) := two_mul_pow_le_pow hq1 le_rfl
    have hle_2m1 : q₁ ^ (2 * m - 1) ≤ q₁ ^ (2 * m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hle_2m : q₁ ^ 2 ≤ q₁ ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
    have hle_mul := Nat.le_mul_of_pos_right (q₁ ^ 2 - q₁) hq2m_pos
    rw [Nat.sub_mul, Nat.sub_mul, one_mul, hq3_2m1, hq2_2m1',
      mul_comm (q₁ ^ (2 * m) - 1), Nat.mul_sub_left_distrib, mul_one,
      Nat.sub_mul, hq2_2m, hq1_2m]
    omega

private lemma modular_run_m_two_case3 {q₁ n δ : ℕ} [NeZero n] (hq1 : 2 ≤ q₁)
    (hn : n = q₁ ^ (2 * 2) - 1) (hδ1 : q₁ ^ 3 - q₁ ^ 2 ≤ δ) (hδ2 : δ < q₁ ^ 3 - q₁ ^ 2 + q₁) :
    IsConsecutiveRun q₁ 2 n δ (q₁ ^ 3 - q₁ ^ 2 + q₁) := by
  have hq_2 : q₁ ≤ q₁ ^ 2 := by nlinarith
  have hq2_3 : q₁ ^ 2 ≤ q₁ ^ 3 := by nlinarith
  have hq_4 : q₁ ^ (2 * 2) = q₁ ^ 4 := by ring
  have hq3_4 : q₁ ^ 3 ≤ q₁ ^ 4 := by nlinarith
  have hq4_pos : 1 ≤ q₁ ^ 4 := Nat.one_le_pow 4 q₁ (by omega)
  have hI_ge1 : 1 ≤ q₁ ^ 3 - q₁ ^ 2 + q₁ := by nlinarith
  have hI_lt : q₁ ^ 3 - q₁ ^ 2 + q₁ < n := by
    have h1 : q₁ ^ 3 + q₁ + 1 < q₁ ^ 4 := by nlinarith
    rw [hn, hq_4]; omega
  have hδ_le_n : δ ≤ n := by rw [hn, hq_4]; omega
  refine ⟨hI_ge1, hI_lt, ?_, ?_⟩
  · intro j hjI x hx1 hxδ k hkm hdvd
    by_cases hj0 : j = 0
    · subst hj0
      exact not_dvd_mul_pow_of_lt hq1 (by omega) hn hx1 (lt_of_lt_of_le hxδ hδ_le_n) hdvd
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl
      · rw [mul_zero, zero_add, pow_one] at hdvd
        have hsum_lt : x * q₁ + j < n := by
          have hpos_q : 2 ≤ q₁ ^ 3 - q₁ ^ 2 + q₁ := by
            have : q₁ ^ 2 + 4 ≤ q₁ ^ 3 := by nlinarith
            omega
          rw [hn, hq_4]
          zify [hq_2, hq2_3, hq3_4, hq4_pos, hpos_q] at hxδ hδ2 hjI ⊢
          have hq1z : (2 : ℤ) ≤ q₁ := by exact_mod_cast hq1
          have hxq : (x : ℤ) * q₁ ≤ ((q₁ : ℤ) ^ 3 - q₁ ^ 2 + q₁ - 2) * q₁ :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          have hid : ((q₁ : ℤ) ^ 3 - q₁ ^ 2 + q₁ - 2) * q₁ + ((q₁ : ℤ) ^ 3 - q₁ ^ 2 + q₁ - 1) =
              (q₁ : ℤ) ^ 4 - q₁ - 1 := by ring
          linarith
        exact not_dvd_of_pos_lt (by omega) hsum_lt hdvd
      · rw [show 2 * 1 + 1 = 3 by rfl] at hdvd
        let c := x / q₁
        let r := x % q₁
        have hx_eq : x = c * q₁ + r := (Nat.div_add_mod' x q₁).symm
        have hr_lt : r < q₁ := Nat.mod_lt x (by omega)
        have hlt_mul : x < (q₁ ^ 2 - q₁ + 1) * q₁ := by
          rw [add_mul, one_mul, sq_sub_self_mul_self]; omega
        have hc_le : c ≤ q₁ ^ 2 - q₁ := div_le_of_lt_succ_mul (by omega) hlt_mul
        have hred := dvd_add_mul_pow_rem_of_eq_pow_sub_one hn (by omega : 1 + 3 = 2 * 2)
          (by simpa only [pow_one] using hx_eq) hdvd
        have hlt_n : r * q₁ ^ 3 + j + c < n := by
          rw [hn, hq_4]
          rcases lt_or_eq_of_le hc_le with hc_lt | hc_eq
          · have h1 : r * q₁ ^ 3 ≤ (q₁ - 1) * q₁ ^ 3 := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.sub_mul, one_mul, show q₁ * q₁ ^ 3 = q₁ ^ 4 by ring] at h1; omega
          · have hr_le : r ≤ q₁ - 2 := by
              have : (q₁ ^ 2 - q₁) * q₁ + r = x := by rw [← hc_eq]; exact hx_eq.symm
              rw [sq_sub_self_mul_self] at this; omega
            have h1 : r * q₁ ^ 3 ≤ q₁ ^ 4 - 2 * q₁ ^ 3 := by
              have ha : r * q₁ ^ 3 ≤ (q₁ - 2) * q₁ ^ 3 := Nat.mul_le_mul_right _ hr_le
              rwa [Nat.sub_mul, show q₁ * q₁ ^ 3 = q₁ ^ 4 by ring] at ha
            have h2_34 : 2 * q₁ ^ 3 ≤ q₁ ^ 4 := two_mul_pow_le_pow hq1 le_rfl
            omega
        exact not_dvd_of_pos_lt (Nat.lt_of_lt_of_le hj1
          (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))) hlt_n hred
  · have hq32_4 : q₁ ^ 2 + 4 ≤ q₁ ^ 3 := by nlinarith
    refine ⟨q₁ ^ 3 - q₁ ^ 2 - 1, by omega, by omega, 1, by omega, ⟨q₁ ^ 2 - q₁, ?_⟩⟩
    rw [show 2 * 1 + 1 = 3 by rfl, hn, hq_4]
    have h2_56 : 2 * q₁ ^ 5 ≤ q₁ ^ 6 := two_mul_pow_le_pow hq1 le_rfl
    have h3_5 : q₁ ^ 3 ≤ q₁ ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2_4 : q₁ ^ 2 ≤ q₁ ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have hle_mul := Nat.le_mul_of_pos_right (q₁ ^ 2 - q₁) hq4_pos
    rw [Nat.sub_mul, Nat.sub_mul, one_mul, show q₁ ^ 3 * q₁ ^ 3 = q₁ ^ 6 by ring,
      show q₁ ^ 2 * q₁ ^ 3 = q₁ ^ 5 by ring, mul_comm (q₁ ^ 4 - 1),
      Nat.mul_sub_left_distrib, mul_one, Nat.sub_mul,
      show q₁ ^ 2 * q₁ ^ 4 = q₁ ^ 6 by ring, show q₁ * q₁ ^ 4 = q₁ ^ 5 by ring]
    omega

private lemma modular_run_m_ge_three_case8 {q₁ m n b δ : ℕ} [NeZero n] (hq1 : 2 ≤ q₁)
    (hm : 3 ≤ m) (hn : n = q₁ ^ (2 * m) - 1) (hb1 : q₁ ^ 2 - q₁ ≤ b) (hb2 : b ≤ q₁ ^ 2 - 2)
    (hδ : δ = q₁ ^ (2 * m - 1) - b) :
    IsConsecutiveRun q₁ m n δ (q₁ ^ 3 - q₁ ^ 2 + 1) := by
  have hq4 : 4 ≤ q₁ ^ 2 := by nlinarith
  have hq_2 : q₁ ≤ q₁ ^ 2 := by nlinarith
  have hq2_3 : q₁ ^ 2 ≤ q₁ ^ 3 := by nlinarith
  have hq3_4 : q₁ ^ 3 ≤ q₁ ^ 4 := by nlinarith
  have hq4_16 : 16 ≤ q₁ ^ 4 := by nlinarith
  have hq3_pos : 1 ≤ q₁ ^ 3 := Nat.one_le_pow 3 q₁ (by omega)
  have hq2m_pos : 1 ≤ q₁ ^ (2 * m) := Nat.one_le_pow (2 * m) q₁ (by omega)
  have hq3_2m3 : q₁ ^ 3 ≤ q₁ ^ (2 * m - 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hq3_2m : q₁ ^ 3 ≤ q₁ ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
  have hq5_2m : q₁ ^ 5 ≤ q₁ ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
  have hq2_2m1 : q₁ ^ 2 ≤ q₁ ^ (2 * m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2_2m2 : 2 * q₁ ^ (2 * m - 2) ≤ q₁ ^ (2 * m - 1) := two_mul_pow_le_pow hq1 (by omega)
  have h2_2m1 : 2 * q₁ ^ (2 * m - 1) ≤ q₁ ^ (2 * m) := two_mul_pow_le_pow hq1 (by omega)
  have h2m2_le : q₁ ^ (2 * m - 2) ≤ q₁ ^ (2 * m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hI_ge1 : 1 ≤ q₁ ^ 3 - q₁ ^ 2 + 1 := by omega
  have hI_lt : q₁ ^ 3 - q₁ ^ 2 + 1 < n := by
    have hmul : q₁ ^ 3 * 4 ≤ q₁ ^ (2 * m) := by
      rw [← pow_add_eq (by omega : 3 + (2 * m - 3) = 2 * m)]
      exact Nat.mul_le_mul_left _ (le_trans (by nlinarith) hq3_2m3)
    have : 8 ≤ q₁ ^ 3 := by nlinarith
    rw [hn]; omega
  have hδ_le_n : δ ≤ n := by
    have : q₁ ^ (2 * m - 1) ≤ q₁ ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [hn]; omega
  refine ⟨hI_ge1, hI_lt, ?_, ?_⟩
  · intro j hjI x hx1 hxδ k hkm hdvd
    by_cases hj0 : j = 0
    · subst hj0
      exact not_dvd_mul_pow_of_lt hq1 (by omega) hn hx1 (lt_of_lt_of_le hxδ hδ_le_n) hdvd
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have hx_ub : x ≤ q₁ ^ (2 * m - 1) - (q₁ ^ 2 - q₁) - 1 := by omega
      rcases lt_trichotomy k 1 with hk0 | rfl | hk2
      · have hk_eq : k = 0 := by omega
        subst hk_eq
        rw [mul_zero, zero_add, pow_one] at hdvd
        have hsum_lt : x * q₁ + j < n := by
          have h1 : x * q₁ ≤ q₁ ^ (2 * m) - (q₁ ^ 3 - q₁ ^ 2) - q₁ := by
            have ha : x * q₁ ≤ (q₁ ^ (2 * m - 1) - (q₁ ^ 2 - q₁) - 1) * q₁ :=
              Nat.mul_le_mul_right q₁ hx_ub
            rwa [Nat.sub_mul, Nat.sub_mul, one_mul, ← pow_succ,
              Nat.sub_add_cancel (by omega : 1 ≤ 2 * m), sq_sub_self_mul_self] at ha
          rw [hn]; omega
        exact not_dvd_of_pos_lt (by omega) hsum_lt hdvd
      · rw [show 2 * 1 + 1 = 3 by rfl] at hdvd
        let c := x / q₁ ^ (2 * m - 3)
        let r := x % q₁ ^ (2 * m - 3)
        have h2m3_pos : 0 < q₁ ^ (2 * m - 3) := Nat.pow_pos (by omega)
        have hx_eq : x = c * q₁ ^ (2 * m - 3) + r := (Nat.div_add_mod' x (q₁ ^ (2 * m - 3))).symm
        have hr_lt : r < q₁ ^ (2 * m - 3) := Nat.mod_lt x h2m3_pos
        have hq2_2m3 : q₁ ^ 2 * q₁ ^ (2 * m - 3) = q₁ ^ (2 * m - 1) := pow_add_eq (by omega)
        have hc_le : c ≤ q₁ ^ 2 - 1 := div_le_of_lt_succ_mul h2m3_pos (by
          rw [Nat.sub_add_cancel (by omega : 1 ≤ q₁ ^ 2), hq2_2m3]; omega)
        have hred := dvd_add_mul_pow_rem_of_eq_pow_sub_one hn
          (by omega : (2 * m - 3) + 3 = 2 * m) hx_eq hdvd
        have hq3_2m3_eq : q₁ ^ (2 * m - 3) * q₁ ^ 3 = q₁ ^ (2 * m) := pow_add_eq (by omega)
        have hlt_n : r * q₁ ^ 3 + j + c < n := by
          rw [hn]
          rcases lt_or_eq_of_le hc_le with hc_lt | hc_eq
          · have h1 : r * q₁ ^ 3 ≤ q₁ ^ (2 * m) - q₁ ^ 3 := by
              have ha : r * q₁ ^ 3 ≤ (q₁ ^ (2 * m - 3) - 1) * q₁ ^ 3 :=
                Nat.mul_le_mul_right _ (by omega)
              rwa [Nat.sub_mul, one_mul, hq3_2m3_eq] at ha
            omega
          · have hmul_sub : (q₁ ^ 2 - 1) * q₁ ^ (2 * m - 3) =
                q₁ ^ (2 * m - 1) - q₁ ^ (2 * m - 3) := by rw [Nat.sub_mul, one_mul, hq2_2m3]
            have hr_le : r ≤ q₁ ^ (2 * m - 3) - (q₁ ^ 2 - q₁) - 1 := by
              have : q₁ ^ (2 * m - 1) - q₁ ^ (2 * m - 3) + r = x := by
                rw [← hmul_sub, ← hc_eq]; exact hx_eq.symm
              omega
            have h1 : r * q₁ ^ 3 ≤ q₁ ^ (2 * m) - (q₁ ^ 5 - q₁ ^ 4) - q₁ ^ 3 := by
              have ha : r * q₁ ^ 3 ≤ (q₁ ^ (2 * m - 3) - (q₁ ^ 2 - q₁) - 1) * q₁ ^ 3 :=
                Nat.mul_le_mul_right _ hr_le
              rwa [Nat.sub_mul, Nat.sub_mul, one_mul, hq3_2m3_eq, Nat.sub_mul,
                pow_add_eq (by omega : 2 + 3 = 5), ← pow_succ'] at ha
            have h2_q4_5 : 2 * q₁ ^ 4 ≤ q₁ ^ 5 := two_mul_pow_le_pow hq1 le_rfl
            have h16_sub : 1 ≤ q₁ ^ 5 - q₁ ^ 4 := by omega
            omega
        exact not_dvd_of_pos_lt (Nat.lt_of_lt_of_le hj1
          (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))) hlt_n hred
      · have hsymm := dvd_add_mul_pow_symm_of_eq_pow_sub_one hn hkm hdvd
        have hk'_le : 2 * (m - 1 - k) + 1 ≤ 2 * m - 5 := by omega
        have hsum_le : j * q₁ ^ (2 * (m - 1 - k) + 1) + x ≤
            (q₁ ^ 3 - q₁ ^ 2) * q₁ ^ (2 * m - 5) + (q₁ ^ (2 * m - 1) - (q₁ ^ 2 - q₁) - 1) :=
          Nat.add_le_add
            (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) hk'_le)) hx_ub
        have h2m3_2m2 : 2 * q₁ ^ (2 * m - 3) ≤ q₁ ^ (2 * m - 2) := two_mul_pow_le_pow hq1 (by omega)
        have hsum_lt : (q₁ ^ 3 - q₁ ^ 2) * q₁ ^ (2 * m - 5) +
            (q₁ ^ (2 * m - 1) - (q₁ ^ 2 - q₁) - 1) < n := by
          rw [Nat.sub_mul, pow_add_eq (by omega : 3 + (2 * m - 5) = 2 * m - 2),
            pow_add_eq (by omega : 2 + (2 * m - 5) = 2 * m - 3), hn]
          omega
        exact not_dvd_of_pos_lt (by omega) (lt_of_le_of_lt hsum_le hsum_lt) hsymm
  · have hmul3 : 3 ≤ (q₁ ^ 2 - 1) * q₁ ^ (2 * m - 3) :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ q₁ (by omega)))
    refine ⟨(q₁ ^ 2 - 1) * q₁ ^ (2 * m - 3) - 1, by omega, ?_, 1, by omega, ⟨q₁ ^ 2 - 1, ?_⟩⟩
    · have hmul : (q₁ ^ 2 - 1) * q₁ ^ (2 * m - 3) = q₁ ^ (2 * m - 1) - q₁ ^ (2 * m - 3) := by
        rw [Nat.sub_mul, one_mul, pow_add_eq (by omega : 2 + (2 * m - 3) = 2 * m - 1)]
      have hbq : b + 2 ≤ q₁ ^ (2 * m - 3) := by omega
      rw [hmul, hδ]; omega
    · rw [show 2 * 1 + 1 = 3 by rfl, hn]
      have hq3_2m3 : q₁ ^ (2 * m - 3) * q₁ ^ 3 = q₁ ^ (2 * m) := pow_add_eq (by omega)
      have hle_mul := Nat.le_mul_of_pos_left (q₁ ^ (2 * m)) (by omega : 1 ≤ q₁ ^ 2 - 1)
      rw [Nat.sub_mul, one_mul, mul_assoc, hq3_2m3, mul_comm (q₁ ^ (2 * m) - 1) (q₁ ^ 2 - 1),
        Nat.mul_sub_left_distrib, mul_one]
      omega

private lemma modular_run_shapeB_div {q₁ m n t δ : ℕ} [NeZero n] (hq1 : 2 ≤ q₁) (hm : 2 ≤ m)
    (hn : n = q₁ ^ (2 * m) - 1) (ht1 : 1 ≤ t) (htm : t ≤ m) (hδ_lo : q₁ ^ (2 * t - 1) ≤ δ)
    (hK_lt : δ / q₁ ^ (2 * t - 1) < q₁ ^ (2 * (m - t) + 1))
    (hδ_mid : t ≤ m - 1 → δ ≤ q₁ ^ (2 * t + 1) - q₁ ^ 2 + 1)
    (hK_top : t = m → δ / q₁ ^ (2 * t - 1) + 1 ≤ q₁) :
    IsConsecutiveRun q₁ m n δ (q₁ ^ (2 * (m - t) + 1) - δ / q₁ ^ (2 * t - 1)) :=
  have hpos : 0 < q₁ ^ (2 * t - 1) := Nat.pow_pos (by omega)
  modular_run_shapeB hq1 hm hn ht1 htm
    ((Nat.le_div_iff_mul_le hpos).mpr (by rw [one_mul]; exact hδ_lo))
    hK_lt (Nat.div_mul_le_self δ _) (le_succ_div_mul_sub_one hpos) hδ_mid hK_top

private lemma modular_run_m_ge_three_aux {q₁ m n δ : ℕ} [NeZero n] (hq1 : 2 ≤ q₁) (hm : 3 ≤ m)
    (hn : n = q₁ ^ (2 * m) - 1) (hδ_low : 2 ≤ δ) :
    ∀ k : ℕ, 1 ≤ k → k ≤ m - 1 → δ < q₁ ^ (2 * k + 1) - q₁ ^ 2 + 2 →
      IsConsecutiveRun q₁ m n δ (hermitianDualBchRunAux q₁ m δ k) := by
  intro k hk1
  induction k with
  | zero => omega
  | succ k ih =>
    intro hkm hδk
    rcases eq_or_lt_of_le hk1 with hkeq | hk_gt1
    · have hk0 : k = 0 := by omega
      subst hk0
      rw [hermitianDualBchRunAux]
      by_cases h1 : δ < q₁
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), show q₁ - δ + 1 = (q₁ - δ) + 1 by rfl]
        have hb1 : 1 ≤ q₁ - δ := by omega
        have hb_hi : q₁ - δ + 2 ≤ q₁ ^ 1 := by rw [pow_one]; omega
        exact modular_run_shapeA hq1 (by omega) hn (by omega : 1 + (2 * m - 1) = 2 * m)
          ⟨0, by ring⟩ hb1 hb_hi (by rw [pow_one]; omega)
          (fun _ ↦ ⟨fun _ ↦ by omega, fun h ↦ by omega⟩) (fun h ↦ by omega)
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
        by_cases h2 : δ < q₁ ^ 3 - q₁ ^ 2
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
          have hlt : δ / q₁ < q₁ ^ 2 - q₁ := by
            rw [Nat.div_lt_iff_lt_mul (by omega), sq_sub_self_mul_self]; exact h2
          have hq2_le : q₁ ^ 2 ≤ q₁ ^ (2 * (m - 1) + 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have hK : δ / q₁ ^ (2 * 1 - 1) < q₁ ^ (2 * (m - 1) + 1) := by rw [pow_one]; omega
          simpa only [show 2 * (m - 1) + 1 = 2 * m - 1 by omega,
              show 2 * 1 - 1 = 1 by rfl, pow_one] using
            modular_run_shapeB_div hq1 (by omega) hn (t := 1) le_rfl (by omega)
              (by rw [pow_one]; exact not_lt.mp h1) hK
              (fun _ ↦ by rw [show 2 * 1 + 1 = 3 by rfl]; omega) (fun h ↦ by omega)
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
          rw [show 2 * (0 + 1) + 1 = 3 by rfl] at hδk
          exact modular_run_m_ge_three_case2 hq1 hm hn (not_lt.mp h2) (by omega)
    · obtain ⟨u, hu⟩ : ∃ u, k + 1 = u + 2 := ⟨k - 1, by omega⟩
      have hq4 : 4 ≤ q₁ ^ 2 := by nlinarith
      rw [hu, hermitianDualBchRunAux, ← hu]
      by_cases hmid : q₁ ^ (2 * (k + 1) - 1) - q₁ ^ 2 + 2 ≤ δ
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmid h)]
        by_cases h3 : δ < q₁ ^ (2 * (k + 1) - 1)
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h3 h),
            show q₁ ^ (2 * (k + 1) - 1) - δ + 1 = (q₁ ^ (2 * (k + 1) - 1) - δ) + 1 by rfl]
          have hb1 : 1 ≤ q₁ ^ (2 * (k + 1) - 1) - δ := by omega
          have hq2_le : q₁ ^ 2 ≤ q₁ ^ (2 * (k + 1) - 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have hb_hi : q₁ ^ (2 * (k + 1) - 1) - δ + 2 ≤ q₁ ^ (2 * (k + 1) - 1) := by omega
          exact modular_run_shapeA hq1 (by omega) hn
            (by omega : (2 * (k + 1) - 1) + (2 * (m - (k + 1)) + 1) = 2 * m)
            ⟨k, by omega⟩ hb1 hb_hi (by omega)
            (fun _ ↦ ⟨fun h ↦ by omega, fun _ ↦ by omega⟩)
            (fun _ ↦ ⟨fun _ ↦ by omega, fun h ↦ by omega⟩)
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h3)]
          have hpow_pos : 0 < q₁ ^ (2 * (k + 1) - 1) := Nat.pow_pos (by omega)
          have hlt_q2 : δ / q₁ ^ (2 * (k + 1) - 1) < q₁ ^ 2 := by
            rw [Nat.div_lt_iff_lt_mul hpow_pos,
              pow_add_eq (by omega : 2 + (2 * (k + 1) - 1) = 2 * (k + 1) + 1)]
            have hq2 : q₁ ^ 2 ≤ q₁ ^ (2 * (k + 1) + 1) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have hq2' : q₁ ^ 2 ≤ q₁ ^ (2 * (m - (k + 1)) + 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          exact modular_run_shapeB_div hq1 (by omega) hn (t := k + 1) (by omega) (by omega)
            (not_lt.mp h3) (by omega) (fun _ ↦ by omega) (fun h ↦ by omega)
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmid), show u + 1 = k by omega]
        have h2k : 2 * k + 1 = 2 * (k + 1) - 1 := by omega
        exact ih (by omega) (by omega) (by rw [h2k]; exact not_le.mp hmid)

private lemma modular_run_hermitianDualBchRun {q₁ m n δ : ℕ} [NeZero n] (hq1 : 2 ≤ q₁)
    (hm : 2 ≤ m) (hn : n = q₁ ^ (2 * m) - 1) (hδ_low : 2 ≤ δ) (hδ_high : δ ≤ n) :
    IsConsecutiveRun q₁ m n δ (hermitianDualBchRun q₁ m δ) := by
  by_cases hm2 : m = 2
  · subst hm2
    rw [hermitianDualBchRun_m_two_def]
    by_cases h1 : δ < q₁
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), show q₁ - δ + 1 = (q₁ - δ) + 1 by rfl]
      have hb1 : 1 ≤ q₁ - δ := by omega
      have hb_hi : q₁ - δ + 2 ≤ q₁ ^ 1 := by rw [pow_one]; omega
      exact modular_run_shapeA hq1 le_rfl hn (by omega : 1 + 3 = 2 * 2) ⟨0, by ring⟩
        hb1 hb_hi (by rw [pow_one]; omega)
        (fun _ ↦ ⟨fun _ ↦ by omega, fun h ↦ by omega⟩) (fun h ↦ by omega)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
      by_cases h2 : δ < q₁ ^ 3 - q₁ ^ 2
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
        have hlt : δ / q₁ < q₁ ^ 2 - q₁ := by
          rw [Nat.div_lt_iff_lt_mul (by omega), sq_sub_self_mul_self]; exact h2
        have hq2_3 : q₁ ^ 2 ≤ q₁ ^ 3 := by nlinarith
        have hK : δ / q₁ ^ (2 * 1 - 1) < q₁ ^ (2 * (2 - 1) + 1) := by
          rw [pow_one, show 2 * (2 - 1) + 1 = 3 by rfl]; omega
        simpa only [show 2 * (2 - 1) + 1 = 3 by rfl, show 2 * 1 - 1 = 1 by rfl, pow_one] using
          modular_run_shapeB_div hq1 le_rfl hn (t := 1) le_rfl (by omega)
            (by rw [pow_one]; exact not_lt.mp h1) hK
            (fun _ ↦ by rw [show 2 * 1 + 1 = 3 by rfl]; omega) (fun h ↦ by omega)
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
        by_cases h3 : δ < q₁ ^ 3 - q₁ ^ 2 + q₁
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h3 h)]
          exact modular_run_m_two_case3 hq1 hn (not_lt.mp h2) h3
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h3)]
          by_cases h4 : δ < q₁ ^ 3
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h4 h),
              show q₁ ^ 3 - δ + 1 = (q₁ ^ 3 - δ) + 1 by rfl]
            have hb1 : 1 ≤ q₁ ^ 3 - δ := by omega
            have hq2_3 : q₁ ^ 2 ≤ q₁ ^ 3 := by nlinarith
            have hq_2 : q₁ ≤ q₁ ^ 2 := by nlinarith
            have hb_hi : q₁ ^ 3 - δ + 2 ≤ q₁ ^ 3 := by omega
            have hb_le : q₁ ^ 3 - δ ≤ q₁ ^ 2 - q₁ := by omega
            simpa only [pow_one] using
              modular_run_shapeA hq1 le_rfl hn (by omega : 3 + 1 = 2 * 2) ⟨1, by ring⟩
                hb1 hb_hi (by omega) (fun h ↦ by omega)
                (fun _ ↦ ⟨fun h ↦ by omega, fun _ ↦ by
                  rcases lt_or_eq_of_le hb_le with hlt | heq
                  · exact Or.inl (by omega)
                  · exact Or.inr ⟨rfl, heq⟩⟩)
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h4)]
            have hq3_pos : 0 < q₁ ^ 3 := Nat.pow_pos (by omega)
            have hlt : δ / q₁ ^ 3 < q₁ := by
              rw [Nat.div_lt_iff_lt_mul hq3_pos, show q₁ * q₁ ^ 3 = q₁ ^ (2 * 2) by ring]; omega
            have hK : δ / q₁ ^ (2 * 2 - 1) < q₁ ^ (2 * (2 - 2) + 1) := by
              simpa only [show 2 * (2 - 2) + 1 = 1 by rfl, pow_one] using hlt
            simpa only [show 2 * (2 - 2) + 1 = 1 by rfl, pow_one] using
              modular_run_shapeB_div hq1 le_rfl hn (t := 2) (by omega) le_rfl
                (not_lt.mp h4) hK (fun h ↦ by omega)
                (fun _ ↦ by rw [show 2 * 2 - 1 = 3 by rfl]; omega)
  · have hm3 : 3 ≤ m := by omega
    rw [hermitianDualBchRun, ite_eq_right_iff.mpr (fun h ↦ absurd h hm2)]
    by_cases htop1 : q₁ ^ (2 * m - 1) ≤ δ
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd htop1 h)]
      have hpow_pos : 0 < q₁ ^ (2 * m - 1) := Nat.pow_pos (by omega)
      have hq2m_eq : q₁ * q₁ ^ (2 * m - 1) = q₁ ^ (2 * m) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)]
      have hlt : δ / q₁ ^ (2 * m - 1) < q₁ := by
        rw [Nat.div_lt_iff_lt_mul hpow_pos, hq2m_eq]; omega
      have hK : δ / q₁ ^ (2 * m - 1) < q₁ ^ (2 * (m - m) + 1) := by
        simpa only [Nat.sub_self, mul_zero, zero_add, pow_one] using hlt
      simpa only [Nat.sub_self, mul_zero, zero_add, pow_one] using
        modular_run_shapeB_div hq1 hm hn (t := m) (by omega) le_rfl htop1 hK
          (fun h ↦ by omega) (fun _ ↦ by omega)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h htop1)]
      by_cases htop2 : q₁ ^ (2 * m - 1) - q₁ ^ 2 + q₁ + 1 ≤ δ
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd htop2 h),
          show q₁ ^ (2 * m - 1) - δ + 1 = (q₁ ^ (2 * m - 1) - δ) + 1 by rfl]
        have hb1 : 1 ≤ q₁ ^ (2 * m - 1) - δ := by omega
        have hq2_le : q₁ ^ 2 ≤ q₁ ^ (2 * m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hq_2 : q₁ + 2 ≤ q₁ ^ 2 := by nlinarith
        have hb_hi : q₁ ^ (2 * m - 1) - δ + 2 ≤ q₁ ^ (2 * m - 1) := by omega
        have hb_le : q₁ ^ (2 * m - 1) - δ ≤ q₁ ^ 2 - q₁ - 1 := by omega
        simpa only [pow_one] using
          modular_run_shapeA hq1 hm hn (by omega : (2 * m - 1) + 1 = 2 * m)
            ⟨m - 1, by omega⟩ hb1 hb_hi (by omega) (fun h ↦ by omega)
            (fun _ ↦ ⟨fun h ↦ by omega, fun _ ↦ Or.inl hb_le⟩)
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h htop2)]
        by_cases htop3 : q₁ ^ (2 * m - 1) - q₁ ^ 2 + 2 ≤ δ
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd htop3 h)]
          have hq2_le : q₁ ^ 2 ≤ q₁ ^ (2 * m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have hq_2 : q₁ + 2 ≤ q₁ ^ 2 := by nlinarith
          have hb1 : q₁ ^ 2 - q₁ ≤ q₁ ^ (2 * m - 1) - δ := by omega
          have hb2 : q₁ ^ (2 * m - 1) - δ ≤ q₁ ^ 2 - 2 := by omega
          exact modular_run_m_ge_three_case8 hq1 hm3 hn hb1 hb2 (by omega)
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h htop3)]
          exact modular_run_m_ge_three_aux hq1 hm3 hn hδ_low (m - 1) (by omega) le_rfl
            (by rw [show 2 * (m - 1) + 1 = 2 * m - 1 by omega]; exact not_le.mp htop3)

end ModularCore

/-! ### 4. Main Consecutive-Zero Theorem, BCH Bound, and Sharpness Witness -/

section MainTheorems

/-- Whenever `2 ≤ q₁`, `2 ≤ m`, and `2 ≤ δ ≤ q₁ ^ (2 * m) - 1`, the consecutive zero run
`hermitianDualBchRun q₁ m δ` is at least `1`. -/
theorem one_le_hermitianDualBchRun {q₁ m δ : ℕ} (hq1 : 2 ≤ q₁) (hm : 2 ≤ m)
    (hδ_low : 2 ≤ δ) (hδ_high : δ ≤ q₁ ^ (2 * m) - 1) :
    1 ≤ hermitianDualBchRun q₁ m δ := by
  have h1sq : 4 ≤ q₁ ^ 2 := by nlinarith
  have h1 : 4 ≤ q₁ ^ 4 := by nlinarith
  have h4 : q₁ ^ 4 ≤ q₁ ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
  have : NeZero (q₁ ^ (2 * m) - 1) := ⟨by omega⟩
  exact (modular_run_hermitianDualBchRun hq1 hm rfl hδ_low hδ_high).1

/-- **Fan–Li–Ding consecutive zero run theorem for Hermitian dual BCH codes**:
for a finite field `F` of cardinality `q₁ ^ 2`, block length `n = q₁ ^ (2 * m) - 1` (`m ≥ 2`),
primitive `n`-th root of unity `β : E`, and `2 ≤ δ ≤ n`, the defining set of
`Submodule.hermitianDual q₁ hq (bchCode F n β δ 1)` contains every residue
`0, 1, ..., hermitianDualBchRun q₁ m δ - 1` modulo `n` and excludes
`(hermitianDualBchRun q₁ m δ : ZMod n)`. -/
theorem definingSet_hermitianDual_bchCode_one_consecutive {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {q₁ : ℕ} (hq : Nat.card F = q₁ ^ 2) {n m δ : ℕ} [NeZero n]
    (hn : n = q₁ ^ (2 * m) - 1) (hm : 2 ≤ m) {β : E} (hβ : IsPrimitiveRoot β n)
    (hδ_low : 2 ≤ δ) (hδ_high : δ ≤ n) :
    (∀ j < hermitianDualBchRun q₁ m δ,
        (j : ZMod n) ∈ definingSet β (Submodule.hermitianDual q₁ hq (bchCode F n β δ 1))) ∧
      ((hermitianDualBchRun q₁ m δ : ZMod n) ∉
        definingSet β (Submodule.hermitianDual q₁ hq (bchCode F n β δ 1))) := by
  have hq1 : 2 ≤ q₁ := FiniteField.one_lt_of_natCard_eq_sq hq
  obtain ⟨_, hI_lt, hmem, hnon⟩ := modular_run_hermitianDualBchRun hq1 hm hn hδ_low hδ_high
  refine ⟨fun j hj ↦ ?_, fun hbad ↦ ?_⟩
  · rw [mem_definingSet_hermitianDual_bchCode_one_iff hq hn hβ]
    intro x hx1 hxδ k hkm
    rw [ZMod.val_natCast_of_lt (lt_trans hj hI_lt)]
    exact hmem j hj x hx1 hxδ k hkm
  · rw [mem_definingSet_hermitianDual_bchCode_one_iff hq hn hβ, ZMod.val_natCast_of_lt hI_lt]
      at hbad
    obtain ⟨x, hx1, hxδ, k, hkm, hdvd⟩ := hnon
    exact hbad x hx1 hxδ k hkm hdvd

/-- **BCH lower bound on the minimum distance of the Hermitian dual BCH code**:
under the hypotheses of `definingSet_hermitianDual_bchCode_one_consecutive`, the minimum Hamming
distance of `Submodule.hermitianDual q₁ hq (bchCode F n β δ 1)` is at least
`hermitianDualBchRun q₁ m δ + 1`. -/
theorem bch_bound_hermitianDual_bchCode_of_run {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Algebra F E] {q₁ : ℕ} (hq : Nat.card F = q₁ ^ 2) {n m δ : ℕ}
    [NeZero n] (hn : n = q₁ ^ (2 * m) - 1) (hm : 2 ≤ m) {β : E} (hβ : IsPrimitiveRoot β n)
    (hδ_low : 2 ≤ δ) (hδ_high : δ ≤ n) :
    hermitianDualBchRun q₁ m δ + 1 ≤
      (Submodule.hermitianDual q₁ hq (bchCode F n β δ 1) : Set (Fin n → F)).hammingMinDist := by
  have hne : Submodule.hermitianDual q₁ hq (bchCode F n β δ 1) ≠ ⊥ :=
    hermitianDual_bchCode_ne_bot_of_two_le F hq hβ hδ_low 1
  refine bch_bound_of_definingSet hβ hne 0 fun k hk ↦ ?_
  have hk_lt : k < hermitianDualBchRun q₁ m δ := by omega
  have hcast : ((0 + (k : ℕ) : ℤ) : ZMod n) = (k : ZMod n) := by simp
  rw [hcast]
  exact (definingSet_hermitianDual_bchCode_one_consecutive hq hn hm hβ hδ_low hδ_high).1 k hk_lt

/-- Exact value `hermitianDualBchRun 2 2 7 = 3` (whereas the unguarded `t = 1` formula at
`s = 3` yields `2 ^ 3 - 3 = 5`). -/
theorem hermitianDualBchRun_two_two_seven : hermitianDualBchRun 2 2 7 = 3 := by
  have h := hermitianDualBchRun_m_two_case2 (q₁ := 2) (b := 1) (δ := 7) (by decide)
    (by decide) (by decide) (by decide)
  simpa using h

/-- **Sharpness witness at `q₁ = 2, m = 2, δ = 7` (`n = 15`)**: over any field `F` of
cardinality `4` (such as `GaloisField 2 2`) with a primitive `15`-th root of unity `β : E`, the
defining set of `Submodule.hermitianDual 2 hq (bchCode F 15 β 7 1)` contains `{0, 1, 2}`, omits
`3`, and yields BCH minimum-distance lower bound `4`. -/
theorem hermitianDual_bchCode_fifteen_seven_witness {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Algebra F E] (hq : Nat.card F = 2 ^ 2) {β : E}
    (hβ : IsPrimitiveRoot β 15) :
    hermitianDualBchRun 2 2 7 = 3 ∧
      (∀ j : ℕ, j < 3 → (j : ZMod 15) ∈
        definingSet β (Submodule.hermitianDual 2 hq (bchCode F 15 β 7 1))) ∧
      (3 : ZMod 15) ∉ definingSet β (Submodule.hermitianDual 2 hq (bchCode F 15 β 7 1)) ∧
      4 ≤ (Submodule.hermitianDual 2 hq (bchCode F 15 β 7 1) :
        Set (Fin 15 → F)).hammingMinDist := by
  have hrun : hermitianDualBchRun 2 2 7 = 3 := hermitianDualBchRun_two_two_seven
  have hcon := definingSet_hermitianDual_bchCode_one_consecutive hq (n := 15) (m := 2) (δ := 7)
    (by decide) (by decide) hβ (by decide) (by decide)
  have hbd := bch_bound_hermitianDual_bchCode_of_run hq (n := 15) (m := 2) (δ := 7)
    (by decide) (by decide) hβ (by decide) (by decide)
  rw [hrun] at hcon hbd
  exact ⟨hrun, hcon.1, hcon.2, hbd⟩

end MainTheorems

end Coding
