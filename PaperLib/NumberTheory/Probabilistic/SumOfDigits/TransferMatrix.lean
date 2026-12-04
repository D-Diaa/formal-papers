module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.List.Destutter
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Digits.Defs

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Block Decomposition, Transfer Matrices, and Cauchy Remainder Bounds

## Main definitions

* `PaperLib.Nat.sumOfDigitsBlockNat`: natural number encoded by alternating `(a, b)` binary
  one-zero block lengths.
* `PaperLib.Nat.sumOfDigitsBlockMatrix`, `PaperLib.Nat.sumOfDigitsBlockVec`: $2 \times 2$
  block transfer matrices and iterated transfer vectors for the binary characteristic-function
  recurrence.
* `PaperLib.Nat.sumOfDigitsProjectiveRatio`, `PaperLib.Nat.sumOfDigitsBlockLogSum`: projective
  ratio contraction and holomorphic logarithm branch for the transfer-matrix product.

## Main results

* `PaperLib.Nat.exists_sumOfDigitsBlockNat`,
  `PaperLib.Nat.binaryOneBlockCount_le_of_variance_recurrence`: block decomposition of positive
  integers and linear lower bound on solutions of the binary variance recurrence.
* `PaperLib.Nat.sumOfDigitsBlockVec_eq_pair`: matrix-vector factorization of solutions to the
  binary characteristic-function recurrence.
* `PaperLib.Nat.differentiableOn_sumOfDigitsBlockLogSum`,
  `PaperLib.Nat.norm_sumOfDigitsBlockLogSum_le`, `PaperLib.Nat.sumOfDigitsBlockLogSum_zero`,
  `PaperLib.Nat.exp_sumOfDigitsBlockLogSum_eq`: holomorphicity, uniform linear norm bound,
  normalization at `0`, and exponential identity on the closed disk of radius `1 / 4000`.
* `PaperLib.Complex.norm_sub_quadratic_le_of_differentiableOn_closedBall`: quantitative Cauchy
  cubic Taylor remainder bound on a closed complex disk.

## References

* L. Spiegelhofer and M. Wallner, *The binary digits of $n + t$*, Ann. Sc. Norm. Super. Pisa
  Cl. Sci. (5) 24 (2023), 1–31, DOI: 10.2422/2036-2145.202009_001.
* Y. Hosten, É. Janvresse, and T. de la Rue, *A central limit theorem for the variation of the
  sum of digits*, Ann. Inst. H. Poincaré Probab. Statist. 60 (2024), no. 2, 1125–1149,
  DOI: 10.1214/22-AIHP1334.

All proofs use standard Lean axioms only.
-/

public section

open Nat
open scoped Topology NNReal

namespace PaperLib.Nat

/-! ### Section 1: Binary One-Zero Block Decomposition and Variance Lower Bound -/

/-- The natural number encoded by a list of `(a, b)` binary block lengths: each step shifts left by
`b` zeros and appends `a` ones in least-significant-bit order. -/
def sumOfDigitsBlockNat : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a, b) :: bs => 2 ^ a * (2 ^ b * sumOfDigitsBlockNat bs) + (2 ^ a - 1)

@[simp]
lemma sumOfDigitsBlockNat_nil : sumOfDigitsBlockNat [] = 0 := by
  unfold sumOfDigitsBlockNat; rfl

@[simp]
lemma sumOfDigitsBlockNat_cons (a b : ℕ) (bs : List (ℕ × ℕ)) :
    sumOfDigitsBlockNat ((a, b) :: bs) =
      2 ^ a * (2 ^ b * sumOfDigitsBlockNat bs) + (2 ^ a - 1) := by
  conv_lhs => unfold sumOfDigitsBlockNat

private lemma exists_two_pow_mul_odd : ∀ {n : ℕ}, 0 < n → ∃ r u, Odd u ∧ n = 2 ^ r * u := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hodd
    · rcases ih k (by omega) (by omega) with ⟨r, u, hu, hku⟩
      refine ⟨r + 1, u, hu, ?_⟩
      calc k + k = 2 * k := by ring
        _ = 2 * (2 ^ r * u) := by rw [hku]
        _ = 2 ^ (r + 1) * u := by ring
    · exact ⟨0, n, hodd, by simp⟩

private lemma digits_two_pow_mul_add_pow_sub_one (a m : ℕ) :
    Nat.digits 2 (2 ^ a * m + (2 ^ a - 1)) = List.replicate a 1 ++ Nat.digits 2 m := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hpow : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have hpow2 : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
    have hstep : 2 ^ (a + 1) * m + (2 ^ (a + 1) - 1) =
        1 + 2 * (2 ^ a * m + (2 ^ a - 1)) := by
      rw [hpow2]; have : 2 * 2 ^ a * m = 2 * (2 ^ a * m) := by ring
      omega
    rw [hstep, Nat.digits_add 2 (by norm_num) 1 _ (by norm_num) (Or.inl one_ne_zero)]
    simp [List.replicate_succ, ih]

private lemma destutter'_ne_replicate_append {α : Type*} [DecidableEq α]
    (x : α) (n : ℕ) (l : List α) :
    (List.replicate n x ++ l).destutter' (· ≠ ·) x = l.destutter' (· ≠ ·) x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

private lemma destutter_ne_replicate_zero_append_one (r : ℕ) (l : List ℕ) :
    ((List.replicate r 0 ++ (1 :: l)).destutter (· ≠ ·)).count 1 =
      ((1 :: l).destutter (· ≠ ·)).count 1 := by
  cases r with
  | zero => rfl
  | succ r =>
    simp only [List.replicate_succ, List.cons_append, List.destutter_cons',
      destutter'_ne_replicate_append, List.destutter'_cons, ne_eq, zero_ne_one,
      not_false_eq_true, ↓reduceIte, List.count_cons, beq_iff_eq, add_zero]

private lemma destutter_ne_replicate_one_zero_append_one {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (l : List ℕ) :
    ((List.replicate a 1 ++ List.replicate b 0 ++ (1 :: l)).destutter (· ≠ ·)).count 1 =
      1 + ((1 :: l).destutter (· ≠ ·)).count 1 := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  simp only [List.replicate_succ, List.cons_append, List.append_assoc, List.destutter_cons',
    destutter'_ne_replicate_append, List.destutter'_cons, ne_eq, one_ne_zero, zero_ne_one,
    not_false_eq_true, ↓reduceIte, List.count_cons, beq_self_eq_true, beq_iff_eq, add_zero]
  omega

private lemma digits_two_of_odd {u : ℕ} (hu : Odd u) : ∃ l, Nat.digits 2 u = 1 :: l := by
  rcases hu with ⟨k, rfl⟩
  refine ⟨Nat.digits 2 k, ?_⟩
  rw [show 2 * k + 1 = 1 + 2 * k by omega,
    Nat.digits_add 2 (by norm_num) 1 k (by norm_num) (Or.inl one_ne_zero)]

private lemma exists_sumOfDigitsBlockNat_odd :
    ∀ {u : ℕ}, Odd u →
      ∃ bs : List (ℕ × ℕ),
        (∀ p ∈ bs, 1 ≤ p.1 ∧ 1 ≤ p.2) ∧
        bs.length = ((Nat.digits 2 u).destutter (· ≠ ·)).count 1 ∧
        u = sumOfDigitsBlockNat bs := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro hu
    rcases exists_two_pow_mul_odd (Nat.succ_pos u) with ⟨a, q, hqodd, huq⟩
    have ha : 1 ≤ a := by
      by_contra h
      have ha0 : a = 0 := by omega
      subst ha0; simp only [pow_zero, one_mul] at huq
      rcases hu with ⟨k, rfl⟩; rcases hqodd with ⟨m, rfl⟩; omega
    rcases hqodd with ⟨w, rfl⟩
    by_cases hw : w = 0
    · subst hw
      have hu_eq : u = 2 ^ a - 1 := by omega
      refine ⟨[(a, 1)], ?_, ?_, by simp [hu_eq]⟩
      · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact ⟨ha, le_rfl⟩
      · obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
        have hdig : Nat.digits 2 u = List.replicate (a' + 1) 1 := by
          simpa [hu_eq] using digits_two_pow_mul_add_pow_sub_one (a' + 1) 0
        rw [hdig, List.replicate_succ, List.destutter_cons',
          ← List.append_nil (List.replicate a' 1), destutter'_ne_replicate_append]
        simp
    · rcases exists_two_pow_mul_odd (by omega : 0 < 2 * w) with ⟨b, u', hu'odd, hbu'⟩
      have hb : 1 ≤ b := by
        by_contra h
        have hb0 : b = 0 := by omega
        subst hb0; simp only [pow_zero, one_mul] at hbu'
        rcases hu'odd with ⟨m, rfl⟩; omega
      have hu'_pos : 0 < u' := by rcases hu'odd with ⟨m, rfl⟩; omega
      have hu_eq : u = 2 ^ a * (2 ^ b * u') + (2 ^ a - 1) := by
        have hpow : 1 ≤ 2 ^ a := Nat.one_le_two_pow
        have : u + 1 = 2 ^ a * (2 ^ b * u') + 2 ^ a := by
          calc u + 1 = 2 ^ a * (2 * w + 1) := huq
            _ = 2 ^ a * (2 * w) + 2 ^ a := by ring
            _ = 2 ^ a * (2 ^ b * u') + 2 ^ a := by rw [hbu']
        omega
      have hu'_lt : u' < u := by
        have h2a : 2 ≤ 2 ^ a := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
        have h2b : 2 ≤ 2 ^ b := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
        have hmul : 4 * u' ≤ 2 ^ a * (2 ^ b * u') := by
          calc 4 * u' = 2 * (2 * u') := by ring
            _ ≤ 2 ^ a * (2 ^ b * u') := Nat.mul_le_mul h2a (Nat.mul_le_mul_right u' h2b)
        omega
      rcases ih u' hu'_lt hu'odd with ⟨bs', hbs', hlen', hu'bs⟩
      refine ⟨(a, b) :: bs', ?_, ?_, by simp [hu_eq, hu'bs]⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨ha, hb⟩
        · exact hbs' p hp'
      · rcases digits_two_of_odd hu'odd with ⟨l', hl'⟩
        have hdig : Nat.digits 2 u =
            List.replicate a 1 ++ List.replicate b 0 ++ (1 :: l') := by
          rw [hu_eq, digits_two_pow_mul_add_pow_sub_one,
            Nat.digits_base_pow_mul (by norm_num) hu'_pos, hl', List.append_assoc]
        rw [hdig, destutter_ne_replicate_one_zero_append_one ha hb, ← hl', ← hlen']
        simp [Nat.add_comm]

/-- Every positive integer `t` decomposes after stripping `r₀` trailing binary zeros into a list
`bs` of positive `(a, b)` one-zero block lengths whose length equals the number of binary
one-blocks in `t`. -/
theorem exists_sumOfDigitsBlockNat {t : ℕ} (ht : 0 < t) :
    ∃ (r₀ : ℕ) (bs : List (ℕ × ℕ)),
      (∀ p ∈ bs, 1 ≤ p.1 ∧ 1 ≤ p.2) ∧
      bs.length = ((Nat.digits 2 t).destutter (· ≠ ·)).count 1 ∧
      t = 2 ^ r₀ * sumOfDigitsBlockNat bs := by
  rcases exists_two_pow_mul_odd ht with ⟨r₀, u, huodd, htu⟩
  rcases exists_sumOfDigitsBlockNat_odd huodd with ⟨bs, hbs, hlen, hubs⟩
  have hu_pos : 0 < u := by rcases huodd with ⟨m, rfl⟩; omega
  refine ⟨r₀, bs, hbs, ?_, by rw [htu, hubs]⟩
  rcases digits_two_of_odd huodd with ⟨l, hl⟩
  have hdig : Nat.digits 2 t = List.replicate r₀ 0 ++ (1 :: l) := by
    rw [htu, Nat.digits_base_pow_mul (by norm_num) hu_pos, hl]
  rw [hdig, destutter_ne_replicate_zero_append_one, ← hl, hlen]

private lemma variance_two_pow_mul {V : ℕ → ℝ} (heven : ∀ t, V (2 * t) = V t) (k u : ℕ) :
    V (2 ^ k * u) = V u := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, heven, ih]

private lemma variance_two_pow_mul_add_one {V : ℕ → ℝ}
    (heven : ∀ t, V (2 * t) = V t)
    (hodd : ∀ t, V (2 * t + 1) = (V t + V (t + 1)) / 2 + 1) (k u : ℕ) :
    V (2 ^ k * u + 1) =
      (1 - (2 : ℝ)⁻¹ ^ k) * V u + (2 : ℝ)⁻¹ ^ k * V (u + 1) +
        2 * (1 - (2 : ℝ)⁻¹ ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 ^ (k + 1) * u + 1 = 2 * (2 ^ k * u) + 1 by ring, hodd,
      variance_two_pow_mul heven, ih]
    ring

private lemma variance_two_pow_mul_add_pow_sub_one {V : ℕ → ℝ}
    (heven : ∀ t, V (2 * t) = V t)
    (hodd : ∀ t, V (2 * t + 1) = (V t + V (t + 1)) / 2 + 1) (a v : ℕ) :
    V (2 ^ a * v + (2 ^ a - 1)) =
      (2 : ℝ)⁻¹ ^ a * V v + (1 - (2 : ℝ)⁻¹ ^ a) * V (v + 1) +
        2 * (1 - (2 : ℝ)⁻¹ ^ a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hpow : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have hpow2 : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
    have hstep : 2 ^ (a + 1) * v + (2 ^ (a + 1) - 1) =
        2 * (2 ^ a * v + (2 ^ a - 1)) + 1 := by
      rw [hpow2]
      have : 2 * 2 ^ a * v = 2 * (2 ^ a * v) := by ring
      omega
    have hsucc : 2 ^ a * v + (2 ^ a - 1) + 1 = 2 ^ a * (v + 1) := by
      have : 2 ^ a * (v + 1) = 2 ^ a * v + 2 ^ a := by ring
      omega
    rw [hstep, hodd, hsucc, variance_two_pow_mul heven, ih]
    ring

private lemma length_le_min_variance_block {V : ℕ → ℝ}
    (h0 : V 0 = 0) (h1 : V 1 = 2)
    (heven : ∀ t, V (2 * t) = V t)
    (hodd : ∀ t, V (2 * t + 1) = (V t + V (t + 1)) / 2 + 1) :
    ∀ bs : List (ℕ × ℕ), (∀ p ∈ bs, 1 ≤ p.1 ∧ 1 ≤ p.2) →
      (bs.length : ℝ) ≤ min (V (sumOfDigitsBlockNat bs)) (V (sumOfDigitsBlockNat bs + 1)) := by
  intro bs
  induction bs with
  | nil => intro _; simp [h0, h1]
  | cons p bs ih =>
    rcases p with ⟨a, b⟩
    intro hbs
    have hab := hbs (a, b) (List.mem_cons_self ..)
    have hih := ih (fun q hq => hbs q (List.mem_cons_of_mem _ hq))
    set u := sumOfDigitsBlockNat bs
    set m := min (V u) (V (u + 1))
    have hmu : m ≤ V u := min_le_left _ _
    have hmu1 : m ≤ V (u + 1) := min_le_right _ _
    have ha_pow : (2 : ℝ)⁻¹ ^ a ≤ 1 / 2 := by
      calc (2 : ℝ)⁻¹ ^ a ≤ (2 : ℝ)⁻¹ ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hab.1
        _ = 1 / 2 := by norm_num
    have hb_pow : (2 : ℝ)⁻¹ ^ b ≤ 1 / 2 := by
      calc (2 : ℝ)⁻¹ ^ b ≤ (2 : ℝ)⁻¹ ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hab.2
        _ = 1 / 2 := by norm_num
    have ha_nonneg : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ a := by positivity
    have hb_nonneg : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ b := by positivity
    set v := 2 ^ b * u
    have hVv : m ≤ V v := by rw [variance_two_pow_mul heven]; exact hmu
    have hVv1 : m + 1 ≤ V (v + 1) := by
      rw [variance_two_pow_mul_add_one heven hodd]; nlinarith
    have hpow : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have hblock_succ : sumOfDigitsBlockNat ((a, b) :: bs) + 1 = 2 ^ a * (v + 1) := by
      simp only [sumOfDigitsBlockNat_cons]
      have : 2 ^ a * (v + 1) = 2 ^ a * v + 2 ^ a := by ring
      change 2 ^ a * v + (2 ^ a - 1) + 1 = 2 ^ a * (v + 1)
      omega
    have hV_right : m + 1 ≤ V (sumOfDigitsBlockNat ((a, b) :: bs) + 1) := by
      rw [hblock_succ, variance_two_pow_mul heven]; exact hVv1
    have hV_left : m + 1 ≤ V (sumOfDigitsBlockNat ((a, b) :: bs)) := by
      rw [sumOfDigitsBlockNat_cons]
      change m + 1 ≤ V (2 ^ a * v + (2 ^ a - 1))
      rw [variance_two_pow_mul_add_pow_sub_one heven hodd]; nlinarith
    rw [show (((a, b) :: bs).length : ℝ) = (bs.length : ℝ) + 1 by simp]
    exact le_min (by linarith) (by linarith)

/-- Any real sequence satisfying the binary sum-of-digits variance recurrence bounds from above
the number of binary one-blocks of `t`. -/
theorem binaryOneBlockCount_le_of_variance_recurrence {V : ℕ → ℝ}
    (h0 : V 0 = 0) (h1 : V 1 = 2)
    (heven : ∀ t, V (2 * t) = V t)
    (hodd : ∀ t, V (2 * t + 1) = (V t + V (t + 1)) / 2 + 1) (t : ℕ) :
    (((Nat.digits 2 t).destutter (· ≠ ·)).count 1 : ℝ) ≤ V t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [h0]
  · rcases exists_sumOfDigitsBlockNat ht with ⟨r₀, bs, hbs, hlen, ht_eq⟩
    rw [← hlen, ht_eq, variance_two_pow_mul heven]
    exact (length_le_min_variance_block h0 h1 heven hodd bs hbs).trans (min_le_left _ _)

/-! ### Section 2: $2 \times 2$ Transfer Matrices and Vector Factorization -/

private noncomputable def sodP (z : ℂ) : ℂ := Complex.exp (z * Complex.I) / 2

private noncomputable def sodA0Pow (b : ℕ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; sodP z * (1 - sodP (-z) ^ b) / (1 - sodP (-z)), sodP (-z) ^ b]

private noncomputable def sodA1Pow (a : ℕ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![sodP z ^ a, sodP (-z) * (1 - sodP z ^ a) / (1 - sodP z); 0, 1]

/-- The $2 \times 2$ closed-form transfer matrix associated with a binary block `(a, b)` at
complex parameter `z`, equal to `A₁(z) ^ a * A₀(z) ^ b`. -/
noncomputable def sumOfDigitsBlockMatrix (a b : ℕ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  sodA1Pow a z * sodA0Pow b z

lemma sumOfDigitsBlockMatrix_apply_00 (a b : ℕ) (z : ℂ) :
    sumOfDigitsBlockMatrix a b z 0 0 =
      (Complex.exp (z * Complex.I) / 2) ^ a +
        (Complex.exp (-z * Complex.I) / 2 *
            (1 - (Complex.exp (z * Complex.I) / 2) ^ a) /
            (1 - Complex.exp (z * Complex.I) / 2)) *
          (Complex.exp (z * Complex.I) / 2 *
            (1 - (Complex.exp (-z * Complex.I) / 2) ^ b) /
            (1 - Complex.exp (-z * Complex.I) / 2)) := by
  simp [sumOfDigitsBlockMatrix, sodA1Pow, sodA0Pow, sodP, Matrix.mul_apply, Fin.sum_univ_two]

lemma sumOfDigitsBlockMatrix_apply_01 (a b : ℕ) (z : ℂ) :
    sumOfDigitsBlockMatrix a b z 0 1 =
      (Complex.exp (-z * Complex.I) / 2 *
          (1 - (Complex.exp (z * Complex.I) / 2) ^ a) /
          (1 - Complex.exp (z * Complex.I) / 2)) *
        (Complex.exp (-z * Complex.I) / 2) ^ b := by
  simp [sumOfDigitsBlockMatrix, sodA1Pow, sodA0Pow, sodP, Matrix.mul_apply, Fin.sum_univ_two]

lemma sumOfDigitsBlockMatrix_apply_10 (a b : ℕ) (z : ℂ) :
    sumOfDigitsBlockMatrix a b z 1 0 =
      Complex.exp (z * Complex.I) / 2 *
        (1 - (Complex.exp (-z * Complex.I) / 2) ^ b) /
        (1 - Complex.exp (-z * Complex.I) / 2) := by
  simp [sumOfDigitsBlockMatrix, sodA1Pow, sodA0Pow, sodP, Matrix.mul_apply, Fin.sum_univ_two]

lemma sumOfDigitsBlockMatrix_apply_11 (a b : ℕ) (z : ℂ) :
    sumOfDigitsBlockMatrix a b z 1 1 = (Complex.exp (-z * Complex.I) / 2) ^ b := by
  simp [sumOfDigitsBlockMatrix, sodA1Pow, sodA0Pow, sodP, Matrix.mul_apply, Fin.sum_univ_two]

/-- The pair of transfer-matrix products built recursively from a binary block list `bs` starting
from the initial vector `(1, exp(iz) / (2 - exp(-iz)))`. -/
noncomputable def sumOfDigitsBlockVec : List (ℕ × ℕ) → ℂ → ℂ × ℂ
  | [], z => (1, Complex.exp (z * Complex.I) / (2 - Complex.exp (-z * Complex.I)))
  | (a, b) :: bs, z =>
      let M := sumOfDigitsBlockMatrix a b z
      let v := sumOfDigitsBlockVec bs z
      (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2)

@[simp]
lemma sumOfDigitsBlockVec_nil (z : ℂ) :
    sumOfDigitsBlockVec [] z =
      (1, Complex.exp (z * Complex.I) / (2 - Complex.exp (-z * Complex.I))) := by
  unfold sumOfDigitsBlockVec; rfl

@[simp]
lemma sumOfDigitsBlockVec_cons (a b : ℕ) (bs : List (ℕ × ℕ)) (z : ℂ) :
    sumOfDigitsBlockVec ((a, b) :: bs) z =
      let M := sumOfDigitsBlockMatrix a b z
      let v := sumOfDigitsBlockVec bs z
      (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2) := by
  conv_lhs => unfold sumOfDigitsBlockVec

private lemma one_sub_sodP_ne_zero {z : ℂ} (hz : 2 - Complex.exp (z * Complex.I) ≠ 0) :
    1 - sodP z ≠ 0 := by
  intro h; apply hz
  have h' : 2 * (1 - sodP z) = 0 := by rw [h, mul_zero]
  unfold sodP at h'; linear_combination h'

private lemma sodA0Pow_action {f : ℕ → ℂ → ℂ} {z : ℂ}
    (hzq : 2 - Complex.exp (-z * Complex.I) ≠ 0)
    (heven : ∀ t, f (2 * t) z = f t z)
    (hodd : ∀ t, f (2 * t + 1) z =
      (Complex.exp (z * Complex.I) * f t z + Complex.exp (-z * Complex.I) * f (t + 1) z) / 2)
    (b u : ℕ) :
    (sodA0Pow b z 0 0 * f u z + sodA0Pow b z 0 1 * f (u + 1) z,
      sodA0Pow b z 1 0 * f u z + sodA0Pow b z 1 1 * f (u + 1) z) =
      (f (2 ^ b * u) z, f (2 ^ b * u + 1) z) := by
  have hq : 1 - sodP (-z) ≠ 0 := one_sub_sodP_ne_zero hzq
  induction b with
  | zero => simp [sodA0Pow]
  | succ b ih =>
    have ih1 : f (2 ^ b * u) z = f u z := by simpa [sodA0Pow] using (congrArg Prod.fst ih).symm
    have ih2 : sodP z * (1 - sodP (-z) ^ b) / (1 - sodP (-z)) * f u z +
        sodP (-z) ^ b * f (u + 1) z = f (2 ^ b * u + 1) z := by
      simpa [sodA0Pow] using congrArg Prod.snd ih
    apply Prod.ext
    · simp only [sodA0Pow, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul, zero_mul, add_zero]
      rw [show 2 ^ (b + 1) * u = 2 * (2 ^ b * u) by ring, heven, ih1]
    · simp only [sodA0Pow, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [show 2 ^ (b + 1) * u + 1 = 2 * (2 ^ b * u) + 1 by ring, hodd, ih1, ← ih2]
      have hsplit : (Complex.exp (z * Complex.I) * f u z +
          Complex.exp (-z * Complex.I) *
            (sodP z * (1 - sodP (-z) ^ b) / (1 - sodP (-z)) * f u z +
              sodP (-z) ^ b * f (u + 1) z)) / 2 =
          sodP z * f u z + sodP (-z) *
            (sodP z * (1 - sodP (-z) ^ b) / (1 - sodP (-z)) * f u z +
              sodP (-z) ^ b * f (u + 1) z) := by
        unfold sodP; ring
      rw [hsplit]; field_simp [hq]; ring

private lemma sodA1Pow_action {f : ℕ → ℂ → ℂ} {z : ℂ}
    (hzp : 2 - Complex.exp (z * Complex.I) ≠ 0)
    (heven : ∀ t, f (2 * t) z = f t z)
    (hodd : ∀ t, f (2 * t + 1) z =
      (Complex.exp (z * Complex.I) * f t z + Complex.exp (-z * Complex.I) * f (t + 1) z) / 2)
    (a v : ℕ) :
    (sodA1Pow a z 0 0 * f v z + sodA1Pow a z 0 1 * f (v + 1) z,
      sodA1Pow a z 1 0 * f v z + sodA1Pow a z 1 1 * f (v + 1) z) =
      (f (2 ^ a * v + (2 ^ a - 1)) z, f (2 ^ a * v + (2 ^ a - 1) + 1) z) := by
  have hp : 1 - sodP z ≠ 0 := one_sub_sodP_ne_zero hzp
  induction a with
  | zero => simp [sodA1Pow]
  | succ a ih =>
    have hpow : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have hpow2 : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
    have hstep0 : 2 ^ (a + 1) * v + (2 ^ (a + 1) - 1) =
        2 * (2 ^ a * v + (2 ^ a - 1)) + 1 := by
      rw [hpow2]
      have : 2 * 2 ^ a * v = 2 * (2 ^ a * v) := by ring
      omega
    have hstep1 : 2 ^ (a + 1) * v + (2 ^ (a + 1) - 1) + 1 =
        2 * (2 ^ a * v + (2 ^ a - 1) + 1) := by omega
    have ih1 : sodP z ^ a * f v z + sodP (-z) * (1 - sodP z ^ a) / (1 - sodP z) * f (v + 1) z =
        f (2 ^ a * v + (2 ^ a - 1)) z := by
      simpa [sodA1Pow] using congrArg Prod.fst ih
    have ih2 : f (2 ^ a * v + (2 ^ a - 1) + 1) z = f (v + 1) z := by
      simpa [sodA1Pow] using (congrArg Prod.snd ih).symm
    apply Prod.ext
    · simp only [sodA1Pow, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [hstep0, hodd, ← ih1, ih2]
      have hsplit : (Complex.exp (z * Complex.I) *
            (sodP z ^ a * f v z +
              sodP (-z) * (1 - sodP z ^ a) / (1 - sodP z) * f (v + 1) z) +
          Complex.exp (-z * Complex.I) * f (v + 1) z) / 2 =
          sodP z * (sodP z ^ a * f v z +
            sodP (-z) * (1 - sodP z ^ a) / (1 - sodP z) * f (v + 1) z) +
          sodP (-z) * f (v + 1) z := by
        unfold sodP; ring
      rw [hsplit]; field_simp [hp]; ring
    · simp only [sodA1Pow, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, zero_mul, one_mul, zero_add]
      rw [hstep1, heven, ih2]

/-- Any solution `φ` of the binary transfer recurrence satisfies `sumOfDigitsBlockVec bs z =
(φ (sumOfDigitsBlockNat bs) z, φ (sumOfDigitsBlockNat bs + 1) z)` whenever the denominator
factors `2 - exp (± i z)` do not vanish. -/
theorem sumOfDigitsBlockVec_eq_pair {«φ» : ℕ → ℂ → ℂ} {z : ℂ}
    (hzp : 2 - Complex.exp (z * Complex.I) ≠ 0)
    (hzq : 2 - Complex.exp (-z * Complex.I) ≠ 0)
    (h0 : «φ» 0 z = 1)
    (h1 : «φ» 1 z = Complex.exp (z * Complex.I) / (2 - Complex.exp (-z * Complex.I)))
    (heven : ∀ t, «φ» (2 * t) z = «φ» t z)
    (hodd : ∀ t, «φ» (2 * t + 1) z =
      (Complex.exp (z * Complex.I) * «φ» t z + Complex.exp (-z * Complex.I) * «φ» (t + 1) z) / 2)
    (bs : List (ℕ × ℕ)) :
    sumOfDigitsBlockVec bs z =
      («φ» (sumOfDigitsBlockNat bs) z, «φ» (sumOfDigitsBlockNat bs + 1) z) := by
  induction bs with
  | nil => simp [h0, h1]
  | cons p bs ih =>
    rcases p with ⟨a, b⟩
    simp only [sumOfDigitsBlockVec_cons, ih]
    set u := sumOfDigitsBlockNat bs
    have hA0 := sodA0Pow_action hzq heven hodd b u
    have hA1 := sodA1Pow_action hzp heven hodd a (2 ^ b * u)
    have hmul : ∀ (A B : Matrix (Fin 2) (Fin 2) ℂ) (x y : ℂ),
        ((A * B) 0 0 * x + (A * B) 0 1 * y, (A * B) 1 0 * x + (A * B) 1 1 * y) =
          (A 0 0 * (B 0 0 * x + B 0 1 * y) + A 0 1 * (B 1 0 * x + B 1 1 * y),
            A 1 0 * (B 0 0 * x + B 0 1 * y) + A 1 1 * (B 1 0 * x + B 1 1 * y)) := by
      intro A B x y
      apply Prod.ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    change ((sodA1Pow a z * sodA0Pow b z) 0 0 * «φ» u z +
        (sodA1Pow a z * sodA0Pow b z) 0 1 * «φ» (u + 1) z,
      (sodA1Pow a z * sodA0Pow b z) 1 0 * «φ» u z +
        (sodA1Pow a z * sodA0Pow b z) 1 1 * «φ» (u + 1) z) = _
    have hA0_1 := congrArg Prod.fst hA0
    have hA0_2 := congrArg Prod.snd hA0
    dsimp only at hA0_1 hA0_2
    rw [hmul, hA0_1, hA0_2, hA1]
    simp [sumOfDigitsBlockNat_cons, u]

/-! ### Section 3: Projective Ratio Contraction and Cumulant Log Sum -/

/-- The shifted projective ratio `v₂ / v₁ - 1` propagated across a binary block list `bs`. -/
noncomputable def sumOfDigitsProjectiveRatio : List (ℕ × ℕ) → ℂ → ℂ
  | [], z => Complex.exp (z * Complex.I) / (2 - Complex.exp (-z * Complex.I)) - 1
  | (a, b) :: bs, z =>
      let M := sumOfDigitsBlockMatrix a b z
      let r := sumOfDigitsProjectiveRatio bs z
      ((M 1 0 + M 1 1) + M 1 1 * r) / ((M 0 0 + M 0 1) + M 0 1 * r) - 1

@[simp]
lemma sumOfDigitsProjectiveRatio_nil (z : ℂ) :
    sumOfDigitsProjectiveRatio [] z =
      Complex.exp (z * Complex.I) / (2 - Complex.exp (-z * Complex.I)) - 1 := by
  unfold sumOfDigitsProjectiveRatio; rfl

@[simp]
lemma sumOfDigitsProjectiveRatio_cons (a b : ℕ) (bs : List (ℕ × ℕ)) (z : ℂ) :
    sumOfDigitsProjectiveRatio ((a, b) :: bs) z =
      let M := sumOfDigitsBlockMatrix a b z
      let r := sumOfDigitsProjectiveRatio bs z
      ((M 1 0 + M 1 1) + M 1 1 * r) / ((M 0 0 + M 0 1) + M 0 1 * r) - 1 := by
  conv_lhs => unfold sumOfDigitsProjectiveRatio

/-- The holomorphic branch of the logarithm of the first coordinate of `sumOfDigitsBlockVec`,
accumulated block-by-block from `sumOfDigitsProjectiveRatio`. -/
noncomputable def sumOfDigitsBlockLogSum : List (ℕ × ℕ) → ℂ → ℂ
  | [], _ => 0
  | (a, b) :: bs, z =>
      let M := sumOfDigitsBlockMatrix a b z
      let r := sumOfDigitsProjectiveRatio bs z
      Complex.log ((M 0 0 + M 0 1) + M 0 1 * r) + sumOfDigitsBlockLogSum bs z

@[simp]
lemma sumOfDigitsBlockLogSum_nil (z : ℂ) : sumOfDigitsBlockLogSum [] z = 0 := by
  unfold sumOfDigitsBlockLogSum; rfl

@[simp]
lemma sumOfDigitsBlockLogSum_cons (a b : ℕ) (bs : List (ℕ × ℕ)) (z : ℂ) :
    sumOfDigitsBlockLogSum ((a, b) :: bs) z =
      let M := sumOfDigitsBlockMatrix a b z
      let r := sumOfDigitsProjectiveRatio bs z
      Complex.log ((M 0 0 + M 0 1) + M 0 1 * r) + sumOfDigitsBlockLogSum bs z := by
  conv_lhs => unfold sumOfDigitsBlockLogSum

private lemma norm_le_of_mem_disk {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) (1 / 4000 : ℝ)) :
    ‖z‖ ≤ 1 / 4000 := by
  simpa [Metric.mem_closedBall, dist_zero_right] using hz

private lemma norm_exp_mul_I_sub_one {z : ℂ} (hz : ‖z‖ ≤ 1 / 4000) :
    ‖Complex.exp (z * Complex.I) - 1‖ ≤ 2 * ‖z‖ := by
  have h1 : ‖z * Complex.I‖ ≤ 1 := by rw [norm_mul, Complex.norm_I, mul_one]; linarith
  simpa [norm_mul, Complex.norm_I] using Complex.norm_exp_sub_one_le h1

private lemma norm_sodP_bounds {z : ℂ} (hz : ‖z‖ ≤ 1 / 4000) :
    ‖sodP z - 1 / 2‖ ≤ ‖z‖ ∧ ‖sodP z‖ ≤ 3 / 4 ∧ 1 / 4 ≤ ‖1 - sodP z‖ := by
  have hsub : ‖sodP z - 1 / 2‖ ≤ ‖z‖ := by
    have heq : sodP z - 1 / 2 = (Complex.exp (z * Complex.I) - 1) / 2 := by unfold sodP; ring
    rw [heq, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith [norm_exp_mul_I_sub_one hz]
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hle : ‖sodP z‖ ≤ 3 / 4 := by
    have htri := norm_add_le (sodP z - 1 / 2) (1 / 2 : ℂ)
    rw [sub_add_cancel, hhalf] at htri
    linarith
  have h1p : 1 / 4 ≤ ‖1 - sodP z‖ := by
    have heq : (1 - sodP z) + (sodP z - 1 / 2) = (1 / 2 : ℂ) := by ring
    have htri := norm_add_le (1 - sodP z) (sodP z - 1 / 2)
    rw [heq, hhalf] at htri
    linarith
  exact ⟨hsub, hle, h1p⟩

private lemma norm_pow_sub_half_pow_le {u : ℂ} (hu : ‖u‖ ≤ 3 / 4) (k : ℕ) :
    ‖u ^ k - (1 / 2 : ℂ) ^ k‖ ≤ 3 * ‖u - 1 / 2‖ := by
  have hstep : ∀ n : ℕ, ‖u ^ n - (1 / 2 : ℂ) ^ n‖ ≤
    (n : ℝ) * (3 / 4 : ℝ) ^ (n - 1) * ‖u - 1 / 2‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rcases n with _ | n
      · simp
      · have hid : u ^ (n + 2) - (1 / 2 : ℂ) ^ (n + 2) =
            (u - 1 / 2) * u ^ (n + 1) + (1 / 2 : ℂ) * (u ^ (n + 1) - (1 / 2 : ℂ) ^ (n + 1)) := by
          ring
        rw [hid]
        have h1 : ‖(u - 1 / 2) * u ^ (n + 1)‖ ≤ (3 / 4 : ℝ) ^ (n + 1) * ‖u - 1 / 2‖ := by
          rw [norm_mul, norm_pow, mul_comm]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu _) (norm_nonneg _)
        simp only [Nat.add_sub_cancel] at ih ⊢
        have h2 : ‖(1 / 2 : ℂ) * (u ^ (n + 1) - (1 / 2 : ℂ) ^ (n + 1))‖ ≤
            ((n + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ (n + 1) * ‖u - 1 / 2‖ := by
          rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
          have hnn : 0 ≤ ((n + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ n * ‖u - 1 / 2‖ := by positivity
          have : (3 / 4 : ℝ) * (((n + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ n * ‖u - 1 / 2‖) =
              ((n + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ (n + 1) * ‖u - 1 / 2‖ := by rw [pow_succ]; ring
          nlinarith
        have htri := norm_add_le ((u - 1 / 2) * u ^ (n + 1))
          ((1 / 2 : ℂ) * (u ^ (n + 1) - (1 / 2 : ℂ) ^ (n + 1)))
        have hcast : ((n + 2 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ (n + 1) * ‖u - 1 / 2‖ =
            (3 / 4 : ℝ) ^ (n + 1) * ‖u - 1 / 2‖ +
              ((n + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ (n + 1) * ‖u - 1 / 2‖ := by push_cast; ring
        linarith
  have hcoef : (k : ℝ) * (3 / 4 : ℝ) ^ (k - 1) ≤ 3 := by
    cases k with
    | zero => norm_num
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have hbern := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 3) m
      rw [show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num] at hbern
      have h43 : ((m + 1 : ℕ) : ℝ) ≤ 3 * (4 / 3 : ℝ) ^ m := by push_cast; linarith
      have hmul := mul_le_mul_of_nonneg_right h43 (show (0 : ℝ) ≤ (3 / 4 : ℝ) ^ m by positivity)
      have hinv : (4 / 3 : ℝ) ^ m * (3 / 4 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
      linarith [show 3 * (4 / 3 : ℝ) ^ m * (3 / 4 : ℝ) ^ m = 3 by rw [mul_assoc, hinv, mul_one]]
  exact (hstep k).trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))

private lemma norm_one_sub_half_pow_le (k : ℕ) : ‖(1 : ℂ) - (1 / 2 : ℂ) ^ k‖ ≤ 1 := by
  have hreal : (1 : ℂ) - (1 / 2 : ℂ) ^ k = ((1 - (1 / 2 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
  rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  · linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity]
  · linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := k)]

private lemma norm_block_series_sub_zero {u v : ℂ} {k : ℕ} {r : ℝ}
    (hu_sub : ‖u - 1 / 2‖ ≤ r) (hv_sub : ‖v - 1 / 2‖ ≤ r)
    (hu : ‖u‖ ≤ 3 / 4) (h1u : 1 / 4 ≤ ‖1 - u‖) :
    ‖v * (1 - u ^ k) / (1 - u) - (1 - (1 / 2 : ℂ) ^ k)‖ ≤ 18 * r := by
  have h1u_ne : 1 - u ≠ 0 := by intro h; rw [h, norm_zero] at h1u; linarith
  have hr0 : 0 ≤ r := le_trans (norm_nonneg _) hu_sub
  have hid : v * (1 - u ^ k) / (1 - u) - (1 - (1 / 2 : ℂ) ^ k) =
      ((v - 1 / 2) * (1 - u ^ k) + (1 / 2 : ℂ) * ((1 / 2 : ℂ) ^ k - u ^ k) +
        (u - 1 / 2) * (1 - (1 / 2 : ℂ) ^ k)) / (1 - u) := by
    field_simp [h1u_ne]; ring
  rw [hid, norm_div, div_le_iff₀ (by linarith)]
  have h1 : ‖1 - u ^ k‖ ≤ 2 := by
    have htri := norm_sub_le (1 : ℂ) (u ^ k)
    rw [norm_one, norm_pow] at htri
    have hup : ‖u‖ ^ k ≤ 1 :=
      (pow_le_pow_left₀ (norm_nonneg u) hu k).trans (pow_le_one₀ (by norm_num) (by norm_num))
    linarith
  have ht1 : ‖(v - 1 / 2) * (1 - u ^ k)‖ ≤ 2 * r := by
    rw [norm_mul]; nlinarith [mul_le_mul hv_sub h1 (norm_nonneg _) hr0]
  have ht2 : ‖(1 / 2 : ℂ) * ((1 / 2 : ℂ) ^ k - u ^ k)‖ ≤ (3 / 2) * r := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, norm_sub_rev]
    linarith [norm_pow_sub_half_pow_le hu k]
  have ht3 : ‖(u - 1 / 2) * (1 - (1 / 2 : ℂ) ^ k)‖ ≤ r := by
    rw [norm_mul]
    simpa [mul_one] using mul_le_mul hu_sub (norm_one_sub_half_pow_le k) (norm_nonneg _) hr0
  have htri1 := norm_add_le
    ((v - 1 / 2) * (1 - u ^ k) + (1 / 2 : ℂ) * ((1 / 2 : ℂ) ^ k - u ^ k))
    ((u - 1 / 2) * (1 - (1 / 2 : ℂ) ^ k))
  have htri2 := norm_add_le ((v - 1 / 2) * (1 - u ^ k))
    ((1 / 2 : ℂ) * ((1 / 2 : ℂ) ^ k - u ^ k))
  nlinarith

private lemma sumOfDigitsBlockMatrix_zero_entries (a b : ℕ) :
    sumOfDigitsBlockMatrix a b 0 0 0 =
        (1 / 2 : ℂ) ^ a + (1 - (1 / 2 : ℂ) ^ a) * (1 - (1 / 2 : ℂ) ^ b) ∧
      sumOfDigitsBlockMatrix a b 0 0 1 = (1 - (1 / 2 : ℂ) ^ a) * (1 / 2 : ℂ) ^ b ∧
      sumOfDigitsBlockMatrix a b 0 1 0 = 1 - (1 / 2 : ℂ) ^ b ∧
      sumOfDigitsBlockMatrix a b 0 1 1 = (1 / 2 : ℂ) ^ b := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sumOfDigitsBlockMatrix_apply_00]; norm_num
  · rw [sumOfDigitsBlockMatrix_apply_01]; norm_num
  · rw [sumOfDigitsBlockMatrix_apply_10]; norm_num
  · rw [sumOfDigitsBlockMatrix_apply_11]; norm_num

private lemma sumOfDigitsBlockMatrix_zero_props {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    sumOfDigitsBlockMatrix a b 0 0 0 + sumOfDigitsBlockMatrix a b 0 0 1 = 1 ∧
      sumOfDigitsBlockMatrix a b 0 1 0 + sumOfDigitsBlockMatrix a b 0 1 1 = 1 ∧
      ‖sumOfDigitsBlockMatrix a b 0 0 1‖ ≤ 1 / 2 ∧
      ‖sumOfDigitsBlockMatrix a b 0 1 1 - sumOfDigitsBlockMatrix a b 0 0 1‖ ≤ 1 / 4 := by
  rcases sumOfDigitsBlockMatrix_zero_entries a b with ⟨h00, h01, h10, h11⟩
  have ha1 : (1 / 2 : ℝ) ^ a ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
      _ = 1 / 2 := by norm_num
  have hb1 : (1 / 2 : ℝ) ^ b ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hb
      _ = 1 / 2 := by norm_num
  have ha0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ a := by positivity
  have hb0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ b := by positivity
  refine ⟨by rw [h00, h01]; ring, by rw [h10, h11]; ring, ?_, ?_⟩
  · rw [h01, norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    nlinarith [norm_one_sub_half_pow_le a, norm_nonneg ((1 : ℂ) - (1 / 2 : ℂ) ^ a)]
  · rw [h11, h01, show (1 / 2 : ℂ) ^ b - (1 - (1 / 2 : ℂ) ^ a) * (1 / 2 : ℂ) ^ b =
        (1 / 2 : ℂ) ^ a * (1 / 2 : ℂ) ^ b by ring,
      norm_mul, norm_pow, norm_pow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    nlinarith

private lemma norm_sumOfDigitsBlockMatrix_sub_zero_le (a b : ℕ) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / 4000) (i j : Fin 2) :
    ‖sumOfDigitsBlockMatrix a b z i j - sumOfDigitsBlockMatrix a b 0 i j‖ ≤ 1 / 40 := by
  have hz_neg : ‖-z‖ ≤ 1 / 4000 := by simpa using hz
  rcases norm_sodP_bounds hz with ⟨hp_sub, hp, h1p⟩
  rcases norm_sodP_bounds hz_neg with ⟨hq_sub', hq, h1q⟩
  have hq_sub : ‖sodP (-z) - 1 / 2‖ ≤ ‖z‖ := by simpa using hq_sub'
  have hpa : ‖sodP z ^ a - (1 / 2 : ℂ) ^ a‖ ≤ 3 * ‖z‖ :=
    (norm_pow_sub_half_pow_le hp a).trans (by linarith)
  have hqb : ‖sodP (-z) ^ b - (1 / 2 : ℂ) ^ b‖ ≤ 3 * ‖z‖ :=
    (norm_pow_sub_half_pow_le hq b).trans (by linarith)
  set sA := sodP (-z) * (1 - sodP z ^ a) / (1 - sodP z)
  set sB := sodP z * (1 - sodP (-z) ^ b) / (1 - sodP (-z))
  set sA0 := (1 : ℂ) - (1 / 2 : ℂ) ^ a
  set sB0 := (1 : ℂ) - (1 / 2 : ℂ) ^ b
  have hsA : ‖sA - sA0‖ ≤ 18 * ‖z‖ := norm_block_series_sub_zero hp_sub hq_sub hp h1p
  have hsB : ‖sB - sB0‖ ≤ 18 * ‖z‖ := norm_block_series_sub_zero hq_sub hp_sub hq h1q
  have hsB_norm : ‖sB‖ ≤ 2 := by
    have htri := norm_add_le (sB - sB0) sB0
    rw [sub_add_cancel] at htri
    linarith [norm_one_sub_half_pow_le b]
  have hqb_norm : ‖sodP (-z) ^ b‖ ≤ 1 := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hq b).trans (pow_le_one₀ (by norm_num) (by norm_num))
  rcases sumOfDigitsBlockMatrix_zero_entries a b with ⟨h00, h01, h10, h11⟩
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta]
    rw [sumOfDigitsBlockMatrix_apply_00, h00]
    change ‖(sodP z ^ a + sA * sB) - ((1 / 2 : ℂ) ^ a + sA0 * sB0)‖ ≤ 1 / 40
    have hid : (sodP z ^ a + sA * sB) - ((1 / 2 : ℂ) ^ a + sA0 * sB0) =
        (sodP z ^ a - (1 / 2 : ℂ) ^ a) + (sA - sA0) * sB + sA0 * (sB - sB0) := by ring
    rw [hid]
    have h1 : ‖(sA - sA0) * sB‖ ≤ 36 * ‖z‖ := by
      rw [norm_mul]; nlinarith [mul_le_mul hsA hsB_norm (norm_nonneg _) (by positivity)]
    have hsA0 : ‖sA0‖ ≤ 1 := norm_one_sub_half_pow_le a
    have h2 : ‖sA0 * (sB - sB0)‖ ≤ 18 * ‖z‖ := by
      rw [norm_mul]
      nlinarith [mul_le_mul hsA0 hsB (norm_nonneg _) (by norm_num)]
    have ht1 := norm_add_le ((sodP z ^ a - (1 / 2 : ℂ) ^ a) + (sA - sA0) * sB) (sA0 * (sB - sB0))
    have ht2 := norm_add_le (sodP z ^ a - (1 / 2 : ℂ) ^ a) ((sA - sA0) * sB)
    linarith
  · simp only [Fin.zero_eta, Fin.mk_one]
    rw [sumOfDigitsBlockMatrix_apply_01, h01]
    change ‖sA * sodP (-z) ^ b - sA0 * (1 / 2 : ℂ) ^ b‖ ≤ 1 / 40
    have hid : sA * sodP (-z) ^ b - sA0 * (1 / 2 : ℂ) ^ b =
        (sA - sA0) * sodP (-z) ^ b + sA0 * (sodP (-z) ^ b - (1 / 2 : ℂ) ^ b) := by ring
    rw [hid]
    have h1 : ‖(sA - sA0) * sodP (-z) ^ b‖ ≤ 18 * ‖z‖ := by
      rw [norm_mul]
      simpa [mul_one] using mul_le_mul hsA hqb_norm (norm_nonneg _) (by positivity)
    have hsA0 : ‖sA0‖ ≤ 1 := norm_one_sub_half_pow_le a
    have h2 : ‖sA0 * (sodP (-z) ^ b - (1 / 2 : ℂ) ^ b)‖ ≤ 3 * ‖z‖ := by
      rw [norm_mul]
      nlinarith [mul_le_mul hsA0 hqb (norm_nonneg _) (by norm_num)]
    have ht := norm_add_le ((sA - sA0) * sodP (-z) ^ b) (sA0 * (sodP (-z) ^ b - (1 / 2 : ℂ) ^ b))
    linarith
  · simp only [Fin.zero_eta, Fin.mk_one]
    rw [sumOfDigitsBlockMatrix_apply_10, h10]
    change ‖sB - sB0‖ ≤ 1 / 40
    linarith
  · simp only [Fin.mk_one]
    rw [sumOfDigitsBlockMatrix_apply_11, h11]
    change ‖sodP (-z) ^ b - (1 / 2 : ℂ) ^ b‖ ≤ 1 / 40
    linarith

private lemma projective_step_bounds {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {z r : ℂ} (hz : ‖z‖ ≤ 1 / 4000) (hr : ‖r‖ ≤ 1 / 2) :
    let M := sumOfDigitsBlockMatrix a b z
    let f := (M 0 0 + M 0 1) + M 0 1 * r
    let g := (M 1 0 + M 1 1) + M 1 1 * r
    ‖f - 1‖ ≤ 7 / 20 ∧ f ∈ Complex.slitPlane ∧ ‖Complex.log f‖ ≤ 1 ∧ ‖g / f - 1‖ ≤ 1 / 2 := by
  intro M f g
  rcases sumOfDigitsBlockMatrix_zero_props ha hb with ⟨hrow0, hrow1, hM01, hMdiff⟩
  have hd00 := norm_sumOfDigitsBlockMatrix_sub_zero_le a b hz 0 0
  have hd01 := norm_sumOfDigitsBlockMatrix_sub_zero_le a b hz 0 1
  have hd10 := norm_sumOfDigitsBlockMatrix_sub_zero_le a b hz 1 0
  have hd11 := norm_sumOfDigitsBlockMatrix_sub_zero_le a b hz 1 1
  have hM01_norm : ‖M 0 1‖ ≤ 3 / 5 := by
    have htri := norm_add_le (M 0 1 - sumOfDigitsBlockMatrix a b 0 0 1)
      (sumOfDigitsBlockMatrix a b 0 0 1)
    rw [sub_add_cancel] at htri; linarith
  have hf_sub : ‖f - 1‖ ≤ 7 / 20 := by
    have hid : f - 1 = (M 0 0 - sumOfDigitsBlockMatrix a b 0 0 0) +
        (M 0 1 - sumOfDigitsBlockMatrix a b 0 0 1) + M 0 1 * r := by
      dsimp [f, M]; linear_combination hrow0
    rw [hid]
    have hmr : ‖M 0 1 * r‖ ≤ (3 / 5) * (1 / 2) := by
      rw [norm_mul]; exact mul_le_mul hM01_norm hr (norm_nonneg _) (by norm_num)
    have ht1 := norm_add_le ((M 0 0 - sumOfDigitsBlockMatrix a b 0 0 0) +
      (M 0 1 - sumOfDigitsBlockMatrix a b 0 0 1)) (M 0 1 * r)
    have ht2 := norm_add_le (M 0 0 - sumOfDigitsBlockMatrix a b 0 0 0)
      (M 0 1 - sumOfDigitsBlockMatrix a b 0 0 1)
    linarith
  have hf_slit : f ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left
    have hre : (1 - f).re ≤ ‖1 - f‖ := Complex.re_le_norm (1 - f)
    rw [norm_sub_rev] at hre
    simp only [Complex.sub_re, Complex.one_re] at hre
    linarith
  have hlog : ‖Complex.log f‖ ≤ 1 := by
    have hlog' := Complex.norm_log_one_add_half_le_self (by linarith : ‖f - 1‖ ≤ 1 / 2)
    rw [add_sub_cancel] at hlog'; linarith
  have hf_ge : 3 / 5 ≤ ‖f‖ := by
    have htri := norm_add_le f (1 - f)
    rw [add_sub_cancel, norm_one, norm_sub_rev] at htri; linarith
  have hf_ne : f ≠ 0 := by intro h; rw [h, norm_zero] at hf_ge; linarith
  have hratio : ‖g / f - 1‖ ≤ 1 / 2 := by
    rw [div_sub_one hf_ne, norm_div, div_le_iff₀ (by linarith)]
    have hM11_01 : ‖M 1 1 - M 0 1‖ ≤ 3 / 10 := by
      have hid : M 1 1 - M 0 1 =
          (sumOfDigitsBlockMatrix a b 0 1 1 - sumOfDigitsBlockMatrix a b 0 0 1) +
            (M 1 1 - sumOfDigitsBlockMatrix a b 0 1 1) -
            (M 0 1 - sumOfDigitsBlockMatrix a b 0 0 1) := by ring
      rw [hid]
      have ht1 := norm_sub_le ((sumOfDigitsBlockMatrix a b 0 1 1 -
          sumOfDigitsBlockMatrix a b 0 0 1) + (M 1 1 - sumOfDigitsBlockMatrix a b 0 1 1))
        (M 0 1 - sumOfDigitsBlockMatrix a b 0 0 1)
      have ht2 := norm_add_le (sumOfDigitsBlockMatrix a b 0 1 1 - sumOfDigitsBlockMatrix a b 0 0 1)
        (M 1 1 - sumOfDigitsBlockMatrix a b 0 1 1)
      linarith
    have hgf : ‖g - f‖ ≤ 1 / 4 := by
      have hid : g - f =
          ((M 1 0 - sumOfDigitsBlockMatrix a b 0 1 0) +
            (M 1 1 - sumOfDigitsBlockMatrix a b 0 1 1)) -
          ((M 0 0 - sumOfDigitsBlockMatrix a b 0 0 0) +
            (M 0 1 - sumOfDigitsBlockMatrix a b 0 0 1)) +
          (M 1 1 - M 0 1) * r := by
        dsimp [g, f, M]; linear_combination hrow1 - hrow0
      rw [hid]
      have hmr : ‖(M 1 1 - M 0 1) * r‖ ≤ (3 / 10) * (1 / 2) := by
        rw [norm_mul]; exact mul_le_mul hM11_01 hr (norm_nonneg _) (by norm_num)
      have ht1 := norm_add_le (((M 1 0 - sumOfDigitsBlockMatrix a b 0 1 0) +
          (M 1 1 - sumOfDigitsBlockMatrix a b 0 1 1)) -
        ((M 0 0 - sumOfDigitsBlockMatrix a b 0 0 0) +
          (M 0 1 - sumOfDigitsBlockMatrix a b 0 0 1))) ((M 1 1 - M 0 1) * r)
      have ht2 := norm_sub_le ((M 1 0 - sumOfDigitsBlockMatrix a b 0 1 0) +
          (M 1 1 - sumOfDigitsBlockMatrix a b 0 1 1))
        ((M 0 0 - sumOfDigitsBlockMatrix a b 0 0 0) + (M 0 1 - sumOfDigitsBlockMatrix a b 0 0 1))
      have ht3 := norm_add_le (M 1 0 - sumOfDigitsBlockMatrix a b 0 1 0)
        (M 1 1 - sumOfDigitsBlockMatrix a b 0 1 1)
      have ht4 := norm_add_le (M 0 0 - sumOfDigitsBlockMatrix a b 0 0 0)
        (M 0 1 - sumOfDigitsBlockMatrix a b 0 0 1)
      linarith
    linarith
  exact ⟨hf_sub, hf_slit, hlog, hratio⟩

private lemma norm_projectiveRatio_nil_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 4000) :
    ‖sumOfDigitsProjectiveRatio [] z‖ ≤ 1 / 2 := by
  have hz_neg : ‖-z‖ ≤ 1 / 4000 := by simpa using hz
  have hneg := norm_exp_mul_I_sub_one hz_neg
  rw [norm_neg] at hneg
  have hden : 1 / 2 ≤ ‖2 - Complex.exp (-z * Complex.I)‖ := by
    have htri := norm_add_le (2 - Complex.exp (-z * Complex.I)) (Complex.exp (-z * Complex.I) - 1)
    rw [show (2 - Complex.exp (-z * Complex.I)) + (Complex.exp (-z * Complex.I) - 1) = 1 by ring,
      norm_one] at htri
    linarith
  have hden_ne : 2 - Complex.exp (-z * Complex.I) ≠ 0 := by
    intro h; rw [h, norm_zero] at hden; linarith
  have hid : sumOfDigitsProjectiveRatio [] z =
      ((Complex.exp (z * Complex.I) - 1) + (Complex.exp (-z * Complex.I) - 1)) /
        (2 - Complex.exp (-z * Complex.I)) := by
    rw [sumOfDigitsProjectiveRatio_nil]
    have hden_ne' : 2 - Complex.exp (-(z * Complex.I)) ≠ 0 := by simpa [neg_mul] using hden_ne
    rw [neg_mul]
    field_simp [hden_ne']; ring
  rw [hid, norm_div, div_le_iff₀ (by linarith)]
  have htri := norm_add_le (Complex.exp (z * Complex.I) - 1) (Complex.exp (-z * Complex.I) - 1)
  linarith [norm_exp_mul_I_sub_one hz]

private lemma norm_projectiveRatio_le {bs : List (ℕ × ℕ)} (hbs : ∀ p ∈ bs, 1 ≤ p.1 ∧ 1 ≤ p.2)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 4000) :
    ‖sumOfDigitsProjectiveRatio bs z‖ ≤ 1 / 2 := by
  induction bs with
  | nil => exact norm_projectiveRatio_nil_le hz
  | cons p bs ih =>
    rcases p with ⟨a, b⟩
    have hab := hbs (a, b) (List.mem_cons_self ..)
    have hr := ih (fun q hq => hbs q (List.mem_cons_of_mem _ hq))
    exact (projective_step_bounds hab.1 hab.2 hz hr).2.2.2

private lemma differentiableAt_sumOfDigitsBlockMatrix_entry (a b : ℕ) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / 4000) (i j : Fin 2) :
    DifferentiableAt ℂ (fun w => sumOfDigitsBlockMatrix a b w i j) z := by
  have hz_neg : ‖-z‖ ≤ 1 / 4000 := by simpa using hz
  have h1p : 1 - sodP z ≠ 0 := by
    intro h; have := (norm_sodP_bounds hz).2.2; rw [h, norm_zero] at this; linarith
  have h1q : 1 - sodP (-z) ≠ 0 := by
    intro h; have := (norm_sodP_bounds hz_neg).2.2; rw [h, norm_zero] at this; linarith
  have hP : DifferentiableAt ℂ sodP z := by unfold sodP; fun_prop
  have hQ : DifferentiableAt ℂ (fun w => sodP (-w)) z := by unfold sodP; fun_prop
  have hsA : DifferentiableAt ℂ (fun w => sodP (-w) * (1 - sodP w ^ a) / (1 - sodP w)) z :=
    (hQ.mul ((differentiableAt_const 1).sub (hP.pow a))).div
      ((differentiableAt_const 1).sub hP) h1p
  have hsB : DifferentiableAt ℂ (fun w => sodP w * (1 - sodP (-w) ^ b) / (1 - sodP (-w))) z :=
    (hP.mul ((differentiableAt_const 1).sub (hQ.pow b))).div
      ((differentiableAt_const 1).sub hQ) h1q
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta]
    have hfun : (fun w => sumOfDigitsBlockMatrix a b w 0 0) =
        fun w => sodP w ^ a +
          (sodP (-w) * (1 - sodP w ^ a) / (1 - sodP w)) *
            (sodP w * (1 - sodP (-w) ^ b) / (1 - sodP (-w))) := by
      ext w; exact sumOfDigitsBlockMatrix_apply_00 a b w
    rw [hfun]; exact (hP.pow a).add (hsA.mul hsB)
  · simp only [Fin.zero_eta, Fin.mk_one]
    have hfun : (fun w => sumOfDigitsBlockMatrix a b w 0 1) =
        fun w => (sodP (-w) * (1 - sodP w ^ a) / (1 - sodP w)) * sodP (-w) ^ b := by
      ext w; exact sumOfDigitsBlockMatrix_apply_01 a b w
    rw [hfun]; exact hsA.mul (hQ.pow b)
  · simp only [Fin.zero_eta, Fin.mk_one]
    have hfun : (fun w => sumOfDigitsBlockMatrix a b w 1 0) =
        fun w => sodP w * (1 - sodP (-w) ^ b) / (1 - sodP (-w)) := by
      ext w; exact sumOfDigitsBlockMatrix_apply_10 a b w
    rw [hfun]; exact hsB
  · simp only [Fin.mk_one]
    have hfun : (fun w => sumOfDigitsBlockMatrix a b w 1 1) = fun w => sodP (-w) ^ b := by
      ext w; exact sumOfDigitsBlockMatrix_apply_11 a b w
    rw [hfun]; exact hQ.pow b

private lemma differentiableAt_ratio_and_logSum {bs : List (ℕ × ℕ)}
    (hbs : ∀ p ∈ bs, 1 ≤ p.1 ∧ 1 ≤ p.2) {z : ℂ} (hz : ‖z‖ ≤ 1 / 4000) :
    DifferentiableAt ℂ (sumOfDigitsProjectiveRatio bs) z ∧
      DifferentiableAt ℂ (sumOfDigitsBlockLogSum bs) z := by
  induction bs with
  | nil =>
    have hden_ne : 2 - Complex.exp (-z * Complex.I) ≠ 0 := by
      intro h
      have h1q := (norm_sodP_bounds (by simpa using hz : ‖-z‖ ≤ 1 / 4000)).2.2
      have h0 : 1 - sodP (-z) = 0 := by unfold sodP; linear_combination h / 2
      rw [h0, norm_zero] at h1q; linarith
    refine ⟨?_, ?_⟩
    · have hfun : sumOfDigitsProjectiveRatio [] =
          fun w => Complex.exp (w * Complex.I) / (2 - Complex.exp (-w * Complex.I)) - 1 := by
        ext w; exact sumOfDigitsProjectiveRatio_nil w
      rw [hfun]
      have hnum : DifferentiableAt ℂ (fun w => Complex.exp (w * Complex.I)) z := by fun_prop
      have hden : DifferentiableAt ℂ (fun w => 2 - Complex.exp (-w * Complex.I)) z := by fun_prop
      exact (hnum.div hden hden_ne).sub (differentiableAt_const 1)
    · have hfun : sumOfDigitsBlockLogSum [] = fun _ => 0 := by
        ext w; exact sumOfDigitsBlockLogSum_nil w
      rw [hfun]; exact differentiableAt_const 0
  | cons p bs ih =>
    rcases p with ⟨a, b⟩
    have hab := hbs (a, b) (List.mem_cons_self ..)
    have hbs' : ∀ q ∈ bs, 1 ≤ q.1 ∧ 1 ≤ q.2 := fun q hq => hbs q (List.mem_cons_of_mem _ hq)
    rcases ih hbs' with ⟨hr_diff, hlog_diff⟩
    have hstep := projective_step_bounds hab.1 hab.2 hz (norm_projectiveRatio_le hbs' hz)
    have hM00 := differentiableAt_sumOfDigitsBlockMatrix_entry a b hz 0 0
    have hM01 := differentiableAt_sumOfDigitsBlockMatrix_entry a b hz 0 1
    have hM10 := differentiableAt_sumOfDigitsBlockMatrix_entry a b hz 1 0
    have hM11 := differentiableAt_sumOfDigitsBlockMatrix_entry a b hz 1 1
    have hf_diff : DifferentiableAt ℂ
        (fun w => (sumOfDigitsBlockMatrix a b w 0 0 + sumOfDigitsBlockMatrix a b w 0 1) +
          sumOfDigitsBlockMatrix a b w 0 1 * sumOfDigitsProjectiveRatio bs w) z :=
      (hM00.add hM01).add (hM01.mul hr_diff)
    have hg_diff : DifferentiableAt ℂ
        (fun w => (sumOfDigitsBlockMatrix a b w 1 0 + sumOfDigitsBlockMatrix a b w 1 1) +
          sumOfDigitsBlockMatrix a b w 1 1 * sumOfDigitsProjectiveRatio bs w) z :=
      (hM10.add hM11).add (hM11.mul hr_diff)
    have hf_slit := hstep.2.1
    have hf_ne := Complex.slitPlane_ne_zero hf_slit
    refine ⟨?_, ?_⟩
    · have hfun : sumOfDigitsProjectiveRatio ((a, b) :: bs) =
          fun w => ((sumOfDigitsBlockMatrix a b w 1 0 + sumOfDigitsBlockMatrix a b w 1 1) +
              sumOfDigitsBlockMatrix a b w 1 1 * sumOfDigitsProjectiveRatio bs w) /
            ((sumOfDigitsBlockMatrix a b w 0 0 + sumOfDigitsBlockMatrix a b w 0 1) +
              sumOfDigitsBlockMatrix a b w 0 1 * sumOfDigitsProjectiveRatio bs w) - 1 := by
        ext w; exact sumOfDigitsProjectiveRatio_cons a b bs w
      rw [hfun]; exact (hg_diff.div hf_diff hf_ne).sub (differentiableAt_const 1)
    · have hfun : sumOfDigitsBlockLogSum ((a, b) :: bs) =
          fun w => Complex.log ((sumOfDigitsBlockMatrix a b w 0 0 +
              sumOfDigitsBlockMatrix a b w 0 1) +
            sumOfDigitsBlockMatrix a b w 0 1 * sumOfDigitsProjectiveRatio bs w) +
          sumOfDigitsBlockLogSum bs w := by
        ext w; exact sumOfDigitsBlockLogSum_cons a b bs w
      rw [hfun]; exact ((Complex.differentiableAt_log hf_slit).comp z hf_diff).add hlog_diff

/-- The block log-sum `sumOfDigitsBlockLogSum bs` is holomorphic on the closed disk of radius
`1 / 4000` for every valid list of positive block lengths. -/
theorem differentiableOn_sumOfDigitsBlockLogSum {bs : List (ℕ × ℕ)}
    (hbs : ∀ p ∈ bs, 1 ≤ p.1 ∧ 1 ≤ p.2) :
    DifferentiableOn ℂ (sumOfDigitsBlockLogSum bs) (Metric.closedBall 0 (1 / 4000 : ℝ)) :=
  fun _ hz =>
    (differentiableAt_ratio_and_logSum hbs (norm_le_of_mem_disk hz)).2.differentiableWithinAt

/-- On the closed disk of radius `1 / 4000`, the block log-sum satisfies the linear uniform bound
`‖sumOfDigitsBlockLogSum bs z‖ ≤ bs.length`. -/
theorem norm_sumOfDigitsBlockLogSum_le {bs : List (ℕ × ℕ)}
    (hbs : ∀ p ∈ bs, 1 ≤ p.1 ∧ 1 ≤ p.2) {z : ℂ}
    (hz : z ∈ Metric.closedBall 0 (1 / 4000 : ℝ)) :
    ‖sumOfDigitsBlockLogSum bs z‖ ≤ (bs.length : ℝ) := by
  have hz' := norm_le_of_mem_disk hz
  induction bs with
  | nil => simp
  | cons p bs ih =>
    rcases p with ⟨a, b⟩
    have hab := hbs (a, b) (List.mem_cons_self ..)
    have hbs' : ∀ q ∈ bs, 1 ≤ q.1 ∧ 1 ≤ q.2 := fun q hq => hbs q (List.mem_cons_of_mem _ hq)
    have hlog := (projective_step_bounds hab.1 hab.2 hz' (norm_projectiveRatio_le hbs' hz')).2.2.1
    have hih := ih hbs'
    rw [sumOfDigitsBlockLogSum_cons]
    have htri := norm_add_le
      (Complex.log ((sumOfDigitsBlockMatrix a b z 0 0 + sumOfDigitsBlockMatrix a b z 0 1) +
        sumOfDigitsBlockMatrix a b z 0 1 * sumOfDigitsProjectiveRatio bs z))
      (sumOfDigitsBlockLogSum bs z)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private lemma ratio_and_logSum_zero {bs : List (ℕ × ℕ)} (hbs : ∀ p ∈ bs, 1 ≤ p.1 ∧ 1 ≤ p.2) :
    sumOfDigitsProjectiveRatio bs 0 = 0 ∧ sumOfDigitsBlockLogSum bs 0 = 0 := by
  induction bs with
  | nil => simp; norm_num
  | cons p bs ih =>
    rcases p with ⟨a, b⟩
    have hab := hbs (a, b) (List.mem_cons_self ..)
    rcases ih (fun q hq => hbs q (List.mem_cons_of_mem _ hq)) with ⟨hr0, hlog0⟩
    rcases sumOfDigitsBlockMatrix_zero_props hab.1 hab.2 with ⟨hrow0, hrow1, _, _⟩
    simp [hr0, hlog0, hrow0, hrow1]

/-- At `z = 0`, the block log-sum vanishes for every list of positive block lengths. -/
theorem sumOfDigitsBlockLogSum_zero {bs : List (ℕ × ℕ)} (hbs : ∀ p ∈ bs, 1 ≤ p.1 ∧ 1 ≤ p.2) :
    sumOfDigitsBlockLogSum bs 0 = 0 :=
  (ratio_and_logSum_zero hbs).2

private lemma exp_logSum_and_ratio_eq {bs : List (ℕ × ℕ)} (hbs : ∀ p ∈ bs, 1 ≤ p.1 ∧ 1 ≤ p.2)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 4000) :
    (sumOfDigitsBlockVec bs z).1 ≠ 0 ∧
      sumOfDigitsProjectiveRatio bs z =
        (sumOfDigitsBlockVec bs z).2 / (sumOfDigitsBlockVec bs z).1 - 1 ∧
      Complex.exp (sumOfDigitsBlockLogSum bs z) = (sumOfDigitsBlockVec bs z).1 := by
  induction bs with
  | nil => simp
  | cons p bs ih =>
    rcases p with ⟨a, b⟩
    have hab := hbs (a, b) (List.mem_cons_self ..)
    have hbs' : ∀ q ∈ bs, 1 ≤ q.1 ∧ 1 ≤ q.2 := fun q hq => hbs q (List.mem_cons_of_mem _ hq)
    rcases ih hbs' with ⟨hv1_ne, hr_eq, hexp_ih⟩
    set M := sumOfDigitsBlockMatrix a b z
    set v := sumOfDigitsBlockVec bs z
    set r := sumOfDigitsProjectiveRatio bs z
    set f := (M 0 0 + M 0 1) + M 0 1 * r
    set g := (M 1 0 + M 1 1) + M 1 1 * r
    have hf_ne : f ≠ 0 :=
      Complex.slitPlane_ne_zero
        (projective_step_bounds hab.1 hab.2 hz (norm_projectiveRatio_le hbs' hz)).2.1
    have hv2 : v.2 = (1 + r) * v.1 := by
      have : v.2 / v.1 = 1 + r := by linear_combination -hr_eq
      rw [← this, div_mul_cancel₀ _ hv1_ne]
    have hnew1 : M 0 0 * v.1 + M 0 1 * v.2 = f * v.1 := by rw [hv2]; dsimp [f]; ring
    have hnew2 : M 1 0 * v.1 + M 1 1 * v.2 = g * v.1 := by rw [hv2]; dsimp [g]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [sumOfDigitsBlockVec_cons]
      change M 0 0 * v.1 + M 0 1 * v.2 ≠ 0
      rw [hnew1]; exact mul_ne_zero hf_ne hv1_ne
    · rw [sumOfDigitsProjectiveRatio_cons, sumOfDigitsBlockVec_cons]
      change g / f - 1 = (M 1 0 * v.1 + M 1 1 * v.2) / (M 0 0 * v.1 + M 0 1 * v.2) - 1
      rw [hnew1, hnew2, mul_div_mul_right _ _ hv1_ne]
    · rw [sumOfDigitsBlockLogSum_cons, sumOfDigitsBlockVec_cons]
      change Complex.exp (Complex.log f + sumOfDigitsBlockLogSum bs z) = M 0 0 * v.1 + M 0 1 * v.2
      rw [hnew1, Complex.exp_add, Complex.exp_log hf_ne, hexp_ih]

/-- On the closed disk of radius `1 / 4000`, `sumOfDigitsBlockLogSum bs` is a logarithm of the
first coordinate of `sumOfDigitsBlockVec bs`. -/
theorem exp_sumOfDigitsBlockLogSum_eq {bs : List (ℕ × ℕ)} (hbs : ∀ p ∈ bs, 1 ≤ p.1 ∧ 1 ≤ p.2)
    {z : ℂ} (hz : z ∈ Metric.closedBall 0 (1 / 4000 : ℝ)) :
    Complex.exp (sumOfDigitsBlockLogSum bs z) = (sumOfDigitsBlockVec bs z).1 :=
  (exp_logSum_and_ratio_eq hbs (norm_le_of_mem_disk hz)).2.2

end PaperLib.Nat

namespace PaperLib.Complex

/-! ### Section 4: Cauchy Cubic Taylor Remainder Bound -/

private lemma taylor_term_eq (H : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    (n.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ n H 0 (fun _ => z) =
      (n.factorial : ℂ)⁻¹ * iteratedDeriv n H 0 * z ^ n := by
  have hsmul : iteratedFDeriv ℂ n H 0 (fun _ => z) = z ^ n * iteratedDeriv n H 0 := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
    have h1 : (fun _ : Fin n => z) = fun _ : Fin n => z • (1 : ℂ) := by ext; simp
    rw [h1, ContinuousMultilinearMap.map_smul_univ]; simp
  rw [hsmul, smul_eq_mul]; ring

/-- Cauchy's cubic Taylor remainder bound on the half-disk `‖z‖ ≤ ρ / 2` for a function holomorphic
on the closed disk `closedBall 0 ρ` and bounded in norm by `M`. -/
theorem norm_sub_quadratic_le_of_differentiableOn_closedBall {H : ℂ → ℂ} {ρ M : ℝ}
    (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hdiff : DifferentiableOn ℂ H (Metric.closedBall 0 ρ))
    (hbound : ∀ z ∈ Metric.closedBall 0 ρ, ‖H z‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ ρ / 2) :
    ‖H z - (H 0 + deriv H 0 * z + (2 : ℂ)⁻¹ * iteratedDeriv 2 H 0 * z ^ 2)‖ ≤
      2 * M * (‖z‖ / ρ) ^ 3 := by
  set R : ℝ≥0 := ⟨ρ, hρ.le⟩
  have hR_pos : (0 : ℝ≥0) < R := hρ
  have hdiff_R : DifferentiableOn ℂ H (Metric.closedBall 0 (R : ℝ)) := hdiff
  have hf := hdiff_R.hasFPowerSeriesOnBall hR_pos
  have hz_lt : ‖z‖ < ρ := by linarith
  have hz_eball : z ∈ Metric.eball (0 : ℂ) (R : ENNReal) := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact_mod_cast hz_lt
  have hsum0 := hf.hasSum_iteratedFDeriv hz_eball
  simp only [zero_add] at hsum0
  have hsum : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ * iteratedDeriv n H 0 * z ^ n) (H z) :=
    hsum0.congr_fun fun n => (taylor_term_eq H n z).symm
  have hsum_tail :
      HasSum (fun n : ℕ => ((n + 3).factorial : ℂ)⁻¹ * iteratedDeriv (n + 3) H 0 * z ^ (n + 3))
        (H z - ∑ i ∈ Finset.range 3, (i.factorial : ℂ)⁻¹ * iteratedDeriv i H 0 * z ^ i) :=
    (hasSum_nat_add_iff' 3).mpr hsum
  have hquad :
      ∑ i ∈ Finset.range 3, (i.factorial : ℂ)⁻¹ * iteratedDeriv i H 0 * z ^ i =
        H 0 + deriv H 0 * z + (2 : ℂ)⁻¹ * iteratedDeriv 2 H 0 * z ^ 2 := by
    simp [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial]
  rw [hquad] at hsum_tail
  have hdiffCont : DiffContOnCl ℂ H (Metric.ball 0 ρ) := by
    refine ⟨hdiff.mono Metric.ball_subset_closedBall, ?_⟩
    rw [closure_ball (0 : ℂ) hρ.ne']; exact hdiff.continuousOn
  have hterm : ∀ n : ℕ,
      ‖((n + 3).factorial : ℂ)⁻¹ * iteratedDeriv (n + 3) H 0 * z ^ (n + 3)‖ ≤
        M * (‖z‖ / ρ) ^ 3 * (‖z‖ / ρ) ^ n := by
    intro n
    have hderiv := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      (n + 3) hρ hdiffCont (fun w hw => hbound w (Metric.sphere_subset_closedBall hw))
    have hfact_pos : (0 : ℝ) < ((n + 3).factorial : ℝ) := by positivity
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
    calc
      ((n + 3).factorial : ℝ)⁻¹ * ‖iteratedDeriv (n + 3) H 0‖ * ‖z‖ ^ (n + 3)
          ≤ ((n + 3).factorial : ℝ)⁻¹ * (((n + 3).factorial : ℝ) * M / ρ ^ (n + 3)) *
              ‖z‖ ^ (n + 3) := by gcongr
      _ = M * (‖z‖ / ρ) ^ (n + 3) := by rw [div_pow]; field_simp [hfact_pos.ne', hρ.ne']
      _ = M * (‖z‖ / ρ) ^ 3 * (‖z‖ / ρ) ^ n := by rw [pow_add]; ring
  set q : ℝ := ‖z‖ / ρ
  have hq_nonneg : 0 ≤ q := div_nonneg (norm_nonneg z) hρ.le
  have hq_half : q ≤ 1 / 2 := (div_le_iff₀ hρ).mpr (by linarith)
  have hgeom : HasSum (fun n : ℕ => M * q ^ 3 * q ^ n) (M * q ^ 3 * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq_nonneg (by linarith)).mul_left (M * q ^ 3)
  have hnorm_sum : Summable
      (fun n : ℕ => ‖((n + 3).factorial : ℂ)⁻¹ * iteratedDeriv (n + 3) H 0 * z ^ (n + 3)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgeom.summable
  calc
    ‖H z - (H 0 + deriv H 0 * z + (2 : ℂ)⁻¹ * iteratedDeriv 2 H 0 * z ^ 2)‖
        = ‖∑' n : ℕ, ((n + 3).factorial : ℂ)⁻¹ * iteratedDeriv (n + 3) H 0 * z ^ (n + 3)‖ := by
          rw [hsum_tail.tsum_eq]
    _ ≤ ∑' n : ℕ, ‖((n + 3).factorial : ℂ)⁻¹ * iteratedDeriv (n + 3) H 0 * z ^ (n + 3)‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, M * q ^ 3 * q ^ n := hnorm_sum.tsum_le_tsum hterm hgeom.summable
    _ = M * q ^ 3 * (1 - q)⁻¹ := hgeom.tsum_eq
    _ ≤ M * q ^ 3 * 2 := by
          have hinv : (1 - q)⁻¹ ≤ 2 := by
            rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
          exact mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = 2 * M * (‖z‖ / ρ) ^ 3 := by ring

end PaperLib.Complex

end
