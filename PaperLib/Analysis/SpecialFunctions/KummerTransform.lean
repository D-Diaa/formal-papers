module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import PaperLib.Analysis.SpecialFunctions.ConfluentHypergeometric
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Kummer's First Transformation and Mittag–Leffler Reduction

This module establishes Kummer's first transformation for the confluent hypergeometric function
$${}_1\mathrm{F}_1(a; b; x) = \exp(x)\,{}_1\mathrm{F}_1(b - a; b; -x)$$
and the upper-parameter-$1$ reduction to the two-parameter Mittag–Leffler function
$${}_1\mathrm{F}_1(1; b; x) = \Gamma(b)\,E_{1, b}(x).$$

## Main declarations

* `SpecialFunctions.ascPochhammer_vandermonde_alternating`: alternating Chu–Vandermonde
  identity for the ascending Pochhammer polynomial over any commutative ring.
* `SpecialFunctions.confluentHypergeometric_eq_exp_mul`: Kummer's first transformation
  `₁F₁ a b x = NormedSpace.exp x * ₁F₁ (b - a) b (-x)` over any `RCLike` field `𝕂`
  (covering both `ℝ` and `ℂ`).
* `SpecialFunctions.confluentHypergeometric_one_eq_gamma_mul_mittagLeffler`: reduction of
  `₁F₁ (1 : ℝ) b x` to `Real.Gamma b * Real.mittagLeffler 1 b x` for $b \notin -\mathbb{N}$.
* `Real.mittagLeffler_one_eq_tsum_div_gamma` and `Complex.mittagLeffler_one_eq_tsum_div_gamma`:
  series expansions of $E_{1, \beta}(x)$.
-/

public section

open Filter FormalMultilinearSeries Nat
open scoped Topology

namespace SpecialFunctions

section AlgebraicIdentities

private lemma ascPochhammer_eval_succ_right {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (ascPochhammer R (n + 1)).eval x = (ascPochhammer R n).eval x * (x + (n : R)) := by
  rw [ascPochhammer_succ_eval, mul_comm]

private lemma ascPochhammer_eval_succ_left {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (ascPochhammer R (n + 1)).eval x = x * (ascPochhammer R n).eval (x + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_eval_succ_right, ih, ascPochhammer_eval_succ_right, mul_assoc]
    congr 1
    push_cast
    ring

private lemma ascPochhammer_eval_add {R : Type*} [CommRing R] (k m : ℕ) (x : R) :
    (ascPochhammer R (k + m)).eval x =
      (ascPochhammer R k).eval x * (ascPochhammer R m).eval (x + (k : R)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, ascPochhammer_eval_succ_right, ih, ascPochhammer_eval_succ_right,
      mul_assoc]
    congr 1
    push_cast
    ring

/-- Alternating Chu–Vandermonde identity for the ascending Pochhammer polynomial:
$$\sum_{k=0}^{n} \binom{n}{k} (-1)^k (b - a)_k (b + k)_{n - k} = (a)_n$$
over any commutative ring. -/
theorem ascPochhammer_vandermonde_alternating {R : Type*} [CommRing R] (n : ℕ) (a b : R) :
    (∑ k ∈ Finset.range (n + 1),
      (n.choose k : R) * (-1 : R) ^ k * (ascPochhammer R k).eval (b - a) *
        (ascPochhammer R (n - k)).eval (b + (k : R))) =
      (ascPochhammer R n).eval a := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    have hsplit :
        (∑ k ∈ Finset.range (n + 2),
          ((n + 1).choose k : R) * (-1 : R) ^ k * (ascPochhammer R k).eval (b - a) *
            (ascPochhammer R (n + 1 - k)).eval (b + (k : R))) =
        (∑ k ∈ Finset.range (n + 1),
          (n.choose k : R) * (-1 : R) ^ k * (ascPochhammer R k).eval (b - a) *
            (ascPochhammer R (n + 1 - k)).eval (b + (k : R))) +
        (∑ k ∈ Finset.range (n + 1),
          (n.choose k : R) * (-1 : R) ^ (k + 1) * (ascPochhammer R (k + 1)).eval (b - a) *
            (ascPochhammer R (n - k)).eval (b + ((k + 1 : ℕ) : R))) := by
      have h1 :
          (∑ k ∈ Finset.range (n + 1),
            (n.choose k : R) * (-1 : R) ^ k * (ascPochhammer R k).eval (b - a) *
              (ascPochhammer R (n + 1 - k)).eval (b + (k : R))) =
          ∑ k ∈ Finset.range (n + 2),
            (n.choose k : R) * (-1 : R) ^ k * (ascPochhammer R k).eval (b - a) *
              (ascPochhammer R (n + 1 - k)).eval (b + (k : R)) := by
        rw [Finset.sum_range_succ _ (n + 1)]
        simp
      have h2 :
          (∑ k ∈ Finset.range (n + 1),
            (n.choose k : R) * (-1 : R) ^ (k + 1) * (ascPochhammer R (k + 1)).eval (b - a) *
              (ascPochhammer R (n - k)).eval (b + ((k + 1 : ℕ) : R))) =
          ∑ k ∈ Finset.range (n + 2),
            (if k = 0 then (0 : R) else
              (n.choose (k - 1) : R) * (-1 : R) ^ k * (ascPochhammer R k).eval (b - a) *
                (ascPochhammer R (n + 1 - k)).eval (b + (k : R))) := by
        rw [Finset.sum_range_succ' _ (n + 1)]
        simp
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.choose_succ_succ,
          Nat.cast_add]
        ring
    have hfirst :
        (∑ k ∈ Finset.range (n + 1),
          (n.choose k : R) * (-1 : R) ^ k * (ascPochhammer R k).eval (b - a) *
            (ascPochhammer R (n + 1 - k)).eval (b + (k : R))) =
        (b + (n : R)) * (ascPochhammer R n).eval a := by
      have hterm : ∀ k ∈ Finset.range (n + 1),
          (n.choose k : R) * (-1 : R) ^ k * (ascPochhammer R k).eval (b - a) *
            (ascPochhammer R (n + 1 - k)).eval (b + (k : R)) =
          (b + (n : R)) *
            ((n.choose k : R) * (-1 : R) ^ k * (ascPochhammer R k).eval (b - a) *
              (ascPochhammer R (n - k)).eval (b + (k : R))) := by
        intro k hk
        have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hsub : n + 1 - k = (n - k) + 1 := by omega
        rw [hsub, ascPochhammer_eval_succ_right]
        have hkn_cast : (k : R) + ((n - k : ℕ) : R) = (n : R) := by
          rw [← Nat.cast_add, Nat.add_sub_of_le hk_le]
        have hbn : b + (k : R) + ((n - k : ℕ) : R) = b + (n : R) := by
          rw [add_assoc, hkn_cast]
        rw [hbn]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ih b]
    have hsecond :
        (∑ k ∈ Finset.range (n + 1),
          (n.choose k : R) * (-1 : R) ^ (k + 1) * (ascPochhammer R (k + 1)).eval (b - a) *
            (ascPochhammer R (n - k)).eval (b + ((k + 1 : ℕ) : R))) =
        -(b - a) * (ascPochhammer R n).eval a := by
      have hterm : ∀ k ∈ Finset.range (n + 1),
          (n.choose k : R) * (-1 : R) ^ (k + 1) * (ascPochhammer R (k + 1)).eval (b - a) *
            (ascPochhammer R (n - k)).eval (b + ((k + 1 : ℕ) : R)) =
          -(b - a) *
            ((n.choose k : R) * (-1 : R) ^ k * (ascPochhammer R k).eval ((b + 1) - a) *
              (ascPochhammer R (n - k)).eval ((b + 1) + (k : R))) := by
        intro k _
        rw [pow_succ, ascPochhammer_eval_succ_left]
        have h1 : b - a + 1 = b + 1 - a := by ring
        have h2 : b + ((k + 1 : ℕ) : R) = b + 1 + (k : R) := by push_cast; ring
        rw [h1, h2]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ih (b + 1)]
    rw [hsplit, hfirst, hsecond, ascPochhammer_eval_succ_right]
    ring

end AlgebraicIdentities

section KummerTransformation

variable {𝕂 : Type*} [RCLike 𝕂]

private lemma confluentHypergeometricCoefficient_eq (a b : 𝕂) (n : ℕ) :
    confluentHypergeometricCoefficient a b n =
      (n !⁻¹ : 𝕂) * (ascPochhammer 𝕂 n).eval a * ((ascPochhammer 𝕂 n).eval b)⁻¹ := rfl

/-- **Kummer's first transformation** for the confluent hypergeometric function:
$${}_1\mathrm{F}_1(a; b; x) = \exp(x)\,{}_1\mathrm{F}_1(b - a; b; -x)$$
for all $a, b \in \mathbb{K}$ with $b \notin -\mathbb{N}$ and all $x \in \mathbb{K}$
(covering both $\mathbb{R}$ and $\mathbb{C}$). -/
theorem confluentHypergeometric_eq_exp_mul {a b : 𝕂} (hb : ∀ kn : ℕ, (kn : 𝕂) ≠ -b) (x : 𝕂) :
    ₁F₁ a b x = NormedSpace.exp x * ₁F₁ (b - a) b (-x) := by
  have hsum_exp : Summable (fun j : ℕ ↦ ‖(j !⁻¹ : 𝕂) • x ^ j‖) := by
    have h1 := (NormedSpace.expSeries_hasSum_exp (𝕂 := 𝕂) x).summable.norm
    refine h1.congr fun j ↦ ?_
    rw [NormedSpace.expSeries_apply_eq]
  have hsum_hyp : Summable
      (fun k : ℕ ↦ ‖confluentHypergeometricCoefficient (b - a) b k • (-x) ^ k‖) :=
    (summable_confluentHypergeometric (𝔸 := 𝕂) (b - a) b hb (-x)).norm
  have hcauchy :
      (∑' j : ℕ, (j !⁻¹ : 𝕂) • x ^ j) *
        (∑' k : ℕ, confluentHypergeometricCoefficient (b - a) b k • (-x) ^ k) =
      ∑' n : ℕ, ∑ p ∈ Finset.antidiagonal n,
        ((p.1 !⁻¹ : 𝕂) • x ^ p.1) *
          (confluentHypergeometricCoefficient (b - a) b p.2 • (-x) ^ p.2) :=
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsum_exp hsum_hyp
  rw [NormedSpace.exp_eq_tsum (𝕂 := 𝕂), confluentHypergeometric_eq_tsum,
    confluentHypergeometric_eq_tsum]
  dsimp only
  rw [hcauchy]
  refine tsum_congr fun n ↦ ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ ((i !⁻¹ : 𝕂) • x ^ i) *
      (confluentHypergeometricCoefficient (b - a) b j • (-x) ^ j)) n,
    ← Finset.sum_range_reflect]
  have hbn_ne : (ascPochhammer 𝕂 n).eval b ≠ 0 :=
    (ascPochhammer_eval_eq_zero_iff n b).not.2 (by push Not; exact fun k _ ↦ hb k)
  have hfn_ne : (n ! : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hanti : ∀ k ∈ Finset.range (n + 1),
      (((n.succ - 1 - k)!⁻¹ : 𝕂) • x ^ (n.succ - 1 - k)) *
        (confluentHypergeometricCoefficient (b - a) b (n - (n.succ - 1 - k)) •
          (-x) ^ (n - (n.succ - 1 - k))) =
      (((n !⁻¹ : 𝕂) * ((ascPochhammer 𝕂 n).eval b)⁻¹) *
        ((n.choose k : 𝕂) * (-1 : 𝕂) ^ k * (ascPochhammer 𝕂 k).eval (b - a) *
          (ascPochhammer 𝕂 (n - k)).eval (b + (k : 𝕂)))) • x ^ n := by
    intro k hk
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub1 : n.succ - 1 - k = n - k := by omega
    have hsub2 : n - (n - k) = k := by omega
    rw [hsub1, hsub2]
    have hpoch_add : (ascPochhammer 𝕂 n).eval b =
        (ascPochhammer 𝕂 k).eval b * (ascPochhammer 𝕂 (n - k)).eval (b + (k : 𝕂)) := by
      have hkn : k + (n - k) = n := Nat.add_sub_of_le hk_le
      simpa [hkn] using ascPochhammer_eval_add k (n - k) b
    have hbk_ne : (ascPochhammer 𝕂 k).eval b ≠ 0 :=
      (ascPochhammer_eval_eq_zero_iff k b).not.2 (by push Not; exact fun j _ ↦ hb j)
    have hchoose : (n.choose k : 𝕂) * (k ! : 𝕂) * ((n - k)! : 𝕂) = (n ! : 𝕂) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk_le
    have hfk_ne : (k ! : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hfnk_ne : ((n - k)! : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have hxpow : x ^ (n - k) * (-x) ^ k = (-1 : 𝕂) ^ k • x ^ n := by
      rw [neg_pow, Algebra.smul_def, map_pow, map_neg, map_one]
      calc x ^ (n - k) * ((-1 : 𝕂) ^ k * x ^ k)
          = (-1 : 𝕂) ^ k * (x ^ (n - k) * x ^ k) := by ring
        _ = (-1 : 𝕂) ^ k * x ^ n := by rw [← pow_add, Nat.sub_add_cancel hk_le]
    rw [smul_mul_smul_comm, hxpow, smul_smul, confluentHypergeometricCoefficient_eq]
    congr 1
    have hchoose_ne : (n.choose k : 𝕂) ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_mul] at hchoose
      exact hfn_ne hchoose.symm
    have hbnk_ne : (ascPochhammer 𝕂 (n - k)).eval (b + (k : 𝕂)) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hpoch_add
      exact hbn_ne hpoch_add
    rw [hpoch_add, ← hchoose]
    field_simp [hfn_ne, hfk_ne, hfnk_ne, hbk_ne, hbnk_ne, hchoose_ne]
  rw [Finset.sum_congr rfl hanti, ← Finset.sum_smul, ← Finset.mul_sum,
    ascPochhammer_vandermonde_alternating, confluentHypergeometricCoefficient_eq]
  congr 1
  ring

/-- Upper-parameter-$1$ reduction of the real confluent hypergeometric function to the
two-parameter Mittag–Leffler function:
$${}_1\mathrm{F}_1(1; b; x) = \Gamma(b)\,E_{1, b}(x)$$
whenever $b \notin -\mathbb{N}$. -/
theorem confluentHypergeometric_one_eq_gamma_mul_mittagLeffler {b : ℝ}
    (hb : ∀ kn : ℕ, (kn : ℝ) ≠ -b) (x : ℝ) :
    ₁F₁ (1 : ℝ) b x = Real.Gamma b * Real.mittagLeffler 1 b x := by
  have hGb_ne : Real.Gamma b ≠ 0 := by
    rw [ne_eq, Real.Gamma_eq_zero_iff]
    rintro ⟨m, h⟩
    exact hb m (by linarith)
  have hpoch_gamma : ∀ n : ℕ, (ascPochhammer ℝ n).eval b * Real.Gamma b =
      Real.Gamma (1 * (n : ℝ) + b) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hbn_ne : (n : ℝ) + b ≠ 0 := by
        intro h
        exact hb n (by linarith)
      rw [ascPochhammer_eval_succ_right, mul_comm ((ascPochhammer ℝ n).eval b), mul_assoc, ih,
        one_mul, one_mul, Nat.cast_add, Nat.cast_one,
        show (n : ℝ) + 1 + b = (n : ℝ) + b + 1 by ring, Real.Gamma_add_one hbn_ne]
      ring
  have hml := Real.hasSum_mittagLeffler zero_lt_one b x
  rw [confluentHypergeometric_eq_tsum]
  dsimp only
  rw [← hml.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hp1 : (ascPochhammer ℝ n).eval (1 : ℝ) = (n.factorial : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ascPochhammer_eval_succ_right, ih, Nat.factorial_succ, Nat.cast_mul]
      push_cast
      ring
  have hfn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpn_ne : (ascPochhammer ℝ n).eval b ≠ 0 :=
    (ascPochhammer_eval_eq_zero_iff n b).not.2 (by push Not; exact fun k _ ↦ hb k)
  have hpg' : (ascPochhammer ℝ n).eval b * Real.Gamma b = Real.Gamma ((n : ℝ) + b) := by
    simpa only [one_mul] using hpoch_gamma n
  rw [confluentHypergeometricCoefficient_eq, hp1, smul_eq_mul, inv_mul_cancel₀ hfn_ne, one_mul,
    one_mul, ← hpg']
  field_simp [hpn_ne, hGb_ne]

end KummerTransformation

end SpecialFunctions

namespace Real

/-- Series expansion of the two-parameter Mittag–Leffler function $E_{1, \beta}(x)$ at
first parameter $1$. -/
theorem mittagLeffler_one_eq_tsum_div_gamma (β x : ℝ) :
    Real.mittagLeffler 1 β x = ∑' n : ℕ, x ^ n / Real.Gamma ((n : ℝ) + β) := by
  simpa only [one_mul] using (Real.hasSum_mittagLeffler zero_lt_one β x).tsum_eq.symm

end Real

namespace Complex

/-- Series expansion of the complex two-parameter Mittag–Leffler function $E_{1, \beta}(z)$ at
first parameter $1$. -/
theorem mittagLeffler_one_eq_tsum_div_gamma (β z : ℂ) :
    Complex.mittagLeffler 1 β z = ∑' n : ℕ, z ^ n / Complex.Gamma ((n : ℂ) + β) := by
  have hpos : (0 : ℝ) < (1 : ℂ).re := by norm_num
  simpa only [one_mul] using (Complex.hasSum_mittagLeffler hpos β z).tsum_eq.symm

end Complex
