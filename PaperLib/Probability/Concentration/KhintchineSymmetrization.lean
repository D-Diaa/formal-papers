/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Distributions.RademacherProduct
public import PaperLib.Probability.EmpiricalProcess.Symmetrization

import PaperLib.Analysis.BanachLocalTheory.Kahane

/-!
# Khintchine Inequalities, Giné–Zinn Symmetrization, Massart Bound, and Contraction

This module establishes the core analytic and empirical-process inequalities for Rademacher sums
on the canonical Boolean product space `(Fin n → Bool, rademacherProductMeasure n)`, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Scalar Khintchine inequalities**: Littlewood's elementary `L¹–L²–L⁴` lower bound with
   constant `1 / √3`, the sharp Latała–Oleszkiewicz lower bound `(1 / √2) ‖a‖₂ ≤ R_p(a)` for
   `p ≥ 1` (improving to `1` for `p ≥ 2`) with a `Fin 2` sharpness witness, and upper bounds
   `1` (`0 < p ≤ 2`), `√(2 ⌈p / 2⌉₊ - 1)` (`p > 2`), and `√2 · √p` (`p ≥ 2`).
2. **Empirical and population Rademacher complexities**: definitions on `rademacherProductMeasure n`
   bridged to `PaperLib.Probability.EmpiricalProcess.Symmetrization`, together with empty-set,
   singleton, nonnegativity, monotonicity, and convex-hull invariance properties.
3. **Giné–Zinn symmetrization, Massart's finite-class lemma, and Ledoux–Talagrand contraction**:
   one- and two-sided symmetrization bounds, Euclidean-radius and bounded-class Massart bounds,
   and Lipschitz contraction principles.

## Main definitions

* `PaperLib.Probability.rademacherComplexity`,
  `PaperLib.Probability.empiricalRademacherComplexity`,
  `PaperLib.Probability.absEmpiricalRademacherComplexity`,
  `PaperLib.Probability.populationRademacherComplexity`,
  `PaperLib.Probability.absPopulationRademacherComplexity`:
  coordinate-free, empirical, and population Rademacher complexities defined via
  `rademacherProductMeasure n`.

## Main results

* `PaperLib.Probability.khintchine_l1_l2_l4_lower`,
  `PaperLib.Probability.khintchine_lower`,
  `PaperLib.Probability.khintchine_lower_of_two_le`,
  `PaperLib.Probability.khintchine_upper_ceil`,
  `PaperLib.Probability.khintchine_upper_of_le_two`,
  `PaperLib.Probability.khintchine_upper`,
  `PaperLib.Probability.khintchine_lower_sharp_fin_two`:
  two-sided scalar Khintchine moment inequalities and `Fin 2` lower-constant sharpness.
* `PaperLib.Probability.rademacherComplexity_eq_empiricalProcess`,
  `PaperLib.Probability.empiricalRademacherComplexity_eq_empiricalProcess`,
  `PaperLib.Probability
    .absEmpiricalRademacherComplexity_eq_empiricalProcess`,
  `PaperLib.Probability.populationRademacherComplexity_eq_empiricalProcess`,
  `PaperLib.Probability
    .absPopulationRademacherComplexity_eq_empiricalProcess`,
  `PaperLib.Probability
    .empiricalRademacherComplexity_eq_rademacherComplexity`,
  `PaperLib.Probability.rademacherComplexity_empty`,
  `PaperLib.Probability.empiricalRademacherComplexity_empty`,
  `PaperLib.Probability.empiricalRademacherComplexity_singleton`,
  `PaperLib.Probability.empiricalRademacherComplexity_nonneg`,
  `PaperLib.Probability.empiricalRademacherComplexity_mono`,
  `PaperLib.Probability.empiricalRademacherComplexity_convexHull`:
  bridges to empirical-process complexities on `(Fin n → ℤˣ)` and algebraic calculus.
* `PaperLib.Probability.gine_zinn_symmetrization`,
  `PaperLib.Probability.gine_zinn_symmetrization_finset`,
  `PaperLib.Probability.gine_zinn_symmetrization_abs`:
  Giné–Zinn symmetrization inequalities `𝔼[sup_{f ∈ ℱ} (P_n f - P f)] ≤ 2 · 𝔼[R_n(ℱ)]`.
* `PaperLib.Probability.massart_finite_class_bound`,
  `PaperLib.Probability.massart_finite_class_bound_of_radius`,
  `PaperLib.Probability.massart_empirical_finset_bound`:
  Massart's finite-class bounds `R_n(A) ≤ max_{a ∈ A} ‖a‖₂ · √(2 log |A|) / n`.
* `PaperLib.Probability.ledoux_talagrand_contraction`,
  `PaperLib.Probability.ledoux_talagrand_contraction_abs`,
  `PaperLib.Probability.ledoux_talagrand_contraction_abs_of_symm`:
  Ledoux–Talagrand Lipschitz contraction principles `R_n(φ ∘ ℱ) ≤ L · R_n(ℱ)`.

## References

* A. Khintchine, *Über dyadische Brüche* (1923), Math. Z. 18, 109–116, doi:10.1007/bf01192399.
* U. Haagerup, *The best constants in the Khintchine inequality* (1981), Studia Math. 70(3),
  231–283, doi:10.4064/sm-70-3-231-283.
* E. Giné and J. Zinn, *Some limit theorems for empirical processes* (1984), Ann. Probab. 12(4),
  929–989, doi:10.1214/aop/1176993138.
* M. Ledoux and M. Talagrand, *Probability in Banach Spaces* (1991), Springer,
  doi:10.1007/978-3-642-20212-4.
* P. Massart, *Some applications of concentration inequalities to statistics* (2000), Ann. Fac.
  Sci. Toulouse Math. 9(2), 245–303, doi:10.5802/afst.961.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence* (2013), Oxford University Press, Chapters 6 and 11,
  doi:10.1093/acprof:oso/9780199535255.001.0001, ISBN 978-0-19-953525-5.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][vershynin2018high] (2018), Cambridge Series in Statistical and Probabilistic Mathematics
  47, Section 2.6, ISBN 9781108415194.

## Tags

Khintchine inequality, Rademacher complexity, Giné–Zinn symmetrization, Massart lemma,
Ledoux–Talagrand contraction
-/

public section

noncomputable section

open Filter Finset MeasureTheory Real Set
open PaperLib.BanachLocalTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace PaperLib.Probability

/-! ### Scalar Khintchine Inequalities -/

private lemma norm_toLp_two_eq_sqrt_sum_sq {n : ℕ} (a : Fin n → ℝ) :
    ‖WithLp.toLp 2 a‖ = Real.sqrt (∑ i : Fin n, a i ^ 2) := by
  rw [PiLp.norm_eq_of_L2]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

private lemma integral_abs_rademacherSum_rpow_eq_rademacherMoment {n : ℕ} (p : ℝ)
    (a : Fin n → ℝ) :
    (∫ ε, |∑ i : Fin n, boolToSign (ε i) * a i| ^ p ∂(rademacherProductMeasure n)) ^ (1 / p) =
      TauCeti.rademacherMomentKhintchine p a := by
  rw [TauCeti.rademacherMoment_def_khintchine, one_div]
  congr 1
  rw [integral_rademacherProductMeasure_eq_expect_units n
    (fun s : Fin n → ℝ ↦ |∑ i : Fin n, s i * a i| ^ p)]
  refine Finset.expect_congr rfl fun u _ ↦ ?_
  congr 1
  rw [Real.norm_eq_abs]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]

private lemma rademacherProductMeasure_sq_le_mul_of_expect {n : ℕ}
    (f g : (Fin n → Bool) → ℝ) :
    (∫ ε, f ε * g ε ∂(rademacherProductMeasure n)) ^ 2 ≤
      (∫ ε, f ε ^ 2 ∂(rademacherProductMeasure n)) *
        (∫ ε, g ε ^ 2 ∂(rademacherProductMeasure n)) := by
  simp_rw [integral_rademacherProductMeasure_eq_expect]
  exact Finset.expect_mul_sq_le_sq_mul_sq Finset.univ f g

/-- **Littlewood `L¹–L²–L⁴` Khintchine lower bound**: proved directly from Parseval's identity
and the fourth-moment inequality `𝔼[(∑ ε_i a_i)^4] ≤ 3 ‖a‖₂⁴` via two applications of
Cauchy–Schwarz. -/
theorem khintchine_l1_l2_l4_lower {n : ℕ} (a : Fin n → ℝ) :
    (1 / Real.sqrt 3) * Real.sqrt (∑ i : Fin n, a i ^ 2) ≤
      ∫ ε, |∑ i : Fin n, boolToSign (ε i) * a i| ∂(rademacherProductMeasure n) := by
  -- Step 1: Express the 2nd and 4th moments via Parseval's identity and the 4th-moment bound.
  set S : (Fin n → Bool) → ℝ := fun ε ↦ |∑ i : Fin n, boolToSign (ε i) * a i|
  have hS_nn : ∀ ε, 0 ≤ S ε := fun ε ↦ abs_nonneg _
  set m1 : ℝ := ∫ ε, S ε ∂(rademacherProductMeasure n)
  set m2 : ℝ := ∫ ε, S ε ^ 2 ∂(rademacherProductMeasure n)
  set m3 : ℝ := ∫ ε, S ε ^ 3 ∂(rademacherProductMeasure n)
  set m4 : ℝ := ∫ ε, S ε ^ 4 ∂(rademacherProductMeasure n)
  have hm1_nn : 0 ≤ m1 := integral_nonneg hS_nn
  have hm2_eq : m2 = ∑ i : Fin n, a i ^ 2 := by
    have hsq : (fun ε : Fin n → Bool ↦ S ε ^ 2) =
        fun ε ↦ (∑ i : Fin n, a i * boolToSign (ε i)) ^ 2 := by
      ext ε
      simp only [S, sq_abs]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    simp only [m2, hsq, integral_sq_rademacherSum]
  have hm4_le : m4 ≤ 3 * m2 ^ 2 := by
    have h4 : (fun ε : Fin n → Bool ↦ S ε ^ 4) =
        fun ε ↦ (∑ i : Fin n, a i * boolToSign (ε i)) ^ 4 := by
      ext ε
      have habs : |∑ i : Fin n, boolToSign (ε i) * a i| ^ 4 =
          (∑ i : Fin n, boolToSign (ε i) * a i) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      simp only [S, habs]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [show m4 = ∫ ε, (∑ i : Fin n, a i * boolToSign (ε i)) ^ 4 ∂(rademacherProductMeasure n)
      from by simp only [m4, h4], hm2_eq]
    exact integral_pow_four_rademacherSum_le a
  -- Step 2: Apply Cauchy–Schwarz to `S^{1/2} · S^{3/2}` and `S · S^2`.
  have hcs1 : m2 ^ 2 ≤ m1 * m3 := by
    have h := rademacherProductMeasure_sq_le_mul_of_expect
      (fun ε ↦ Real.sqrt (S ε)) (fun ε ↦ S ε * Real.sqrt (S ε))
    have hlhs : (∫ ε, Real.sqrt (S ε) * (S ε * Real.sqrt (S ε)) ∂(rademacherProductMeasure n)) =
        m2 := by
      refine integral_congr_ae (ae_of_all _ fun ε ↦ ?_)
      have hsq : Real.sqrt (S ε) * Real.sqrt (S ε) = S ε := Real.mul_self_sqrt (hS_nn ε)
      calc Real.sqrt (S ε) * (S ε * Real.sqrt (S ε))
          = S ε * (Real.sqrt (S ε) * Real.sqrt (S ε)) := by ring
        _ = S ε ^ 2 := by rw [hsq, sq]
    have hr1 : (∫ ε, Real.sqrt (S ε) ^ 2 ∂(rademacherProductMeasure n)) = m1 :=
      integral_congr_ae (ae_of_all _ fun ε ↦ Real.sq_sqrt (hS_nn ε))
    have hr2 : (∫ ε, (S ε * Real.sqrt (S ε)) ^ 2 ∂(rademacherProductMeasure n)) = m3 := by
      refine integral_congr_ae (ae_of_all _ fun ε ↦ ?_)
      dsimp only
      rw [mul_pow, Real.sq_sqrt (hS_nn ε)]
      ring
    rwa [hlhs, hr1, hr2] at h
  have hcs2 : m3 ^ 2 ≤ m2 * m4 := by
    have h := rademacherProductMeasure_sq_le_mul_of_expect S (fun ε ↦ S ε ^ 2)
    have hlhs : (∫ ε, S ε * S ε ^ 2 ∂(rademacherProductMeasure n)) = m3 :=
      integral_congr_ae (ae_of_all _ fun ε ↦ by ring)
    have hr2 : (∫ ε, (S ε ^ 2) ^ 2 ∂(rademacherProductMeasure n)) = m4 :=
      integral_congr_ae (ae_of_all _ fun ε ↦ by ring)
    rwa [hlhs, hr2] at h
  -- Step 3: Chain the interpolation bounds to conclude `m2 ≤ 3 * m1^2` and take square roots.
  have hm2_nn : 0 ≤ m2 := by
    rw [hm2_eq]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hm2_le : m2 ≤ 3 * m1 ^ 2 := by
    by_cases hm2_zero : m2 = 0
    · rw [hm2_zero]
      positivity
    · have hm2_pos : 0 < m2 := lt_of_le_of_ne hm2_nn (Ne.symm hm2_zero)
      have hpow4 : m2 ^ 4 ≤ m1 ^ 2 * (m2 * m4) := by
        calc m2 ^ 4 = (m2 ^ 2) ^ 2 := by ring
          _ ≤ (m1 * m3) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
          _ = m1 ^ 2 * m3 ^ 2 := mul_pow m1 m3 2
          _ ≤ m1 ^ 2 * (m2 * m4) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg m1)
      have hpow4' : m2 ^ 4 ≤ m2 ^ 3 * (3 * m1 ^ 2) := by
        calc m2 ^ 4 ≤ m1 ^ 2 * (m2 * m4) := hpow4
          _ ≤ m1 ^ 2 * (m2 * (3 * m2 ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm4_le hm2_nn) (sq_nonneg m1)
          _ = m2 ^ 3 * (3 * m1 ^ 2) := by ring
      have hpow3_pos : 0 < m2 ^ 3 := pow_pos hm2_pos 3
      have hmul : m2 ^ 3 * m2 ≤ m2 ^ 3 * (3 * m1 ^ 2) := by
        simpa [pow_succ] using hpow4'
      exact le_of_mul_le_mul_left hmul hpow3_pos
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  rw [← hm2_eq, one_div, inv_mul_eq_div, div_le_iff₀ hsqrt3_pos]
  refine (sq_le_sq₀ (Real.sqrt_nonneg m2) (mul_nonneg hm1_nn hsqrt3_pos.le)).1 ?_
  rw [Real.sq_sqrt hm2_nn, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  linarith

/-- **Sharp lower scalar Khintchine inequality**: for every `p ≥ 1` (in particular `1 ≤ p < 2`)
and every coefficient vector `a : Fin n → ℝ`,
`(1 / √2) ‖a‖₂ ≤ (𝔼 |∑ i, ε_i a_i|^p)^{1/p}`. -/
theorem khintchine_lower {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (a : Fin n → ℝ) :
    (1 / Real.sqrt 2) * Real.sqrt (∑ i : Fin n, a i ^ 2) ≤
      (∫ ε, |∑ i : Fin n, boolToSign (ε i) * a i| ^ p ∂(rademacherProductMeasure n)) ^ (1 / p) := by
  rw [← norm_toLp_two_eq_sqrt_sum_sq, integral_abs_rademacherSum_rpow_eq_rademacherMoment]
  exact (one_div_sqrt_two_mul_norm_toLp_two_le_rademacherMoment_one a).trans
    (TauCeti.rademacherMoment_mono zero_lt_one hp a)

/-- For `p ≥ 2`, the lower scalar Khintchine inequality holds with sharp constant `1`. -/
theorem khintchine_lower_of_two_le {n : ℕ} {p : ℝ} (hp : 2 ≤ p) (a : Fin n → ℝ) :
    Real.sqrt (∑ i : Fin n, a i ^ 2) ≤
      (∫ ε, |∑ i : Fin n, boolToSign (ε i) * a i| ^ p ∂(rademacherProductMeasure n)) ^ (1 / p) := by
  rw [← norm_toLp_two_eq_sqrt_sum_sq, integral_abs_rademacherSum_rpow_eq_rademacherMoment]
  have h := khintchineLowerConst_mul_norm_toLp_two_le_rademacherMoment
    (by linarith : (1 : ℝ) ≤ p) a
  rwa [khintchineLowerConst_of_two_le hp, one_mul] at h

/-- **Tight ceiling-constant upper scalar Khintchine inequality** for `p > 2`:
`(𝔼 |∑ i, ε_i a_i|^p)^{1/p} ≤ √(2 ⌈p / 2⌉₊ - 1) ‖a‖₂`. -/
theorem khintchine_upper_ceil {n : ℕ} {p : ℝ} (hp : 2 < p) (a : Fin n → ℝ) :
    (∫ ε, |∑ i : Fin n, boolToSign (ε i) * a i| ^ p ∂(rademacherProductMeasure n)) ^ (1 / p) ≤
      Real.sqrt (2 * (⌈p / 2⌉₊ : ℝ) - 1) * Real.sqrt (∑ i : Fin n, a i ^ 2) := by
  rw [← norm_toLp_two_eq_sqrt_sum_sq, integral_abs_rademacherSum_rpow_eq_rademacherMoment]
  have h := rademacherMoment_le_khintchineUpperConst_mul_norm_toLp_two
    (by linarith : (1 : ℝ) ≤ p) a
  rwa [khintchineUpperConst_of_two_lt hp] at h

/-- For `0 < p ≤ 2`, the upper scalar Khintchine inequality holds with sharp constant `1`. -/
theorem khintchine_upper_of_le_two {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) (a : Fin n → ℝ) :
    (∫ ε, |∑ i : Fin n, boolToSign (ε i) * a i| ^ p ∂(rademacherProductMeasure n)) ^ (1 / p) ≤
      Real.sqrt (∑ i : Fin n, a i ^ 2) := by
  rw [← norm_toLp_two_eq_sqrt_sum_sq, integral_abs_rademacherSum_rpow_eq_rademacherMoment,
    ← TauCeti.rademacherSecondMoment_eq_norm_toLp_two ℝ a,
    ← TauCeti.rademacherMoment_two_eq_rademacherSecondMoment]
  exact TauCeti.rademacherMoment_mono hp0 hp2 a

/-- **Upper scalar Khintchine inequality**: for every `p ≥ 2` and every `a : Fin n → ℝ`,
`(𝔼 |∑ i, ε_i a_i|^p)^{1/p} ≤ √2 · √p · ‖a‖₂`. -/
theorem khintchine_upper {n : ℕ} {p : ℝ} (hp : 2 ≤ p) (a : Fin n → ℝ) :
    (∫ ε, |∑ i : Fin n, boolToSign (ε i) * a i| ^ p ∂(rademacherProductMeasure n)) ^ (1 / p) ≤
      Real.sqrt 2 * Real.sqrt p * Real.sqrt (∑ i : Fin n, a i ^ 2) := by
  have hsqrt_le : Real.sqrt (2 * p) = Real.sqrt 2 * Real.sqrt p :=
    Real.sqrt_mul zero_le_two p
  by_cases hp2 : p = 2
  · subst hp2
    have h1 := khintchine_upper_of_le_two two_pos le_rfl a
    have hmul : (1 : ℝ) ≤ Real.sqrt 2 * Real.sqrt 2 := by
      rw [Real.mul_self_sqrt zero_le_two]
      norm_num
    calc (∫ ε, |∑ i : Fin n, boolToSign (ε i) * a i| ^ (2 : ℝ)
            ∂(rademacherProductMeasure n)) ^ (1 / (2 : ℝ))
        ≤ 1 * Real.sqrt (∑ i : Fin n, a i ^ 2) := by simpa using h1
      _ ≤ Real.sqrt 2 * Real.sqrt 2 * Real.sqrt (∑ i : Fin n, a i ^ 2) :=
          mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg _)
  · have hlt : 2 < p := lt_of_le_of_ne hp (Ne.symm hp2)
    have hceil : (⌈p / 2⌉₊ : ℝ) < p / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hbound : 2 * (⌈p / 2⌉₊ : ℝ) - 1 ≤ 2 * p := by linarith
    calc (∫ ε, |∑ i : Fin n, boolToSign (ε i) * a i| ^ p ∂(rademacherProductMeasure n)) ^ (1 / p)
        ≤ Real.sqrt (2 * (⌈p / 2⌉₊ : ℝ) - 1) * Real.sqrt (∑ i : Fin n, a i ^ 2) :=
            khintchine_upper_ceil hlt a
      _ ≤ Real.sqrt (2 * p) * Real.sqrt (∑ i : Fin n, a i ^ 2) :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hbound) (Real.sqrt_nonneg _)
      _ = Real.sqrt 2 * Real.sqrt p * Real.sqrt (∑ i : Fin n, a i ^ 2) := by rw [hsqrt_le]

/-! ### Empirical and Population Rademacher Complexities -/

/-- Coordinate-free one-sided Rademacher complexity of `A ⊆ Fin n → ℝ` under
`rademacherProductMeasure n`. -/
def rademacherComplexity {n : ℕ} (A : Set (Fin n → ℝ)) : ℝ :=
  ∫ ε, sSup ((fun a : Fin n → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, boolToSign (ε i) * a i) '' A)
    ∂(rademacherProductMeasure n)

/-- Definitional expansion of `rademacherComplexity`. -/
lemma rademacherComplexity_def {n : ℕ} (A : Set (Fin n → ℝ)) :
    rademacherComplexity A =
      ∫ ε, sSup ((fun a : Fin n → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, boolToSign (ε i) * a i) '' A)
        ∂(rademacherProductMeasure n) := by rfl

/-- One-sided empirical Rademacher complexity of a function class `ℱ ⊆ α → ℝ` on sample
`x : Fin n → α`, defined as expectation over `rademacherProductMeasure n`. -/
def empiricalRademacherComplexity {α : Type*} {n : ℕ} (ℱ : Set (α → ℝ)) (x : Fin n → α) : ℝ :=
  ∫ ε, sSup ((fun f : α → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, boolToSign (ε i) * f (x i)) '' ℱ)
    ∂(rademacherProductMeasure n)

/-- Definitional expansion of `empiricalRademacherComplexity`. -/
lemma empiricalRademacherComplexity_def {α : Type*} {n : ℕ} (ℱ : Set (α → ℝ)) (x : Fin n → α) :
    empiricalRademacherComplexity ℱ x =
      ∫ ε, sSup ((fun f : α → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, boolToSign (ε i) * f (x i)) '' ℱ)
        ∂(rademacherProductMeasure n) := by rfl

/-- Two-sided (absolute) empirical Rademacher complexity of `ℱ ⊆ α → ℝ` on `x : Fin n → α`. -/
def absEmpiricalRademacherComplexity {α : Type*} {n : ℕ} (ℱ : Set (α → ℝ)) (x : Fin n → α) : ℝ :=
  ∫ ε, sSup ((fun f : α → ℝ ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, boolToSign (ε i) * f (x i)|) '' ℱ)
    ∂(rademacherProductMeasure n)

/-- Definitional expansion of `absEmpiricalRademacherComplexity`. -/
lemma absEmpiricalRademacherComplexity_def {α : Type*} {n : ℕ} (ℱ : Set (α → ℝ))
    (x : Fin n → α) :
    absEmpiricalRademacherComplexity ℱ x =
      ∫ ε, sSup ((fun f : α → ℝ ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, boolToSign (ε i) * f (x i)|) '' ℱ)
        ∂(rademacherProductMeasure n) := by rfl

/-- One-sided population Rademacher complexity of `ℱ ⊆ α → ℝ` for `n` i.i.d. draws from `P`. -/
def populationRademacherComplexity {α : Type*} [MeasurableSpace α] (n : ℕ) (P : Measure α)
    (ℱ : Set (α → ℝ)) : ℝ :=
  ∫ x : Fin n → α, empiricalRademacherComplexity ℱ x ∂(Measure.pi fun _ : Fin n ↦ P)

/-- Definitional expansion of `populationRademacherComplexity`. -/
lemma populationRademacherComplexity_def {α : Type*} [MeasurableSpace α] (n : ℕ) (P : Measure α)
    (ℱ : Set (α → ℝ)) :
    populationRademacherComplexity n P ℱ =
      ∫ x : Fin n → α, empiricalRademacherComplexity ℱ x ∂(Measure.pi fun _ : Fin n ↦ P) := by rfl

/-- Two-sided (absolute) population Rademacher complexity of `ℱ ⊆ α → ℝ` for `n` i.i.d. draws
from `P`. -/
def absPopulationRademacherComplexity {α : Type*} [MeasurableSpace α] (n : ℕ) (P : Measure α)
    (ℱ : Set (α → ℝ)) : ℝ :=
  ∫ x : Fin n → α, absEmpiricalRademacherComplexity ℱ x ∂(Measure.pi fun _ : Fin n ↦ P)

/-- Definitional expansion of `absPopulationRademacherComplexity`. -/
lemma absPopulationRademacherComplexity_def {α : Type*} [MeasurableSpace α] (n : ℕ)
    (P : Measure α) (ℱ : Set (α → ℝ)) :
    absPopulationRademacherComplexity n P ℱ =
      ∫ x : Fin n → α, absEmpiricalRademacherComplexity ℱ x ∂(Measure.pi fun _ : Fin n ↦ P) := by
  rfl

private lemma integral_rademacherProductMeasure_eq_expect_units_classical (n : ℕ)
    (f : (Fin n → ℝ) → ℝ) :
    ∫ ε, f (fun i ↦ boolToSign (ε i)) ∂(rademacherProductMeasure n) =
      let _ := Classical.decEq (Fin n)
      𝔼 u : Fin n → ℤˣ, f (fun i ↦ ((u i : ℤ) : ℝ)) := by
  rw [integral_rademacherProductMeasure_eq_expect_units]
  have h : @Pi.instFintype (Fin n) (fun _ ↦ ℤˣ) (instDecidableEqFin n) _ _ =
      @Pi.instFintype (Fin n) (fun _ ↦ ℤˣ) (Classical.decEq (Fin n)) _ _ :=
    Subsingleton.elim _ _
  rw [h]

/-- Bridge from `PaperLib.Probability.rademacherComplexity` to
`ProbabilityTheory.rademacherComplexity`. -/
theorem rademacherComplexity_eq_empiricalProcess {n : ℕ} (A : Set (Fin n → ℝ)) :
    rademacherComplexity A = _root_.ProbabilityTheory.rademacherComplexity A := by
  rw [rademacherComplexity_def, _root_.ProbabilityTheory.rademacherComplexity_def,
    integral_rademacherProductMeasure_eq_expect_units_classical n
      (fun s : Fin n → ℝ ↦
        sSup ((fun a : Fin n → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, s i * a i) '' A)),
    Fintype.card_fin]

/-- Bridge from `PaperLib.Probability.empiricalRademacherComplexity` to
`ProbabilityTheory.empiricalRademacherComplexity`. -/
theorem empiricalRademacherComplexity_eq_empiricalProcess {α : Type*} {n : ℕ}
    (ℱ : Set (α → ℝ)) (x : Fin n → α) :
    empiricalRademacherComplexity ℱ x =
      _root_.ProbabilityTheory.empiricalRademacherComplexity ℱ x := by
  rw [empiricalRademacherComplexity_def,
    _root_.ProbabilityTheory.empiricalRademacherComplexity_def,
    integral_rademacherProductMeasure_eq_expect_units_classical n
      (fun s : Fin n → ℝ ↦
        sSup ((fun f : α → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, s i * f (x i)) '' ℱ)),
    Fintype.card_fin]

/-- Bridge from `PaperLib.Probability.absEmpiricalRademacherComplexity` to
`ProbabilityTheory.absEmpiricalRademacherComplexity`. -/
theorem absEmpiricalRademacherComplexity_eq_empiricalProcess {α : Type*} {n : ℕ}
    (ℱ : Set (α → ℝ)) (x : Fin n → α) :
    absEmpiricalRademacherComplexity ℱ x =
      _root_.ProbabilityTheory.absEmpiricalRademacherComplexity ℱ x := by
  rw [absEmpiricalRademacherComplexity_def,
    _root_.ProbabilityTheory.absEmpiricalRademacherComplexity_def,
    integral_rademacherProductMeasure_eq_expect_units_classical n
      (fun s : Fin n → ℝ ↦
        sSup ((fun f : α → ℝ ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, s i * f (x i)|) '' ℱ)),
    Fintype.card_fin]

/-- Bridge from `PaperLib.Probability.populationRademacherComplexity` to
`ProbabilityTheory.populationRademacherComplexity`. -/
theorem populationRademacherComplexity_eq_empiricalProcess {α : Type*} [MeasurableSpace α]
    (n : ℕ) (P : Measure α) (ℱ : Set (α → ℝ)) :
    populationRademacherComplexity n P ℱ =
      _root_.ProbabilityTheory.populationRademacherComplexity (Fin n) P ℱ := by
  rw [populationRademacherComplexity_def,
    _root_.ProbabilityTheory.populationRademacherComplexity_def]
  simp_rw [empiricalRademacherComplexity_eq_empiricalProcess]

/-- Bridge from `PaperLib.Probability.absPopulationRademacherComplexity` to
`ProbabilityTheory.absPopulationRademacherComplexity`. -/
theorem absPopulationRademacherComplexity_eq_empiricalProcess {α : Type*} [MeasurableSpace α]
    (n : ℕ) (P : Measure α) (ℱ : Set (α → ℝ)) :
    absPopulationRademacherComplexity n P ℱ =
      _root_.ProbabilityTheory.absPopulationRademacherComplexity (Fin n) P ℱ := by
  rw [absPopulationRademacherComplexity_def,
    _root_.ProbabilityTheory.absPopulationRademacherComplexity_def]
  simp_rw [absEmpiricalRademacherComplexity_eq_empiricalProcess]

/-- `empiricalRademacherComplexity` equals `rademacherComplexity` of the evaluation image. -/
theorem empiricalRademacherComplexity_eq_rademacherComplexity {α : Type*} {n : ℕ}
    (ℱ : Set (α → ℝ)) (x : Fin n → α) :
    empiricalRademacherComplexity ℱ x = rademacherComplexity ((fun f i ↦ f (x i)) '' ℱ) := by
  rw [empiricalRademacherComplexity_eq_empiricalProcess, rademacherComplexity_eq_empiricalProcess]
  exact _root_.ProbabilityTheory.empiricalRademacherComplexity_eq_rademacherComplexity ℱ x

/-- The coordinate-free Rademacher complexity of the empty set is `0`. -/
@[simp]
theorem rademacherComplexity_empty {n : ℕ} :
    rademacherComplexity (∅ : Set (Fin n → ℝ)) = 0 := by
  rw [rademacherComplexity_eq_empiricalProcess]
  exact _root_.ProbabilityTheory.rademacherComplexity_empty

/-- The empirical Rademacher complexity of the empty function class is `0`. -/
@[simp]
theorem empiricalRademacherComplexity_empty {α : Type*} {n : ℕ} (x : Fin n → α) :
    empiricalRademacherComplexity (∅ : Set (α → ℝ)) x = 0 := by
  rw [empiricalRademacherComplexity_eq_empiricalProcess]
  exact _root_.ProbabilityTheory.empiricalRademacherComplexity_empty x

/-- The empirical Rademacher complexity of any singleton function class `{f₀}` is `0`. -/
@[simp]
theorem empiricalRademacherComplexity_singleton {α : Type*} {n : ℕ} (f₀ : α → ℝ)
    (x : Fin n → α) :
    empiricalRademacherComplexity ({f₀} : Set (α → ℝ)) x = 0 := by
  rw [empiricalRademacherComplexity_eq_rademacherComplexity, Set.image_singleton,
    rademacherComplexity_eq_empiricalProcess]
  exact _root_.ProbabilityTheory.rademacherComplexity_singleton _

/-- Nonnegativity of `empiricalRademacherComplexity` on pointwise bounded classes. -/
theorem empiricalRademacherComplexity_nonneg {α : Type*} {n : ℕ} {ℱ : Set (α → ℝ)}
    {x : Fin n → α} (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : Fin n, |f (x i)| ≤ C) :
    0 ≤ empiricalRademacherComplexity ℱ x := by
  rw [empiricalRademacherComplexity_eq_empiricalProcess]
  exact _root_.ProbabilityTheory.empiricalRademacherComplexity_nonneg hbdd

/-- Monotonicity of `empiricalRademacherComplexity` under class inclusion. -/
theorem empiricalRademacherComplexity_mono {α : Type*} {n : ℕ} {ℱ 𝒢 : Set (α → ℝ)}
    {x : Fin n → α} (hsub : ℱ ⊆ 𝒢) (hbdd : ∃ C, ∀ g ∈ 𝒢, ∀ i : Fin n, |g (x i)| ≤ C) :
    empiricalRademacherComplexity ℱ x ≤ empiricalRademacherComplexity 𝒢 x := by
  rw [empiricalRademacherComplexity_eq_empiricalProcess,
    empiricalRademacherComplexity_eq_empiricalProcess]
  exact _root_.ProbabilityTheory.empiricalRademacherComplexity_mono hsub hbdd

/-- Convex-hull invariance of `empiricalRademacherComplexity`. -/
theorem empiricalRademacherComplexity_convexHull {α : Type*} {n : ℕ} {ℱ : Set (α → ℝ)}
    {x : Fin n → α} (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : Fin n, |f (x i)| ≤ C) :
    empiricalRademacherComplexity (convexHull ℝ ℱ) x = empiricalRademacherComplexity ℱ x := by
  rw [empiricalRademacherComplexity_eq_empiricalProcess,
    empiricalRademacherComplexity_eq_empiricalProcess]
  exact _root_.ProbabilityTheory.empiricalRademacherComplexity_convexHull hbdd

/-! ### Giné–Zinn Symmetrization -/

/-- **Giné–Zinn symmetrization inequality** for countable uniformly bounded function classes
and sample size `n > 0`: `𝔼[sup_{f ∈ ℱ} (P_n f - P f)] ≤ 2 · 𝔼[R_n(ℱ)]`. -/
theorem gine_zinn_symmetrization {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable)
    (hm : ∀ f ∈ ℱ, Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ f ∈ ℱ, ∀ a : α, |f a| ≤ M) :
    ∫ x : Fin n → α,
      sSup ((fun f : α → ℝ ↦ (n : ℝ)⁻¹ * (∑ i : Fin n, f (x i)) - ∫ a, f a ∂P) '' ℱ)
      ∂(Measure.pi fun _ : Fin n ↦ P) ≤
    2 * populationRademacherComplexity n P ℱ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  rw [populationRademacherComplexity_eq_empiricalProcess]
  have h := _root_.ProbabilityTheory.integral_empiricalSupExcess_le_two_mul_of_bdd (κ := Fin n) P
    hcount hm hM hbdd
  have heq : (fun x : Fin n → α ↦ _root_.ProbabilityTheory.empiricalSupExcess P ℱ x) =
      fun x ↦ sSup ((fun f : α → ℝ ↦ (n : ℝ)⁻¹ * (∑ i : Fin n, f (x i)) - ∫ a, f a ∂P) '' ℱ) := by
    ext x
    simp only [_root_.ProbabilityTheory.empiricalSupExcess_def,
      _root_.ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin]
  rwa [heq] at h

/-- **Giné–Zinn symmetrization** for arbitrary nonempty finite integrable function classes and
sample size `n > 0` (no uniform bound required). -/
theorem gine_zinn_symmetrization_finset {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {ℱ : Finset (α → ℝ)} (hℱ : ℱ.Nonempty)
    (hm : ∀ f ∈ ℱ, Measurable f) (hi : ∀ f ∈ ℱ, Integrable f P) :
    ∫ x : Fin n → α,
      sSup ((fun f : α → ℝ ↦ (n : ℝ)⁻¹ * (∑ i : Fin n, f (x i)) - ∫ a, f a ∂P) ''
        (ℱ : Set (α → ℝ)))
      ∂(Measure.pi fun _ : Fin n ↦ P) ≤
    2 * populationRademacherComplexity n P (ℱ : Set (α → ℝ)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  rw [populationRademacherComplexity_eq_empiricalProcess]
  have h := _root_.ProbabilityTheory.integral_empiricalSupExcess_finset_le (κ := Fin n) P
    hℱ hm hi
  have heq : (fun x : Fin n → α ↦
      _root_.ProbabilityTheory.empiricalSupExcess P (ℱ : Set (α → ℝ)) x) =
      fun x ↦ sSup ((fun f : α → ℝ ↦ (n : ℝ)⁻¹ * (∑ i : Fin n, f (x i)) - ∫ a, f a ∂P) ''
        (ℱ : Set (α → ℝ))) := by
    ext x
    simp only [_root_.ProbabilityTheory.empiricalSupExcess_def,
      _root_.ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin]
  rwa [heq] at h

/-- **Two-sided Giné–Zinn symmetrization inequality** for countable uniformly bounded function
classes and sample size `n > 0`: `𝔼[sup_{f ∈ ℱ} |P_n f - P f|] ≤ 2 · 𝔼[R_n^{abs}(ℱ)]`. -/
theorem gine_zinn_symmetrization_abs {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable)
    (hm : ∀ f ∈ ℱ, Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ f ∈ ℱ, ∀ a : α, |f a| ≤ M) :
    ∫ x : Fin n → α,
      sSup ((fun f : α → ℝ ↦ |(n : ℝ)⁻¹ * (∑ i : Fin n, f (x i)) - ∫ a, f a ∂P|) '' ℱ)
      ∂(Measure.pi fun _ : Fin n ↦ P) ≤
    2 * absPopulationRademacherComplexity n P ℱ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  rw [absPopulationRademacherComplexity_eq_empiricalProcess]
  have h := _root_.ProbabilityTheory.integral_empiricalSupDiscrepancy_le_two_mul_of_bdd (κ := Fin n)
    P hcount hm hM hbdd
  have heq : (fun x : Fin n → α ↦ _root_.ProbabilityTheory.empiricalSupDiscrepancy P ℱ x) =
      fun x ↦ sSup ((fun f : α → ℝ ↦
        |(n : ℝ)⁻¹ * (∑ i : Fin n, f (x i)) - ∫ a, f a ∂P|) '' ℱ) := by
    ext x
    simp only [_root_.ProbabilityTheory.empiricalSupDiscrepancy_def,
      _root_.ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin]
  rwa [heq] at h

/-! ### Massart's Finite-Class Bound -/

/-- **Massart's finite-class lemma** with an explicit upper bound `R` on the Euclidean norms
`‖a‖₂`: `R_n(A) ≤ R · √(2 log |A|) / n`. -/
theorem massart_finite_class_bound_of_radius {n : ℕ} (A : Finset (Fin n → ℝ))
    (hA : A.Nonempty) {R : ℝ} (hR : 0 ≤ R)
    (ha : ∀ a ∈ A, Real.sqrt (∑ i : Fin n, a i ^ 2) ≤ R) :
    rademacherComplexity (A : Set (Fin n → ℝ)) ≤
      R * Real.sqrt (2 * Real.log (A.card : ℝ)) / (n : ℝ) := by
  rw [rademacherComplexity_eq_empiricalProcess]
  have h := _root_.ProbabilityTheory.rademacherComplexity_finset_le A hA hR ha
  rwa [Fintype.card_fin] at h

/-- **Massart's finite-class lemma**: for every nonempty finite set `A ⊆ Fin n → ℝ`,
`R_n(A) ≤ (max_{a ∈ A} ‖a‖₂) · √(2 log |A|) / n`. -/
theorem massart_finite_class_bound {n : ℕ} (A : Finset (Fin n → ℝ))
    (hA : A.Nonempty) :
    rademacherComplexity (A : Set (Fin n → ℝ)) ≤
      (A.sup' hA fun a ↦ Real.sqrt (∑ i : Fin n, a i ^ 2)) *
        Real.sqrt (2 * Real.log (A.card : ℝ)) / (n : ℝ) := by
  let f : (Fin n → ℝ) → ℝ := fun a ↦ Real.sqrt (∑ i : Fin n, a i ^ 2)
  have hR : 0 ≤ A.sup' hA f := by
    rcases hA with ⟨a₀, ha₀⟩
    exact (Real.sqrt_nonneg _).trans (Finset.le_sup' f ha₀)
  exact massart_finite_class_bound_of_radius A hA hR fun a ha ↦ Finset.le_sup' f ha

/-- **Massart's finite-class bound for bounded function classes**: if `n > 0` and `|f(x_i)| ≤ M`
for all `f ∈ ℱ` and `i : Fin n`, then `R_n(ℱ; x) ≤ M · √(2 log |ℱ| / n)`. -/
theorem massart_empirical_finset_bound {α : Type*} {n : ℕ} (hn : 0 < n) (ℱ : Finset (α → ℝ))
    (hℱ : ℱ.Nonempty) (x : Fin n → α) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ f ∈ ℱ, ∀ i : Fin n, |f (x i)| ≤ M) :
    empiricalRademacherComplexity (ℱ : Set (α → ℝ)) x ≤
      M * Real.sqrt (2 * Real.log (ℱ.card : ℝ) / (n : ℝ)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  rw [empiricalRademacherComplexity_eq_empiricalProcess]
  have h := _root_.ProbabilityTheory.empiricalRademacherComplexity_finset_le ℱ hℱ x hM hbdd
  rwa [Fintype.card_fin] at h

/-! ### Ledoux–Talagrand Contraction Principle -/

/-- **Ledoux–Talagrand Lipschitz contraction lemma** for one-sided empirical Rademacher
complexity: for every `L`-Lipschitz map `φ : ℝ → ℝ` (`L ≥ 0`) and pointwise bounded class `ℱ`,
`R_n(φ ∘ ℱ; x) ≤ L · R_n(ℱ; x)`. -/
theorem ledoux_talagrand_contraction {α : Type*} {n : ℕ} {ℱ : Set (α → ℝ)} {x : Fin n → α}
    (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : Fin n, |f (x i)| ≤ C) {L : ℝ} (hL : 0 ≤ L) (φ : ℝ → ℝ)
    (hφ : ∀ a b, |φ a - φ b| ≤ L * |a - b|) :
    empiricalRademacherComplexity ((fun f a ↦ φ (f a)) '' ℱ) x ≤
      L * empiricalRademacherComplexity ℱ x := by
  rw [empiricalRademacherComplexity_eq_empiricalProcess,
    empiricalRademacherComplexity_eq_empiricalProcess]
  exact _root_.ProbabilityTheory.empiricalRademacherComplexity_comp_lipschitz_le hbdd hL φ hφ

/-- **Ledoux–Talagrand Lipschitz contraction lemma** for two-sided (absolute) empirical
Rademacher complexity: when `φ(0) = 0` and `φ` is `L`-Lipschitz,
`R_n^{abs}(φ ∘ ℱ; x) ≤ 2 L · R_n^{abs}(ℱ; x)`. -/
theorem ledoux_talagrand_contraction_abs {α : Type*} {n : ℕ} {ℱ : Set (α → ℝ)} {x : Fin n → α}
    (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : Fin n, |f (x i)| ≤ C) {L : ℝ} (hL : 0 ≤ L) (φ : ℝ → ℝ)
    (hφ : ∀ a b, |φ a - φ b| ≤ L * |a - b|) (hφ0 : φ 0 = 0) :
    absEmpiricalRademacherComplexity ((fun f a ↦ φ (f a)) '' ℱ) x ≤
      2 * L * absEmpiricalRademacherComplexity ℱ x := by
  rw [absEmpiricalRademacherComplexity_eq_empiricalProcess,
    absEmpiricalRademacherComplexity_eq_empiricalProcess]
  exact _root_.ProbabilityTheory.absEmpiricalRademacherComplexity_comp_lipschitz_le
    hbdd hL φ hφ hφ0

/-- When `φ` is odd (`φ(-t) = -φ(t)`) and `ℱ` is symmetric (`-ℱ = ℱ`), two-sided contraction
holds with constant `L` (no factor of `2`). -/
theorem ledoux_talagrand_contraction_abs_of_symm {α : Type*} {n : ℕ} {ℱ : Set (α → ℝ)}
    {x : Fin n → α} (hsym : (-·) '' ℱ = ℱ)
    (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : Fin n, |f (x i)| ≤ C) {L : ℝ} (hL : 0 ≤ L) (φ : ℝ → ℝ)
    (hφ : ∀ a b, |φ a - φ b| ≤ L * |a - b|) (hodd : ∀ t, φ (-t) = -φ t) :
    absEmpiricalRademacherComplexity ((fun f a ↦ φ (f a)) '' ℱ) x ≤
      L * absEmpiricalRademacherComplexity ℱ x := by
  have hsym_phi : (-·) '' ((fun f a ↦ φ (f a)) '' ℱ) = (fun f a ↦ φ (f a)) '' ℱ := by
    ext g
    constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      refine ⟨-f, hsym ▸ ⟨f, hf, rfl⟩, ?_⟩
      ext a
      simp [hodd]
    · rintro ⟨f, hf, rfl⟩
      have hneg : -f ∈ ℱ := hsym ▸ ⟨f, hf, rfl⟩
      refine ⟨fun a ↦ φ ((-f) a), ⟨-f, hneg, rfl⟩, ?_⟩
      ext a
      simp [hodd]
  rw [absEmpiricalRademacherComplexity_eq_empiricalProcess,
    absEmpiricalRademacherComplexity_eq_empiricalProcess,
    _root_.ProbabilityTheory.absEmpiricalRademacherComplexity_eq_of_neg_eq hsym_phi,
    _root_.ProbabilityTheory.absEmpiricalRademacherComplexity_eq_of_neg_eq hsym,
    ← empiricalRademacherComplexity_eq_empiricalProcess,
    ← empiricalRademacherComplexity_eq_empiricalProcess]
  exact ledoux_talagrand_contraction hbdd hL φ hφ

/-! ### Sharpness and Non-Vacuity Examples -/

/-- **Sharpness theorem for `khintchine_lower`**: on `Fin 2` with `a = ![1, 1]` and `p = 1`, both
sides of `khintchine_lower` equal `1`, proving that the constant `1 / √2` is optimal. -/
theorem khintchine_lower_sharp_fin_two :
    (∫ ε, |∑ i : Fin 2, boolToSign (ε i) * (![1, 1] : Fin 2 → ℝ) i|
        ∂(rademacherProductMeasure 2) = 1) ∧
    ((1 / Real.sqrt 2) * Real.sqrt (∑ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i ^ 2) = 1) := by
  refine ⟨?_, ?_⟩
  · have h := integral_abs_rademacherSum_rpow_eq_rademacherMoment (n := 2) 1 (![1, 1] : Fin 2 → ℝ)
    simp only [Real.rpow_one, one_div_one] at h
    rw [h, rademacherMoment_one_fin_two_ones.1]
  · have hsum : (∑ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i ^ 2) = 2 := by
      norm_num [Fin.sum_univ_two]
    rw [hsum, one_div, inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 two_pos)]

-- Non-vacuity check on `Fin 2 → ℝ`: strict Rademacher contraction under a `1`-Lipschitz map
-- fixing `0` with strictly positive ambient Rademacher complexity.
example :
    ∃ (T : Set (Fin 2 → ℝ)) (φ : ℝ → ℝ),
      T.Nonempty ∧ Bornology.IsBounded T ∧ φ 0 = 0 ∧
      (∀ a b, |φ a - φ b| ≤ 1 * |a - b|) ∧
      0 < rademacherComplexity T ∧
      rademacherComplexity ((fun v i ↦ φ (v i)) '' T) < 1 * rademacherComplexity T := by
  obtain ⟨T, φ, hTne, hTbdd, hφ0, hφLip, hstrict⟩ :=
    _root_.ProbabilityTheory.exists_strict_lipschitz_contraction
  have hpos : 0 < rademacherComplexity T := by
    have hnn : 0 ≤ rademacherComplexity ((fun v i ↦ φ (v i)) '' T) := by
      rw [rademacherComplexity_eq_empiricalProcess]
      obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hTbdd
      have hbdd' : ∃ B, ∀ v ∈ (fun v i ↦ φ (v i)) '' T, ∀ i : Fin 2, |v i| ≤ B := by
        refine ⟨1 * C, ?_⟩
        rintro _ ⟨v, hv, rfl⟩ i
        have hvi : |v i| ≤ C := by
          have hvC := Metric.mem_closedBall.1 (hC hv)
          rw [dist_zero_right] at hvC
          exact (norm_le_pi_norm v i).trans hvC
        have h1 := hφLip (v i) 0
        rw [hφ0, sub_zero, sub_zero] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hvi zero_le_one)
      have hconv := _root_.ProbabilityTheory.empiricalRademacherComplexity_nonneg
        (ℱ := (fun v i ↦ φ (v i)) '' T) (x := (id : Fin 2 → Fin 2)) hbdd'
      rwa [_root_.ProbabilityTheory.empiricalRademacherComplexity_eq_rademacherComplexity,
        show (fun (f : Fin 2 → ℝ) (i : Fin 2) ↦ f (id i)) = id from rfl,
        Set.image_id] at hconv
    rw [rademacherComplexity_eq_empiricalProcess] at hnn ⊢
    linarith
  refine ⟨T, φ, hTne, hTbdd, hφ0, hφLip, hpos, ?_⟩
  simpa only [rademacherComplexity_eq_empiricalProcess] using hstrict

end PaperLib.Probability
