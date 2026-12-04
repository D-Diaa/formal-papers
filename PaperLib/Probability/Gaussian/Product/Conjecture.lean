module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.Moments.Isserlis
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.MixedMoments

/-!
# The Gaussian Product Inequality Conjecture, Low-Dimensional Cases, and Strong-GPI Counterexample

This module formalizes the classical and weak real-exponent Gaussian Product Inequality (GPI)
open conjectures as canonical `Prop` predicates in `PaperLib.ProbabilityTheory`, proves the
integrability of arbitrary nonnegative real-power absolute coordinate products under multivariate
Gaussian laws, establishes dimension monotonicity and conditional extensions to nonnegative
exponents, proves the unconditional low-dimensional (`d = 0, 1`), bivariate second-moment, and
trivariate weak second-moment cases, and constructs the explicit `3 × 3` positive-definite
covariance family refuting the strong Gaussian Product Inequality at `d = 3` and
`(n₁, n₂, n₃) = (2, 2, 2)`.

## Main declarations

- **Integrability of absolute real-power products**:
  `integrable_prod_abs_rpow_multivariateGaussian`,
  `integrable_prod_univ_abs_rpow_multivariateGaussian`,
  `integrable_abs_rpow_eval_multivariateGaussian`,
  `integrable_prod_abs_rpow_of_hasLaw_multivariateGaussian`.
- **Canonical open-conjecture predicates**: `ClassicalGaussianProductConjectureFor`,
  `ClassicalGaussianProductConjecture`, `WeakGaussianProductConjectureFor`,
  `WeakGaussianProductConjecture`, with `_def` and `@[grind =]` `_iff` lemmas,
  dimension-monotonicity transfers `weakGaussianProductConjectureFor_of_le` and
  `classicalGaussianProductConjectureFor_of_le`, and conditional implications
  `classicalGaussianProductConjectureFor_of_weakGaussianProductConjectureFor`,
  `classicalGaussianProductConjecture_of_weakGaussianProductConjecture`,
  `prod_integral_abs_rpow_le_of_weakGaussianProductConjectureFor`, and
  `prod_integral_abs_rpow_le_of_weakGaussianProductConjecture`.
- **Unconditional low-dimensional & second-moment cases**: `weakGaussianProductConjectureFor_zero`,
  `weakGaussianProductConjectureFor_one`, `classicalGaussianProductConjectureFor_zero`,
  `classicalGaussianProductConjectureFor_one`, `integral_mul_eval_multivariateGaussian_zero`,
  `integral_sq_eval_multivariateGaussian_zero`, `integral_sq_mul_sq_multivariateGaussian`,
  `integral_sq_mul_sq_sub_multivariateGaussian`,
  `mul_integral_sq_le_integral_sq_mul_sq_multivariateGaussian`,
  `prod_integral_sq_le_fin_two_multivariateGaussian`.
- **Sixth mixed moment & strong-GPI counterexamples (`d = 3`, `n = (2, 2, 2)`)**:
  `integral_sq_mul_sq_mul_sq_multivariateGaussian`,
  `integral_sq_mul_sq_mul_sq_sub_multivariateGaussian`,
  `integral_sq_prod_fin_three_sub_multivariateGaussian`,
  `prod_integral_sq_le_fin_three_multivariateGaussian`, `strongGpiCounterexampleCov`,
  `strongGpiCounterexampleCov_def`, `strongGpiCounterexampleCov_apply`,
  `isHermitian_strongGpiCounterexampleCov`, `posDef_strongGpiCounterexampleCov`,
  `posDef_strongGpiCounterexampleCov_iff`, `integral_sq_prod_strongGpiCounterexampleCov_sub`,
  `integral_sq_prod_strongGpiCounterexampleCov_sub_lt_zero`,
  `exists_strongGpiCounterexampleCov_of_abs_mem_Ioo`,
  `posDef_strongGpiCounterexampleCov_neg_three_fifths`, `strongGpi_violation_neg_three_fifths`,
  `posDef_strongGpiCounterexampleCov_neg_three_fourths`, `strongGpi_violation_neg_three_fourths`,
  `not_forall_strongGpi_fin_three`.
-/

public section

open Finset MeasureTheory Matrix ProbabilityTheory WithLp
open scoped BigOperators MatrixOrder Nat

namespace PaperLib.ProbabilityTheory

/-! ### 1. Integrability of Absolute Real-Power Products under Multivariate Gaussians -/

section Integrability

private lemma abs_rpow_le_one_add_pow_two_mul_ceil (u : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    |u| ^ r ≤ 1 + u ^ (2 * ⌈r⌉₊) := by
  have heven : Even (2 * ⌈r⌉₊) := even_two_mul ⌈r⌉₊
  have hpow : 0 ≤ u ^ (2 * ⌈r⌉₊) := heven.pow_nonneg u
  rcases le_total |u| 1 with hle | hge
  · linarith [Real.rpow_le_one (abs_nonneg u) hle hr]
  · have hr_le : r ≤ ((2 * ⌈r⌉₊ : ℕ) : ℝ) := by
      have hceil : r ≤ (⌈r⌉₊ : ℝ) := Nat.le_ceil r
      have hnn : (0 : ℝ) ≤ (⌈r⌉₊ : ℝ) := Nat.cast_nonneg ⌈r⌉₊
      push_cast; linarith
    calc |u| ^ r ≤ |u| ^ ((2 * ⌈r⌉₊ : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hge hr_le
      _ = |u| ^ (2 * ⌈r⌉₊) := Real.rpow_natCast |u| (2 * ⌈r⌉₊)
      _ = u ^ (2 * ⌈r⌉₊) := heven.pow_abs u
      _ ≤ 1 + u ^ (2 * ⌈r⌉₊) := by linarith

private lemma prod_one_add_eq_sum_powerset {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∏ i ∈ s, (1 + a i)) = ∑ t ∈ s.powerset, ∏ i ∈ t, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, ih, Finset.sum_powerset_insert hj]
    have hins : (∑ t ∈ s.powerset, ∏ i ∈ insert j t, a i) =
        a j * ∑ t ∈ s.powerset, ∏ i ∈ t, a i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t ht ↦
        Finset.prod_insert (fun hjt ↦ hj (Finset.mem_powerset.mp ht hjt))
    rw [hins]; ring

private lemma integrable_prod_one_add_pow_multivariateGaussian {ι : Type*} [Fintype ι]
    [DecidableEq ι] (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (s : Finset ι) (k : ι → ℕ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ ∏ i ∈ s, (1 + x i ^ k i))
      (multivariateGaussian m S) := by
  have hrew : (fun x : EuclideanSpace ℝ ι ↦ ∏ i ∈ s, (1 + x i ^ k i)) =
      fun x ↦ ∑ t ∈ s.powerset, ∏ i ∈ t, x i ^ k i :=
    funext fun x ↦ prod_one_add_eq_sum_powerset s (fun i ↦ x i ^ k i)
  rw [hrew]
  refine integrable_finsetSum s.powerset fun t _ ↦ ?_
  have hmon : (fun x : EuclideanSpace ℝ ι ↦ ∏ i ∈ t, x i ^ k i) =
      fun x ↦ ∏ i : ι, (x i - (0 : EuclideanSpace ℝ ι) i) ^ (if i ∈ t then k i else 0) := by
    ext x; symm
    calc (∏ i : ι, (x i - (0 : EuclideanSpace ℝ ι) i) ^ (if i ∈ t then k i else 0))
        = ∏ i : ι, if i ∈ t then x i ^ k i else 1 :=
          Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp
      _ = ∏ i ∈ t, x i ^ k i := by
          rw [← Finset.prod_filter]; congr 1; ext i; simp
  rw [hmon]
  exact TauCeti.Probability.integrable_prod_pow_sub_multivariateGaussian m 0 S
    (fun i ↦ if i ∈ t then k i else 0)

/-- Any finite product `x ↦ ∏ i ∈ s, |x i| ^ n i` with nonnegative real exponents `0 ≤ n i` on `s`
is integrable under `multivariateGaussian m S` (without any positive-semidefiniteness assumption
on `S`). -/
theorem integrable_prod_abs_rpow_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (s : Finset ι) {n : ι → ℝ}
    (hn : ∀ i ∈ s, 0 ≤ n i) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ ∏ i ∈ s, |x i| ^ n i)
      (multivariateGaussian m S) := by
  refine (integrable_prod_one_add_pow_multivariateGaussian m S s
    (fun i ↦ 2 * ⌈n i⌉₊)).mono' ?_ (ae_of_all _ fun x ↦ ?_)
  · exact Measurable.aestronglyMeasurable (Finset.measurable_prod s fun i _ ↦
      ((continuous_abs.measurable.comp
        (by fun_prop : Measurable fun x : EuclideanSpace ℝ ι ↦ x i)).pow_const (n i)))
  · rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦
      Real.rpow_nonneg (abs_nonneg (x i)) (n i))]
    exact Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i)) (n i))
      fun i hi ↦ abs_rpow_le_one_add_pow_two_mul_ceil (x i) (hn i hi)

/-- Full-coordinate specialization of `integrable_prod_abs_rpow_multivariateGaussian`: for
`∀ i, 0 ≤ n i`, `x ↦ ∏ i, |x i| ^ n i` is integrable under `multivariateGaussian m S`. -/
theorem integrable_prod_univ_abs_rpow_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) {n : ι → ℝ} (hn : ∀ i, 0 ≤ n i) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ ∏ i, |x i| ^ n i) (multivariateGaussian m S) :=
  integrable_prod_abs_rpow_multivariateGaussian m S Finset.univ fun i _ ↦ hn i

/-- Single-coordinate specialization of `integrable_prod_abs_rpow_multivariateGaussian`: for
`0 ≤ r`, `x ↦ |x i| ^ r` is integrable under `multivariateGaussian m S`. -/
theorem integrable_abs_rpow_eval_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (i : ι) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ |x i| ^ r) (multivariateGaussian m S) := by
  simpa using integrable_prod_abs_rpow_multivariateGaussian m S {i} (n := fun _ ↦ r)
    (fun _ _ ↦ hr)

/-- Transfer of `integrable_prod_abs_rpow_multivariateGaussian` to any random vector `X` with
joint law `multivariateGaussian m S` under `P`. -/
theorem integrable_prod_abs_rpow_of_hasLaw_multivariateGaussian {Ω ι : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    {X : Ω → EuclideanSpace ℝ ι} {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hX : HasLaw X (multivariateGaussian m S) P) (s : Finset ι) {n : ι → ℝ}
    (hn : ∀ i ∈ s, 0 ≤ n i) :
    Integrable (fun ω ↦ ∏ i ∈ s, |X ω i| ^ n i) P := by
  simpa [Function.comp_def] using
    hX.integrable_comp (integrable_prod_abs_rpow_multivariateGaussian m S s hn)

end Integrability

/-! ### 2. Canonical Open-Conjecture Predicates and Conditional Implications -/

section Conjectures

/-- **Classical Gaussian Product Inequality Conjecture in Dimension `d`**: for every `d × d`
positive-semidefinite covariance matrix `S : Matrix (Fin d) (Fin d) ℝ` and every natural number
`n : ℕ`, a centered Gaussian vector `X ~ N(0, S)` satisfies
`∏ j, 𝔼[X_j ^ (2n)] ≤ 𝔼[∏ j, X_j ^ (2n)]`.

References:
* P. E. Frenkel, *Pfaffians, Hafnians and products of real linear functionals*,
  Math. Res. Lett. **15** (2008), no. 2, 351–358.
* W. V. Li and A. Wei, *A Gaussian inequality for expected absolute products*,
  J. Theor. Probab. **25** (2012), no. 1, 92–99.
* A. Wei, *Representations of the absolute value function and applications in Gaussian estimates*,
  J. Theor. Probab. **27** (2014), no. 3, 1059–1070. -/
@[expose] def ClassicalGaussianProductConjectureFor (d : ℕ) : Prop :=
  ∀ (S : Matrix (Fin d) (Fin d) ℝ), S.PosSemidef → ∀ n : ℕ,
    (∏ j : Fin d, ∫ x : EuclideanSpace ℝ (Fin d), x j ^ (2 * n) ∂(multivariateGaussian 0 S)) ≤
      ∫ x : EuclideanSpace ℝ (Fin d), (∏ j : Fin d, x j ^ (2 * n)) ∂(multivariateGaussian 0 S)

/-- Definitional unfolding of
`PaperLib.ProbabilityTheory.ClassicalGaussianProductConjectureFor`. -/
theorem classicalGaussianProductConjectureFor_def (d : ℕ) :
    ClassicalGaussianProductConjectureFor d =
      (∀ (S : Matrix (Fin d) (Fin d) ℝ), S.PosSemidef → ∀ n : ℕ,
        (∏ j : Fin d, ∫ x : EuclideanSpace ℝ (Fin d), x j ^ (2 * n) ∂(multivariateGaussian 0 S)) ≤
          ∫ x : EuclideanSpace ℝ (Fin d), (∏ j : Fin d, x j ^ (2 * n))
            ∂(multivariateGaussian 0 S)) := rfl

@[grind =]
theorem classicalGaussianProductConjectureFor_iff {d : ℕ} :
    ClassicalGaussianProductConjectureFor d ↔
      ∀ (S : Matrix (Fin d) (Fin d) ℝ), S.PosSemidef → ∀ n : ℕ,
        (∏ j : Fin d, ∫ x : EuclideanSpace ℝ (Fin d), x j ^ (2 * n) ∂(multivariateGaussian 0 S)) ≤
          ∫ x : EuclideanSpace ℝ (Fin d), (∏ j : Fin d, x j ^ (2 * n))
            ∂(multivariateGaussian 0 S) := .rfl

/-- **Classical Gaussian Product Inequality Conjecture**: `ClassicalGaussianProductConjectureFor d`
holds in every dimension `d : ℕ`.

References: Frenkel (2008, *Math. Res. Lett.* 15, 351–358); Li & Wei (2012, *J. Theor. Probab.* 25,
92–99); Wei (2014, *J. Theor. Probab.* 27, 1059–1070). -/
@[expose] def ClassicalGaussianProductConjecture : Prop :=
  ∀ d : ℕ, ClassicalGaussianProductConjectureFor d

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.ClassicalGaussianProductConjecture`. -/
theorem classicalGaussianProductConjecture_def :
    ClassicalGaussianProductConjecture = ∀ d : ℕ, ClassicalGaussianProductConjectureFor d := rfl

@[grind =]
theorem classicalGaussianProductConjecture_iff :
    ClassicalGaussianProductConjecture ↔ ∀ d : ℕ, ClassicalGaussianProductConjectureFor d := .rfl

/-- **Weak Real-Exponent Gaussian Product Inequality Conjecture in Dimension `d`** (Li & Wei 2012):
for every `d × d` positive-semidefinite covariance matrix `S : Matrix (Fin d) (Fin d) ℝ` and every
tuple of positive real exponents `n : Fin d → ℝ` (`∀ j, 0 < n j`), a centered Gaussian vector
`X ~ N(0, S)` satisfies `∏ j, 𝔼[|X_j| ^ (n_j)] ≤ 𝔼[∏ j, |X_j| ^ (n_j)]`.

References:
* P. E. Frenkel, *Pfaffians, Hafnians and products of real linear functionals*,
  Math. Res. Lett. **15** (2008), no. 2, 351–358.
* W. V. Li and A. Wei, *A Gaussian inequality for expected absolute products*,
  J. Theor. Probab. **25** (2012), no. 1, 92–99.
* A. Wei, *Representations of the absolute value function and applications in Gaussian estimates*,
  J. Theor. Probab. **27** (2014), no. 3, 1059–1070. -/
@[expose] def WeakGaussianProductConjectureFor (d : ℕ) : Prop :=
  ∀ (S : Matrix (Fin d) (Fin d) ℝ), S.PosSemidef → ∀ n : Fin d → ℝ, (∀ j, 0 < n j) →
    (∏ j : Fin d, ∫ x : EuclideanSpace ℝ (Fin d), |x j| ^ n j ∂(multivariateGaussian 0 S)) ≤
      ∫ x : EuclideanSpace ℝ (Fin d), (∏ j : Fin d, |x j| ^ n j) ∂(multivariateGaussian 0 S)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.WeakGaussianProductConjectureFor`. -/
theorem weakGaussianProductConjectureFor_def (d : ℕ) :
    WeakGaussianProductConjectureFor d =
      (∀ (S : Matrix (Fin d) (Fin d) ℝ), S.PosSemidef → ∀ n : Fin d → ℝ, (∀ j, 0 < n j) →
        (∏ j : Fin d, ∫ x : EuclideanSpace ℝ (Fin d), |x j| ^ n j ∂(multivariateGaussian 0 S)) ≤
          ∫ x : EuclideanSpace ℝ (Fin d), (∏ j : Fin d, |x j| ^ n j)
            ∂(multivariateGaussian 0 S)) := rfl

@[grind =]
theorem weakGaussianProductConjectureFor_iff {d : ℕ} :
    WeakGaussianProductConjectureFor d ↔
      ∀ (S : Matrix (Fin d) (Fin d) ℝ), S.PosSemidef → ∀ n : Fin d → ℝ, (∀ j, 0 < n j) →
        (∏ j : Fin d, ∫ x : EuclideanSpace ℝ (Fin d), |x j| ^ n j ∂(multivariateGaussian 0 S)) ≤
          ∫ x : EuclideanSpace ℝ (Fin d), (∏ j : Fin d, |x j| ^ n j)
            ∂(multivariateGaussian 0 S) := .rfl

/-- **Weak Real-Exponent Gaussian Product Inequality Conjecture**:
`WeakGaussianProductConjectureFor d` holds in every dimension `d : ℕ`.

References: Frenkel (2008, *Math. Res. Lett.* 15, 351–358); Li & Wei (2012, *J. Theor. Probab.* 25,
92–99); Wei (2014, *J. Theor. Probab.* 27, 1059–1070). -/
@[expose] def WeakGaussianProductConjecture : Prop := ∀ d : ℕ, WeakGaussianProductConjectureFor d

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.WeakGaussianProductConjecture`. -/
theorem weakGaussianProductConjecture_def :
    WeakGaussianProductConjecture = ∀ d : ℕ, WeakGaussianProductConjectureFor d := rfl

@[grind =]
theorem weakGaussianProductConjecture_iff :
    WeakGaussianProductConjecture ↔ ∀ d : ℕ, WeakGaussianProductConjectureFor d := .rfl

/-- In any fixed dimension `d`, the positive real-exponent Gaussian Product Conjecture implies the
classical even-integer Gaussian Product Conjecture. -/
theorem classicalGaussianProductConjectureFor_of_weakGaussianProductConjectureFor {d : ℕ}
    (h : WeakGaussianProductConjectureFor d) : ClassicalGaussianProductConjectureFor d := by
  rw [classicalGaussianProductConjectureFor_iff]
  intro S hS n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hpos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos two_pos (Nat.pos_of_ne_zero hn)
    have hpow (u : ℝ) : |u| ^ ((2 * n : ℕ) : ℝ) = u ^ (2 * n) := by
      rw [Real.rpow_natCast, (even_two_mul n).pow_abs]
    simpa only [hpow] using h S hS (fun _ ↦ ((2 * n : ℕ) : ℝ)) (fun _ ↦ hpos)

/-- The positive real-exponent Gaussian Product Conjecture across all dimensions implies the
classical even-integer Gaussian Product Conjecture across all dimensions. -/
theorem classicalGaussianProductConjecture_of_weakGaussianProductConjecture
    (h : WeakGaussianProductConjecture) : ClassicalGaussianProductConjecture :=
  fun d ↦ classicalGaussianProductConjectureFor_of_weakGaussianProductConjectureFor (h d)

private lemma posSemidef_fromBlocks_fin_one {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) :
    (Matrix.fromBlocks S 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef := by
  let B : Matrix (Fin d ⊕ Fin 1) (Fin d ⊕ Fin 1) ℝ := Matrix.fromBlocks S 0 0 1
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext (i | i) (j | j)
    · simpa [B] using hS.isHermitian.apply i j
    · simp
    · simp
    · simp [Fin.eq_zero i, Fin.eq_zero j]
  · have hquad : star v ⬝ᵥ (B *ᵥ v) =
        star (v ∘ Sum.inl) ⬝ᵥ (S *ᵥ (v ∘ Sum.inl)) + v (Sum.inr 0) * v (Sum.inr 0) := by
      simp [dotProduct, mulVec, Fintype.sum_sum_type, B]
    rw [hquad]
    exact add_nonneg (hS.dotProduct_mulVec_nonneg (v ∘ Sum.inl)) (mul_self_nonneg _)

private lemma integral_eval_abs_rpow_submatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (f : κ → ι)
    (k : κ) (r : ℝ) :
    ∫ y : EuclideanSpace ℝ κ, |y k| ^ r ∂(multivariateGaussian 0 (S.submatrix f f)) =
      ∫ x : EuclideanSpace ℝ ι, |x (f k)| ^ r ∂(multivariateGaussian 0 S) := by
  have hmap := TauCeti.Probability.map_comp_multivariateGaussian (0 : EuclideanSpace ℝ ι) hS f
  have h0 : (toLp 2 fun k : κ ↦ (0 : EuclideanSpace ℝ ι) (f k)) = 0 := by ext; simp
  rw [h0] at hmap
  have hmeas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ κ ↦ |y k| ^ r)
      ((multivariateGaussian 0 S).map (fun x ↦ toLp 2 fun j ↦ x (f j))) :=
    Measurable.aestronglyMeasurable
      ((continuous_abs.measurable.comp
        (by fun_prop : Measurable fun y : EuclideanSpace ℝ κ ↦ y k)).pow_const r)
  rw [← hmap, integral_map (by fun_prop) hmeas]

private lemma integral_prod_abs_rpow_submatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (f : κ → ι)
    (n : κ → ℝ) :
    ∫ y : EuclideanSpace ℝ κ, (∏ k : κ, |y k| ^ n k)
        ∂(multivariateGaussian 0 (S.submatrix f f)) =
      ∫ x : EuclideanSpace ℝ ι, (∏ k : κ, |x (f k)| ^ n k) ∂(multivariateGaussian 0 S) := by
  have hmap := TauCeti.Probability.map_comp_multivariateGaussian (0 : EuclideanSpace ℝ ι) hS f
  have h0 : (toLp 2 fun k : κ ↦ (0 : EuclideanSpace ℝ ι) (f k)) = 0 := by ext; simp
  rw [h0] at hmap
  have hmeas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ κ ↦ ∏ k : κ, |y k| ^ n k)
      ((multivariateGaussian 0 S).map (fun x ↦ toLp 2 fun j ↦ x (f j))) :=
    Measurable.aestronglyMeasurable (Finset.measurable_prod Finset.univ fun k _ ↦
      ((continuous_abs.measurable.comp
        (by fun_prop : Measurable fun y : EuclideanSpace ℝ κ ↦ y k)).pow_const (n k)))
  rw [← hmap, integral_map (by fun_prop) hmeas]

private lemma fromBlocks_fin_one_abs_rpow_factor {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (n : Fin d → ℝ) (r : ℝ) :
    let e : Fin d ⊕ Fin 1 ≃ Fin (d + 1) := finSumFinEquiv
    let B : Matrix (Fin d ⊕ Fin 1) (Fin d ⊕ Fin 1) ℝ := Matrix.fromBlocks S 0 0 1
    let S' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := B.submatrix e.symm e.symm
    let n' : Fin (d + 1) → ℝ := Sum.elim n (fun _ ↦ r) ∘ e.symm
    let c : ℝ := ∫ z : EuclideanSpace ℝ (Fin d ⊕ Fin 1), |z (Sum.inr 0)| ^ r
      ∂(multivariateGaussian 0 B)
    (∏ k : Fin (d + 1), ∫ y : EuclideanSpace ℝ (Fin (d + 1)), |y k| ^ n' k
        ∂(multivariateGaussian 0 S')) =
      (∏ j : Fin d, ∫ x : EuclideanSpace ℝ (Fin d), |x j| ^ n j ∂(multivariateGaussian 0 S)) * c ∧
    ∫ y : EuclideanSpace ℝ (Fin (d + 1)), (∏ k : Fin (d + 1), |y k| ^ n' k)
        ∂(multivariateGaussian 0 S') =
      (∫ x : EuclideanSpace ℝ (Fin d), (∏ j : Fin d, |x j| ^ n j)
        ∂(multivariateGaussian 0 S)) * c := by
  intro e B S' n' c
  have hB : B.PosSemidef := posSemidef_fromBlocks_fin_one hS
  have hSubL : B.submatrix Sum.inl Sum.inl = S := by ext; simp [B]
  have hSubCross : B.submatrix Sum.inl Sum.inr = 0 := by ext; simp [B]
  have hind := (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff
    (0 : EuclideanSpace ℝ (Fin d ⊕ Fin 1)) hB).mpr hSubCross
  let nSum : Fin d ⊕ Fin 1 → ℝ := Sum.elim n (fun _ ↦ r)
  refine ⟨?_, ?_⟩
  · calc (∏ k : Fin (d + 1), ∫ y : EuclideanSpace ℝ (Fin (d + 1)), |y k| ^ n' k
            ∂(multivariateGaussian 0 S'))
        = ∏ k : Fin (d + 1), ∫ z : EuclideanSpace ℝ (Fin d ⊕ Fin 1),
            |z (e.symm k)| ^ nSum (e.symm k) ∂(multivariateGaussian 0 B) :=
          Finset.prod_congr rfl fun k _ ↦ integral_eval_abs_rpow_submatrix hB e.symm k (n' k)
      _ = ∏ a : Fin d ⊕ Fin 1, ∫ z : EuclideanSpace ℝ (Fin d ⊕ Fin 1),
            |z a| ^ nSum a ∂(multivariateGaussian 0 B) :=
          Equiv.prod_comp e.symm (fun a ↦ ∫ z, |z a| ^ nSum a ∂(multivariateGaussian 0 B))
      _ = (∏ j : Fin d, ∫ z : EuclideanSpace ℝ (Fin d ⊕ Fin 1),
            |z (Sum.inl j)| ^ n j ∂(multivariateGaussian 0 B)) * c := by
          simp [Fintype.prod_sum_type, nSum, c]
      _ = (∏ j : Fin d, ∫ x : EuclideanSpace ℝ (Fin d), |x j| ^ n j
            ∂(multivariateGaussian 0 S)) * c := by
          congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [← integral_eval_abs_rpow_submatrix hB Sum.inl j (n j), hSubL]
  · rw [integral_prod_abs_rpow_submatrix hB e.symm n']
    have hprod_z (z : EuclideanSpace ℝ (Fin d ⊕ Fin 1)) :
        (∏ k : Fin (d + 1), |z (e.symm k)| ^ n' k) =
          (∏ j : Fin d, |z (Sum.inl j)| ^ n j) * |z (Sum.inr 0)| ^ r :=
      (Equiv.prod_comp e.symm (fun a ↦ |z a| ^ nSum a)).trans
        (by simp [Fintype.prod_sum_type, nSum])
    simp_rw [hprod_z]
    let φ₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∏ j : Fin d, |x j| ^ n j
    let φ₂ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ |y 0| ^ r
    have hmeas₁ : Measurable φ₁ := Finset.measurable_prod Finset.univ fun j _ ↦
      ((continuous_abs.measurable.comp
        (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ x j)).pow_const (n j))
    have hmeas₂ : Measurable φ₂ := (continuous_abs.measurable.comp
      (by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)).pow_const r
    have hsplit : ∫ z : EuclideanSpace ℝ (Fin d ⊕ Fin 1),
          (∏ j : Fin d, |z (Sum.inl j)| ^ n j) * |z (Sum.inr 0)| ^ r ∂(multivariateGaussian 0 B) =
        (∫ z : EuclideanSpace ℝ (Fin d ⊕ Fin 1),
          (∏ j : Fin d, |z (Sum.inl j)| ^ n j) ∂(multivariateGaussian 0 B)) * c :=
      (hind.comp hmeas₁ hmeas₂).integral_fun_mul_eq_mul_integral
        (hmeas₁.comp (by fun_prop)).aestronglyMeasurable
        (hmeas₂.comp (by fun_prop)).aestronglyMeasurable
    rw [hsplit]; congr 1; rw [← integral_prod_abs_rpow_submatrix hB Sum.inl n, hSubL]

private lemma weakGaussianProductConjectureFor_of_succ {d : ℕ}
    (h : WeakGaussianProductConjectureFor (d + 1)) : WeakGaussianProductConjectureFor d := by
  rw [weakGaussianProductConjectureFor_iff] at h ⊢
  intro S hS n hn
  let e : Fin d ⊕ Fin 1 ≃ Fin (d + 1) := finSumFinEquiv
  let B : Matrix (Fin d ⊕ Fin 1) (Fin d ⊕ Fin 1) ℝ := Matrix.fromBlocks S 0 0 1
  have hB : B.PosSemidef := posSemidef_fromBlocks_fin_one hS
  let n' : Fin (d + 1) → ℝ := Sum.elim n (fun _ ↦ 2) ∘ e.symm
  have hn' : ∀ k : Fin (d + 1), 0 < n' k := fun k ↦ by
    rcases hks : e.symm k with j | r
    · simpa [n', hks] using hn j
    · simp [n', hks]
  have hineq := h (B.submatrix e.symm e.symm) (hB.submatrix e.symm) n' hn'
  obtain ⟨hlhs, hrhs⟩ := fromBlocks_fin_one_abs_rpow_factor hS n 2
  have hc : ∫ z : EuclideanSpace ℝ (Fin d ⊕ Fin 1), |z (Sum.inr 0)| ^ (2 : ℝ)
      ∂(multivariateGaussian 0 B) = 1 := by
    have hpow2 (u : ℝ) : |u| ^ (2 : ℝ) = u * u := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, sq]
    simp_rw [hpow2]
    have hlaw : HasLaw (fun z : EuclideanSpace ℝ (Fin d ⊕ Fin 1) ↦ toLp 2 (fun a ↦ z a))
        (multivariateGaussian 0 B) (multivariateGaussian 0 B) := ⟨by fun_prop, by simp⟩
    simpa [B] using integral_mul_of_hasLaw_multivariateGaussian_zero hlaw hB (Sum.inr 0) (Sum.inr 0)
  rwa [hlhs, hrhs, hc, mul_one, mul_one] at hineq

/-- **Dimension monotonicity of `WeakGaussianProductConjectureFor`**: if `d' ≤ d` and the weak
real-exponent Gaussian Product Conjecture holds in dimension `d`, then it holds in
dimension `d'`. -/
theorem weakGaussianProductConjectureFor_of_le {d' d : ℕ} (hd : d' ≤ d)
    (h : WeakGaussianProductConjectureFor d) : WeakGaussianProductConjectureFor d' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd; clear hd
  induction k with
  | zero => simpa using h
  | succ k ih => exact ih (weakGaussianProductConjectureFor_of_succ h)

/-- **Dimension monotonicity of `ClassicalGaussianProductConjectureFor`**: if `d' ≤ d` and the
classical even-integer Gaussian Product Conjecture holds in dimension `d`, then it holds in
dimension `d'`. -/
theorem classicalGaussianProductConjectureFor_of_le {d' d : ℕ} (hd : d' ≤ d)
    (h : ClassicalGaussianProductConjectureFor d) : ClassicalGaussianProductConjectureFor d' := by
  have hstep : ∀ {m : ℕ}, ClassicalGaussianProductConjectureFor (m + 1) →
      ClassicalGaussianProductConjectureFor m := fun {m} hm ↦ by
    rw [classicalGaussianProductConjectureFor_iff] at hm ⊢
    intro S hS n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    let B : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℝ := Matrix.fromBlocks S 0 0 1
    have hB : B.PosSemidef := posSemidef_fromBlocks_fin_one hS
    have hineq := hm (B.submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
      (hB.submatrix finSumFinEquiv.symm) n
    have hpow (u : ℝ) : u ^ (2 * n) = |u| ^ ((2 * n : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, (even_two_mul n).pow_abs]
    simp_rw [hpow] at hineq ⊢
    have hconst (k : Fin (m + 1)) : (Sum.elim (fun _ : Fin m ↦ ((2 * n : ℕ) : ℝ))
        (fun _ : Fin 1 ↦ ((2 * n : ℕ) : ℝ)) ∘ finSumFinEquiv.symm) k = ((2 * n : ℕ) : ℝ) := by simp
    obtain ⟨hlhs, hrhs⟩ := fromBlocks_fin_one_abs_rpow_factor hS
      (fun _ : Fin m ↦ ((2 * n : ℕ) : ℝ)) ((2 * n : ℕ) : ℝ)
    simp_rw [hconst] at hlhs hrhs; dsimp only [B] at hineq; rw [hlhs, hrhs] at hineq
    have hc_pos : 0 < ∫ z : EuclideanSpace ℝ (Fin m ⊕ Fin 1),
        |z (Sum.inr 0)| ^ ((2 * n : ℕ) : ℝ) ∂(multivariateGaussian 0 B) := by
      simp_rw [← hpow]
      have hmap := (measurePreserving_eval_multivariateGaussian
        (μ := (0 : EuclideanSpace ℝ (Fin m ⊕ Fin 1))) hB (i := Sum.inr 0)).map_eq
      have h1 : B (Sum.inr 0) (Sum.inr 0) = 1 := by simp [B]
      have h0 : (0 : EuclideanSpace ℝ (Fin m ⊕ Fin 1)) (Sum.inr 0) = 0 := rfl
      rw [h0, h1, Real.toNNReal_one] at hmap
      have hc_eq : (∫ z : EuclideanSpace ℝ (Fin m ⊕ Fin 1), z (Sum.inr 0) ^ (2 * n)
          ∂(multivariateGaussian 0 B)) = ∫ u : ℝ, (u - 0) ^ (2 * n) ∂gaussianReal 0 1 := by
        rw [← hmap, integral_map (by fun_prop) (by fun_prop)]; simp
      rw [hc_eq, TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 n]
      simpa using (Nat.cast_pos.mpr (Nat.doubleFactorial_pos (2 * n - 1)) :
        (0 : ℝ) < (2 * n - 1 : ℕ)‼)
    exact le_of_mul_le_mul_right hineq hc_pos
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd; clear hd
  induction k with
  | zero => simpa using h
  | succ k ih => exact ih (hstep h)

/-- **Extension of `WeakGaussianProductConjectureFor d` to nonnegative exponents `0 ≤ n j`**:
assuming `WeakGaussianProductConjectureFor d`, the inequality
`∏ j, 𝔼[|X_j| ^ (n_j)] ≤ 𝔼[∏ j, |X_j| ^ (n_j)]` holds for all `n : Fin d → ℝ` with `∀ j, 0 ≤ n j`
and all `S.PosSemidef` (including singular `S`), by factoring out coordinates with `n j = 0`
(`|x j| ^ 0 = 1`) and applying dimension monotonicity on the support `{j | 0 < n j}`. -/
theorem prod_integral_abs_rpow_le_of_weakGaussianProductConjectureFor {d : ℕ}
    (h : WeakGaussianProductConjectureFor d) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {n : Fin d → ℝ} (hn : ∀ j, 0 ≤ n j) :
    (∏ j : Fin d, ∫ x : EuclideanSpace ℝ (Fin d), |x j| ^ n j ∂(multivariateGaussian 0 S)) ≤
      ∫ x : EuclideanSpace ℝ (Fin d), (∏ j : Fin d, |x j| ^ n j) ∂(multivariateGaussian 0 S) := by
  classical
  let s : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ 0 < n j
  have hs_le : #s ≤ d := by simpa using Finset.card_le_univ s
  have hd' : WeakGaussianProductConjectureFor #s := weakGaussianProductConjectureFor_of_le hs_le h
  let e : Fin #s ≃ s := (Finset.equivFin s).symm
  let f : Fin #s → Fin d := fun k ↦ (e k).1
  let nPos : Fin #s → ℝ := fun k ↦ n (f k)
  have hnPos : ∀ k : Fin #s, 0 < nPos k := fun k ↦ (Finset.mem_filter.mp (e k).2).2
  have hzero : ∀ j : Fin d, j ∉ s → n j = 0 := fun j hj ↦
    le_antisymm (not_lt.mp fun hlt ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)) (hn j)
  have hineq := weakGaussianProductConjectureFor_iff.mp hd' (S.submatrix f f) (hS.submatrix f)
    nPos hnPos
  have hlhs : (∏ k : Fin #s, ∫ y : EuclideanSpace ℝ (Fin #s), |y k| ^ nPos k
        ∂(multivariateGaussian 0 (S.submatrix f f))) =
      ∏ j : Fin d, ∫ x : EuclideanSpace ℝ (Fin d), |x j| ^ n j ∂(multivariateGaussian 0 S) := by
    calc (∏ k : Fin #s, ∫ y : EuclideanSpace ℝ (Fin #s), |y k| ^ nPos k
            ∂(multivariateGaussian 0 (S.submatrix f f)))
        = ∏ k : Fin #s, ∫ x : EuclideanSpace ℝ (Fin d), |x (f k)| ^ n (f k)
            ∂(multivariateGaussian 0 S) :=
          Finset.prod_congr rfl fun k _ ↦ integral_eval_abs_rpow_submatrix hS f k (nPos k)
      _ = ∏ u : s, ∫ x : EuclideanSpace ℝ (Fin d), |x u.1| ^ n u.1 ∂(multivariateGaussian 0 S) :=
          Fintype.prod_equiv e _ _ fun _ ↦ rfl
      _ = ∏ j ∈ s, ∫ x : EuclideanSpace ℝ (Fin d), |x j| ^ n j ∂(multivariateGaussian 0 S) :=
          Finset.prod_coe_sort s (fun j ↦ ∫ x, |x j| ^ n j ∂(multivariateGaussian 0 S))
      _ = ∏ j : Fin d, ∫ x : EuclideanSpace ℝ (Fin d), |x j| ^ n j ∂(multivariateGaussian 0 S) :=
          Finset.prod_subset (Finset.subset_univ s) fun j _ hj ↦ by simp [hzero j hj]
  have hrhs : ∫ y : EuclideanSpace ℝ (Fin #s), (∏ k : Fin #s, |y k| ^ nPos k)
        ∂(multivariateGaussian 0 (S.submatrix f f)) =
      ∫ x : EuclideanSpace ℝ (Fin d), (∏ j : Fin d, |x j| ^ n j) ∂(multivariateGaussian 0 S) := by
    rw [integral_prod_abs_rpow_submatrix hS f nPos]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    exact (Fintype.prod_equiv e _ _ fun _ ↦ rfl).trans
      ((Finset.prod_coe_sort s (fun j ↦ |x j| ^ n j)).trans
        (Finset.prod_subset (Finset.subset_univ s) fun j _ hj ↦ by simp [hzero j hj]))
  rwa [hlhs, hrhs] at hineq

/-- Global nonnegative-exponent corollary of `WeakGaussianProductConjecture` in arbitrary
dimension `d` and for arbitrary `n : Fin d → ℝ` with `∀ j, 0 ≤ n j`. -/
theorem prod_integral_abs_rpow_le_of_weakGaussianProductConjecture
    (h : WeakGaussianProductConjecture) {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) {n : Fin d → ℝ} (hn : ∀ j, 0 ≤ n j) :
    (∏ j : Fin d, ∫ x : EuclideanSpace ℝ (Fin d), |x j| ^ n j ∂(multivariateGaussian 0 S)) ≤
      ∫ x : EuclideanSpace ℝ (Fin d), (∏ j : Fin d, |x j| ^ n j) ∂(multivariateGaussian 0 S) :=
  prod_integral_abs_rpow_le_of_weakGaussianProductConjectureFor (h d) hS hn

end Conjectures

/-! ### 3. Unconditionally Proved Low-Dimensional and Second-Moment Cases -/

section LowDimensionAndSecondMoments

/-- The weak real-exponent Gaussian Product Conjecture holds unconditionally in dimension `0`. -/
theorem weakGaussianProductConjectureFor_zero : WeakGaussianProductConjectureFor 0 := by
  rw [weakGaussianProductConjectureFor_iff]; intro S _ n _; simp

/-- The weak real-exponent Gaussian Product Conjecture holds unconditionally in dimension `1`
(where both sides equal the univariate expectation `𝔼[|X₀| ^ n₀]`). -/
theorem weakGaussianProductConjectureFor_one : WeakGaussianProductConjectureFor 1 := by
  rw [weakGaussianProductConjectureFor_iff]; intro S _ n _; simp

/-- The classical even-integer Gaussian Product Conjecture holds unconditionally in
dimension `0`. -/
theorem classicalGaussianProductConjectureFor_zero : ClassicalGaussianProductConjectureFor 0 :=
  classicalGaussianProductConjectureFor_of_weakGaussianProductConjectureFor
    weakGaussianProductConjectureFor_zero

/-- The classical even-integer Gaussian Product Conjecture holds unconditionally in
dimension `1`. -/
theorem classicalGaussianProductConjectureFor_one : ClassicalGaussianProductConjectureFor 1 :=
  classicalGaussianProductConjectureFor_of_weakGaussianProductConjectureFor
    weakGaussianProductConjectureFor_one

/-- For any positive-semidefinite `S : Matrix ι ι ℝ` and coordinates `i, j : ι`, the centered
second mixed moment `∫ x, x i * x j ∂(multivariateGaussian 0 S)` equals `S i j`. -/
theorem integral_mul_eval_multivariateGaussian_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) :
    ∫ x : EuclideanSpace ℝ ι, x i * x j ∂(multivariateGaussian 0 S) = S i j := by
  have hlaw : HasLaw (fun x : EuclideanSpace ℝ ι ↦ toLp 2 (fun k ↦ x k))
      (multivariateGaussian 0 S) (multivariateGaussian 0 S) := ⟨by fun_prop, by simp⟩
  exact integral_mul_of_hasLaw_multivariateGaussian_zero hlaw hS i j

/-- For any positive-semidefinite `S : Matrix ι ι ℝ` and coordinate `i : ι`,
`∫ x, x i ^ 2 ∂(multivariateGaussian 0 S) = S i i`. -/
theorem integral_sq_eval_multivariateGaussian_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i : ι) :
    ∫ x : EuclideanSpace ℝ ι, x i ^ 2 ∂(multivariateGaussian 0 S) = S i i := by
  simpa only [sq] using integral_mul_eval_multivariateGaussian_zero hS i i

/-- Fourth mixed moment of two squared coordinates under `multivariateGaussian 0 S`:
`∫ x, x i ^ 2 * x j ^ 2 ∂(multivariateGaussian 0 S) = S i i * S j j + 2 * (S i j) ^ 2`
(valid for all `i, j : ι`, including `i = j` and singular `S`). -/
theorem integral_sq_mul_sq_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) :
    ∫ x : EuclideanSpace ℝ ι, x i ^ 2 * x j ^ 2 ∂(multivariateGaussian 0 S) =
      S i i * S j j + 2 * (S i j) ^ 2 := by
  have hrew : (fun x : EuclideanSpace ℝ ι ↦ x i ^ 2 * x j ^ 2) =
      fun x ↦ x i * x i * x j * x j := funext fun x ↦ by ring
  rw [hrew, TauCeti.Probability.integral_mul_mul_mul_multivariateGaussian hS i i j j]; ring

/-- **Exact Second-Moment Gaussian Product Excess**: for any positive-semidefinite
`S : Matrix ι ι ℝ` and any coordinates `i, j : ι` (distinct or equal),
`𝔼[X_i^2 X_j^2] - 𝔼[X_i^2] 𝔼[X_j^2] = 2 (S_{ij})^2`. -/
theorem integral_sq_mul_sq_sub_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) :
    ∫ x : EuclideanSpace ℝ ι, x i ^ 2 * x j ^ 2 ∂(multivariateGaussian 0 S) -
      (∫ x : EuclideanSpace ℝ ι, x i ^ 2 ∂(multivariateGaussian 0 S)) *
        (∫ x : EuclideanSpace ℝ ι, x j ^ 2 ∂(multivariateGaussian 0 S)) = 2 * (S i j) ^ 2 := by
  rw [integral_sq_mul_sq_multivariateGaussian hS i j,
    integral_sq_eval_multivariateGaussian_zero hS i,
    integral_sq_eval_multivariateGaussian_zero hS j]; ring

/-- **Bivariate Second-Moment Gaussian Product Inequality**: for any positive-semidefinite
`S : Matrix ι ι ℝ` and coordinates `i, j : ι`, `𝔼[X_i^2] 𝔼[X_j^2] ≤ 𝔼[X_i^2 X_j^2]`. -/
theorem mul_integral_sq_le_integral_sq_mul_sq_multivariateGaussian {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) :
    (∫ x : EuclideanSpace ℝ ι, x i ^ 2 ∂(multivariateGaussian 0 S)) *
        (∫ x : EuclideanSpace ℝ ι, x j ^ 2 ∂(multivariateGaussian 0 S)) ≤
      ∫ x : EuclideanSpace ℝ ι, x i ^ 2 * x j ^ 2 ∂(multivariateGaussian 0 S) := by
  linarith [integral_sq_mul_sq_sub_multivariateGaussian hS i j,
    show 0 ≤ 2 * (S i j) ^ 2 by positivity]

/-- Bivariate `Fin 2` product form of the second-moment Gaussian Product Inequality (`n = 1` of
`ClassicalGaussianProductConjectureFor 2`). -/
theorem prod_integral_sq_le_fin_two_multivariateGaussian
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef) :
    (∏ j : Fin 2, ∫ x : EuclideanSpace ℝ (Fin 2), x j ^ 2 ∂(multivariateGaussian 0 S)) ≤
      ∫ x : EuclideanSpace ℝ (Fin 2), (∏ j : Fin 2, x j ^ 2) ∂(multivariateGaussian 0 S) := by
  simpa [Fin.prod_univ_two] using
    mul_integral_sq_le_integral_sq_mul_sq_multivariateGaussian hS (0 : Fin 2) (1 : Fin 2)

end LowDimensionAndSecondMoments

/-! ### 4. Sixth Mixed Moment `(X₁² X₂² X₃²)` and Strong-GPI Counterexample (`d = 3`) -/

section SixthMomentAndStrongCounterexample

private lemma sum_isPairing_pairBlockWeight_empty {α : Type*} [DecidableEq α] (K : α → α → ℝ) :
    (∑ P ∈ Finset.univ.filter (fun P : Finpartition (∅ : Finset α) ↦ P.IsPairing),
        ∏ B ∈ P.parts, pairBlockWeight K B) = 1 := by
  have huniq : (Finset.univ.filter fun P : Finpartition (∅ : Finset α) ↦ P.IsPairing) =
      {Finpartition.empty (Finset α)} := by
    ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    obtain rfl : P = Finpartition.empty (Finset α) := by
      ext B; simp [Finpartition.parts_eq_empty_iff.mpr rfl]
    simp [Finpartition.isPairing_iff]
  rw [huniq, Finset.sum_singleton]; simp

private lemma sum_isPairing_pairBlockWeight_two {α : Type*} [DecidableEq α]
    {K : α → α → ℝ} (hsym : ∀ u v, K u v = K v u) {a b : α} (hab : a ≠ b) :
    (∑ P ∈ Finset.univ.filter (fun P : Finpartition ({a, b} : Finset α) ↦ P.IsPairing),
        ∏ B ∈ P.parts, pairBlockWeight K B) = K a b := by
  rw [Finpartition.sum_filter_isPairing_eq_sum_erase (Finset.mem_insert_self a {b})
      (pairBlockWeight K), Finset.erase_insert (by simp [hab]), Finset.sum_singleton,
    Finset.erase_singleton, sum_isPairing_pairBlockWeight_empty K, mul_one,
    pairBlockWeight_pair hab (hsym a b)]

private lemma sum_isPairing_pairBlockWeight_four {α : Type*} [DecidableEq α]
    {K : α → α → ℝ} (hsym : ∀ u v, K u v = K v u) {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (∑ P ∈ Finset.univ.filter (fun P : Finpartition ({a, b, c, d} : Finset α) ↦ P.IsPairing),
        ∏ B ∈ P.parts, pairBlockWeight K B) =
      K a b * K c d + K a c * K b d + K a d * K b c := by
  have ha_not : a ∉ ({b, c, d} : Finset α) := by simp [hab, hac, had]
  have hb_not : b ∉ ({c, d} : Finset α) := by simp [hbc, hbd]
  have herase_c : ({b, c, d} : Finset α).erase c = {b, d} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; grind
  have herase_d : ({b, c, d} : Finset α).erase d = {b, c} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; grind
  rw [Finpartition.sum_filter_isPairing_eq_sum_erase (Finset.mem_insert_self a {b, c, d})
      (pairBlockWeight K), Finset.erase_insert ha_not, Finset.sum_insert hb_not,
    Finset.sum_pair hcd, Finset.erase_insert hb_not, herase_c, herase_d,
    pairBlockWeight_pair hab (hsym a b), pairBlockWeight_pair hac (hsym a c),
    pairBlockWeight_pair had (hsym a d), sum_isPairing_pairBlockWeight_two hsym hcd,
    sum_isPairing_pairBlockWeight_two hsym hbd, sum_isPairing_pairBlockWeight_two hsym hbc]
  ring

private lemma sum_isPairing_pairBlockWeight_fin_six {K : Fin 6 → Fin 6 → ℝ}
    (hsym : ∀ u v, K u v = K v u) :
    (∑ P ∈ Finset.univ.filter
        (fun P : Finpartition (Finset.univ : Finset (Fin 6)) ↦ P.IsPairing),
        ∏ B ∈ P.parts, pairBlockWeight K B) =
      K 0 1 * (K 2 3 * K 4 5 + K 2 4 * K 3 5 + K 2 5 * K 3 4) +
      K 0 2 * (K 1 3 * K 4 5 + K 1 4 * K 3 5 + K 1 5 * K 3 4) +
      K 0 3 * (K 1 2 * K 4 5 + K 1 4 * K 2 5 + K 1 5 * K 2 4) +
      K 0 4 * (K 1 2 * K 3 5 + K 1 3 * K 2 5 + K 1 5 * K 2 3) +
      K 0 5 * (K 1 2 * K 3 4 + K 1 3 * K 2 4 + K 1 4 * K 2 3) := by
  rw [Finpartition.sum_filter_isPairing_eq_sum_erase (Finset.mem_univ (0 : Fin 6))
      (pairBlockWeight K),
    (by decide : (Finset.univ : Finset (Fin 6)).erase 0 = {1, 2, 3, 4, 5}),
    Finset.sum_insert (by decide : (1 : Fin 6) ∉ ({2, 3, 4, 5} : Finset (Fin 6))),
    Finset.sum_insert (by decide : (2 : Fin 6) ∉ ({3, 4, 5} : Finset (Fin 6))),
    Finset.sum_insert (by decide : (3 : Fin 6) ∉ ({4, 5} : Finset (Fin 6))),
    Finset.sum_pair (by decide : (4 : Fin 6) ≠ 5),
    (by decide : ({1, 2, 3, 4, 5} : Finset (Fin 6)).erase 1 = {2, 3, 4, 5}),
    (by decide : ({1, 2, 3, 4, 5} : Finset (Fin 6)).erase 2 = {1, 3, 4, 5}),
    (by decide : ({1, 2, 3, 4, 5} : Finset (Fin 6)).erase 3 = {1, 2, 4, 5}),
    (by decide : ({1, 2, 3, 4, 5} : Finset (Fin 6)).erase 4 = {1, 2, 3, 5}),
    (by decide : ({1, 2, 3, 4, 5} : Finset (Fin 6)).erase 5 = {1, 2, 3, 4}),
    pairBlockWeight_pair (by decide : (0 : Fin 6) ≠ 1) (hsym 0 1),
    pairBlockWeight_pair (by decide : (0 : Fin 6) ≠ 2) (hsym 0 2),
    pairBlockWeight_pair (by decide : (0 : Fin 6) ≠ 3) (hsym 0 3),
    pairBlockWeight_pair (by decide : (0 : Fin 6) ≠ 4) (hsym 0 4),
    pairBlockWeight_pair (by decide : (0 : Fin 6) ≠ 5) (hsym 0 5)]
  repeat rw [sum_isPairing_pairBlockWeight_four hsym (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)]
  ring

/-- **Sixth Mixed Moment of Three Squared Coordinates**: for any positive-semidefinite
`S : Matrix ι ι ℝ` and coordinates `i, j, k : ι`, `𝔼[X_i^2 X_j^2 X_k^2]` equals
`S_{ii} S_{jj} S_{kk} + 2 S_{ij}^2 S_{kk} + 2 S_{ii} S_{jk}^2 + 2 S_{ik}^2 S_{jj}`
`+ 8 S_{ij} S_{ik} S_{jk}`. -/
theorem integral_sq_mul_sq_mul_sq_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j k : ι) :
    ∫ x : EuclideanSpace ℝ ι, (x i ^ 2 * x j ^ 2 * x k ^ 2) ∂(multivariateGaussian 0 S) =
      S i i * S j j * S k k + 2 * (S i j) ^ 2 * S k k + 2 * S i i * (S j k) ^ 2 +
        2 * (S i k) ^ 2 * S j j + 8 * S i j * S i k * S j k := by
  let idx : Fin 6 → ι := fun u ↦ if u = 0 ∨ u = 1 then i else if u = 2 ∨ u = 3 then j else k
  have hidx : idx 0 = i ∧ idx 1 = i ∧ idx 2 = j ∧ idx 3 = j ∧ idx 4 = k ∧ idx 5 = k := by
    simp [idx]
  rcases hidx with ⟨h0, h1, h2, h3, h4, h5⟩
  have hprod : (fun x : EuclideanSpace ℝ ι ↦ x i ^ 2 * x j ^ 2 * x k ^ 2) =
      fun x ↦ ∏ u ∈ (Finset.univ : Finset (Fin 6)), x (idx u) := by
    ext x; rw [Fin.prod_univ_six, h0, h1, h2, h3, h4, h5]; ring
  have hsymm (a b : ι) : S a b = S b a := by simpa using (hS.isHermitian.apply a b).symm
  rw [hprod, integral_prod_eval_multivariateGaussian_zero hS Finset.univ idx,
    sum_isPairing_pairBlockWeight_fin_six (fun u v ↦ hsymm (idx u) (idx v)),
    h0, h1, h2, h3, h4, h5]
  ring

/-- **General Three-Coordinate Strong-GPI Excess Identity**: for any positive-semidefinite
`S : Matrix ι ι ℝ` and coordinates `i, j, k : ι`, `𝔼[X_i^2 X_j^2 X_k^2] - 𝔼[X_i^2 X_j^2] 𝔼[X_k^2]`
equals `2 (S_{ii} S_{jk}^2 + 4 S_{ij} S_{ik} S_{jk} + S_{ik}^2 S_{jj})`. -/
theorem integral_sq_mul_sq_mul_sq_sub_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j k : ι) :
    ∫ x : EuclideanSpace ℝ ι, (x i ^ 2 * x j ^ 2 * x k ^ 2) ∂(multivariateGaussian 0 S) -
      (∫ x : EuclideanSpace ℝ ι, (x i ^ 2 * x j ^ 2) ∂(multivariateGaussian 0 S)) *
        (∫ x : EuclideanSpace ℝ ι, x k ^ 2 ∂(multivariateGaussian 0 S)) =
      2 * (S i i * (S j k) ^ 2 + 4 * S i j * S i k * S j k + (S i k) ^ 2 * S j j) := by
  rw [integral_sq_mul_sq_mul_sq_multivariateGaussian hS i j k,
    integral_sq_mul_sq_multivariateGaussian hS i j,
    integral_sq_eval_multivariateGaussian_zero hS k]
  ring

/-- **Trivariate Strong-GPI Excess Formula (`Fin 3`, `(n₁, n₂, n₃) = (2, 2, 2)`)**: for any
positive-semidefinite `S : Matrix (Fin 3) (Fin 3) ℝ`,
`𝔼[X₀² X₁² X₂²] - 𝔼[X₀² X₁²] 𝔼[X₂²] = 2 (S₀₀ S₁₂² + 4 S₀₁ S₀₂ S₁₂ + S₀₂² S₁₁)`. -/
theorem integral_sq_prod_fin_three_sub_multivariateGaussian
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosSemidef) :
    ∫ x : EuclideanSpace ℝ (Fin 3), (x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2) ∂(multivariateGaussian 0 S) -
      (∫ x : EuclideanSpace ℝ (Fin 3), (x 0 ^ 2 * x 1 ^ 2) ∂(multivariateGaussian 0 S)) *
        (∫ x : EuclideanSpace ℝ (Fin 3), x 2 ^ 2 ∂(multivariateGaussian 0 S)) =
      2 * (S 0 0 * (S 1 2) ^ 2 + 4 * S 0 1 * S 0 2 * S 1 2 + (S 0 2) ^ 2 * S 1 1) :=
  integral_sq_mul_sq_mul_sq_sub_multivariateGaussian hS 0 1 2

/-- **Unconditional Trivariate Weak Second-Moment Gaussian Product Inequality** (Frenkel 2008 at
`d = 3`): for every positive-semidefinite `S : Matrix (Fin 3) (Fin 3) ℝ`,
`∏ j : Fin 3, 𝔼[X_j²] ≤ 𝔼[∏ j : Fin 3, X_j²]`, even when the strong form fails. -/
theorem prod_integral_sq_le_fin_three_multivariateGaussian
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosSemidef) :
    (∏ j : Fin 3, ∫ x : EuclideanSpace ℝ (Fin 3), x j ^ 2 ∂(multivariateGaussian 0 S)) ≤
      ∫ x : EuclideanSpace ℝ (Fin 3), (∏ j : Fin 3, x j ^ 2) ∂(multivariateGaussian 0 S) := by
  have hlhs : (∏ j : Fin 3, ∫ x : EuclideanSpace ℝ (Fin 3), x j ^ 2
        ∂(multivariateGaussian 0 S)) = S 0 0 * S 1 1 * S 2 2 := by
    rw [Fin.prod_univ_three, integral_sq_eval_multivariateGaussian_zero hS 0,
      integral_sq_eval_multivariateGaussian_zero hS 1,
      integral_sq_eval_multivariateGaussian_zero hS 2, mul_assoc]
  have hrhs : ∫ x : EuclideanSpace ℝ (Fin 3), (∏ j : Fin 3, x j ^ 2)
        ∂(multivariateGaussian 0 S) = S 0 0 * S 1 1 * S 2 2 + 2 * (S 0 1) ^ 2 * S 2 2 +
        2 * S 0 0 * (S 1 2) ^ 2 + 2 * (S 0 2) ^ 2 * S 1 1 + 8 * S 0 1 * S 0 2 * S 1 2 := by
    rw [show (fun x : EuclideanSpace ℝ (Fin 3) ↦ ∏ j : Fin 3, x j ^ 2) =
          fun x ↦ x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 from
          funext fun x ↦ by simp [Fin.prod_univ_three, mul_assoc],
      integral_sq_mul_sq_mul_sq_multivariateGaussian hS 0 1 2]
  rw [hlhs, hrhs]
  let v : Fin 3 → ℝ := fun a ↦ if a = 0 then S 1 2 else if a = 1 then S 0 2 else S 0 1
  have hv : 0 ≤ star v ⬝ᵥ (S *ᵥ v) := hS.dotProduct_mulVec_nonneg v
  have hsymm (a b : Fin 3) : S a b = S b a := by simpa using (hS.isHermitian.apply a b).symm
  have hv_eq : star v ⬝ᵥ (S *ᵥ v) = S 0 0 * (S 1 2) ^ 2 + (S 0 2) ^ 2 * S 1 1 +
      (S 0 1) ^ 2 * S 2 2 + 6 * S 0 1 * S 0 2 * S 1 2 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_three, star_trivial, v,
      hsymm 1 0, hsymm 2 0, hsymm 2 1]; norm_num [Fin.ext_iff]; ring
  have h00 : 0 ≤ S 0 0 := hS.diag_nonneg
  have h11 : 0 ≤ S 1 1 := hS.diag_nonneg
  have h22 : 0 ≤ S 2 2 := hS.diag_nonneg
  linarith [hv_eq ▸ hv, show 0 ≤ (S 0 1) ^ 2 * S 2 2 + S 0 0 * (S 1 2) ^ 2 +
    (S 0 2) ^ 2 * S 1 1 by positivity]

/-- Symmetric `3 × 3` correlation matrix with unit diagonal, `(0, 1) = (1, 0) = σ₁₂`, and
`(0, 2) = (2, 0) = (1, 2) = (2, 1) = ρ` used by Edelmann, Richards, and Royen to refute the
strong form of the Gaussian Product Inequality at `d = 3`, `(n₁, n₂, n₃) = (2, 2, 2)`. -/
@[expose] def strongGpiCounterexampleCov (σ₁₂ ρ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    if i = j then 1 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then σ₁₂ else ρ

/-- Definitional formula for `strongGpiCounterexampleCov`. -/
theorem strongGpiCounterexampleCov_def (σ₁₂ ρ : ℝ) :
    strongGpiCounterexampleCov σ₁₂ ρ = Matrix.of fun i j : Fin 3 ↦
      if i = j then 1 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then σ₁₂ else ρ := rfl

@[simp, grind =]
theorem strongGpiCounterexampleCov_apply (σ₁₂ ρ : ℝ) (i j : Fin 3) :
    strongGpiCounterexampleCov σ₁₂ ρ i j =
      if i = j then 1 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then σ₁₂ else ρ := rfl

/-- `strongGpiCounterexampleCov σ₁₂ ρ` is symmetric (hence Hermitian over `ℝ`) for all `σ₁₂, ρ`. -/
theorem isHermitian_strongGpiCounterexampleCov (σ₁₂ ρ : ℝ) :
    (strongGpiCounterexampleCov σ₁₂ ρ).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma dotProduct_mulVec_strongGpiCounterexampleCov (σ₁₂ ρ : ℝ) (v : Fin 3 → ℝ) :
    star v ⬝ᵥ (strongGpiCounterexampleCov σ₁₂ ρ *ᵥ v) =
      (1 / 2) * (1 - σ₁₂) * (v 0 - v 1) ^ 2 + (v 2 + ρ * (v 0 + v 1)) ^ 2 +
        (1 / 2) * (1 + σ₁₂ - 2 * ρ ^ 2) * (v 0 + v 1) ^ 2 := by
  simp only [dotProduct, mulVec, Fin.sum_univ_three, star_trivial,
    strongGpiCounterexampleCov_apply]
  norm_num [Fin.ext_iff]; ring

/-- `strongGpiCounterexampleCov σ₁₂ ρ` is positive definite whenever `2 * ρ ^ 2 - 1 < σ₁₂` and
`σ₁₂ < 1` (in particular whenever `σ₁₂ ∈ Set.Ioo (2 * ρ ^ 2 - 1) (-1 / 2)`). -/
theorem posDef_strongGpiCounterexampleCov {σ₁₂ ρ : ℝ}
    (hlo : 2 * ρ ^ 2 - 1 < σ₁₂) (hhi : σ₁₂ < 1) :
    (strongGpiCounterexampleCov σ₁₂ ρ).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_strongGpiCounterexampleCov σ₁₂ ρ, fun v hv ↦ ?_⟩
  rw [dotProduct_mulVec_strongGpiCounterexampleCov]
  have ht₁ : 0 ≤ (1 / 2) * (1 - σ₁₂) * (v 0 - v 1) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have ht₂ : 0 ≤ (v 2 + ρ * (v 0 + v 1)) ^ 2 := sq_nonneg _
  have ht₃ : 0 ≤ (1 / 2) * (1 + σ₁₂ - 2 * ρ ^ 2) * (v 0 + v 1) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  by_contra! hle
  have hdiff : v 0 - v 1 = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have hsum : v 0 + v 1 = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have hmid : v 2 + ρ * (v 0 + v 1) = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have hv0 : v 0 = 0 := by linarith
  have hv1 : v 1 = 0 := by linarith
  have hv2 : v 2 = 0 := by rw [hsum, mul_zero, add_zero] at hmid; exact hmid
  apply hv; ext i; fin_cases i
  · exact hv0
  · exact hv1
  · exact hv2

/-- Exact parameter characterization of positive definiteness for
`strongGpiCounterexampleCov σ₁₂ ρ`: it is positive definite if and only if
`2 * ρ ^ 2 - 1 < σ₁₂ ∧ σ₁₂ < 1`. -/
@[grind =]
theorem posDef_strongGpiCounterexampleCov_iff (σ₁₂ ρ : ℝ) :
    (strongGpiCounterexampleCov σ₁₂ ρ).PosDef ↔ 2 * ρ ^ 2 - 1 < σ₁₂ ∧ σ₁₂ < 1 := by
  refine ⟨fun hpd ↦ ?_, fun ⟨hlo, hhi⟩ ↦ posDef_strongGpiCounterexampleCov hlo hhi⟩
  have hquad := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2
  let v₁ : Fin 3 → ℝ := fun a ↦ if a = 0 then 1 else if a = 1 then -1 else 0
  let v₂ : Fin 3 → ℝ := fun a ↦ if a = 0 then 1 else if a = 1 then 1 else -2 * ρ
  have hv₁ : v₁ ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num [v₁] at this
  have hv₂ : v₂ ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num [v₂] at this
  have hq₁ := hquad hv₁
  have hq₂ := hquad hv₂
  rw [dotProduct_mulVec_strongGpiCounterexampleCov] at hq₁ hq₂
  dsimp only [v₁, v₂] at hq₁ hq₂
  norm_num at hq₁ hq₂
  constructor <;> linarith

/-- Under `multivariateGaussian 0 (strongGpiCounterexampleCov σ₁₂ ρ)` (when positive semidefinite),
the strong-GPI difference `𝔼[X₀² X₁² X₂²] - 𝔼[X₀² X₁²] 𝔼[X₂²]` equals `4 ρ² (1 + 2 σ₁₂)`. -/
theorem integral_sq_prod_strongGpiCounterexampleCov_sub {σ₁₂ ρ : ℝ}
    (hS : (strongGpiCounterexampleCov σ₁₂ ρ).PosSemidef) :
    ∫ x : EuclideanSpace ℝ (Fin 3), (x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2)
        ∂(multivariateGaussian 0 (strongGpiCounterexampleCov σ₁₂ ρ)) -
      (∫ x : EuclideanSpace ℝ (Fin 3), (x 0 ^ 2 * x 1 ^ 2)
          ∂(multivariateGaussian 0 (strongGpiCounterexampleCov σ₁₂ ρ))) *
        (∫ x : EuclideanSpace ℝ (Fin 3), x 2 ^ 2
          ∂(multivariateGaussian 0 (strongGpiCounterexampleCov σ₁₂ ρ))) =
      4 * ρ ^ 2 * (1 + 2 * σ₁₂) := by
  rw [integral_sq_prod_fin_three_sub_multivariateGaussian hS]
  simp only [strongGpiCounterexampleCov_apply]; norm_num [Fin.ext_iff]; ring

/-- **Parametric Counterexample Family to Strong GPI (`d = 3`, `n = (2, 2, 2)`)**: for any `ρ` with
`0 < |ρ|` and `σ₁₂ ∈ Set.Ioo (2 * ρ ^ 2 - 1) (-1 / 2)` (which is nonempty precisely when
`|ρ| < 1 / 2`), `strongGpiCounterexampleCov σ₁₂ ρ` is positive definite and
`𝔼[X₀² X₁² X₂²] - 𝔼[X₀² X₁²] 𝔼[X₂²] = 4 ρ² (1 + 2 σ₁₂) < 0`. -/
theorem integral_sq_prod_strongGpiCounterexampleCov_sub_lt_zero {σ₁₂ ρ : ℝ}
    (hρ : 0 < |ρ|) (hσ : σ₁₂ ∈ Set.Ioo (2 * ρ ^ 2 - 1) (-1 / 2)) :
    ∫ x : EuclideanSpace ℝ (Fin 3), (x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2)
        ∂(multivariateGaussian 0 (strongGpiCounterexampleCov σ₁₂ ρ)) -
      (∫ x : EuclideanSpace ℝ (Fin 3), (x 0 ^ 2 * x 1 ^ 2)
          ∂(multivariateGaussian 0 (strongGpiCounterexampleCov σ₁₂ ρ))) *
        (∫ x : EuclideanSpace ℝ (Fin 3), x 2 ^ 2
          ∂(multivariateGaussian 0 (strongGpiCounterexampleCov σ₁₂ ρ))) < 0 := by
  have hpd := posDef_strongGpiCounterexampleCov hσ.1 (by linarith [hσ.2])
  rw [integral_sq_prod_strongGpiCounterexampleCov_sub hpd.posSemidef]
  have hρ_sq : 0 < ρ ^ 2 := by rw [← sq_abs]; exact pow_pos hρ 2
  nlinarith [hσ.2]

/-- Whenever `0 < |ρ|` and `|ρ| < 1 / 2`, the interval `Set.Ioo (2 * ρ ^ 2 - 1) (-1 / 2)` is
nonempty and every `σ₁₂` in it yields a positive-definite covariance matrix violating the strong
Gaussian Product Inequality. -/
theorem exists_strongGpiCounterexampleCov_of_abs_mem_Ioo {ρ : ℝ}
    (hρ₀ : 0 < |ρ|) (hρ₁ : |ρ| < 1 / 2) :
    ∃ σ₁₂ ∈ Set.Ioo (2 * ρ ^ 2 - 1) (-1 / 2),
      (strongGpiCounterexampleCov σ₁₂ ρ).PosDef ∧
        ∫ x : EuclideanSpace ℝ (Fin 3), (x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2)
            ∂(multivariateGaussian 0 (strongGpiCounterexampleCov σ₁₂ ρ)) -
          (∫ x : EuclideanSpace ℝ (Fin 3), (x 0 ^ 2 * x 1 ^ 2)
              ∂(multivariateGaussian 0 (strongGpiCounterexampleCov σ₁₂ ρ))) *
            (∫ x : EuclideanSpace ℝ (Fin 3), x 2 ^ 2
              ∂(multivariateGaussian 0 (strongGpiCounterexampleCov σ₁₂ ρ))) < 0 := by
  have hρ_sq : ρ ^ 2 < 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg ρ]
  exact ⟨ρ ^ 2 - 3 / 4, ⟨by linarith, by linarith⟩,
    posDef_strongGpiCounterexampleCov (by linarith) (by linarith),
    integral_sq_prod_strongGpiCounterexampleCov_sub_lt_zero hρ₀ ⟨by linarith, by linarith⟩⟩

private lemma strongGpi_finset_two_lt_iff {S : Matrix (Fin 3) (Fin 3) ℝ} :
    (∫ x : EuclideanSpace ℝ (Fin 3), (∏ j : Fin 3, |x j| ^ (2 : ℝ)) ∂(multivariateGaussian 0 S) <
      (∫ x : EuclideanSpace ℝ (Fin 3), (∏ j ∈ ({0, 1} : Finset (Fin 3)), |x j| ^ (2 : ℝ))
          ∂(multivariateGaussian 0 S)) *
        ∫ x : EuclideanSpace ℝ (Fin 3), (∏ j ∈ ({0, 1} : Finset (Fin 3))ᶜ, |x j| ^ (2 : ℝ))
          ∂(multivariateGaussian 0 S)) ↔
      ∫ x : EuclideanSpace ℝ (Fin 3), (x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2) ∂(multivariateGaussian 0 S) -
        (∫ x : EuclideanSpace ℝ (Fin 3), (x 0 ^ 2 * x 1 ^ 2) ∂(multivariateGaussian 0 S)) *
          (∫ x : EuclideanSpace ℝ (Fin 3), x 2 ^ 2 ∂(multivariateGaussian 0 S)) < 0 := by
  have hpow2 (u : ℝ) : |u| ^ (2 : ℝ) = u ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  have hcompl : (({0, 1} : Finset (Fin 3))ᶜ : Finset (Fin 3)) = {2} := by decide
  have hfull : (fun x : EuclideanSpace ℝ (Fin 3) ↦ ∏ j : Fin 3, |x j| ^ (2 : ℝ)) =
      fun x ↦ x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 :=
    funext fun x ↦ by simp [Fin.prod_univ_three, hpow2, mul_assoc]
  have hpair : (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ∏ j ∈ ({0, 1} : Finset (Fin 3)), |x j| ^ (2 : ℝ)) = fun x ↦ x 0 ^ 2 * x 1 ^ 2 :=
    funext fun x ↦ by rw [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1), hpow2, hpow2]
  have hsing : (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ∏ j ∈ ({0, 1} : Finset (Fin 3))ᶜ, |x j| ^ (2 : ℝ)) = fun x ↦ x 2 ^ 2 :=
    funext fun x ↦ by rw [hcompl, Finset.prod_singleton, hpow2]
  rw [hfull, hpair, hsing, sub_lt_zero]

/-- First concrete numerical benchmark from Edelmann, Richards, and Royen: at
`(σ₁₂, ρ) = (-3 / 5, 2 / 5)`, `strongGpiCounterexampleCov (-3 / 5) (2 / 5)` is positive definite. -/
theorem posDef_strongGpiCounterexampleCov_neg_three_fifths :
    (strongGpiCounterexampleCov (-3 / 5) (2 / 5)).PosDef :=
  posDef_strongGpiCounterexampleCov (by norm_num) (by norm_num)

/-- First concrete numerical benchmark from Edelmann, Richards, and Royen: at
`(σ₁₂, ρ) = (-3 / 5, 2 / 5)`, `strongGpiCounterexampleCov (-3 / 5) (2 / 5)` is positive definite
and strictly violates the strong Gaussian Product Inequality on `I = {0, 1}` with exponent vector
`n = fun _ ↦ 2` (with exact difference `-16 / 125 < 0`). -/
theorem strongGpi_violation_neg_three_fifths :
    (strongGpiCounterexampleCov (-3 / 5) (2 / 5)).PosDef ∧
      ∫ x : EuclideanSpace ℝ (Fin 3), (∏ j : Fin 3, |x j| ^ (2 : ℝ))
          ∂(multivariateGaussian 0 (strongGpiCounterexampleCov (-3 / 5) (2 / 5))) <
        (∫ x : EuclideanSpace ℝ (Fin 3), (∏ j ∈ ({0, 1} : Finset (Fin 3)), |x j| ^ (2 : ℝ))
            ∂(multivariateGaussian 0 (strongGpiCounterexampleCov (-3 / 5) (2 / 5)))) *
          ∫ x : EuclideanSpace ℝ (Fin 3), (∏ j ∈ ({0, 1} : Finset (Fin 3))ᶜ, |x j| ^ (2 : ℝ))
            ∂(multivariateGaussian 0 (strongGpiCounterexampleCov (-3 / 5) (2 / 5))) :=
  ⟨posDef_strongGpiCounterexampleCov_neg_three_fifths,
    strongGpi_finset_two_lt_iff.mpr <|
      integral_sq_prod_strongGpiCounterexampleCov_sub_lt_zero (by norm_num)
        ⟨by norm_num, by norm_num⟩⟩

/-- Second concrete numerical benchmark from Edelmann, Richards, and Royen: at
`(σ₁₂, ρ) = (-3 / 4, 3 / 10)`, `strongGpiCounterexampleCov (-3 / 4) (3 / 10)` is positive
definite. -/
theorem posDef_strongGpiCounterexampleCov_neg_three_fourths :
    (strongGpiCounterexampleCov (-3 / 4) (3 / 10)).PosDef :=
  posDef_strongGpiCounterexampleCov (by norm_num) (by norm_num)

/-- Second concrete numerical benchmark from Edelmann, Richards, and Royen: at
`(σ₁₂, ρ) = (-3 / 4, 3 / 10)`, `strongGpiCounterexampleCov (-3 / 4) (3 / 10)` is positive
definite and strictly violates the strong Gaussian Product Inequality on `I = {0, 1}` with
exponent vector `n = fun _ ↦ 2` (with exact difference `-9 / 50 < 0`). -/
theorem strongGpi_violation_neg_three_fourths :
    (strongGpiCounterexampleCov (-3 / 4) (3 / 10)).PosDef ∧
      ∫ x : EuclideanSpace ℝ (Fin 3), (∏ j : Fin 3, |x j| ^ (2 : ℝ))
          ∂(multivariateGaussian 0 (strongGpiCounterexampleCov (-3 / 4) (3 / 10))) <
        (∫ x : EuclideanSpace ℝ (Fin 3), (∏ j ∈ ({0, 1} : Finset (Fin 3)), |x j| ^ (2 : ℝ))
            ∂(multivariateGaussian 0 (strongGpiCounterexampleCov (-3 / 4) (3 / 10)))) *
          ∫ x : EuclideanSpace ℝ (Fin 3), (∏ j ∈ ({0, 1} : Finset (Fin 3))ᶜ, |x j| ^ (2 : ℝ))
            ∂(multivariateGaussian 0 (strongGpiCounterexampleCov (-3 / 4) (3 / 10))) :=
  ⟨posDef_strongGpiCounterexampleCov_neg_three_fourths,
    strongGpi_finset_two_lt_iff.mpr <|
      integral_sq_prod_strongGpiCounterexampleCov_sub_lt_zero (by norm_num)
        ⟨by norm_num, by norm_num⟩⟩

/-- **Refutation of Unrestricted Strong GPI at `d = 3`**: the strong form of the Gaussian Product
Inequality fails to hold over all `3 × 3` positive-definite covariance matrices `S`, subsets
`I ⊆ Fin 3`, and positive exponent vectors `n : Fin 3 → ℝ`. -/
theorem not_forall_strongGpi_fin_three :
    ¬ (∀ (S : Matrix (Fin 3) (Fin 3) ℝ), S.PosDef →
        ∀ (I : Finset (Fin 3)) (n : Fin 3 → ℝ), (∀ j, 0 < n j) →
          (∫ x : EuclideanSpace ℝ (Fin 3), (∏ j ∈ I, |x j| ^ n j) ∂(multivariateGaussian 0 S)) *
            (∫ x : EuclideanSpace ℝ (Fin 3), (∏ j ∈ Iᶜ, |x j| ^ n j) ∂(multivariateGaussian 0 S)) ≤
          ∫ x : EuclideanSpace ℝ (Fin 3), (∏ j : Fin 3, |x j| ^ n j)
            ∂(multivariateGaussian 0 S)) := by
  intro hall
  obtain ⟨hpd, hlt⟩ := strongGpi_violation_neg_three_fifths
  exact not_le_of_gt hlt (hall _ hpd {0, 1} (fun _ ↦ 2) (fun _ ↦ two_pos))

end SixthMomentAndStrongCounterexample

end PaperLib.ProbabilityTheory
