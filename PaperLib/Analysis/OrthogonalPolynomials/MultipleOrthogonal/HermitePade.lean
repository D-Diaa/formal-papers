module

public import PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal.Defs
public import PaperLib.Probability.FreeProbability.BooleanConvolution.Basic
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

/-!
# Type I and Type II Hermite–Padé Approximation of Cauchy Transforms

Exact algebraic divided-difference numerator polynomials and asymptotic error analysis linking
Type I and Type II multiple orthogonal polynomials (`Polynomial.IsTypeIIMOP`,
`Polynomial.IsTypeIMOP`, `Polynomial.IsNormalizedTypeIMOP`) to simultaneous rational approximation
of Cauchy transforms `PaperLib.ProbabilityTheory.cauchyTransform (μ j) z = ∫ x, (z - x)⁻¹ ∂μ j`:

1. **Cauchy numerator polynomials (`Polynomial.cauchyNumeratorPoly`,
   `Polynomial.typeIINumeratorPoly`, `Polynomial.typeINumeratorPoly`)**: explicit real polynomial
   formula representing `Z ↦ ∫ (P(Z) - P(x)) / (Z - x) dμ(x)` of degree strictly below `deg P`,
   together with exact integral error identities off the support of `μ`.
2. **Orthogonal remainder factorization (`Polynomial.typeII_cauchy_error_eq_pow_inv_mul`,
   `Polynomial.typeI_cauchy_error_eq_pow_inv_mul`)**:
   cancellation of lower-degree moments via the geometric expansion of `(z - x)⁻¹`, yielding exact
   non-real remainder bounds for `z.im ≠ 0` (`norm_typeII_cauchy_error_le`,
   `norm_typeI_cauchy_error_le`).
3. **Asymptotics as `z → ∞`**: both Stolz-sector `O(|z|^{-(n_j + 1)})` / `O(|z|^{-|n|})` estimates
   for general finite-moment measures (covering weights supported on `[0, ∞)`), and full
   unconditional `Asymptotics.IsBigO (Bornology.cobounded ℂ)` estimates (including rational
   approximant order `O(|z|^{-(|n| + n_j + 1)})` and normalized Type I leading coefficient `→ 1`)
   for compactly supported measures.

## Main declarations

* `Polynomial.cauchyNumeratorPoly`, `Polynomial.cauchyNumeratorPoly_def`,
  `Polynomial.cauchyNumeratorPoly_mem_degreeLT`, `Polynomial.typeIINumeratorPoly`,
  `Polynomial.typeIINumeratorPoly_def`, `Polynomial.typeINumeratorPoly`,
  `Polynomial.typeINumeratorPoly_def`.
* `Polynomial.eval_cauchyTransform_sub_cauchyNumeratorPoly`,
  `Polynomial.typeII_cauchy_error_eq_integral`, `Polynomial.typeI_cauchy_error_eq_integral`.
* `Polynomial.typeII_cauchy_error_eq_pow_inv_mul`,
  `Polynomial.norm_typeII_cauchy_error_le`,
  `Polynomial.typeI_cauchy_error_eq_pow_inv_mul`,
  `Polynomial.norm_typeI_cauchy_error_le`.
* `Polynomial.typeII_cauchy_error_isBigO_sector`,
  `Polynomial.typeII_rational_error_isBigO_sector`,
  `Polynomial.typeI_cauchy_error_isBigO_sector`,
  `Polynomial.typeI_cauchy_error_tendsto_one_sector`.
* `Polynomial.typeII_cauchy_error_isBigO_cobounded`,
  `Polynomial.typeII_rational_error_isBigO_cobounded`,
  `Polynomial.typeI_cauchy_error_isBigO_cobounded`,
  `Polynomial.typeI_cauchy_error_tendsto_one_cobounded`.
-/

public section
noncomputable section

open Asymptotics Bornology Complex Filter Finset MeasureTheory ProbabilityTheory
open PaperLib.ProbabilityTheory
open scoped Topology

namespace Polynomial

/-! ### Section 1: Cauchy numerator polynomials and exact integral error identities -/

/-- The divided-difference Cauchy numerator polynomial
`Q_μ(P)(Z) = ∫ (P(Z) - P(x)) / (Z - x) dμ(x)` in `ℝ[X]`. -/
def cauchyNumeratorPoly (μ : Measure ℝ) (P : ℝ[X]) : ℝ[X] :=
  ∑ m ∈ Finset.range P.natDegree,
    ∑ k ∈ Finset.range (m + 1),
      C (P.coeff (m + 1) * ∫ x : ℝ, x ^ (m - k) ∂μ) * X ^ k

/-- Definitional unfolding of `Polynomial.cauchyNumeratorPoly`. -/
lemma cauchyNumeratorPoly_def (μ : Measure ℝ) (P : ℝ[X]) :
    cauchyNumeratorPoly μ P =
      ∑ m ∈ Finset.range P.natDegree,
        ∑ k ∈ Finset.range (m + 1),
          C (P.coeff (m + 1) * ∫ x : ℝ, x ^ (m - k) ∂μ) * X ^ k := by
  rfl

@[simp, grind =]
lemma cauchyNumeratorPoly_zero (μ : Measure ℝ) : cauchyNumeratorPoly μ 0 = 0 := by
  simp [cauchyNumeratorPoly_def]

@[simp, grind =]
lemma cauchyNumeratorPoly_C (μ : Measure ℝ) (c : ℝ) : cauchyNumeratorPoly μ (C c) = 0 := by
  simp [cauchyNumeratorPoly_def]

lemma cauchyNumeratorPoly_mem_degreeLT (μ : Measure ℝ) {m : ℕ} {P : ℝ[X]}
    (hP : P ∈ Polynomial.degreeLE ℝ m) : cauchyNumeratorPoly μ P ∈ Polynomial.degreeLT ℝ m := by
  by_cases h0 : P = 0
  · simp [h0]
  · have hm : P.natDegree ≤ m := by
      have hd := Polynomial.mem_degreeLE.mp hP
      rwa [Polynomial.degree_eq_natDegree h0, Nat.cast_le] at hd
    rw [cauchyNumeratorPoly_def]
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.sum_mem _ fun k hk ↦ ?_
    rw [Polynomial.mem_degreeLT]
    have hi_lt : i < P.natDegree := Finset.mem_range.mp hi
    have hk_le : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le k _) (Nat.cast_lt.mpr (by omega))

/-- The `j`-th Type II Hermite–Padé numerator polynomial `Q_{n,j}(Z) = cauchyNumeratorPoly (μ j) P`.
-/
def typeIINumeratorPoly {r : ℕ} (μ : Fin r → Measure ℝ) (P : ℝ[X]) (j : Fin r) : ℝ[X] :=
  cauchyNumeratorPoly (μ j) P

/-- Definitional unfolding of `Polynomial.typeIINumeratorPoly`. -/
lemma typeIINumeratorPoly_def {r : ℕ} (μ : Fin r → Measure ℝ) (P : ℝ[X]) (j : Fin r) :
    typeIINumeratorPoly μ P j = cauchyNumeratorPoly (μ j) P := by
  rfl

/-- The Type I Hermite–Padé numerator polynomial `B_μ(A) = ∑ j, cauchyNumeratorPoly (μ j) (A j)`.
-/
def typeINumeratorPoly {r : ℕ} (μ : Fin r → Measure ℝ) (A : Fin r → ℝ[X]) : ℝ[X] :=
  ∑ j : Fin r, cauchyNumeratorPoly (μ j) (A j)

/-- Definitional unfolding of `Polynomial.typeINumeratorPoly`. -/
lemma typeINumeratorPoly_def {r : ℕ} (μ : Fin r → Measure ℝ) (A : Fin r → ℝ[X]) :
    typeINumeratorPoly μ A = ∑ j : Fin r, cauchyNumeratorPoly (μ j) (A j) := by
  rfl

private lemma mul_sum_pow_div_diff (P : ℝ[X]) (z : ℂ) (x : ℝ) :
    (z - (x : ℂ)) *
        ∑ m ∈ Finset.range P.natDegree, ∑ k ∈ Finset.range (m + 1),
          (P.coeff (m + 1) : ℂ) * z ^ k * (x : ℂ) ^ (m - k) =
      P.aeval z - ((P.eval x : ℝ) : ℂ) := by
  rw [Finset.mul_sum]
  have hterm (m : ℕ) :
      (z - (x : ℂ)) * ∑ k ∈ Finset.range (m + 1),
          (P.coeff (m + 1) : ℂ) * z ^ k * (x : ℂ) ^ (m - k) =
        (P.coeff (m + 1) : ℂ) * (z ^ (m + 1) - (x : ℂ) ^ (m + 1)) := by
    have hmul : (∑ k ∈ Finset.range (m + 1), z ^ k * (x : ℂ) ^ (m - k)) * (z - (x : ℂ)) =
        z ^ (m + 1) - (x : ℂ) ^ (m + 1) := by
      have hg := (Commute.all z (x : ℂ)).geom_sum₂_mul (m + 1)
      simpa only [Nat.add_sub_cancel] using hg
    calc
      (z - (x : ℂ)) * ∑ k ∈ Finset.range (m + 1),
          (P.coeff (m + 1) : ℂ) * z ^ k * (x : ℂ) ^ (m - k)
          = (P.coeff (m + 1) : ℂ) *
              ((∑ k ∈ Finset.range (m + 1), z ^ k * (x : ℂ) ^ (m - k)) * (z - (x : ℂ))) := by
            rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (P.coeff (m + 1) : ℂ) * (z ^ (m + 1) - (x : ℂ) ^ (m + 1)) := by rw [hmul]
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hpz : P.aeval z = (P.coeff 0 : ℂ) +
      ∑ m ∈ Finset.range P.natDegree, (P.coeff (m + 1) : ℂ) * z ^ (m + 1) := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ']
    simp [add_comm]
  have hpx : ((P.eval x : ℝ) : ℂ) = (P.coeff 0 : ℂ) +
      ∑ m ∈ Finset.range P.natDegree, (P.coeff (m + 1) : ℂ) * (x : ℂ) ^ (m + 1) := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ']
    push_cast
    simp [add_comm]
  rw [hpz, hpx]
  ring

private lemma aeval_cauchyNumeratorPoly_eq (μ : Measure ℝ) (hμ : HasFiniteMoments μ)
    (P : ℝ[X]) (z : ℂ) :
    (cauchyNumeratorPoly μ P).aeval z =
      ∫ x : ℝ, ∑ m ∈ Finset.range P.natDegree, ∑ k ∈ Finset.range (m + 1),
        (P.coeff (m + 1) : ℂ) * z ^ k * (x : ℂ) ^ (m - k) ∂μ := by
  have hint (m k : ℕ) : Integrable
      (fun x : ℝ ↦ (P.coeff (m + 1) : ℂ) * z ^ k * (x : ℂ) ^ (m - k)) μ := by
    have hr := ((hasFiniteMoments_iff.mp hμ) (m - k)).ofReal (𝕜 := ℂ)
    have hr' : Integrable (fun x : ℝ ↦ (x : ℂ) ^ (m - k)) μ := by
      simpa using hr
    simpa only [mul_assoc] using hr'.const_mul ((P.coeff (m + 1) : ℂ) * z ^ k)
  rw [integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun k _ ↦ hint m k]
  simp_rw [integral_finsetSum _ fun k _ ↦ hint _ k, integral_const_mul]
  rw [cauchyNumeratorPoly_def, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc : (∫ x : ℝ, (x : ℂ) ^ (m - k) ∂μ) = ((∫ x : ℝ, x ^ (m - k) ∂μ : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_pow] using
      (integral_complex_ofReal (μ := μ) (f := fun x : ℝ ↦ x ^ (m - k)))
  rw [map_mul, map_pow, aeval_C, aeval_X]
  simp only [Complex.coe_algebraMap, Complex.ofReal_mul, hc]
  ring

private lemma eval_cauchyTransform_sub_cauchyNumeratorPoly_of_integrable
    (μ : Measure ℝ) (hμ : HasFiniteMoments μ) (P : ℝ[X]) {z : ℂ}
    (hne : ∀ᵐ (x : ℝ) ∂μ, ((x : ℝ) : ℂ) ≠ z)
    (hint1 : Integrable (fun x : ℝ ↦ (z - (x : ℂ))⁻¹) μ)
    (hint2 : Integrable (fun x : ℝ ↦ ((P.eval x : ℝ) : ℂ) * (z - (x : ℂ))⁻¹) μ) :
    P.aeval z * cauchyTransform μ z - (cauchyNumeratorPoly μ P).aeval z =
      ∫ x : ℝ, ((P.eval x : ℝ) : ℂ) * (z - (x : ℂ))⁻¹ ∂μ := by
  have hint_diff : Integrable
      (fun x : ℝ ↦ ∑ m ∈ Finset.range P.natDegree, ∑ k ∈ Finset.range (m + 1),
        (P.coeff (m + 1) : ℂ) * z ^ k * (x : ℂ) ^ (m - k)) μ :=
    integrable_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun k _ ↦ by
      have hr : Integrable (fun x : ℝ ↦ (x : ℂ) ^ (m - k)) μ := by
        simpa using ((hasFiniteMoments_iff.mp hμ) (m - k)).ofReal (𝕜 := ℂ)
      simpa only [mul_assoc] using hr.const_mul ((P.coeff (m + 1) : ℂ) * z ^ k)
  have hcongr : (fun x : ℝ ↦ ∑ m ∈ Finset.range P.natDegree, ∑ k ∈ Finset.range (m + 1),
        (P.coeff (m + 1) : ℂ) * z ^ k * (x : ℂ) ^ (m - k)) =ᵐ[μ]
      fun x : ℝ ↦ P.aeval z * (z - (x : ℂ))⁻¹ - ((P.eval x : ℝ) : ℂ) * (z - (x : ℂ))⁻¹ := by
    filter_upwards [hne] with x hx
    have hzx : z - (x : ℂ) ≠ 0 := sub_ne_zero.mpr hx.symm
    have hm := mul_sum_pow_div_diff P z x
    calc
      ∑ m ∈ Finset.range P.natDegree, ∑ k ∈ Finset.range (m + 1),
          (P.coeff (m + 1) : ℂ) * z ^ k * (x : ℂ) ^ (m - k)
          = (z - (x : ℂ))⁻¹ * ((z - (x : ℂ)) *
              ∑ m ∈ Finset.range P.natDegree, ∑ k ∈ Finset.range (m + 1),
                (P.coeff (m + 1) : ℂ) * z ^ k * (x : ℂ) ^ (m - k)) := by
            rw [inv_mul_cancel_left₀ hzx]
      _ = (z - (x : ℂ))⁻¹ * (P.aeval z - ((P.eval x : ℝ) : ℂ)) := by rw [hm]
      _ = P.aeval z * (z - (x : ℂ))⁻¹ - ((P.eval x : ℝ) : ℂ) * (z - (x : ℂ))⁻¹ := by ring
  rw [aeval_cauchyNumeratorPoly_eq μ hμ P z, integral_congr_ae hcongr,
    integral_sub (hint1.const_mul (P.aeval z)) hint2, integral_const_mul,
    ← cauchyTransform_eq_integral]
  ring

private lemma integrable_inv_sub_of_im_ne_zero {μ : Measure ℝ} (hμ : HasFiniteMoments μ)
    {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun x : ℝ ↦ (z - (x : ℂ))⁻¹) μ := by
  have := isFiniteMeasure_of_hasFiniteMoments hμ
  refine (integrable_resolvent_of_im_ne_zero (μ := μ) hz).neg.congr (ae_of_all _ fun x ↦ ?_)
  simp [resolvent, Ring.inverse_eq_inv', ← inv_neg, neg_sub]

private lemma integrable_eval_mul_inv_sub_of_im_ne_zero {μ : Measure ℝ}
    (hμ : HasFiniteMoments μ) (P : ℝ[X]) {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun x : ℝ ↦ ((P.eval x : ℝ) : ℂ) * (z - (x : ℂ))⁻¹) μ := by
  have hP : Integrable (fun x : ℝ ↦ ((P.eval x : ℝ) : ℂ)) μ := by
    simpa using (integrable_eval_of_hasFiniteMoments hμ P).ofReal (𝕜 := ℂ)
  have h1 : Integrable (fun x : ℝ ↦ (z - (x : ℂ))⁻¹ * ((P.eval x : ℝ) : ℂ)) μ := by
    refine hP.bdd_mul (c := |z.im|⁻¹)
      ((continuous_const.sub Complex.continuous_ofReal).inv₀ ?_).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    · intro x hzx
      exact hz (by simpa using (congrArg Complex.im (sub_eq_zero.mp hzx)))
    · rw [norm_inv]
      have hle : |z.im| ≤ ‖z - (x : ℂ)‖ := by
        simpa using Complex.abs_im_le_norm (z - (x : ℂ))
      exact inv_anti₀ (abs_pos.mpr hz) hle
  exact h1.congr (ae_of_all _ fun _ ↦ mul_comm _ _)

private lemma ae_ne_of_im_ne_zero (μ : Measure ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ∀ᵐ (x : ℝ) ∂μ, ((x : ℝ) : ℂ) ≠ z :=
  ae_of_all _ fun x hx ↦ hz (by simpa using (congrArg Complex.im hx).symm)

/-- For any measure `μ` with finite moments and any `z : ℂ` off the real axis (`z.im ≠ 0`),
`P(z) f_μ(z) - Q_μ(P)(z) = ∫ P(x) / (z - x) dμ(x)`. -/
theorem eval_cauchyTransform_sub_cauchyNumeratorPoly {μ : Measure ℝ} (hμ : HasFiniteMoments μ)
    (P : ℝ[X]) {z : ℂ} (hz : z.im ≠ 0) :
    P.aeval z * cauchyTransform μ z - (cauchyNumeratorPoly μ P).aeval z =
      ∫ x : ℝ, ((P.eval x : ℝ) : ℂ) * (z - (x : ℂ))⁻¹ ∂μ :=
  eval_cauchyTransform_sub_cauchyNumeratorPoly_of_integrable μ hμ P (ae_ne_of_im_ne_zero μ hz)
    (integrable_inv_sub_of_im_ne_zero hμ hz) (integrable_eval_mul_inv_sub_of_im_ne_zero hμ P hz)

/-- Exact Type II Hermite–Padé integral error formula off the real axis (`z.im ≠ 0`). -/
theorem typeII_cauchy_error_eq_integral {r : ℕ} {μ : Fin r → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) (P : ℝ[X]) (j : Fin r) {z : ℂ} (hz : z.im ≠ 0) :
    P.aeval z * cauchyTransform (μ j) z - (typeIINumeratorPoly μ P j).aeval z =
      ∫ x : ℝ, ((P.eval x : ℝ) : ℂ) * (z - (x : ℂ))⁻¹ ∂(μ j) :=
  eval_cauchyTransform_sub_cauchyNumeratorPoly (hμ j) P hz

/-- Exact Type I Hermite–Padé integral error formula off the real axis (`z.im ≠ 0`). -/
theorem typeI_cauchy_error_eq_integral {r : ℕ} {μ : Fin r → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) (A : Fin r → ℝ[X]) {z : ℂ} (hz : z.im ≠ 0) :
    (∑ j : Fin r, (A j).aeval z * cauchyTransform (μ j) z) -
        (typeINumeratorPoly μ A).aeval z =
      ∑ j : Fin r, ∫ x : ℝ, (((A j).eval x : ℝ) : ℂ) * (z - (x : ℂ))⁻¹ ∂(μ j) := by
  rw [typeINumeratorPoly_def, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact eval_cauchyTransform_sub_cauchyNumeratorPoly (hμ j) (A j) hz

/-! ### Section 2: Orthogonal remainder factorizations and non-real norm bounds -/

private lemma inv_sub_eq_sum_add_rem (m : ℕ) {z : ℂ} (hz0 : z ≠ 0) {x : ℝ} (hxz : (x : ℂ) ≠ z) :
    (z - (x : ℂ))⁻¹ =
      ∑ k ∈ Finset.range m, (x : ℂ) ^ k * z⁻¹ ^ (k + 1) +
        z⁻¹ ^ m * ((x : ℂ) ^ m * (z - (x : ℂ))⁻¹) := by
  have hzx : z - (x : ℂ) ≠ 0 := sub_ne_zero.mpr hxz.symm
  have hterm (k : ℕ) : (z - (x : ℂ)) * ((x : ℂ) ^ k * z⁻¹ ^ (k + 1)) =
      ((x : ℂ) * z⁻¹) ^ k - ((x : ℂ) * z⁻¹) ^ (k + 1) := by
    calc
      (z - (x : ℂ)) * ((x : ℂ) ^ k * z⁻¹ ^ (k + 1))
          = (z * z⁻¹) * ((x : ℂ) ^ k * z⁻¹ ^ k) -
              ((x : ℂ) ^ k * (x : ℂ)) * (z⁻¹ ^ k * z⁻¹) := by
            rw [pow_succ]
            ring
      _ = ((x : ℂ) * z⁻¹) ^ k - ((x : ℂ) * z⁻¹) ^ (k + 1) := by
            rw [mul_inv_cancel₀ hz0, one_mul, mul_pow, mul_pow]
            simp only [pow_succ]
  have htele : (z - (x : ℂ)) * ∑ k ∈ Finset.range m, (x : ℂ) ^ k * z⁻¹ ^ (k + 1) =
      1 - ((x : ℂ) * z⁻¹) ^ m := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ ↦ hterm k,
      Finset.sum_range_sub' (fun k ↦ ((x : ℂ) * z⁻¹) ^ k) m, pow_zero]
  rw [mul_pow] at htele
  field_simp [hz0, hzx] at htele ⊢
  linear_combination -htele

private lemma integral_eval_mul_inv_sub_eq_sum_add_rem {μ : Measure ℝ}
    (hμ : HasFiniteMoments μ) (f : ℝ[X]) (m : ℕ) {z : ℂ} (hz0 : z ≠ 0)
    (hne : ∀ᵐ (x : ℝ) ∂μ, ((x : ℝ) : ℂ) ≠ z)
    (hint : Integrable (fun x : ℝ ↦ ((f.eval x : ℝ) : ℂ) * (x : ℂ) ^ m * (z - (x : ℂ))⁻¹) μ) :
    ∫ x : ℝ, ((f.eval x : ℝ) : ℂ) * (z - (x : ℂ))⁻¹ ∂μ =
      (∑ k ∈ Finset.range m, z⁻¹ ^ (k + 1) * ((∫ x : ℝ, f.eval x * x ^ k ∂μ : ℝ) : ℂ)) +
        z⁻¹ ^ m * ∫ x : ℝ, ((f.eval x : ℝ) : ℂ) * (x : ℂ) ^ m * (z - (x : ℂ))⁻¹ ∂μ := by
  have hint_sum (k : ℕ) (_ : k ∈ Finset.range m) :
      Integrable (fun x : ℝ ↦ z⁻¹ ^ (k + 1) * ((f.eval x * x ^ k : ℝ) : ℂ)) μ := by
    have hk_int : Integrable (fun x : ℝ ↦ f.eval x * x ^ k) μ := by
      simpa only [eval_X_pow] using integrable_mul_eval_of_hasFiniteMoments hμ f (X ^ k)
    exact (hk_int.ofReal (𝕜 := ℂ)).const_mul _
  have hcongr : (fun x : ℝ ↦ ((f.eval x : ℝ) : ℂ) * (z - (x : ℂ))⁻¹) =ᵐ[μ]
      fun x : ℝ ↦
        (∑ k ∈ Finset.range m, z⁻¹ ^ (k + 1) * ((f.eval x * x ^ k : ℝ) : ℂ)) +
          z⁻¹ ^ m * (((f.eval x : ℝ) : ℂ) * (x : ℂ) ^ m * (z - (x : ℂ))⁻¹) := by
    filter_upwards [hne] with x hx
    conv_lhs => rw [inv_sub_eq_sum_add_rem m hz0 hx, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      ring
    · ring
  rw [integral_congr_ae hcongr,
    integral_add (integrable_finsetSum _ hint_sum) (hint.const_mul (z⁻¹ ^ m)),
    integral_finsetSum _ hint_sum, integral_const_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, integral_complex_ofReal]

private lemma integral_pow_mul_inv_sub_eq_of_orth {μ : Measure ℝ} (hμ : HasFiniteMoments μ)
    (m : ℕ) (f : ℝ[X]) (horth : ∀ k < m, ∫ x : ℝ, f.eval x * x ^ k ∂μ = 0)
    {z : ℂ} (hz0 : z ≠ 0) (hne : ∀ᵐ (x : ℝ) ∂μ, ((x : ℝ) : ℂ) ≠ z)
    (hint : Integrable (fun x : ℝ ↦ ((f.eval x : ℝ) : ℂ) * (x : ℂ) ^ m * (z - (x : ℂ))⁻¹) μ) :
    ∫ x : ℝ, ((f.eval x : ℝ) : ℂ) * (z - (x : ℂ))⁻¹ ∂μ =
      z⁻¹ ^ m * ∫ x : ℝ, ((f.eval x : ℝ) : ℂ) * (x : ℂ) ^ m * (z - (x : ℂ))⁻¹ ∂μ := by
  rw [integral_eval_mul_inv_sub_eq_sum_add_rem hμ f m hz0 hne hint]
  have hsum_zero : ∑ k ∈ Finset.range m,
      z⁻¹ ^ (k + 1) * ((∫ x : ℝ, f.eval x * x ^ k ∂μ : ℝ) : ℂ) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [horth k (Finset.mem_range.mp hk), Complex.ofReal_zero, mul_zero]
  rw [hsum_zero, zero_add]

private lemma integrable_eval_pow_mul_inv_sub_of_im_ne_zero {μ : Measure ℝ}
    (hμ : HasFiniteMoments μ) (f : ℝ[X]) (m : ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun x : ℝ ↦ ((f.eval x : ℝ) : ℂ) * (x : ℂ) ^ m * (z - (x : ℂ))⁻¹) μ := by
  have hf : (fun x : ℝ ↦ ((f.eval x : ℝ) : ℂ) * (x : ℂ) ^ m * (z - (x : ℂ))⁻¹) =
      fun x : ℝ ↦ (((f * X ^ m).eval x : ℝ) : ℂ) * (z - (x : ℂ))⁻¹ := by
    ext x
    simp [mul_assoc]
  rw [hf]
  exact integrable_eval_mul_inv_sub_of_im_ne_zero hμ (f * X ^ m) hz

private lemma norm_integral_eval_pow_mul_inv_sub_le_of_im_ne_zero {μ : Measure ℝ}
    (hμ : HasFiniteMoments μ) (f : ℝ[X]) (m : ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖∫ x : ℝ, ((f.eval x : ℝ) : ℂ) * (x : ℂ) ^ m * (z - (x : ℂ))⁻¹ ∂μ‖ ≤
      (∫ x : ℝ, |f.eval x * x ^ m| ∂μ) / |z.im| := by
  have hint_abs : Integrable (fun x : ℝ ↦ |f.eval x * x ^ m|) μ := by
    simpa only [eval_mul, eval_X_pow, Real.norm_eq_abs] using
      (integrable_mul_eval_of_hasFiniteMoments hμ f (X ^ m)).norm
  rw [← integral_div]
  refine norm_integral_le_of_norm_le (hint_abs.div_const |z.im|) (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    norm_inv, ← abs_pow, ← abs_mul, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left (inv_anti₀ (abs_pos.mpr hz) ?_) (abs_nonneg _)
  simpa using Complex.abs_im_le_norm (z - (x : ℂ))

private lemma sum_eval_cauchy_sub_numerator_eq {r : ℕ} {μ : Fin r → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) (A : Fin r → ℝ[X]) (M : ℕ) {z : ℂ} (hz0 : z ≠ 0)
    (hne : ∀ j, ∀ᵐ (x : ℝ) ∂(μ j), ((x : ℝ) : ℂ) ≠ z)
    (hint1 : ∀ j, Integrable (fun x : ℝ ↦ (z - (x : ℂ))⁻¹) (μ j))
    (hint2 : ∀ j, Integrable (fun x : ℝ ↦ (((A j).eval x : ℝ) : ℂ) * (z - (x : ℂ))⁻¹) (μ j))
    (hintM : ∀ j, Integrable (fun x : ℝ ↦
      (((A j).eval x : ℝ) : ℂ) * (x : ℂ) ^ M * (z - (x : ℂ))⁻¹) (μ j)) :
    (∑ j : Fin r, (A j).aeval z * cauchyTransform (μ j) z) -
        (typeINumeratorPoly μ A).aeval z =
      (∑ k ∈ Finset.range M, ∑ j : Fin r,
          z⁻¹ ^ (k + 1) * ((∫ x : ℝ, (A j).eval x * x ^ k ∂(μ j) : ℝ) : ℂ)) +
        z⁻¹ ^ M * ∑ j : Fin r,
          ∫ x : ℝ, (((A j).eval x : ℝ) : ℂ) * (x : ℂ) ^ M * (z - (x : ℂ))⁻¹ ∂(μ j) := by
  have hsplit (j : Fin r) :
      (A j).aeval z * cauchyTransform (μ j) z - (cauchyNumeratorPoly (μ j) (A j)).aeval z =
        (∑ k ∈ Finset.range M, z⁻¹ ^ (k + 1) *
            ((∫ x : ℝ, (A j).eval x * x ^ k ∂(μ j) : ℝ) : ℂ)) +
          z⁻¹ ^ M *
            ∫ x : ℝ, (((A j).eval x : ℝ) : ℂ) * (x : ℂ) ^ M * (z - (x : ℂ))⁻¹ ∂(μ j) := by
    rw [eval_cauchyTransform_sub_cauchyNumeratorPoly_of_integrable (μ j) (hμ j) (A j)
      (hne j) (hint1 j) (hint2 j)]
    exact integral_eval_mul_inv_sub_eq_sum_add_rem (hμ j) (A j) M hz0 (hne j) (hintM j)
  rw [typeINumeratorPoly_def, map_sum, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_add_distrib, Finset.sum_comm,
    ← Finset.mul_sum]

private lemma typeI_sum_integral_range_eq_zero {r : ℕ} {μ : Fin r → Measure ℝ}
    {n : Fin r → ℕ} {A : Fin r → ℝ[X]} (hA : IsTypeIMOP μ n A)
    {M : ℕ} (hM : M + 1 ≤ multiIndexNorm n) (z : ℂ) :
    ∑ k ∈ Finset.range M, ∑ j : Fin r,
        z⁻¹ ^ (k + 1) * ((∫ x : ℝ, (A j).eval x * x ^ k ∂(μ j) : ℝ) : ℂ) = 0 := by
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [← Finset.mul_sum, ← Complex.ofReal_sum]
  have hk_lt : k + 1 < multiIndexNorm n := by
    have : k < M := Finset.mem_range.mp hk
    omega
  rw [hA.sum_integral_mul_pow hk_lt, Complex.ofReal_zero, mul_zero]

private lemma typeI_cauchy_error_eq_pow_inv_mul_of_integrable {r : ℕ} {μ : Fin r → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) {n : Fin r → ℕ} (hn : 1 ≤ multiIndexNorm n)
    {A : Fin r → ℝ[X]} (hA : IsTypeIMOP μ n A) {z : ℂ} (hz0 : z ≠ 0)
    (hne : ∀ j, ∀ᵐ (x : ℝ) ∂(μ j), ((x : ℝ) : ℂ) ≠ z)
    (hint1 : ∀ j, Integrable (fun x : ℝ ↦ (z - (x : ℂ))⁻¹) (μ j))
    (hint2 : ∀ j, Integrable (fun x : ℝ ↦ (((A j).eval x : ℝ) : ℂ) * (z - (x : ℂ))⁻¹) (μ j))
    (hintm : ∀ j, Integrable (fun x : ℝ ↦
      (((A j).eval x : ℝ) : ℂ) * (x : ℂ) ^ (multiIndexNorm n - 1) * (z - (x : ℂ))⁻¹) (μ j)) :
    (∑ j : Fin r, (A j).aeval z * cauchyTransform (μ j) z) -
        (typeINumeratorPoly μ A).aeval z =
      z⁻¹ ^ (multiIndexNorm n - 1) * ∑ j : Fin r, ∫ x : ℝ,
        (((A j).eval x : ℝ) : ℂ) * (x : ℂ) ^ (multiIndexNorm n - 1) * (z - (x : ℂ))⁻¹ ∂(μ j) := by
  rw [sum_eval_cauchy_sub_numerator_eq hμ A (multiIndexNorm n - 1) hz0 hne hint1 hint2 hintm,
    typeI_sum_integral_range_eq_zero hA (by omega) z, zero_add]

private lemma typeI_cauchy_error_norm_rem_of_integrable {r : ℕ} {μ : Fin r → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) {n : Fin r → ℕ}
    {A : Fin r → ℝ[X]} (hA : IsNormalizedTypeIMOP μ n A) {z : ℂ} (hz0 : z ≠ 0)
    (hne : ∀ j, ∀ᵐ (x : ℝ) ∂(μ j), ((x : ℝ) : ℂ) ≠ z)
    (hint1 : ∀ j, Integrable (fun x : ℝ ↦ (z - (x : ℂ))⁻¹) (μ j))
    (hint2 : ∀ j, Integrable (fun x : ℝ ↦ (((A j).eval x : ℝ) : ℂ) * (z - (x : ℂ))⁻¹) (μ j))
    (hintm : ∀ j, Integrable (fun x : ℝ ↦
      (((A j).eval x : ℝ) : ℂ) * (x : ℂ) ^ multiIndexNorm n * (z - (x : ℂ))⁻¹) (μ j)) :
    z ^ multiIndexNorm n *
        ((∑ j : Fin r, (A j).aeval z * cauchyTransform (μ j) z) -
          (typeINumeratorPoly μ A).aeval z) - 1 =
      ∑ j : Fin r, ∫ x : ℝ,
        (((A j).eval x : ℝ) : ℂ) * (x : ℂ) ^ multiIndexNorm n * (z - (x : ℂ))⁻¹ ∂(μ j) := by
  let m := multiIndexNorm n - 1
  have hexp : m + 1 = multiIndexNorm n := Nat.sub_add_cancel hA.one_le_norm
  have htop :
      ∑ j : Fin r, z⁻¹ ^ (m + 1) * ((∫ x : ℝ, (A j).eval x * x ^ m ∂(μ j) : ℝ) : ℂ) =
        z⁻¹ ^ (m + 1) := by
    rw [← Finset.mul_sum, ← Complex.ofReal_sum]
    have h1 : ∑ j : Fin r, ∫ x : ℝ, (A j).eval x * x ^ m ∂(μ j) = 1 := by
      simpa only [m] using hA.sum_integral_mul_top
    rw [h1, Complex.ofReal_one, mul_one]
  have hsplit_all :
      (∑ j : Fin r, (A j).aeval z * cauchyTransform (μ j) z) -
          (typeINumeratorPoly μ A).aeval z =
        z⁻¹ ^ multiIndexNorm n + z⁻¹ ^ multiIndexNorm n * ∑ j : Fin r,
          ∫ x : ℝ, (((A j).eval x : ℝ) : ℂ) * (x : ℂ) ^ multiIndexNorm n * (z - (x : ℂ))⁻¹
            ∂(μ j) := by
    rw [sum_eval_cauchy_sub_numerator_eq hμ A (m + 1) hz0 hne hint1 hint2
        (by simpa [hexp] using hintm),
      Finset.sum_range_succ, typeI_sum_integral_range_eq_zero hA.isTypeIMOP (by omega) z,
      zero_add, htop, hexp]
  have hzpow : z ^ multiIndexNorm n * z⁻¹ ^ multiIndexNorm n = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hz0, one_pow]
  rw [hsplit_all, mul_add, ← mul_assoc, hzpow, one_mul, add_sub_cancel_left]

/-- Exact orthogonal remainder formula for Type II MOPs off `ℝ` (`z.im ≠ 0`). -/
theorem typeII_cauchy_error_eq_pow_inv_mul {r : ℕ} {μ : Fin r → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) {n : Fin r → ℕ} {P : ℝ[X]} (hP : IsTypeIIMOP μ n P)
    (j : Fin r) {z : ℂ} (hz : z.im ≠ 0) :
    P.aeval z * cauchyTransform (μ j) z - (typeIINumeratorPoly μ P j).aeval z =
      z⁻¹ ^ (n j) *
        ∫ x : ℝ, ((P.eval x : ℝ) : ℂ) * (x : ℂ) ^ (n j) * (z - (x : ℂ))⁻¹ ∂(μ j) := by
  have hz0 : z ≠ 0 := fun h ↦ hz (by simp [h])
  rw [typeII_cauchy_error_eq_integral hμ P j hz]
  exact integral_pow_mul_inv_sub_eq_of_orth (hμ j) (n j) P (fun k hk ↦ hP.integral_mul_pow hk)
    hz0 (ae_ne_of_im_ne_zero (μ j) hz)
    (integrable_eval_pow_mul_inv_sub_of_im_ne_zero (hμ j) P (n j) hz)

/-- Global non-real error bound for Type II Hermite–Padé approximation:
`‖P(z) f_j(z) - Q_{n,j}(z)‖ ≤ (∫ |P(x) x^{n_j}| dμ_j) / (‖z‖^{n_j} * |z.im|)`. -/
theorem norm_typeII_cauchy_error_le {r : ℕ} {μ : Fin r → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) {n : Fin r → ℕ} {P : ℝ[X]} (hP : IsTypeIIMOP μ n P)
    (j : Fin r) {z : ℂ} (hz : z.im ≠ 0) :
    ‖P.aeval z * cauchyTransform (μ j) z - (typeIINumeratorPoly μ P j).aeval z‖ ≤
      (∫ x : ℝ, |P.eval x * x ^ (n j)| ∂(μ j)) / (‖z‖ ^ (n j) * |z.im|) := by
  have hbound := norm_integral_eval_pow_mul_inv_sub_le_of_im_ne_zero (hμ j) P (n j) hz
  rw [typeII_cauchy_error_eq_pow_inv_mul hμ hP j hz, norm_mul, norm_pow, norm_inv]
  calc
    ‖z‖⁻¹ ^ (n j) *
        ‖∫ x : ℝ, ((P.eval x : ℝ) : ℂ) * (x : ℂ) ^ (n j) * (z - (x : ℂ))⁻¹ ∂(μ j)‖
        ≤ ‖z‖⁻¹ ^ (n j) * ((∫ x : ℝ, |P.eval x * x ^ (n j)| ∂(μ j)) / |z.im|) := by gcongr
    _ = (∫ x : ℝ, |P.eval x * x ^ (n j)| ∂(μ j)) / (‖z‖ ^ (n j) * |z.im|) := by
      rw [inv_pow]; ring

/-- Exact orthogonal remainder formula for Type I MOPs (`1 ≤ |n|`, `z.im ≠ 0`). -/
theorem typeI_cauchy_error_eq_pow_inv_mul {r : ℕ} {μ : Fin r → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) {n : Fin r → ℕ} (hn : 1 ≤ multiIndexNorm n)
    {A : Fin r → ℝ[X]} (hA : IsTypeIMOP μ n A) {z : ℂ} (hz : z.im ≠ 0) :
    (∑ j : Fin r, (A j).aeval z * cauchyTransform (μ j) z) - (typeINumeratorPoly μ A).aeval z =
      z⁻¹ ^ (multiIndexNorm n - 1) *
        ∑ j : Fin r, ∫ x : ℝ,
          (((A j).eval x : ℝ) : ℂ) * (x : ℂ) ^ (multiIndexNorm n - 1) * (z - (x : ℂ))⁻¹ ∂(μ j) :=
  typeI_cauchy_error_eq_pow_inv_mul_of_integrable hμ hn hA (fun h ↦ hz (by simp [h]))
    (fun j ↦ ae_ne_of_im_ne_zero (μ j) hz)
    (fun j ↦ integrable_inv_sub_of_im_ne_zero (hμ j) hz)
    (fun j ↦ integrable_eval_mul_inv_sub_of_im_ne_zero (hμ j) (A j) hz)
    (fun j ↦ integrable_eval_pow_mul_inv_sub_of_im_ne_zero (hμ j) (A j) (multiIndexNorm n - 1) hz)

/-- Global non-real error bound for Type I Hermite–Padé approximation (`1 ≤ |n|`, `z.im ≠ 0`):
`‖∑ A_j(z) f_j(z) - B_n(z)‖ ≤ (∑ j, ∫ |A_j(x) x^{|n|-1}| dμ_j) / (‖z‖^{|n|-1} * |z.im|)`. -/
theorem norm_typeI_cauchy_error_le {r : ℕ} {μ : Fin r → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) {n : Fin r → ℕ} (hn : 1 ≤ multiIndexNorm n)
    {A : Fin r → ℝ[X]} (hA : IsTypeIMOP μ n A) {z : ℂ} (hz : z.im ≠ 0) :
    ‖(∑ j : Fin r, (A j).aeval z * cauchyTransform (μ j) z) -
        (typeINumeratorPoly μ A).aeval z‖ ≤
      (∑ j : Fin r, ∫ x : ℝ, |(A j).eval x * x ^ (multiIndexNorm n - 1)| ∂(μ j)) /
        (‖z‖ ^ (multiIndexNorm n - 1) * |z.im|) := by
  let m := multiIndexNorm n - 1
  rw [typeI_cauchy_error_eq_pow_inv_mul hμ hn hA hz, norm_mul, norm_pow, norm_inv]
  calc
    ‖z‖⁻¹ ^ m * ‖∑ j : Fin r,
        ∫ x : ℝ, (((A j).eval x : ℝ) : ℂ) * (x : ℂ) ^ m * (z - (x : ℂ))⁻¹ ∂(μ j)‖
        ≤ ‖z‖⁻¹ ^ m * ∑ j : Fin r,
            ‖∫ x : ℝ, (((A j).eval x : ℝ) : ℂ) * (x : ℂ) ^ m * (z - (x : ℂ))⁻¹ ∂(μ j)‖ := by
          gcongr
          exact norm_sum_le _ _
    _ ≤ ‖z‖⁻¹ ^ m * ∑ j : Fin r, (∫ x : ℝ, |(A j).eval x * x ^ m| ∂(μ j)) / |z.im| := by
          gcongr with j _
          exact norm_integral_eval_pow_mul_inv_sub_le_of_im_ne_zero (hμ j) (A j) m hz
    _ = (∑ j : Fin r, ∫ x : ℝ, |(A j).eval x * x ^ m| ∂(μ j)) / (‖z‖ ^ m * |z.im|) := by
          rw [← Finset.sum_div, inv_pow]
          ring

/-! ### Section 3: Stolz-sector and compact-support Hermite–Padé asymptotics -/

private lemma eventually_cobounded_norm_ge (R : ℝ) :
    ∀ᶠ z : ℂ in cobounded ℂ, R ≤ ‖z‖ :=
  (tendsto_norm_cobounded_atTop (E := ℂ)).eventually (Filter.eventually_ge_atTop R)

private lemma poly_aeval_eventually_ne_zero_cobounded {P : ℝ[X]} (hPm : P.Monic) :
    ∀ᶠ z : ℂ in cobounded ℂ, P.aeval z ≠ 0 := by
  let s : Finset ℂ := (P.map (algebraMap ℝ ℂ)).roots.toFinset
  let R : ℝ := (insert (0 : ℝ) (s.image (norm : ℂ → ℝ))).max' (Finset.insert_nonempty _ _)
  filter_upwards [eventually_cobounded_norm_ge (R + 1)] with z hz h0
  have hroot : z ∈ s := by
    rw [Multiset.mem_toFinset,
      Polynomial.mem_roots ((hPm.map (algebraMap ℝ ℂ)).ne_zero), Polynomial.IsRoot]
    simpa [Polynomial.aeval_def, Polynomial.eval_map] using h0
  have hle : ‖z‖ ≤ R := Finset.le_max' _ _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hroot))
  linarith

/-- **Type II Hermite–Padé sectorial asymptotic**: along every non-real Stolz sector
`δ * ‖z‖ ≤ |z.im|` (`0 < δ`), `P(z) f_j(z) - Q_{n,j}(z) = O(‖z‖⁻¹ ^ (n_j + 1))`. -/
theorem typeII_cauchy_error_isBigO_sector {r : ℕ} {μ : Fin r → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) {n : Fin r → ℕ} {P : ℝ[X]} (hP : IsTypeIIMOP μ n P)
    (j : Fin r) {δ : ℝ} (hδ : 0 < δ) :
    (fun z : ℂ ↦ P.aeval z * cauchyTransform (μ j) z - (typeIINumeratorPoly μ P j).aeval z)
      =O[cobounded ℂ ⊓ Filter.principal {z : ℂ | δ * ‖z‖ ≤ |z.im|}]
      (fun z : ℂ ↦ ‖z‖⁻¹ ^ (n j + 1)) := by
  let C : ℝ := (∫ x : ℝ, |P.eval x * x ^ (n j)| ∂(μ j)) * δ⁻¹
  refine Asymptotics.IsBigO.of_bound C ?_
  have hev : ∀ᶠ z : ℂ in cobounded ℂ ⊓ Filter.principal {z : ℂ | δ * ‖z‖ ≤ |z.im|},
      1 ≤ ‖z‖ ∧ δ * ‖z‖ ≤ |z.im| :=
    (eventually_cobounded_norm_ge 1).filter_mono inf_le_left |>.and
      ((Filter.eventually_principal.mpr fun _ h ↦ h).filter_mono inf_le_right)
  filter_upwards [hev] with z ⟨hz1, hsec⟩
  have hz_pos : 0 < ‖z‖ := by linarith
  have him_pos : 0 < |z.im| := lt_of_lt_of_le (mul_pos hδ hz_pos) hsec
  have hnorm_le := norm_typeII_cauchy_error_le hμ hP j (abs_pos.mp him_pos)
  have hint_nonneg : 0 ≤ ∫ x : ℝ, |P.eval x * x ^ (n j)| ∂(μ j) :=
    integral_nonneg fun _ ↦ abs_nonneg _
  have him_inv : |z.im|⁻¹ ≤ δ⁻¹ * ‖z‖⁻¹ :=
    (inv_anti₀ (mul_pos hδ hz_pos) hsec).trans_eq (mul_inv δ ‖z‖)
  have hrew : (∫ x : ℝ, |P.eval x * x ^ (n j)| ∂(μ j)) / (‖z‖ ^ (n j) * |z.im|) =
      (∫ x : ℝ, |P.eval x * x ^ (n j)| ∂(μ j)) * (‖z‖⁻¹ ^ (n j) * |z.im|⁻¹) := by
    rw [inv_pow]
    ring
  rw [hrew] at hnorm_le
  refine hnorm_le.trans ?_
  calc
    (∫ x : ℝ, |P.eval x * x ^ (n j)| ∂(μ j)) * (‖z‖⁻¹ ^ (n j) * |z.im|⁻¹)
        ≤ (∫ x : ℝ, |P.eval x * x ^ (n j)| ∂(μ j)) * (‖z‖⁻¹ ^ (n j) * (δ⁻¹ * ‖z‖⁻¹)) := by
          gcongr
    _ = C * ‖‖z‖⁻¹ ^ (n j + 1)‖ := by
      rw [Real.norm_of_nonneg (by positivity), pow_succ]
      dsimp [C]
      ring

private lemma poly_inv_isBigO_cobounded {P : ℝ[X]} (hPm : P.Monic) :
    (fun z : ℂ ↦ (P.aeval z)⁻¹) =O[cobounded ℂ] (fun z : ℂ ↦ ‖z‖⁻¹ ^ P.natDegree) := by
  let Pc : ℂ[X] := P.map (algebraMap ℝ ℂ)
  have hPc_monic : Pc.Monic := hPm.map (algebraMap ℝ ℂ)
  have hPc_deg : Pc.natDegree = P.natDegree := by simp [Pc, hPm.natDegree_map]
  have heq : Pc.eval ~[cobounded ℂ] fun z : ℂ ↦ z ^ P.natDegree := by
    have h0 := Polynomial.isEquivalent_cobounded_leading_monomial (P := Pc)
    simpa [Pc, hPc_monic.leadingCoeff, hPc_deg] using h0
  have hsym := heq.isBigO_symm
  rw [Asymptotics.isBigO_iff] at hsym
  obtain ⟨c, hc⟩ := hsym
  refine Asymptotics.IsBigO.of_bound (max c 1) ?_
  filter_upwards [hc, eventually_cobounded_norm_ge 1] with z hcz hz1
  have hz_pos : 0 < ‖z‖ := by linarith
  have hrew : ‖P.aeval z‖ = ‖Pc.eval z‖ := by
    simp [Pc, Polynomial.aeval_def, Polynomial.eval_map]
  have hc_pos : 0 < c := by
    by_contra hle
    have h1 : ‖z ^ P.natDegree‖ ≤ c * ‖Pc.eval z‖ := by simpa using hcz
    have h0 : c * ‖Pc.eval z‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (norm_nonneg _)
    have hpow : 0 < ‖z ^ P.natDegree‖ := by rw [norm_pow]; exact pow_pos hz_pos _
    linarith
  have h1 : ‖z‖ ^ P.natDegree ≤ c * ‖P.aeval z‖ := by
    simpa only [norm_pow, Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) _),
      Real.norm_of_nonneg (mul_nonneg hc_pos.le (norm_nonneg _)), hrew] using hcz
  rw [norm_inv, Real.norm_of_nonneg (by positivity), inv_pow]
  have hinv_le : ‖P.aeval z‖⁻¹ ≤ c * (‖z‖ ^ P.natDegree)⁻¹ := by
    calc
      ‖P.aeval z‖⁻¹ = (c * ‖P.aeval z‖)⁻¹ * c := by
        field_simp [hc_pos.ne']
      _ ≤ (‖z‖ ^ P.natDegree)⁻¹ * c := by
        refine mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos hz_pos P.natDegree) h1) hc_pos.le
      _ = c * (‖z‖ ^ P.natDegree)⁻¹ := mul_comm _ _
  exact hinv_le.trans (mul_le_mul_of_nonneg_right (le_max_left c 1) (by positivity))

/-- **Type II rational Hermite–Padé sectorial asymptotic**: for a monic Type II polynomial `P` of
degree `|n|`, `f_j(z) - Q_{n,j}(z) / P(z) = O(‖z‖⁻¹ ^ (|n| + n_j + 1))` along every Stolz sector. -/
theorem typeII_rational_error_isBigO_sector {r : ℕ} {μ : Fin r → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) {n : Fin r → ℕ} {P : ℝ[X]} (hPm : P.Monic)
    (hPd : P.natDegree = multiIndexNorm n) (hP : IsTypeIIMOP μ n P) (j : Fin r)
    {δ : ℝ} (hδ : 0 < δ) :
    (fun z : ℂ ↦ cauchyTransform (μ j) z - (typeIINumeratorPoly μ P j).aeval z / P.aeval z)
      =O[cobounded ℂ ⊓ Filter.principal {z : ℂ | δ * ‖z‖ ≤ |z.im|}]
      (fun z : ℂ ↦ ‖z‖⁻¹ ^ (multiIndexNorm n + n j + 1)) := by
  have h1 := typeII_cauchy_error_isBigO_sector hμ hP j hδ
  have h2 := (poly_inv_isBigO_cobounded hPm).mono
    (inf_le_left : cobounded ℂ ⊓ Filter.principal {z : ℂ | δ * ‖z‖ ≤ |z.im|} ≤ cobounded ℂ)
  refine (h2.mul h1).congr' ?_ ?_
  · filter_upwards [(poly_aeval_eventually_ne_zero_cobounded hPm).filter_mono inf_le_left] with z hz
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hz, one_mul, ← div_eq_inv_mul]
  · filter_upwards with z
    rw [hPd, ← pow_add, show multiIndexNorm n + (n j + 1) = multiIndexNorm n + n j + 1 by omega]

/-- **Type I Hermite–Padé sectorial asymptotic**: for `1 ≤ |n|`,
`∑ A_j(z) f_j(z) - B_n(z) = O(‖z‖⁻¹ ^ |n|)` along every non-real Stolz sector. -/
theorem typeI_cauchy_error_isBigO_sector {r : ℕ} {μ : Fin r → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) {n : Fin r → ℕ} (hn : 1 ≤ multiIndexNorm n)
    {A : Fin r → ℝ[X]} (hA : IsTypeIMOP μ n A) {δ : ℝ} (hδ : 0 < δ) :
    (fun z : ℂ ↦
        (∑ j : Fin r, (A j).aeval z * cauchyTransform (μ j) z) - (typeINumeratorPoly μ A).aeval z)
      =O[cobounded ℂ ⊓ Filter.principal {z : ℂ | δ * ‖z‖ ≤ |z.im|}]
      (fun z : ℂ ↦ ‖z‖⁻¹ ^ multiIndexNorm n) := by
  let C : ℝ :=
    (∑ j : Fin r, ∫ x : ℝ, |(A j).eval x * x ^ (multiIndexNorm n - 1)| ∂(μ j)) * δ⁻¹
  refine Asymptotics.IsBigO.of_bound C ?_
  have hev : ∀ᶠ z : ℂ in cobounded ℂ ⊓ Filter.principal {z : ℂ | δ * ‖z‖ ≤ |z.im|},
      1 ≤ ‖z‖ ∧ δ * ‖z‖ ≤ |z.im| :=
    (eventually_cobounded_norm_ge 1).filter_mono inf_le_left |>.and
      ((Filter.eventually_principal.mpr fun _ h ↦ h).filter_mono inf_le_right)
  filter_upwards [hev] with z ⟨hz1, hsec⟩
  have hz_pos : 0 < ‖z‖ := by linarith
  have him_pos : 0 < |z.im| := lt_of_lt_of_le (mul_pos hδ hz_pos) hsec
  have hnorm_le := norm_typeI_cauchy_error_le hμ hn hA (abs_pos.mp him_pos)
  have hint_nonneg :
      0 ≤ ∑ j : Fin r, ∫ x : ℝ, |(A j).eval x * x ^ (multiIndexNorm n - 1)| ∂(μ j) :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
  have him_inv : |z.im|⁻¹ ≤ δ⁻¹ * ‖z‖⁻¹ :=
    (inv_anti₀ (mul_pos hδ hz_pos) hsec).trans_eq (mul_inv δ ‖z‖)
  have hexp : multiIndexNorm n - 1 + 1 = multiIndexNorm n := Nat.sub_add_cancel hn
  calc
    ‖(∑ j : Fin r, (A j).aeval z * cauchyTransform (μ j) z) - (typeINumeratorPoly μ A).aeval z‖
        ≤ (∑ j : Fin r, ∫ x : ℝ, |(A j).eval x * x ^ (multiIndexNorm n - 1)| ∂(μ j)) *
            (‖z‖⁻¹ ^ (multiIndexNorm n - 1) * |z.im|⁻¹) := by
          simpa only [div_eq_mul_inv, mul_inv, ← inv_pow, mul_assoc] using hnorm_le
    _ ≤ (∑ j : Fin r, ∫ x : ℝ, |(A j).eval x * x ^ (multiIndexNorm n - 1)| ∂(μ j)) *
            (‖z‖⁻¹ ^ (multiIndexNorm n - 1) * (δ⁻¹ * ‖z‖⁻¹)) := by gcongr
    _ = C * ‖‖z‖⁻¹ ^ multiIndexNorm n‖ := by
      rw [Real.norm_of_nonneg (by positivity), ← hexp, pow_succ]
      dsimp [C]
      ring

/-- **Normalized Type I leading asymptotic**: if `A` is normalized (`1 ≤ |n|`), then along every
non-real Stolz sector `z ^ |n| * (∑ A_j(z) f_j(z) - B_n(z)) → 1`. -/
theorem typeI_cauchy_error_tendsto_one_sector {r : ℕ} {μ : Fin r → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) {n : Fin r → ℕ}
    {A : Fin r → ℝ[X]} (hA : IsNormalizedTypeIMOP μ n A) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun z : ℂ ↦ z ^ multiIndexNorm n *
        ((∑ j : Fin r, (A j).aeval z * cauchyTransform (μ j) z) -
          (typeINumeratorPoly μ A).aeval z))
      (cobounded ℂ ⊓ Filter.principal {z : ℂ | δ * ‖z‖ ≤ |z.im|}) (𝓝 1) := by
  let C : ℝ := (∑ j : Fin r, ∫ x : ℝ, |(A j).eval x * x ^ multiIndexNorm n| ∂(μ j)) * δ⁻¹
  have hev : ∀ᶠ z : ℂ in cobounded ℂ ⊓ Filter.principal {z : ℂ | δ * ‖z‖ ≤ |z.im|},
      1 ≤ ‖z‖ ∧ δ * ‖z‖ ≤ |z.im| :=
    (eventually_cobounded_norm_ge 1).filter_mono inf_le_left |>.and
      ((Filter.eventually_principal.mpr fun _ h ↦ h).filter_mono inf_le_right)
  have hsub_le : ∀ᶠ z : ℂ in cobounded ℂ ⊓ Filter.principal {z : ℂ | δ * ‖z‖ ≤ |z.im|},
      ‖z ^ multiIndexNorm n *
          ((∑ j : Fin r, (A j).aeval z * cauchyTransform (μ j) z) -
            (typeINumeratorPoly μ A).aeval z) - 1‖ ≤ C * ‖z‖⁻¹ := by
    filter_upwards [hev] with z ⟨hz1, hsec⟩
    have hz_pos : 0 < ‖z‖ := by linarith
    have hz0 : z ≠ 0 := norm_pos_iff.mp hz_pos
    have him_pos : 0 < |z.im| := lt_of_lt_of_le (mul_pos hδ hz_pos) hsec
    have him : z.im ≠ 0 := abs_pos.mp him_pos
    rw [typeI_cauchy_error_norm_rem_of_integrable hμ hA hz0
      (fun j ↦ ae_ne_of_im_ne_zero (μ j) him)
      (fun j ↦ integrable_inv_sub_of_im_ne_zero (hμ j) him)
      (fun j ↦ integrable_eval_mul_inv_sub_of_im_ne_zero (hμ j) (A j) him)
      (fun j ↦ integrable_eval_pow_mul_inv_sub_of_im_ne_zero (hμ j) (A j) (multiIndexNorm n) him)]
    have him_inv : |z.im|⁻¹ ≤ δ⁻¹ * ‖z‖⁻¹ :=
      (inv_anti₀ (mul_pos hδ hz_pos) hsec).trans_eq (mul_inv δ ‖z‖)
    calc
      ‖∑ j : Fin r,
          ∫ x : ℝ, (((A j).eval x : ℝ) : ℂ) * (x : ℂ) ^ multiIndexNorm n * (z - (x : ℂ))⁻¹
            ∂(μ j)‖
          ≤ ∑ j : Fin r,
              ‖∫ x : ℝ,
                (((A j).eval x : ℝ) : ℂ) * (x : ℂ) ^ multiIndexNorm n * (z - (x : ℂ))⁻¹
                  ∂(μ j)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ j : Fin r,
            (∫ x : ℝ, |(A j).eval x * x ^ multiIndexNorm n| ∂(μ j)) / |z.im| :=
          Finset.sum_le_sum fun j _ ↦
            norm_integral_eval_pow_mul_inv_sub_le_of_im_ne_zero (hμ j) (A j) (multiIndexNorm n) him
      _ = (∑ j : Fin r, ∫ x : ℝ, |(A j).eval x * x ^ multiIndexNorm n| ∂(μ j)) * |z.im|⁻¹ := by
          rw [← Finset.sum_div, div_eq_mul_inv]
      _ ≤ (∑ j : Fin r, ∫ x : ℝ, |(A j).eval x * x ^ multiIndexNorm n| ∂(μ j)) *
            (δ⁻¹ * ‖z‖⁻¹) := by
          refine mul_le_mul_of_nonneg_left him_inv
            (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      _ = C * ‖z‖⁻¹ := by dsimp [C]; ring
  have hlim0 :
      Tendsto (fun z : ℂ ↦ C * ‖z‖⁻¹)
        (cobounded ℂ ⊓ Filter.principal {z : ℂ | δ * ‖z‖ ≤ |z.im|}) (𝓝 0) := by
    have ht : Tendsto (fun z : ℂ ↦ ‖z‖⁻¹) (cobounded ℂ) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_norm_cobounded_atTop (E := ℂ))
    simpa [mul_zero] using (tendsto_const_nhds (x := C)).mul (ht.mono_left inf_le_left)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hsub_le hlim0)

private lemma ae_norm_sub_ge_of_ae_abs_le {μ : Measure ℝ} {R : ℝ}
    (hsupp : ∀ᵐ (x : ℝ) ∂μ, |x| ≤ R) {z : ℂ} (hz : 2 * max R 0 + 1 ≤ ‖z‖) :
    ∀ᵐ (x : ℝ) ∂μ, (1 / 2 : ℝ) * ‖z‖ ≤ ‖z - (x : ℂ)‖ := by
  filter_upwards [hsupp] with x hx
  have hle : |x| ≤ max R 0 := hx.trans (le_max_left _ _)
  have htri : ‖z‖ - ‖(x : ℂ)‖ ≤ ‖z - (x : ℂ)‖ := norm_sub_norm_le z (x : ℂ)
  rw [norm_real, Real.norm_eq_abs] at htri
  linarith [le_max_right R 0]

private lemma ae_ne_of_ae_abs_le {μ : Measure ℝ} {R : ℝ}
    (hsupp : ∀ᵐ (x : ℝ) ∂μ, |x| ≤ R) {z : ℂ} (hz : 2 * max R 0 + 1 ≤ ‖z‖) :
    ∀ᵐ (x : ℝ) ∂μ, ((x : ℝ) : ℂ) ≠ z := by
  filter_upwards [ae_norm_sub_ge_of_ae_abs_le hsupp hz] with x hx h0
  have hzp : 0 < ‖z‖ := by linarith [le_max_right R 0]
  rw [h0, sub_self, norm_zero] at hx
  linarith

private lemma integrable_eval_pow_inv_sub_of_ae_abs_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    {R : ℝ} (hsupp : ∀ᵐ (x : ℝ) ∂μ, |x| ≤ R) (f : ℝ[X]) (m : ℕ) {z : ℂ}
    (hz : 2 * max R 0 + 1 ≤ ‖z‖) :
    Integrable (fun x : ℝ ↦ ((f.eval x : ℝ) : ℂ) * (x : ℂ) ^ m * (z - (x : ℂ))⁻¹) μ := by
  have hz_pos : 0 < ‖z‖ := by linarith [le_max_right R 0]
  have hfm : Integrable (fun x : ℝ ↦ ((f.eval x : ℝ) : ℂ) * (x : ℂ) ^ m) μ := by
    have h1 := integrable_eval_of_hasFiniteMoments (hasFiniteMoments_of_ae_abs_le hsupp)
      (f * X ^ m)
    simpa [eval_mul, eval_X_pow] using h1.ofReal (𝕜 := ℂ)
  have hae : AEStronglyMeasurable
      (fun x : ℝ ↦ ((f.eval x : ℝ) : ℂ) * (x : ℂ) ^ m * (z - (x : ℂ))⁻¹) μ :=
    hfm.aestronglyMeasurable.mul
      (measurable_const.sub Complex.continuous_ofReal.measurable).inv.aestronglyMeasurable
  refine Integrable.mono' (hfm.norm.mul_const (2 * ‖z‖⁻¹)) hae ?_
  filter_upwards [ae_norm_sub_ge_of_ae_abs_le hsupp hz] with x hx
  rw [norm_mul, norm_inv]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hinv := inv_anti₀ (by positivity) hx
  simpa [one_div, mul_comm] using hinv

private lemma integrable_inv_sub_of_ae_abs_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    {R : ℝ} (hsupp : ∀ᵐ (x : ℝ) ∂μ, |x| ≤ R) {z : ℂ} (hz : 2 * max R 0 + 1 ≤ ‖z‖) :
    Integrable (fun x : ℝ ↦ (z - (x : ℂ))⁻¹) μ := by
  simpa using integrable_eval_pow_inv_sub_of_ae_abs_le hsupp 1 0 hz

private lemma norm_integral_eval_pow_mul_inv_sub_le_of_ae_abs_le {μ : Measure ℝ}
    [IsFiniteMeasure μ] {R : ℝ} (hsupp : ∀ᵐ (x : ℝ) ∂μ, |x| ≤ R) (f : ℝ[X]) (m : ℕ)
    {z : ℂ} (hz : 2 * max R 0 + 1 ≤ ‖z‖) :
    ‖∫ x : ℝ, ((f.eval x : ℝ) : ℂ) * (x : ℂ) ^ m * (z - (x : ℂ))⁻¹ ∂μ‖ ≤
      (2 * ∫ x : ℝ, |f.eval x * x ^ m| ∂μ) * ‖z‖⁻¹ := by
  have hz_pos : 0 < ‖z‖ := by linarith [le_max_right R 0]
  have hμ := hasFiniteMoments_of_ae_abs_le hsupp
  have hint_abs : Integrable (fun x : ℝ ↦ |f.eval x * x ^ m|) μ := by
    simpa only [eval_mul, eval_X_pow, Real.norm_eq_abs] using
      (integrable_mul_eval_of_hasFiniteMoments hμ f (X ^ m)).norm
  have h1 :
      ‖∫ x : ℝ, ((f.eval x : ℝ) : ℂ) * (x : ℂ) ^ m * (z - (x : ℂ))⁻¹ ∂μ‖ ≤
        ∫ x : ℝ, |f.eval x * x ^ m| * (2 * ‖z‖⁻¹) ∂μ := by
    refine norm_integral_le_of_norm_le (hint_abs.mul_const _) ?_
    filter_upwards [ae_norm_sub_ge_of_ae_abs_le hsupp hz] with x hx
    rw [norm_mul, norm_mul, norm_pow, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      norm_inv, ← abs_pow, ← abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simpa [one_div, mul_comm] using inv_anti₀ (by positivity) hx
  rw [integral_mul_const] at h1
  simpa [mul_assoc, mul_left_comm, mul_comm] using h1

/-- **Compact-support Type II Hermite–Padé asymptotic**: when `μ j` is finite and concentrated on
`[-R, R]`, `P(z) f_j(z) - Q_{n,j}(z) = O(‖z‖⁻¹ ^ (n_j + 1))` unconditionally as `z → ∞` in `ℂ`. -/
theorem typeII_cauchy_error_isBigO_cobounded {r : ℕ} {μ : Fin r → Measure ℝ}
    (j : Fin r) [IsFiniteMeasure (μ j)] {R : ℝ} (hsupp : ∀ᵐ (x : ℝ) ∂(μ j), |x| ≤ R)
    {n : Fin r → ℕ} {P : ℝ[X]} (hP : IsTypeIIMOP μ n P) :
    (fun z : ℂ ↦ P.aeval z * cauchyTransform (μ j) z - (typeIINumeratorPoly μ P j).aeval z)
      =O[cobounded ℂ] (fun z : ℂ ↦ ‖z‖⁻¹ ^ (n j + 1)) := by
  have hμj : HasFiniteMoments (μ j) := hasFiniteMoments_of_ae_abs_le hsupp
  let C : ℝ := 2 * ∫ x : ℝ, |P.eval x * x ^ (n j)| ∂(μ j)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_cobounded_norm_ge (2 * max R 0 + 1)] with z hz
  have hz_pos : 0 < ‖z‖ := by linarith [le_max_right R 0]
  have hz0 : z ≠ 0 := norm_pos_iff.mp hz_pos
  have herr : P.aeval z * cauchyTransform (μ j) z - (typeIINumeratorPoly μ P j).aeval z =
      z⁻¹ ^ (n j) *
        ∫ x : ℝ, ((P.eval x : ℝ) : ℂ) * (x : ℂ) ^ (n j) * (z - (x : ℂ))⁻¹ ∂(μ j) := by
    rw [typeIINumeratorPoly_def,
      eval_cauchyTransform_sub_cauchyNumeratorPoly_of_integrable (μ j) hμj P
        (ae_ne_of_ae_abs_le hsupp hz) (integrable_inv_sub_of_ae_abs_le hsupp hz)
        (by simpa using integrable_eval_pow_inv_sub_of_ae_abs_le hsupp P 0 hz)]
    exact integral_pow_mul_inv_sub_eq_of_orth hμj (n j) P (fun k hk ↦ hP.integral_mul_pow hk)
      hz0 (ae_ne_of_ae_abs_le hsupp hz) (integrable_eval_pow_inv_sub_of_ae_abs_le hsupp P (n j) hz)
  have hnorm_rem := norm_integral_eval_pow_mul_inv_sub_le_of_ae_abs_le hsupp P (n j) hz
  rw [herr, norm_mul, norm_pow, norm_inv, Real.norm_of_nonneg (by positivity), pow_succ]
  calc
    ‖z‖⁻¹ ^ (n j) *
        ‖∫ x : ℝ, ((P.eval x : ℝ) : ℂ) * (x : ℂ) ^ (n j) * (z - (x : ℂ))⁻¹ ∂(μ j)‖
        ≤ ‖z‖⁻¹ ^ (n j) * (C * ‖z‖⁻¹) := by gcongr
    _ = C * (‖z‖⁻¹ ^ (n j) * ‖z‖⁻¹) := by ring

/-- **Compact-support Type II rational Hermite–Padé asymptotic**: when `μ j` is finite and
concentrated on `[-R, R]`, `f_j(z) - Q_{n,j}(z) / P(z) = O(‖z‖⁻¹ ^ (|n| + n_j + 1))`
unconditionally as `z → ∞` in `ℂ`. -/
theorem typeII_rational_error_isBigO_cobounded {r : ℕ} {μ : Fin r → Measure ℝ}
    (j : Fin r) [IsFiniteMeasure (μ j)] {R : ℝ} (hsupp : ∀ᵐ (x : ℝ) ∂(μ j), |x| ≤ R)
    {n : Fin r → ℕ} {P : ℝ[X]} (hPm : P.Monic) (hPd : P.natDegree = multiIndexNorm n)
    (hP : IsTypeIIMOP μ n P) :
    (fun z : ℂ ↦ cauchyTransform (μ j) z - (typeIINumeratorPoly μ P j).aeval z / P.aeval z)
      =O[cobounded ℂ] (fun z : ℂ ↦ ‖z‖⁻¹ ^ (multiIndexNorm n + n j + 1)) := by
  have h1 := typeII_cauchy_error_isBigO_cobounded j hsupp hP
  have h2 := poly_inv_isBigO_cobounded hPm
  refine (h2.mul h1).congr' ?_ ?_
  · filter_upwards [poly_aeval_eventually_ne_zero_cobounded hPm] with z hz
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hz, one_mul, ← div_eq_inv_mul]
  · filter_upwards with z
    rw [hPd, ← pow_add, show multiIndexNorm n + (n j + 1) = multiIndexNorm n + n j + 1 by omega]

/-- **Compact-support Type I Hermite–Padé asymptotic**: when each `μ j` is finite and
concentrated on `[-R, R]` (`1 ≤ |n|`), `∑ A_j(z) f_j(z) - B_n(z) = O(‖z‖⁻¹ ^ |n|)`
unconditionally as `z → ∞` in `ℂ`. -/
theorem typeI_cauchy_error_isBigO_cobounded {r : ℕ} {μ : Fin r → Measure ℝ}
    (hfin : ∀ j, IsFiniteMeasure (μ j)) {R : ℝ} (hsupp : ∀ j, ∀ᵐ (x : ℝ) ∂(μ j), |x| ≤ R)
    {n : Fin r → ℕ} (hn : 1 ≤ multiIndexNorm n) {A : Fin r → ℝ[X]} (hA : IsTypeIMOP μ n A) :
    (fun z : ℂ ↦
        (∑ j : Fin r, (A j).aeval z * cauchyTransform (μ j) z) - (typeINumeratorPoly μ A).aeval z)
      =O[cobounded ℂ] (fun z : ℂ ↦ ‖z‖⁻¹ ^ multiIndexNorm n) := by
  have hμ : ∀ j, HasFiniteMoments (μ j) := fun j ↦
    let _ := hfin j
    hasFiniteMoments_of_ae_abs_le (hsupp j)
  let m := multiIndexNorm n - 1
  let C : ℝ := 2 * ∑ j : Fin r, ∫ x : ℝ, |(A j).eval x * x ^ m| ∂(μ j)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_cobounded_norm_ge (2 * max R 0 + 1)] with z hz
  have hz_pos : 0 < ‖z‖ := by linarith [le_max_right R 0]
  have hz0 : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hsum_err := typeI_cauchy_error_eq_pow_inv_mul_of_integrable hμ hn hA hz0
    (fun j ↦ ae_ne_of_ae_abs_le (hsupp j) hz)
    (fun j ↦ let _ := hfin j; integrable_inv_sub_of_ae_abs_le (hsupp j) hz)
    (fun j ↦ let _ := hfin j
      by simpa using integrable_eval_pow_inv_sub_of_ae_abs_le (hsupp j) (A j) 0 hz)
    (fun j ↦ let _ := hfin j; integrable_eval_pow_inv_sub_of_ae_abs_le (hsupp j) (A j) m hz)
  have hexp : m + 1 = multiIndexNorm n := Nat.sub_add_cancel hn
  rw [hsum_err, norm_mul, norm_pow, norm_inv, Real.norm_of_nonneg (by positivity), ← hexp, pow_succ]
  calc
    ‖z‖⁻¹ ^ m *
        ‖∑ j : Fin r,
          ∫ x : ℝ, (((A j).eval x : ℝ) : ℂ) * (x : ℂ) ^ m * (z - (x : ℂ))⁻¹ ∂(μ j)‖
        ≤ ‖z‖⁻¹ ^ m * ∑ j : Fin r,
            ‖∫ x : ℝ, (((A j).eval x : ℝ) : ℂ) * (x : ℂ) ^ m * (z - (x : ℂ))⁻¹ ∂(μ j)‖ := by
          gcongr
          exact norm_sum_le _ _
    _ ≤ ‖z‖⁻¹ ^ m * ∑ j : Fin r, (2 * ∫ x : ℝ, |(A j).eval x * x ^ m| ∂(μ j)) * ‖z‖⁻¹ := by
          gcongr with j _
          let _ := hfin j
          exact norm_integral_eval_pow_mul_inv_sub_le_of_ae_abs_le (hsupp j) (A j) m hz
    _ = C * (‖z‖⁻¹ ^ m * ‖z‖⁻¹) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          dsimp [C]
          ring

/-- **Compact-support normalized Type I leading asymptotic**: when each `μ j` is finite and
concentrated on `[-R, R]` and `A` is normalized, `z ^ |n| * (∑ A_j(z) f_j(z) - B_n(z)) → 1`
unconditionally as `z → ∞` in `ℂ`. -/
theorem typeI_cauchy_error_tendsto_one_cobounded {r : ℕ} {μ : Fin r → Measure ℝ}
    (hfin : ∀ j, IsFiniteMeasure (μ j)) {R : ℝ} (hsupp : ∀ j, ∀ᵐ (x : ℝ) ∂(μ j), |x| ≤ R)
    {n : Fin r → ℕ} {A : Fin r → ℝ[X]} (hA : IsNormalizedTypeIMOP μ n A) :
    Tendsto (fun z : ℂ ↦ z ^ multiIndexNorm n *
        ((∑ j : Fin r, (A j).aeval z * cauchyTransform (μ j) z) -
          (typeINumeratorPoly μ A).aeval z))
      (cobounded ℂ) (𝓝 1) := by
  have hμ : ∀ j, HasFiniteMoments (μ j) := fun j ↦
    let _ := hfin j
    hasFiniteMoments_of_ae_abs_le (hsupp j)
  let C : ℝ := 2 * ∑ j : Fin r, ∫ x : ℝ, |(A j).eval x * x ^ multiIndexNorm n| ∂(μ j)
  have hsub_le : ∀ᶠ z : ℂ in cobounded ℂ,
      ‖z ^ multiIndexNorm n *
          ((∑ j : Fin r, (A j).aeval z * cauchyTransform (μ j) z) -
            (typeINumeratorPoly μ A).aeval z) - 1‖ ≤ C * ‖z‖⁻¹ := by
    filter_upwards [eventually_cobounded_norm_ge (2 * max R 0 + 1)] with z hz
    have hz_pos : 0 < ‖z‖ := by linarith [le_max_right R 0]
    have hz0 : z ≠ 0 := norm_pos_iff.mp hz_pos
    rw [typeI_cauchy_error_norm_rem_of_integrable hμ hA hz0
      (fun j ↦ ae_ne_of_ae_abs_le (hsupp j) hz)
      (fun j ↦ let _ := hfin j; integrable_inv_sub_of_ae_abs_le (hsupp j) hz)
      (fun j ↦ let _ := hfin j
        by simpa using integrable_eval_pow_inv_sub_of_ae_abs_le (hsupp j) (A j) 0 hz)
      (fun j ↦ let _ := hfin j
        integrable_eval_pow_inv_sub_of_ae_abs_le (hsupp j) (A j) (multiIndexNorm n) hz)]
    calc
      ‖∑ j : Fin r,
          ∫ x : ℝ, (((A j).eval x : ℝ) : ℂ) * (x : ℂ) ^ multiIndexNorm n * (z - (x : ℂ))⁻¹
            ∂(μ j)‖
          ≤ ∑ j : Fin r,
              ‖∫ x : ℝ,
                (((A j).eval x : ℝ) : ℂ) * (x : ℂ) ^ multiIndexNorm n * (z - (x : ℂ))⁻¹
                  ∂(μ j)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ j : Fin r,
            (2 * ∫ x : ℝ, |(A j).eval x * x ^ multiIndexNorm n| ∂(μ j)) * ‖z‖⁻¹ := by
          gcongr with j _
          let _ := hfin j
          exact norm_integral_eval_pow_mul_inv_sub_le_of_ae_abs_le
            (hsupp j) (A j) (multiIndexNorm n) hz
      _ = C * ‖z‖⁻¹ := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hlim0 : Tendsto (fun z : ℂ ↦ C * ‖z‖⁻¹) (cobounded ℂ) (𝓝 0) := by
    have ht : Tendsto (fun z : ℂ ↦ ‖z‖⁻¹) (cobounded ℂ) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_norm_cobounded_atTop (E := ℂ))
    simpa [mul_zero] using (tendsto_const_nhds (x := C)).mul ht
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hsub_le hlim0)

end Polynomial
