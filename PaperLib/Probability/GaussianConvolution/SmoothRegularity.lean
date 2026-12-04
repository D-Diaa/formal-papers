module

public import PaperLib.Probability.GaussianConvolution.MultivariateSmoothing
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Higher-Order and Nondegenerate Regularity of Multivariate Gaussian Smoothing

Higher-order ($C^3$) regularity and nondegenerate Gaussian-kernel smoothing on $\mathbb{R}^m$:

1. For general (possibly singular) covariance factor $\Lambda \in \mathbb{R}^{m \times m}$, if
   $g : \mathbb{R}^m \to \mathbb{R}$ is $C^3$ and $g$ together with all partial derivatives of
   orders $1, 2, 3$ have multivariate polynomial growth (`ProbabilityTheory.HasMvPolyGrowthDeriv3`),
   then $y \mapsto \mathrm{mvGaussianConv}\,g\,y\,\Lambda$ is $C^3$ with third partial derivatives
   commuting with Gaussian convolution (`ProbabilityTheory.contDiff_mvGaussianConv_three`).
2. For *merely continuous* $g : \mathbb{R}^m \to \mathbb{R}$ of multivariate polynomial growth
   (`Continuous g` and `HasMvPolyGrowth g`) and any invertible factor $\Lambda$ (`IsUnit Λ.det`),
   Lebesgue change of variables $z = y + \Lambda \xi$ expresses
   $\mathrm{mvGaussianConv}\,g\,y\,\Lambda$ as an integral against a $C^\infty$ rapidly decaying
   Gaussian kernel, proving $C^\infty$ (hence $C^3$) regularity, explicit gradient and Hessian
   formulas, and exact second-order Fourier--Hermite vs.\ Taylor matching
   (`ProbabilityTheory.contDiff_mvGaussianConv_of_isUnit`,
   `ProbabilityTheory.fhHermiteSecondOrderApprox_eq_taylor_sub_trace_of_isUnit`).

## Main declarations

* Third-order polynomial-growth derivatives and $C^3$ smoothing:
  `ProbabilityTheory.HasMvPolyGrowthDeriv3`, `hasMvPolyGrowthDeriv3_def`,
  `hasMvPolyGrowthDeriv3_iff`, `HasMvPolyGrowthDeriv3.contDiff`,
  `HasMvPolyGrowthDeriv3.hasMvPolyGrowthDeriv2`,
  `HasMvPolyGrowthDeriv3.hasMvPolyGrowthDeriv`, `HasMvPolyGrowthDeriv3.hasMvPolyGrowth`,
  `HasMvPolyGrowthDeriv3.partial`, `HasMvPolyGrowthDeriv3.second_partial`,
  `HasMvPolyGrowthDeriv3.third_partial`, `HasMvPolyGrowthDeriv3.hasMvPolyGrowthDeriv2_partial`,
  `hasMvPolyGrowthDeriv3_of_bounded_derivs`, `hasMvPolyGrowthDeriv3_mvPolynomial`,
  `third_partial_mvGaussianConv`, `contDiff_mvGaussianConv_three`.
* Lebesgue change of variables and $C^\infty$ smoothing under invertible `Λ`:
  `ProbabilityTheory.mvGaussianKernel`, `ProbabilityTheory.mvGaussianKernel_def`,
  `ProbabilityTheory.mvGaussianKernel_apply`,
  `ProbabilityTheory.mvGaussianConv_eq_integral_gaussianKernel`,
  `ProbabilityTheory.contDiff_mvGaussianConv_of_isUnit`,
  `ProbabilityTheory.hasFDerivAt_mvGaussianConv_of_isUnit`,
  `ProbabilityTheory.fderiv_mvGaussianConv_of_isUnit_apply`,
  `ProbabilityTheory.partial_mvGaussianConv_of_isUnit`,
  `ProbabilityTheory.second_partial_mvGaussianConv_of_isUnit`,
  `ProbabilityTheory.exactFHCoeffB_eq_mulVec_grad_of_isUnit`,
  `ProbabilityTheory.exactFHCoeffC_eq_transpose_mul_hessian_mul_of_isUnit`,
  `ProbabilityTheory.fhSecondOrderApprox_eq_taylor_of_isUnit`,
  `ProbabilityTheory.fhHermiteSecondOrderApprox_eq_taylor_sub_trace_of_isUnit`,
  `ProbabilityTheory.trace_exactFHCoeffC_eq_trace_hessian_mul_cov_of_isUnit`,
  `ProbabilityTheory.fhSecondOrderApprox_abs_witness`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Filter
open scoped Matrix Topology NNReal

namespace ProbabilityTheory

local notation "γ[" m "]" => (Measure.pi fun _ : Fin m ↦ gaussianReal (0 : ℝ) 1)

/-! ### Private Helpers -/

private lemma contDiff_eval_mvPolynomial_top {m : ℕ} (P : MvPolynomial (Fin m) ℝ) :
    ContDiff ℝ ⊤ (fun x : Fin m → ℝ ↦ MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p j hp =>
      have hcoord : ContDiff ℝ ⊤ (fun x : Fin m → ℝ ↦ x j) :=
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ ↦ ℝ) j).contDiff
      simpa only [map_mul, MvPolynomial.eval_X] using hp.mul hcoord

private lemma fderiv_eval_mvPolynomial_single' {m : ℕ} (P : MvPolynomial (Fin m) ℝ)
    (x : Fin m → ℝ) (j : Fin m) :
    fderiv ℝ (fun y : Fin m → ℝ ↦ MvPolynomial.eval y P) x (Pi.single j 1) =
      MvPolynomial.eval x (MvPolynomial.pderiv j P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      have hfn : (fun y : Fin m → ℝ ↦ MvPolynomial.eval y (MvPolynomial.C a)) = fun _ ↦ a := by
        ext y; simp
      rw [hfn]; simp
  | add p q hp hq =>
      have hp_diff : DifferentiableAt ℝ (fun y : Fin m → ℝ ↦ MvPolynomial.eval y p) x :=
        ((contDiff_eval_mvPolynomial_top p).differentiable (by decide) x)
      have hq_diff : DifferentiableAt ℝ (fun y : Fin m → ℝ ↦ MvPolynomial.eval y q) x :=
        ((contDiff_eval_mvPolynomial_top q).differentiable (by decide) x)
      have hfn : (fun y : Fin m → ℝ ↦ MvPolynomial.eval y (p + q)) =
          (fun y ↦ MvPolynomial.eval y p) + (fun y ↦ MvPolynomial.eval y q) := by
        ext y; simp
      rw [hfn, fderiv_add hp_diff hq_diff]; simp [hp, hq]
  | mul_X p i hp =>
      have hp_diff : DifferentiableAt ℝ (fun y : Fin m → ℝ ↦ MvPolynomial.eval y p) x :=
        ((contDiff_eval_mvPolynomial_top p).differentiable (by decide) x)
      have hx_diff : DifferentiableAt ℝ (fun y : Fin m → ℝ ↦ y i) x :=
        (differentiableAt_pi.mp differentiableAt_id) i
      have hx_fd : fderiv ℝ (fun y : Fin m → ℝ ↦ y i) x (Pi.single j 1) =
          if i = j then 1 else 0 := by
        rw [(hasFDerivAt_apply i x).fderiv]
        simp [Pi.single_apply, eq_comm]
      have hfn : (fun y : Fin m → ℝ ↦ MvPolynomial.eval y (p * MvPolynomial.X i)) =
          fun y ↦ MvPolynomial.eval y p * y i := by
        ext y; simp
      rw [hfn, fderiv_fun_mul hp_diff hx_diff]
      simp only [add_apply, smul_apply, smul_eq_mul, hp, hx_fd, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X, MvPolynomial.eval_X, map_add, map_mul]
      by_cases hij : i = j <;> simp [hij] <;> ring

private lemma fderiv_apply_eq_sum_single' {m : ℕ} (f : (Fin m → ℝ) → ℝ) (x v : Fin m → ℝ) :
    fderiv ℝ f x v = ∑ j : Fin m, v j * fderiv ℝ f x (Pi.single j 1) := by
  have hv : v = ∑ j : Fin m, v j • Pi.single j 1 := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]

private lemma rpow_le_one_add_rpow' {x q r : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q) (hqr : q ≤ r) :
    x ^ q ≤ 1 + x ^ r := by
  by_cases hx1 : x ≤ 1
  · calc x ^ q ≤ 1 ^ q := Real.rpow_le_rpow hx hx1 hq
      _ ≤ 1 + x ^ r := by rw [Real.one_rpow]; exact le_add_of_nonneg_right (Real.rpow_nonneg hx r)
  · exact (Real.rpow_le_rpow_of_exponent_le (not_le.mp hx1).le hqr).trans
      (le_add_of_nonneg_left zero_le_one)

private lemma add_rpow_le_two_rpow_mul' {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) :
    (a + b) ^ q ≤ (2 : ℝ) ^ q * (a ^ q + b ^ q) := by
  have hmax : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  calc (a + b) ^ q ≤ (2 * max a b) ^ q := Real.rpow_le_rpow (add_nonneg ha hb) hmax hq
    _ = (2 : ℝ) ^ q * (max a b) ^ q := Real.mul_rpow zero_le_two (le_trans ha (le_max_left a b))
    _ ≤ (2 : ℝ) ^ q * (a ^ q + b ^ q) := by
      gcongr; rcases le_total a b with hab | hab
      · rw [max_eq_right hab]; exact le_add_of_nonneg_left (Real.rpow_nonneg ha q)
      · rw [max_eq_left hab]; exact le_add_of_nonneg_right (Real.rpow_nonneg hb q)

private lemma mulVec_norm_le_sum_abs' {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) :
    ‖M *ᵥ x‖ ≤ (∑ i : Fin m, ∑ j : Fin m, |M i j|) * ‖x‖ := by
  rw [Pi.norm_def]
  have hnn : 0 ≤ (∑ i : Fin m, ∑ j : Fin m, |M i j|) * ‖x‖ :=
    mul_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (M i j))
      (norm_nonneg _)
  have hle : (Finset.univ.sup fun i : Fin m ↦ ‖(M *ᵥ x) i‖₊) ≤ Real.toNNReal
      ((∑ i : Fin m, ∑ j : Fin m, |M i j|) * ‖x‖) := by
    refine Finset.sup_le fun i _ ↦ ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hnn, coe_nnNorm, Real.norm_eq_abs,
      Matrix.mulVec, dotProduct]
    calc |∑ j : Fin m, M i j * x j|
        ≤ ∑ j : Fin m, |M i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin m, |M i j| * |x j| := by simp_rw [abs_mul]
      _ ≤ ∑ j : Fin m, |M i j| * ‖x‖ := by
          gcongr with j _; simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
      _ = (∑ j : Fin m, |M i j|) * ‖x‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ i' : Fin m, ∑ j : Fin m, |M i' j|) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (Finset.single_le_sum
            (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (M i' j)) (Finset.mem_univ i))
            (norm_nonneg x)
  exact (NNReal.coe_le_coe.mpr hle).trans_eq (Real.coe_toNNReal _ hnn)

private lemma poly_shift_bound' {q R L t : ℝ} (hq : 0 ≤ q) (hR : 0 ≤ R) (hL : 0 ≤ L) (ht : 0 ≤ t) :
    1 + (R + L * t) ^ q ≤ (1 + (2 : ℝ) ^ q * (R ^ q + L ^ q + 1)) * (1 + t ^ q) := by
  have h2q := Real.rpow_nonneg zero_le_two q; have hRq := Real.rpow_nonneg hR q
  have hLq := Real.rpow_nonneg hL q; have htq := Real.rpow_nonneg ht q
  have h1 : 0 ≤ (2 : ℝ) ^ q * (R ^ q * t ^ q) := by positivity
  have h2 : 0 ≤ (2 : ℝ) ^ q * (L ^ q * t ^ q) := by positivity
  calc 1 + (R + L * t) ^ q ≤ 1 + (2 : ℝ) ^ q * (R ^ q + (L * t) ^ q) := by
        gcongr; exact add_rpow_le_two_rpow_mul' hR (mul_nonneg hL ht) hq
    _ = 1 + (2 : ℝ) ^ q * (R ^ q + L ^ q * t ^ q) := by rw [Real.mul_rpow hL ht]
    _ ≤ (1 + (2 : ℝ) ^ q * (R ^ q + L ^ q + 1)) * (1 + t ^ q) := by nlinarith

/-! ### 1. Third-Order Polynomial Growth and $C^3$ Regularity -/

section ThirdOrderRegularity

/-- `g : (Fin m → ℝ) → ℝ` is `C^3`, satisfies `HasMvPolyGrowthDeriv2 g`, and all third partial
derivatives `x ↦ ∂_l ∂_k ∂_j g(x)` have multivariate polynomial growth. -/
def HasMvPolyGrowthDeriv3 {m : ℕ} (g : (Fin m → ℝ) → ℝ) : Prop :=
  ContDiff ℝ 3 g ∧ HasMvPolyGrowthDeriv2 g ∧
    ∀ j k l : Fin m, HasMvPolyGrowth
      (fun x : Fin m → ℝ ↦
        fderiv ℝ (fun y ↦ fderiv ℝ (fun u ↦ fderiv ℝ g u (Pi.single j 1)) y (Pi.single k 1))
          x (Pi.single l 1))

theorem hasMvPolyGrowthDeriv3_def {m : ℕ} (g : (Fin m → ℝ) → ℝ) :
    HasMvPolyGrowthDeriv3 g = (ContDiff ℝ 3 g ∧ HasMvPolyGrowthDeriv2 g ∧
      ∀ j k l : Fin m, HasMvPolyGrowth
        (fun x : Fin m → ℝ ↦
          fderiv ℝ (fun y ↦ fderiv ℝ (fun u ↦ fderiv ℝ g u (Pi.single j 1)) y (Pi.single k 1))
            x (Pi.single l 1))) := by
  unfold HasMvPolyGrowthDeriv3; rfl

@[simp, grind =]
theorem hasMvPolyGrowthDeriv3_iff {m : ℕ} (g : (Fin m → ℝ) → ℝ) :
    HasMvPolyGrowthDeriv3 g ↔ ContDiff ℝ 3 g ∧ HasMvPolyGrowthDeriv2 g ∧
      ∀ j k l : Fin m, HasMvPolyGrowth
        (fun x : Fin m → ℝ ↦
          fderiv ℝ (fun y ↦ fderiv ℝ (fun u ↦ fderiv ℝ g u (Pi.single j 1)) y (Pi.single k 1))
            x (Pi.single l 1)) := by
  unfold HasMvPolyGrowthDeriv3; exact Iff.rfl

theorem HasMvPolyGrowthDeriv3.contDiff {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : HasMvPolyGrowthDeriv3 g) : ContDiff ℝ 3 g := hg.1

theorem HasMvPolyGrowthDeriv3.hasMvPolyGrowthDeriv2 {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : HasMvPolyGrowthDeriv3 g) : HasMvPolyGrowthDeriv2 g := hg.2.1

theorem HasMvPolyGrowthDeriv3.hasMvPolyGrowthDeriv {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : HasMvPolyGrowthDeriv3 g) : HasMvPolyGrowthDeriv g := hg.2.1.hasMvPolyGrowthDeriv

theorem HasMvPolyGrowthDeriv3.hasMvPolyGrowth {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : HasMvPolyGrowthDeriv3 g) : HasMvPolyGrowth g := hg.2.1.hasMvPolyGrowth

theorem HasMvPolyGrowthDeriv3.partial {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : HasMvPolyGrowthDeriv3 g) (j : Fin m) :
    HasMvPolyGrowth (fun x : Fin m → ℝ ↦ fderiv ℝ g x (Pi.single j 1)) :=
  hg.2.1.partial j

theorem HasMvPolyGrowthDeriv3.second_partial {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : HasMvPolyGrowthDeriv3 g) (j k : Fin m) :
    HasMvPolyGrowth
      (fun x : Fin m → ℝ ↦ fderiv ℝ (fun y ↦ fderiv ℝ g y (Pi.single j 1)) x (Pi.single k 1)) :=
  hg.2.1.second_partial j k

theorem HasMvPolyGrowthDeriv3.third_partial {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : HasMvPolyGrowthDeriv3 g) (j k l : Fin m) :
    HasMvPolyGrowth
      (fun x : Fin m → ℝ ↦
        fderiv ℝ (fun y ↦ fderiv ℝ (fun u ↦ fderiv ℝ g u (Pi.single j 1)) y (Pi.single k 1))
          x (Pi.single l 1)) :=
  hg.2.2 j k l

/-- Each first partial derivative of a `HasMvPolyGrowthDeriv3` function satisfies
`HasMvPolyGrowthDeriv2`. -/
theorem HasMvPolyGrowthDeriv3.hasMvPolyGrowthDeriv2_partial {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : HasMvPolyGrowthDeriv3 g) (j : Fin m) :
    HasMvPolyGrowthDeriv2 (fun x : Fin m → ℝ ↦ fderiv ℝ g x (Pi.single j 1)) :=
  (hasMvPolyGrowthDeriv2_iff _).mpr
    ⟨(hg.contDiff.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const,
     hg.hasMvPolyGrowthDeriv2.hasMvPolyGrowthDeriv_partial j, hg.third_partial j⟩

/-- Any `C^3` function with uniformly bounded value and derivatives up to order `3` satisfies
`HasMvPolyGrowthDeriv3`. -/
theorem hasMvPolyGrowthDeriv3_of_bounded_derivs {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hC3 : ContDiff ℝ 3 g) {B₀ B₁ B₂ B₃ : ℝ}
    (hB₀ : ∀ x, |g x| ≤ B₀) (hB₁ : ∀ j x, |fderiv ℝ g x (Pi.single j 1)| ≤ B₁)
    (hB₂ : ∀ j k x,
      |fderiv ℝ (fun y ↦ fderiv ℝ g y (Pi.single j 1)) x (Pi.single k 1)| ≤ B₂)
    (hB₃ : ∀ j k l x,
      |fderiv ℝ (fun y ↦ fderiv ℝ (fun u ↦ fderiv ℝ g u (Pi.single j 1)) y (Pi.single k 1))
        x (Pi.single l 1)| ≤ B₃) :
    HasMvPolyGrowthDeriv3 g :=
  ⟨hC3, hasMvPolyGrowthDeriv2_of_bounded_derivs (hC3.of_le (by norm_num)) hB₀ hB₁ hB₂,
   fun j k l ↦ hasMvPolyGrowth_of_bdd (hB₃ j k l)⟩

/-- Every multivariate polynomial satisfies `HasMvPolyGrowthDeriv3`. -/
theorem hasMvPolyGrowthDeriv3_mvPolynomial {m : ℕ} (P : MvPolynomial (Fin m) ℝ) :
    HasMvPolyGrowthDeriv3 (fun x : Fin m → ℝ ↦ MvPolynomial.eval x P) := by
  refine ⟨(contDiff_eval_mvPolynomial_top P).of_le le_top, hasMvPolyGrowthDeriv2_mvPolynomial P,
    fun j k l ↦ ?_⟩
  have h1 : (fun u : Fin m → ℝ ↦ fderiv ℝ (fun z ↦ MvPolynomial.eval z P) u (Pi.single j 1)) =
      fun u ↦ MvPolynomial.eval u (MvPolynomial.pderiv j P) :=
    funext fun u ↦ fderiv_eval_mvPolynomial_single' P u j
  have h2 : (fun y : Fin m → ℝ ↦ fderiv ℝ (fun u ↦
      fderiv ℝ (fun z ↦ MvPolynomial.eval z P) u (Pi.single j 1)) y (Pi.single k 1)) =
      fun y ↦ MvPolynomial.eval y (MvPolynomial.pderiv k (MvPolynomial.pderiv j P)) := by
    ext y; rw [h1]; exact fderiv_eval_mvPolynomial_single' (MvPolynomial.pderiv j P) y k
  have h3 : (fun x : Fin m → ℝ ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun u ↦
      fderiv ℝ (fun z ↦ MvPolynomial.eval z P) u (Pi.single j 1)) y (Pi.single k 1)) x
        (Pi.single l 1)) =
      fun x ↦ MvPolynomial.eval x
        (MvPolynomial.pderiv l (MvPolynomial.pderiv k (MvPolynomial.pderiv j P))) := by
    ext x; rw [h2]
    exact fderiv_eval_mvPolynomial_single' (MvPolynomial.pderiv k (MvPolynomial.pderiv j P)) x l
  rw [h3]; exact hasMvPolyGrowth_mvPolynomial _

/-- Third partial derivatives commute with multivariate Gaussian convolution for
`HasMvPolyGrowthDeriv3 g`. -/
theorem third_partial_mvGaussianConv {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : HasMvPolyGrowthDeriv3 g) (y : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ)
    (j k l : Fin m) :
    fderiv ℝ (fun y' : Fin m → ℝ ↦
      fderiv ℝ (fun u : Fin m → ℝ ↦
        fderiv ℝ (fun w : Fin m → ℝ ↦ mvGaussianConv g w Λ) u (Pi.single j 1)) y'
          (Pi.single k 1)) y (Pi.single l 1) =
      mvGaussianConv (fun z ↦
        fderiv ℝ (fun y' ↦ fderiv ℝ (fun u ↦ fderiv ℝ g u (Pi.single j 1)) y' (Pi.single k 1))
          z (Pi.single l 1)) y Λ := by
  rw [show (fun y' : Fin m → ℝ ↦
      fderiv ℝ (fun u : Fin m → ℝ ↦
        fderiv ℝ (fun w : Fin m → ℝ ↦ mvGaussianConv g w Λ) u (Pi.single j 1)) y'
          (Pi.single k 1)) =
      fun y' ↦ mvGaussianConv (fun z ↦
        fderiv ℝ (fun u ↦ fderiv ℝ g u (Pi.single j 1)) z (Pi.single k 1)) y' Λ from
    funext fun y' ↦ second_partial_mvGaussianConv hg.hasMvPolyGrowthDeriv2 y' Λ j k]
  exact partial_mvGaussianConv
    ((hg.hasMvPolyGrowthDeriv2_partial j).hasMvPolyGrowthDeriv_partial k) y Λ l

/-- If `g` satisfies `HasMvPolyGrowthDeriv3 g`, then `y ↦ mvGaussianConv g y Λ` is `C^3`
for every (possibly singular) covariance factor `Λ`. -/
theorem contDiff_mvGaussianConv_three {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : HasMvPolyGrowthDeriv3 g) (Λ : Matrix (Fin m) (Fin m) ℝ) :
    ContDiff ℝ 3 (fun y' : Fin m → ℝ ↦ mvGaussianConv g y' Λ) := by
  rw [show (3 : WithTop ℕ∞) = (2 : ℕ) + 1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨fun y' ↦ (hasFDerivAt_mvGaussianConv hg.hasMvPolyGrowthDeriv y' Λ).differentiableAt,
    by simp, ?_⟩
  have hfderiv_eq : fderiv ℝ (fun y' : Fin m → ℝ ↦ mvGaussianConv g y' Λ) =
      fun y' ↦ ∑ j : Fin m,
        (mvGaussianConv (fun z ↦ fderiv ℝ g z (Pi.single j 1)) y' Λ) •
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ ↦ ℝ) j) := by
    ext y' v; rw [fderiv_apply_eq_sum_single']
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul,
      partial_mvGaussianConv hg.hasMvPolyGrowthDeriv y' Λ]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hfderiv_eq]
  refine ContDiff.sum (𝕜 := ℝ) (E := Fin m → ℝ) (F := (Fin m → ℝ) →L[ℝ] ℝ) fun j _ ↦ ?_
  exact (contDiff_mvGaussianConv_two (hg.hasMvPolyGrowthDeriv2_partial j) Λ).smul contDiff_const

end ThirdOrderRegularity

/-! ### 2. Lebesgue Change of Variables and $C^\infty$ Regularity under Invertible `Λ` -/

section NondegenerateSmoothing

/-- Smooth multivariate Gaussian kernel `|det Λ|⁻¹ (2π)^{-m/2} exp (-‖Λ⁻¹ (z - y)‖₂² / 2)` for
invertible `Λ` (`hΛ : IsUnit Λ.det`). -/
def mvGaussianKernel {m : ℕ} (Λ : Matrix (Fin m) (Fin m) ℝ) (hΛ : IsUnit Λ.det)
    (y z : Fin m → ℝ) : ℝ :=
  |((hΛ.unit⁻¹ : ℝˣ) : ℝ)| * (2 * Real.pi) ^ (-(m : ℝ) / 2) *
    Real.exp (-(∑ i : Fin m, (((Matrix.nonsingInvUnit Λ hΛ)⁻¹ :
      (Matrix (Fin m) (Fin m) ℝ)ˣ).val *ᵥ (z - y)) i ^ 2) / 2)

theorem mvGaussianKernel_def {m : ℕ} (Λ : Matrix (Fin m) (Fin m) ℝ) (hΛ : IsUnit Λ.det)
    (y z : Fin m → ℝ) :
    mvGaussianKernel Λ hΛ y z =
      |((hΛ.unit⁻¹ : ℝˣ) : ℝ)| * (2 * Real.pi) ^ (-(m : ℝ) / 2) *
        Real.exp (-(∑ i : Fin m, (((Matrix.nonsingInvUnit Λ hΛ)⁻¹ :
          (Matrix (Fin m) (Fin m) ℝ)ˣ).val *ᵥ (z - y)) i ^ 2) / 2) := by
  unfold mvGaussianKernel; rfl

@[simp, grind =]
theorem mvGaussianKernel_apply {m : ℕ} (Λ : Matrix (Fin m) (Fin m) ℝ) (hΛ : IsUnit Λ.det)
    (y z : Fin m → ℝ) :
    mvGaussianKernel Λ hΛ y z =
      |Λ.det|⁻¹ * (2 * Real.pi) ^ (-(m : ℝ) / 2) *
        Real.exp (-(∑ i : Fin m, (Λ⁻¹ *ᵥ (z - y)) i ^ 2) / 2) := by
  unfold mvGaussianKernel
  rw [show ((Matrix.nonsingInvUnit Λ hΛ)⁻¹ : (Matrix (Fin m) (Fin m) ℝ)ˣ).val = Λ⁻¹ from rfl]
  simp

private lemma integrable_exp_neg_quad {m : ℕ} {a : ℝ} (ha : 0 < a) :
    Integrable (fun z : Fin m → ℝ ↦ Real.exp (-a * ∑ i : Fin m, z i ^ 2)) volume := by
  rw [MeasureTheory.volume_pi, show (fun z : Fin m → ℝ ↦ Real.exp (-a * ∑ i : Fin m, z i ^ 2)) =
      fun z ↦ ∏ i : Fin m, Real.exp (-a * z i ^ 2) from
    funext fun z ↦ by rw [Finset.mul_sum, Real.exp_sum]]
  exact MeasureTheory.Integrable.fintype_prod (fun _ : Fin m ↦ integrable_exp_neg_mul_sq ha)

private lemma integrable_norm_rpow_mul_exp_neg_quad {m : ℕ} {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    Integrable (fun z : Fin m → ℝ ↦ ‖z‖ ^ r * Real.exp (-a * ∑ i : Fin m, z i ^ 2)) volume := by
  set n : ℕ := ⌈r⌉₊; have han : r ≤ (n : ℝ) := Nat.le_ceil r
  have hexp : Integrable (fun z : Fin m → ℝ ↦ Real.exp (-a * ∑ i : Fin m, z i ^ 2)) volume :=
    integrable_exp_neg_quad ha
  have hcoord : ∀ j : Fin m,
      Integrable (fun z : Fin m → ℝ ↦ |z j| ^ n * Real.exp (-a * ∑ i : Fin m, z i ^ 2))
        volume := fun j ↦ by
    let f : Fin m → ℝ → ℝ := fun i t ↦
      if i = j then |t| ^ n * Real.exp (-a * t ^ 2) else Real.exp (-a * t ^ 2)
    have hf_int : ∀ i : Fin m, Integrable (f i) volume := fun i ↦ by
      by_cases hij : i = j
      · simp only [f, hij, ↓reduceIte]
        let w : ℝ≥0 := ⟨(2 * a)⁻¹, by positivity⟩
        have hw_ne : w ≠ 0 := by
          intro h0; exact (inv_ne_zero (by positivity : 2 * a ≠ 0)) (congrArg NNReal.toReal h0)
        have hn_int : Integrable (fun t : ℝ ↦ t ^ n * Real.exp (-a * t ^ 2)) volume :=
          (TauCeti.integrable_eval_mul_gaussianEnvelope 0 (Polynomial.X ^ n) hw_ne).congr
            (ae_of_all _ fun t ↦ by
              simp only [Polynomial.eval_pow, Polynomial.eval_X, sub_zero]
              rw [show (w : ℝ) = (2 * a)⁻¹ from rfl]; congr 2; field_simp [ha.ne'])
        exact hn_int.norm.congr (ae_of_all _ fun t ↦ by
          simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])
      · simp only [f, hij, ↓reduceIte]; exact integrable_exp_neg_mul_sq ha
    have hprod_int := MeasureTheory.Integrable.fintype_prod hf_int
    rw [← MeasureTheory.volume_pi] at hprod_int
    refine hprod_int.congr (ae_of_all _ fun z ↦ ?_)
    have hpow : (∏ i : Fin m, f i (z i)) = |z j| ^ n * ∏ i : Fin m, Real.exp (-a * z i ^ 2) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ f i (z i)) (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ (fun i ↦ Real.exp (-a * z i ^ 2)) (Finset.mem_univ j)]
      simp only [f, ↓reduceIte]; rw [mul_assoc]; congr 1
      refine congrArg (Real.exp (-a * z j ^ 2) * ·)
        (Finset.prod_congr rfl fun i hi ↦
          ite_eq_right_iff.mpr fun h ↦ False.elim (Finset.ne_of_mem_erase hi h))
    exact hpow.trans (congrArg (|z j| ^ n * ·) (by rw [← Real.exp_sum, Finset.mul_sum]))
  have hsum : Integrable (fun z : Fin m → ℝ ↦
        2 * Real.exp (-a * ∑ i : Fin m, z i ^ 2) +
          ∑ j : Fin m, |z j| ^ n * Real.exp (-a * ∑ i : Fin m, z i ^ 2)) volume :=
    (hexp.const_mul 2).add (integrable_finsetSum Finset.univ fun j _ ↦ hcoord j)
  refine hsum.mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg z) r)
    (Real.exp_pos _).le)]
  have hzn : ‖z‖ ^ r ≤ 2 + ∑ j : Fin m, |z j| ^ n := by
    calc ‖z‖ ^ r ≤ 1 + ‖z‖ ^ (n : ℝ) := rpow_le_one_add_rpow' (norm_nonneg z) hr han
      _ ≤ 1 + (1 + ∑ j : Fin m, |z j| ^ (n : ℝ)) := by
          gcongr
          by_cases hz1 : ‖z‖ ≤ 1
          · calc ‖z‖ ^ (n : ℝ) ≤ 1 ^ (n : ℝ) :=
                  Real.rpow_le_rpow (norm_nonneg z) hz1 (Nat.cast_nonneg n)
              _ ≤ 1 + ∑ j : Fin m, |z j| ^ (n : ℝ) := by
                  rw [Real.one_rpow]
                  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ by positivity)
          · push Not at hz1
            have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz1; linarith
            have hm_ne : Nonempty (Fin m) := by
              by_contra h0; have : IsEmpty (Fin m) := not_nonempty_iff.mp h0
              exact hz_ne (Subsingleton.elim z 0)
            obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
              (fun j : Fin m ↦ ‖z j‖₊)
            rw [show ‖z‖ = |z j₀| by rw [Pi.norm_def, hj₀, coe_nnNorm, Real.norm_eq_abs]]
            exact (Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (z j)) _)
              (Finset.mem_univ j₀)).trans (le_add_of_nonneg_left zero_le_one)
      _ = 2 + ∑ j : Fin m, |z j| ^ n := by simp_rw [Real.rpow_natCast]; ring
  calc ‖z‖ ^ r * Real.exp (-a * ∑ i : Fin m, z i ^ 2)
      ≤ (2 + ∑ j : Fin m, |z j| ^ n) * Real.exp (-a * ∑ i : Fin m, z i ^ 2) :=
        mul_le_mul_of_nonneg_right hzn (Real.exp_pos _).le
    _ = 2 * Real.exp (-a * ∑ i : Fin m, z i ^ 2) +
          ∑ j : Fin m, |z j| ^ n * Real.exp (-a * ∑ i : Fin m, z i ^ 2) := by
        rw [add_mul, Finset.sum_mul]

private lemma integrable_comp_matrix_mulVec {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsUnit A.det) {f : (Fin m → ℝ) → ℝ} (hf : Integrable f volume) :
    Integrable (fun w : Fin m → ℝ ↦ f (A *ᵥ w)) volume := by
  have hdet : A.det ≠ 0 := isUnit_iff_ne_zero.mp hA
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet
  have hc0 : ENNReal.ofReal |A.det⁻¹| ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    exact not_le.mpr (abs_pos.mpr (inv_ne_zero hdet))
  have hsmul_int : Integrable f (Measure.map (Matrix.toLin' A) volume) := by
    rw [hmap]
    exact (integrable_smul_measure hc0 ENNReal.ofReal_ne_top).mpr hf
  have hmeas : AEStronglyMeasurable f (Measure.map (Matrix.toLin' A) volume) :=
    hsmul_int.aestronglyMeasurable
  have hcomp := (integrable_map_measure hmeas
    (Matrix.toLin' A).continuous_of_finiteDimensional.aemeasurable).mp hsmul_int
  refine hcomp.congr (ae_of_all _ fun w ↦ ?_)
  simp [Matrix.toLin'_apply]

private lemma integrable_poly_mul_invGaussian {m : ℕ} (Λ : Matrix (Fin m) (Fin m) ℝ)
    (hΛ : IsUnit Λ.det) {K : ℝ} (hK : 0 ≤ K) {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r)
    (y : Fin m → ℝ) :
    Integrable (fun z : Fin m → ℝ ↦
      K * (1 + ‖z‖ ^ r) * Real.exp (-a * ∑ i : Fin m, (Λ⁻¹ *ᵥ (z - y)) i ^ 2)) volume := by
  have hdet_inv : Λ⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero (isUnit_iff_ne_zero.mp hΛ)
  set L : ℝ := ∑ i : Fin m, ∑ j : Fin m, |Λ i j|
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (Λ i j)
  set C₀ : ℝ := 1 + (2 : ℝ) ^ r * (‖y‖ ^ r + L ^ r + 1)
  have h0 : Integrable (fun u : Fin m → ℝ ↦
      K * C₀ * (1 + ‖u‖ ^ r) * Real.exp (-a * ∑ i : Fin m, u i ^ 2)) volume :=
    ((integrable_exp_neg_quad ha).const_mul (K * C₀)).add
      ((integrable_norm_rpow_mul_exp_neg_quad ha hr).const_mul (K * C₀))
      |>.congr (ae_of_all _ fun u ↦ by dsimp only [Pi.add_apply]; ring)
  have h1 : Integrable (fun w : Fin m → ℝ ↦
      K * C₀ * (1 + ‖Λ⁻¹ *ᵥ w‖ ^ r) * Real.exp (-a * ∑ i : Fin m, (Λ⁻¹ *ᵥ w) i ^ 2)) volume :=
    integrable_comp_matrix_mulVec (isUnit_iff_ne_zero.mpr hdet_inv) h0
  have h2 : Integrable (fun z : Fin m → ℝ ↦
      K * C₀ * (1 + ‖Λ⁻¹ *ᵥ (z - y)‖ ^ r) * Real.exp (-a * ∑ i : Fin m, (Λ⁻¹ *ᵥ (z - y)) i ^ 2))
      volume :=
    h1.comp_sub_right y
  refine h2.mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  have hnonneg : 0 ≤ K * (1 + ‖z‖ ^ r) * Real.exp (-a * ∑ i : Fin m, (Λ⁻¹ *ᵥ (z - y)) i ^ 2) :=
    mul_nonneg (mul_nonneg hK (by positivity [Real.rpow_nonneg (norm_nonneg z) r]))
      (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  have hz_eq : z = y + Λ *ᵥ (Λ⁻¹ *ᵥ (z - y)) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Λ hΛ, Matrix.one_mulVec, add_sub_cancel]
  have hz_norm : ‖z‖ ≤ ‖y‖ + L * ‖Λ⁻¹ *ᵥ (z - y)‖ := by
    conv_lhs => rw [hz_eq]
    refine (norm_add_le y _).trans ?_
    gcongr
    exact mulVec_norm_le_sum_abs' Λ (Λ⁻¹ *ᵥ (z - y))
  have hr_bd : 1 + ‖z‖ ^ r ≤ C₀ * (1 + ‖Λ⁻¹ *ᵥ (z - y)‖ ^ r) :=
    calc 1 + ‖z‖ ^ r ≤ 1 + (‖y‖ + L * ‖Λ⁻¹ *ᵥ (z - y)‖) ^ r := by gcongr
      _ ≤ C₀ * (1 + ‖Λ⁻¹ *ᵥ (z - y)‖ ^ r) :=
          poly_shift_bound' hr (norm_nonneg y) hL (norm_nonneg _)
  calc K * (1 + ‖z‖ ^ r) * Real.exp (-a * ∑ i : Fin m, (Λ⁻¹ *ᵥ (z - y)) i ^ 2)
      ≤ K * (C₀ * (1 + ‖Λ⁻¹ *ᵥ (z - y)‖ ^ r)) *
          Real.exp (-a * ∑ i : Fin m, (Λ⁻¹ *ᵥ (z - y)) i ^ 2) := by gcongr
    _ = K * C₀ * (1 + ‖Λ⁻¹ *ᵥ (z - y)‖ ^ r) *
          Real.exp (-a * ∑ i : Fin m, (Λ⁻¹ *ᵥ (z - y)) i ^ 2) := by ring

/-- **Lebesgue kernel change of variables**: for any continuous `g` of multivariate polynomial
growth and invertible covariance factor `Λ` (`IsUnit Λ.det`), `mvGaussianConv g y Λ` equals the
Lebesgue integral `∫ z, g z * mvGaussianKernel Λ hΛ y z ∂volume`. -/
theorem mvGaussianConv_eq_integral_gaussianKernel {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hcont : Continuous g) (_hg : HasMvPolyGrowth g) (y : Fin m → ℝ)
    {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : IsUnit Λ.det) :
    mvGaussianConv g y Λ =
      ∫ z : Fin m → ℝ, g z * mvGaussianKernel Λ hΛ y z ∂volume := by
  have hpi_dens := TauCeti.Probability.pi_gaussianReal_eq_withDensity (ι := Fin m)
  rw [mvGaussianConv_apply, hpi_dens]
  have hmeas : Measurable
      fun x : Fin m → ℝ ↦ ENNReal.ofReal (∏ i : Fin m, gaussianPDFReal 0 1 (x i)) :=
    (TauCeti.Probability.measurable_prod_gaussianPDFReal (Fin m)).ennreal_ofReal
  have hlt : ∀ᵐ (x : Fin m → ℝ) ∂(Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)),
      ENNReal.ofReal (∏ i : Fin m, gaussianPDFReal 0 1 (x i)) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hlt, MeasureTheory.volume_pi.symm]
  have htoReal : ∀ ξ : Fin m → ℝ,
      (ENNReal.ofReal (∏ i : Fin m, gaussianPDFReal 0 1 (ξ i))).toReal • g (y + Λ *ᵥ ξ) =
        g (y + Λ *ᵥ ξ) * ((2 * Real.pi) ^ (-(m : ℝ) / 2) *
          Real.exp (-(∑ i : Fin m, ξ i ^ 2) / 2)) := fun ξ ↦ by
    have hnn : 0 ≤ ∏ i : Fin m, gaussianPDFReal 0 1 (ξ i) :=
      (TauCeti.Probability.prod_gaussianPDFReal_pos (Fin m) ξ).le
    rw [ENNReal.toReal_ofReal hnn, smul_eq_mul,
      TauCeti.Probability.prod_gaussianPDFReal_zero_one (Fin m) ξ, Fintype.card_fin, mul_comm]
  simp_rw [htoReal]
  have hdet_ne : Λ.det ≠ 0 := isUnit_iff_ne_zero.mp hΛ
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet_ne
  let F : (Fin m → ℝ) → ℝ := fun w ↦
    g (y + w) * ((2 * Real.pi) ^ (-(m : ℝ) / 2) *
      Real.exp (-(∑ i : Fin m, (Λ⁻¹ *ᵥ w) i ^ 2) / 2))
  have hF_cont : Continuous F := by
    have hsum_cont : Continuous (fun w : Fin m → ℝ ↦ ∑ i : Fin m, (Λ⁻¹ *ᵥ w) i ^ 2) := by
      have hm_lin : Continuous (fun w : Fin m → ℝ ↦ Λ⁻¹ *ᵥ w) :=
        (Matrix.mulVecLin Λ⁻¹).continuous_of_finiteDimensional
      fun_prop
    exact (hcont.comp (continuous_const.add continuous_id)).mul
      (continuous_const.mul (Real.continuous_exp.comp (hsum_cont.neg.div_const 2)))
  have hleft_eq : (fun ξ : Fin m → ℝ ↦
      g (y + Λ *ᵥ ξ) * ((2 * Real.pi) ^ (-(m : ℝ) / 2) *
        Real.exp (-(∑ i : Fin m, ξ i ^ 2) / 2))) =
      fun ξ ↦ F (Matrix.toLin' Λ ξ) := by
    ext ξ; simp only [F, Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Λ hΛ,
      Matrix.one_mulVec]
  simp_rw [hleft_eq]
  rw [← integral_map (Matrix.toLin' Λ).continuous_of_finiteDimensional.aemeasurable
    hF_cont.aestronglyMeasurable, hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
    smul_eq_mul, ← integral_const_mul, ← integral_add_left_eq_self (μ := volume) _ (-y)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [F, mvGaussianKernel_apply, abs_inv]
  rw [show y + (-y + z) = z by abel, show -y + z = z - y by ring]; ring

private lemma uniform_ball_invGaussian_dom {m : ℕ} (Λ : Matrix (Fin m) (Fin m) ℝ)
    (y y' z : Fin m → ℝ) (hy' : y' ∈ Metric.ball y 1) :
    Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin m, (Λ⁻¹ *ᵥ (z - y')) i ^ 2) ≤
      Real.exp (((m : ℝ) * (∑ i : Fin m, ∑ j : Fin m, |Λ⁻¹ i j|) ^ 2) / 2) *
        Real.exp (-(1 / 4 : ℝ) * ∑ i : Fin m, (Λ⁻¹ *ᵥ (z - y)) i ^ 2) := by
  set Linv : ℝ := ∑ i : Fin m, ∑ j : Fin m, |Λ⁻¹ i j|
  have hLinv : 0 ≤ Linv :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (Λ⁻¹ i j)
  rw [Metric.mem_ball, dist_eq_norm] at hy'
  have hdy : ‖y - y'‖ ≤ 1 := by simpa [norm_sub_rev] using hy'.le
  have hdiff : ∀ i : Fin m,
      |(Λ⁻¹ *ᵥ (z - y)) i - (Λ⁻¹ *ᵥ (z - y')) i| ≤ Linv := fun i ↦ by
    have heq : (Λ⁻¹ *ᵥ (z - y)) i - (Λ⁻¹ *ᵥ (z - y')) i = (Λ⁻¹ *ᵥ (y' - y)) i := by
      rw [← Pi.sub_apply, ← Matrix.mulVec_sub, show (z - y) - (z - y') = y' - y by abel]
    rw [heq]
    exact (norm_le_pi_norm (Λ⁻¹ *ᵥ (y' - y)) i).trans
      ((mulVec_norm_le_sum_abs' Λ⁻¹ (y' - y)).trans
        (mul_le_of_le_one_right hLinv (norm_sub_rev y' y ▸ hdy)))
  have hsq : ∀ i : Fin m,
      (Λ⁻¹ *ᵥ (z - y)) i ^ 2 ≤ 2 * (Λ⁻¹ *ᵥ (z - y')) i ^ 2 + 2 * Linv ^ 2 := fun i ↦ by
    set u := (Λ⁻¹ *ᵥ (z - y')) i; set v := (Λ⁻¹ *ᵥ (z - y)) i - (Λ⁻¹ *ᵥ (z - y')) i
    have hv : v ^ 2 ≤ Linv ^ 2 := by
      rw [← sq_abs v]; exact pow_le_pow_left₀ (abs_nonneg v) (hdiff i) 2
    have huv : (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by nlinarith [sq_nonneg (u - v)]
    calc (Λ⁻¹ *ᵥ (z - y)) i ^ 2 = (u + v) ^ 2 := by simp [u, v]
      _ ≤ 2 * u ^ 2 + 2 * v ^ 2 := huv
      _ ≤ 2 * u ^ 2 + 2 * Linv ^ 2 := by linarith
  have hsum_sq :
      ∑ i : Fin m, (Λ⁻¹ *ᵥ (z - y)) i ^ 2 ≤
        2 * (∑ i : Fin m, (Λ⁻¹ *ᵥ (z - y')) i ^ 2) + 2 * ((m : ℝ) * Linv ^ 2) :=
    (Finset.sum_le_sum fun i _ ↦ hsq i).trans_eq (by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul]; ring)
  rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; linarith

private lemma mvGaussianKernel_hasFDerivAt_y {m : ℕ} (Λ : Matrix (Fin m) (Fin m) ℝ)
    (hΛ : IsUnit Λ.det) (y z : Fin m → ℝ) :
    HasFDerivAt (fun u : Fin m → ℝ ↦ mvGaussianKernel Λ hΛ u z)
      (mvGaussianKernel Λ hΛ y z •
        (∑ i : Fin m, (Λ⁻¹ *ᵥ (z - y)) i •
          ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ ↦ ℝ) i).comp
            (Matrix.mulVecLin Λ⁻¹).toContinuousLinearMap))) y := by
  let L_inv : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := (Matrix.mulVecLin Λ⁻¹).toContinuousLinearMap
  let q : (Fin m → ℝ) → ℝ := fun u ↦ -(∑ i : Fin m, (Λ⁻¹ *ᵥ (z - u)) i ^ 2) / 2
  have hq : HasFDerivAt q
      (∑ i : Fin m, (Λ⁻¹ *ᵥ (z - y)) i •
        ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ ↦ ℝ) i).comp L_inv)) y := by
    have hcoord : ∀ i : Fin m,
        HasFDerivAt (fun u : Fin m → ℝ ↦ (Λ⁻¹ *ᵥ (z - u)) i)
          (-((ContinuousLinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ ↦ ℝ) i).comp L_inv))
          y := fun i ↦ by
      have hsub : HasFDerivAt (fun u : Fin m → ℝ ↦ z - u)
          (-(ContinuousLinearMap.id ℝ (Fin m → ℝ))) y := (hasFDerivAt_id y).const_sub z
      have hlin :=
        ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ ↦ ℝ) i).comp
          L_inv).hasFDerivAt (x := z - y)
      refine (hlin.comp y hsub).congr_fderiv ?_; ext v; simp [L_inv]
    have hsq : ∀ i : Fin m,
        HasFDerivAt (fun u : Fin m → ℝ ↦ (Λ⁻¹ *ᵥ (z - u)) i ^ 2)
          (-(2 * (Λ⁻¹ *ᵥ (z - y)) i) •
            ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ ↦ ℝ) i).comp L_inv))
          y := fun i ↦ by
      refine ((hcoord i).pow 2).congr_fderiv ?_; ext v
      simp only [smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, neg_mul]; ring
    have hdiv0 :=
      ((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hsq i).neg).const_mul (1 / 2 : ℝ)
    refine (hdiv0.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_fderiv ?_
    · dsimp only [q]; simp [Pi.neg_apply]; ring
    · ext v
      simp only [smul_apply, neg_apply, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, neg_mul]
      rw [Finset.sum_neg_distrib, neg_neg, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [mvGaussianKernel_apply]
  refine ((hq.exp).const_mul (|Λ.det|⁻¹ * (2 * Real.pi) ^ (-(m : ℝ) / 2))).congr_fderiv ?_
  ext v
  simp only [q, smul_apply, smul_eq_mul, FunLike.coe_sum,
    Finset.sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, L_inv]
  ring

private lemma mvPolynomial_comp_inv_hasFDerivAt {m : ℕ} (Λ : Matrix (Fin m) (Fin m) ℝ)
    (P : MvPolynomial (Fin m) ℝ) (y z : Fin m → ℝ) :
    HasFDerivAt (fun u : Fin m → ℝ ↦ MvPolynomial.eval (Λ⁻¹ *ᵥ (z - u)) P)
      (-∑ i : Fin m, MvPolynomial.eval (Λ⁻¹ *ᵥ (z - y)) (MvPolynomial.pderiv i P) •
        ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ ↦ ℝ) i).comp
          (Matrix.mulVecLin Λ⁻¹).toContinuousLinearMap)) y := by
  let L_inv : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := (Matrix.mulVecLin Λ⁻¹).toContinuousLinearMap
  have hP_diff : HasFDerivAt (fun w : Fin m → ℝ ↦ MvPolynomial.eval w P)
      (fderiv ℝ (fun w : Fin m → ℝ ↦ MvPolynomial.eval w P) (Λ⁻¹ *ᵥ (z - y))) (Λ⁻¹ *ᵥ (z - y)) :=
    ((contDiff_eval_mvPolynomial_top P).differentiable (by decide) (Λ⁻¹ *ᵥ (z - y))).hasFDerivAt
  have hsub : HasFDerivAt (fun u : Fin m → ℝ ↦ L_inv (z - u)) (-L_inv) y := by
    have h1 : HasFDerivAt (fun u : Fin m → ℝ ↦ z - u) (-(ContinuousLinearMap.id ℝ (Fin m → ℝ))) y :=
      (hasFDerivAt_id y).const_sub z
    simpa [ContinuousLinearMap.comp_neg] using L_inv.hasFDerivAt.comp y h1
  refine ((hP_diff.comp y hsub).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
  ext v
  rw [ContinuousLinearMap.comp_apply, neg_apply, map_neg, fderiv_apply_eq_sum_single']
  simp only [neg_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    fderiv_eval_mvPolynomial_single', L_inv]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)

private lemma poly_inv_kernel_val_bound {m : ℕ} (Λ : Matrix (Fin m) (Fin m) ℝ)
    (P : MvPolynomial (Fin m) ℝ) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
      ∀ (y' z : Fin m → ℝ),
        |MvPolynomial.eval (Λ⁻¹ *ᵥ (z - y')) P| ≤ C * (1 + ‖z‖ ^ N + ‖y'‖ ^ N) := by
  obtain ⟨C0, hC0, q0, hqg0, hbd0⟩ := (hasMvPolyGrowth_iff _).mp (hasMvPolyGrowth_mvPolynomial P)
  set N : ℕ := ⌈q0⌉₊
  set M0 : ℝ := ∑ a : Fin m, ∑ b : Fin m, |Λ⁻¹ a b|
  have hM0 : 0 ≤ M0 := Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg _
  set K0 : ℝ := 1 + (2 : ℝ) ^ (N : ℝ) * (M0 ^ (N : ℝ) + 2)
  refine ⟨2 * C0 * K0 * (2 : ℝ) ^ (N : ℝ), N, by positivity, fun y' z ↦ ?_⟩
  have h1 : |MvPolynomial.eval (Λ⁻¹ *ᵥ (z - y')) P| ≤
      2 * C0 * (1 + ‖Λ⁻¹ *ᵥ (z - y')‖ ^ (N : ℝ)) :=
    HasMvPolyGrowth.mono_exponent hC0 hqg0 (Nat.le_ceil q0) hbd0 (Λ⁻¹ *ᵥ (z - y'))
  have h2 : ‖Λ⁻¹ *ᵥ (z - y')‖ ≤ M0 * (‖z‖ + ‖y'‖) :=
    (mulVec_norm_le_sum_abs' Λ⁻¹ (z - y')).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le z y') hM0)
  have h3 : 1 + ‖Λ⁻¹ *ᵥ (z - y')‖ ^ (N : ℝ) ≤ K0 * (1 + (‖z‖ + ‖y'‖) ^ (N : ℝ)) := by
    have h4 : 1 + ‖Λ⁻¹ *ᵥ (z - y')‖ ^ (N : ℝ) ≤ 1 + (M0 * (‖z‖ + ‖y'‖)) ^ (N : ℝ) := by gcongr
    have hs := poly_shift_bound' (q := (N : ℝ)) (R := 0) (L := M0) (t := ‖z‖ + ‖y'‖)
      (Nat.cast_nonneg N) le_rfl hM0 (by positivity)
    rw [zero_add] at hs
    have h0N : (0 : ℝ) ^ (N : ℝ) ≤ 1 := by
      rw [Real.rpow_natCast]; exact pow_le_one₀ le_rfl zero_le_one
    have hk : 1 + (2 : ℝ) ^ (N : ℝ) * ((0 : ℝ) ^ (N : ℝ) + M0 ^ (N : ℝ) + 1) ≤ K0 := by
      dsimp only [K0]; nlinarith [Real.rpow_nonneg zero_le_two (N : ℝ)]
    exact h4.trans (hs.trans (mul_le_mul_of_nonneg_right hk (by positivity)))
  have h4 : 1 + (‖z‖ + ‖y'‖) ^ (N : ℝ) ≤
      (2 : ℝ) ^ (N : ℝ) * (1 + ‖z‖ ^ (N : ℝ) + ‖y'‖ ^ (N : ℝ)) := by
    have h2N : (1 : ℝ) ≤ (2 : ℝ) ^ (N : ℝ) :=
      Real.one_le_rpow (by norm_num) (Nat.cast_nonneg N)
    have ha : (‖z‖ + ‖y'‖) ^ (N : ℝ) ≤ (2 : ℝ) ^ (N : ℝ) * (‖z‖ ^ (N : ℝ) + ‖y'‖ ^ (N : ℝ)) :=
      add_rpow_le_two_rpow_mul' (norm_nonneg z) (norm_nonneg y') (Nat.cast_nonneg N)
    nlinarith
  have hpow : 1 + ‖Λ⁻¹ *ᵥ (z - y')‖ ^ (N : ℝ) ≤
      K0 * (2 : ℝ) ^ (N : ℝ) * (1 + ‖z‖ ^ N + ‖y'‖ ^ N) := by
    have htmp := h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
    simp only [Real.rpow_natCast] at htmp ⊢; linarith
  exact h1.trans ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by ring))

private lemma poly_inv_kernel_deriv_bound {m : ℕ} (Λ : Matrix (Fin m) (Fin m) ℝ)
    (P : MvPolynomial (Fin m) ℝ) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
      ∀ (y' z : Fin m → ℝ),
        ‖∑ i : Fin m,
          MvPolynomial.eval (Λ⁻¹ *ᵥ (z - y')) (P * MvPolynomial.X i - MvPolynomial.pderiv i P) •
            ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ ↦ ℝ) i).comp
              (Matrix.mulVecLin Λ⁻¹).toContinuousLinearMap)‖ ≤
          C * (1 + ‖z‖ ^ N + ‖y'‖ ^ N) := by
  let Q : Fin m → MvPolynomial (Fin m) ℝ := fun i ↦ P * MvPolynomial.X i - MvPolynomial.pderiv i P
  let L_inv : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := (Matrix.mulVecLin Λ⁻¹).toContinuousLinearMap
  let CLM : Fin m → ((Fin m → ℝ) →L[ℝ] ℝ) := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ ↦ ℝ) i).comp L_inv
  have hterm : ∀ i : Fin m, ∃ (Ci : ℝ) (Ni : ℕ), 0 ≤ Ci ∧ ∀ y' z : Fin m → ℝ,
      |MvPolynomial.eval (Λ⁻¹ *ᵥ (z - y')) (Q i)| * ‖CLM i‖ ≤ Ci * (1 + ‖z‖ ^ Ni + ‖y'‖ ^ Ni) := by
    intro i; obtain ⟨Ci, Ni, hCi, hbd⟩ := poly_inv_kernel_val_bound Λ (Q i)
    refine ⟨Ci * ‖CLM i‖, Ni, mul_nonneg hCi (norm_nonneg _), fun y' z ↦ ?_⟩
    exact ((mul_le_mul_of_nonneg_right (hbd y' z) (norm_nonneg _))).trans_eq (by ring)
  choose Ci Ni hCi hbd using hterm
  set N : ℕ := Finset.univ.sup Ni
  have hmono : ∀ (i : Fin m) (t : ℝ), 0 ≤ t → t ^ Ni i ≤ 1 + t ^ N := fun i t ht ↦ by
    simpa only [Real.rpow_natCast] using rpow_le_one_add_rpow' ht (Nat.cast_nonneg (Ni i))
      (Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ i)))
  refine ⟨3 * ∑ i : Fin m, Ci i, N,
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ hCi i), fun y' z ↦ ?_⟩
  refine ((norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ ↦ by
    rw [norm_smul, Real.norm_eq_abs])).trans ?_
  calc ∑ i : Fin m, |MvPolynomial.eval (Λ⁻¹ *ᵥ (z - y')) (Q i)| * ‖CLM i‖
      ≤ ∑ i : Fin m, Ci i * (1 + ‖z‖ ^ Ni i + ‖y'‖ ^ Ni i) :=
        Finset.sum_le_sum fun i _ ↦ hbd i y' z
    _ ≤ ∑ i : Fin m, Ci i * (3 * (1 + ‖z‖ ^ N + ‖y'‖ ^ N)) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hCi i)
        have hz_le := hmono i ‖z‖ (norm_nonneg z); have hy_le := hmono i ‖y'‖ (norm_nonneg y')
        have hz_nn : 0 ≤ ‖z‖ ^ N := pow_nonneg (norm_nonneg z) N
        have hy_nn : 0 ≤ ‖y'‖ ^ N := pow_nonneg (norm_nonneg y') N
        linarith
    _ = (3 * ∑ i : Fin m, Ci i) * (1 + ‖z‖ ^ N + ‖y'‖ ^ N) := by rw [← Finset.sum_mul]; ring

private lemma growth_prod_bound_ball {a b c R : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (N : ℕ) (hR : c ≤ R) (hc : 0 ≤ c) :
    (1 + a ^ b) * (1 + a ^ N + c ^ N) ≤
      4 * (1 + R ^ N) * (1 + a ^ (b + (N : ℝ))) := by
  have hmul : (1 + a ^ b) * (1 + a ^ (N : ℝ)) ≤ 4 * (1 + a ^ (b + (N : ℝ))) := by
    by_cases ha1 : a ≤ 1
    · have h1 : a ^ b ≤ 1 := Real.rpow_le_one ha ha1 hb
      have h2 : a ^ (N : ℝ) ≤ 1 := Real.rpow_le_one ha ha1 (Nat.cast_nonneg N)
      have h3 : 0 ≤ a ^ (b + (N : ℝ)) := Real.rpow_nonneg ha (b + (N : ℝ))
      have hp : (1 + a ^ b) * (1 + a ^ (N : ℝ)) ≤ 2 * 2 :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      linarith
    · push Not at ha1
      have h1 : a ^ b ≤ a ^ (b + (N : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le ha1.le (le_add_of_nonneg_right (Nat.cast_nonneg N))
      have h2 : a ^ (N : ℝ) ≤ a ^ (b + (N : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le ha1.le (le_add_of_nonneg_left hb)
      have h3 : (1 : ℝ) ≤ a ^ (b + (N : ℝ)) :=
        Real.one_le_rpow ha1.le (add_nonneg hb (Nat.cast_nonneg N))
      have hprod : a ^ b * a ^ (N : ℝ) = a ^ (b + (N : ℝ)) :=
        (Real.rpow_add (lt_trans zero_lt_one ha1) b (N : ℝ)).symm
      nlinarith
  have hcN : c ^ N ≤ R ^ N := pow_le_pow_left₀ hc hR N
  have haN_nn : 0 ≤ a ^ N := pow_nonneg ha N
  have hRN_nn : 0 ≤ R ^ N := pow_nonneg (hc.trans hR) N
  have hsub1 : 1 + a ^ N + c ^ N ≤ (1 + R ^ N) * (1 + a ^ (N : ℝ)) := by
    simp only [Real.rpow_natCast]; nlinarith [mul_nonneg hRN_nn haN_nn]
  calc (1 + a ^ b) * (1 + a ^ N + c ^ N)
      ≤ (1 + a ^ b) * ((1 + R ^ N) * (1 + a ^ (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hsub1 (by positivity [Real.rpow_nonneg ha b])
    _ = (1 + R ^ N) * ((1 + a ^ b) * (1 + a ^ (N : ℝ))) := by ring
    _ ≤ (1 + R ^ N) * (4 * (1 + a ^ (b + (N : ℝ)))) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = 4 * (1 + R ^ N) * (1 + a ^ (b + (N : ℝ))) := by ring

private lemma integrable_poly_mul_mvGaussianKernel {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hcont : Continuous g) (hg : HasMvPolyGrowth g) (Λ : Matrix (Fin m) (Fin m) ℝ)
    (hΛ : IsUnit Λ.det) (P : MvPolynomial (Fin m) ℝ) (u : Fin m → ℝ) :
    Integrable (fun z : Fin m → ℝ ↦
      g z * MvPolynomial.eval (Λ⁻¹ *ᵥ (z - u)) P * mvGaussianKernel Λ hΛ u z) volume := by
  let L_inv : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := (Matrix.mulVecLin Λ⁻¹).toContinuousLinearMap
  obtain ⟨Cg, hCg, qg, hqg, hbdg⟩ := (hasMvPolyGrowth_iff _).mp hg
  obtain ⟨Cp, Np, hCp, hbdp⟩ := poly_inv_kernel_val_bound Λ P
  set q0 : ℝ := qg + (Np : ℝ); set K0 : ℝ := 1 + ‖u‖ ^ Np
  set c_ker : ℝ := |Λ.det|⁻¹ * (2 * Real.pi) ^ (-(m : ℝ) / 2)
  have hdom0 : Integrable (fun z : Fin m → ℝ ↦
      (4 * Cg * Cp * K0 * c_ker) * (1 + ‖z‖ ^ q0) *
        Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin m, (Λ⁻¹ *ᵥ (z - u)) j ^ 2)) volume :=
    integrable_poly_mul_invGaussian Λ hΛ (by positivity) (by norm_num)
      (add_nonneg hqg (by positivity)) u
  have hc_ker : Continuous (fun z : Fin m → ℝ ↦ mvGaussianKernel Λ hΛ u z) := by
    have hcL : Continuous (fun z : Fin m → ℝ ↦ ∑ j : Fin m, (Λ⁻¹ *ᵥ (z - u)) j ^ 2) := by fun_prop
    simp_rw [mvGaussianKernel_apply]
    exact continuous_const.mul (Real.continuous_exp.comp (hcL.neg.div_const 2))
  have hc_p : Continuous (fun z : Fin m → ℝ ↦ MvPolynomial.eval (Λ⁻¹ *ᵥ (z - u)) P) :=
    (contDiff_eval_mvPolynomial_top P).continuous.comp
      (L_inv.continuous.comp (continuous_id.sub continuous_const))
  refine hdom0.mono' (((hcont.mul hc_p).mul hc_ker).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
  have hprod_le := growth_prod_bound_ball (norm_nonneg z) hqg Np le_rfl (norm_nonneg u)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  calc |g z| * |MvPolynomial.eval (Λ⁻¹ *ᵥ (z - u)) P| * |mvGaussianKernel Λ hΛ u z|
      ≤ (Cg * (1 + ‖z‖ ^ qg)) * (Cp * (1 + ‖z‖ ^ Np + ‖u‖ ^ Np)) *
          (c_ker * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin m, (Λ⁻¹ *ᵥ (z - u)) j ^ 2)) := by
        gcongr
        · exact hbdg z
        · exact hbdp u z
        · rw [mvGaussianKernel_apply, abs_of_nonneg (by positivity),
            show -(∑ i : Fin m, (Λ⁻¹ *ᵥ (z - u)) i ^ 2) / 2 =
              -(1 / 2 : ℝ) * ∑ j : Fin m, (Λ⁻¹ *ᵥ (z - u)) j ^ 2 from by ring]
    _ ≤ (Cg * Cp) * (4 * K0 * (1 + ‖z‖ ^ q0)) *
          (c_ker * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin m, (Λ⁻¹ *ᵥ (z - u)) j ^ 2)) := by
        have ha : (Cg * (1 + ‖z‖ ^ qg)) * (Cp * (1 + ‖z‖ ^ Np + ‖u‖ ^ Np)) ≤
            (Cg * Cp) * (4 * K0 * (1 + ‖z‖ ^ q0)) := by
          have hb := mul_le_mul_of_nonneg_left hprod_le (mul_nonneg hCg.le hCp); linarith
        exact mul_le_mul_of_nonneg_right ha (by positivity)
    _ = (4 * Cg * Cp * K0 * c_ker) * (1 + ‖z‖ ^ q0) *
          Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin m, (Λ⁻¹ *ᵥ (z - u)) j ^ 2) := by ring

private lemma hasFDerivAt_poly_mul_mvGaussianKernel {m : ℕ}
    {g : (Fin m → ℝ) → ℝ} (hcont : Continuous g) (hg : HasMvPolyGrowth g)
    (Λ : Matrix (Fin m) (Fin m) ℝ) (hΛ : IsUnit Λ.det)
    (P : MvPolynomial (Fin m) ℝ) (y : Fin m → ℝ) :
    HasFDerivAt
      (fun u : Fin m → ℝ ↦
        ∫ z : Fin m → ℝ,
          g z * MvPolynomial.eval (Λ⁻¹ *ᵥ (z - u)) P * mvGaussianKernel Λ hΛ u z ∂volume)
      (∫ z : Fin m → ℝ,
        (g z * mvGaussianKernel Λ hΛ y z) •
          (∑ i : Fin m,
            MvPolynomial.eval (Λ⁻¹ *ᵥ (z - y)) (P * MvPolynomial.X i - MvPolynomial.pderiv i P) •
              ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ ↦ ℝ) i).comp
                (Matrix.mulVecLin Λ⁻¹).toContinuousLinearMap)) ∂volume) y := by
  let L_inv : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := (Matrix.mulVecLin Λ⁻¹).toContinuousLinearMap
  let CLM : Fin m → ((Fin m → ℝ) →L[ℝ] ℝ) := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ ↦ ℝ) i).comp L_inv
  let Q : Fin m → MvPolynomial (Fin m) ℝ := fun i ↦ P * MvPolynomial.X i - MvPolynomial.pderiv i P
  let F : (Fin m → ℝ) → (Fin m → ℝ) → ℝ := fun u z ↦
    g z * MvPolynomial.eval (Λ⁻¹ *ᵥ (z - u)) P * mvGaussianKernel Λ hΛ u z
  let F' : (Fin m → ℝ) → (Fin m → ℝ) → ((Fin m → ℝ) →L[ℝ] ℝ) := fun u z ↦
    (g z * mvGaussianKernel Λ hΛ u z) •
      (∑ i : Fin m, MvPolynomial.eval (Λ⁻¹ *ᵥ (z - u)) (Q i) • CLM i)
  obtain ⟨Cg, hCg, qg, hqg, hbdg⟩ := (hasMvPolyGrowth_iff _).mp hg
  obtain ⟨Cd, Nd, hCd, hbd_deriv⟩ := poly_inv_kernel_deriv_bound Λ P
  set qtot : ℝ := qg + (Nd : ℝ)
  have hqtot : 0 ≤ qtot := add_nonneg hqg (Nat.cast_nonneg Nd)
  set c_ker : ℝ := |Λ.det|⁻¹ * (2 * Real.pi) ^ (-(m : ℝ) / 2)
  set B : ℝ := (m : ℝ) * (∑ i : Fin m, ∑ j : Fin m, |Λ⁻¹ i j|) ^ 2
  set Ky : ℝ := 1 + (‖y‖ + 1) ^ Nd
  set Cbound : ℝ := 4 * Cg * Cd * Ky * c_ker * Real.exp (B / 2)
  let bound : (Fin m → ℝ) → ℝ := fun z ↦
    Cbound * (1 + ‖z‖ ^ qtot) * Real.exp (-(1 / 4 : ℝ) * ∑ i : Fin m, (Λ⁻¹ *ᵥ (z - y)) i ^ 2)
  have hbound_int : Integrable bound volume :=
    integrable_poly_mul_invGaussian Λ hΛ (by positivity) (by norm_num) hqtot y
  have hF_meas : ∀ u : Fin m → ℝ, AEStronglyMeasurable (F u) volume := fun u ↦ by
    have hc1 : Continuous (fun z : Fin m → ℝ ↦ MvPolynomial.eval (Λ⁻¹ *ᵥ (z - u)) P) :=
      (contDiff_eval_mvPolynomial_top P).continuous.comp
        (L_inv.continuous.comp (continuous_id.sub continuous_const))
    have hc2 : Continuous (fun z : Fin m → ℝ ↦ mvGaussianKernel Λ hΛ u z) := by
      have hcL : Continuous (fun z : Fin m → ℝ ↦ ∑ i : Fin m, (Λ⁻¹ *ᵥ (z - u)) i ^ 2) := by
        fun_prop
      simp_rw [mvGaussianKernel_apply]
      exact continuous_const.mul (Real.continuous_exp.comp (hcL.neg.div_const 2))
    exact ((hcont.mul hc1).mul hc2).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' y) volume := by
    have hc1 : Continuous (fun z : Fin m → ℝ ↦ g z * mvGaussianKernel Λ hΛ y z) := by
      have hcL : Continuous (fun z : Fin m → ℝ ↦ ∑ i : Fin m, (Λ⁻¹ *ᵥ (z - y)) i ^ 2) := by
        fun_prop
      simp_rw [mvGaussianKernel_apply]
      exact hcont.mul (continuous_const.mul (Real.continuous_exp.comp (hcL.neg.div_const 2)))
    have hc2 : Continuous (fun z : Fin m → ℝ ↦
        ∑ i : Fin m, MvPolynomial.eval (Λ⁻¹ *ᵥ (z - y)) (Q i) • CLM i) :=
      continuous_finsetSum Finset.univ fun i _ ↦
        ((contDiff_eval_mvPolynomial_top (Q i)).continuous.comp
          (L_inv.continuous.comp (continuous_id.sub continuous_const))).smul continuous_const
    exact (hc1.smul hc2).aestronglyMeasurable
  have hF_int : Integrable (F y) volume := integrable_poly_mul_mvGaussianKernel hcont hg Λ hΛ P y
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds y zero_lt_one) (Eventually.of_forall hF_meas) hF_int hF'_meas ?_
    hbound_int ?_
  · refine ae_of_all _ fun z u hu ↦ ?_
    have hu_norm : ‖u‖ ≤ ‖y‖ + 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hu; linarith [norm_sub_norm_le u y]
    have hprod_le := growth_prod_bound_ball (norm_nonneg z) hqg Nd hu_norm (norm_nonneg u)
    have hdom_exp := uniform_ball_invGaussian_dom Λ y u z hu
    have hker_le : |mvGaussianKernel Λ hΛ u z| ≤
        c_ker * Real.exp (B / 2) *
          Real.exp (-(1 / 4 : ℝ) * ∑ i : Fin m, (Λ⁻¹ *ᵥ (z - y)) i ^ 2) := by
      rw [mvGaussianKernel_apply, abs_of_nonneg (by positivity),
        show -(∑ i : Fin m, (Λ⁻¹ *ᵥ (z - u)) i ^ 2) / 2 =
          -(1 / 2 : ℝ) * ∑ i : Fin m, (Λ⁻¹ *ᵥ (z - u)) i ^ 2 from by ring]
      exact (mul_le_mul_of_nonneg_left hdom_exp (by positivity)).trans_eq (by ring)
    calc ‖F' u z‖
        = |g z| * |mvGaussianKernel Λ hΛ u z| *
            ‖∑ i : Fin m, MvPolynomial.eval (Λ⁻¹ *ᵥ (z - u)) (Q i) • CLM i‖ := by
          dsimp only [F']; rw [norm_smul, Real.norm_eq_abs, abs_mul]
      _ ≤ (Cg * (1 + ‖z‖ ^ qg)) *
            (c_ker * Real.exp (B / 2) *
              Real.exp (-(1 / 4 : ℝ) * ∑ i : Fin m, (Λ⁻¹ *ᵥ (z - y)) i ^ 2)) *
            (Cd * (1 + ‖z‖ ^ Nd + ‖u‖ ^ Nd)) := by
          gcongr; exacts [hbdg z, hbd_deriv u z]
      _ ≤ (Cg * Cd) * (4 * Ky * (1 + ‖z‖ ^ qtot)) *
            (c_ker * Real.exp (B / 2) *
              Real.exp (-(1 / 4 : ℝ) * ∑ i : Fin m, (Λ⁻¹ *ᵥ (z - y)) i ^ 2)) := by
          have ha : (Cg * (1 + ‖z‖ ^ qg)) * (Cd * (1 + ‖z‖ ^ Nd + ‖u‖ ^ Nd)) ≤
              (Cg * Cd) * (4 * Ky * (1 + ‖z‖ ^ qtot)) := by
            have hb := mul_le_mul_of_nonneg_left hprod_le (mul_nonneg hCg.le hCd); linarith
          have hb := mul_le_mul_of_nonneg_right ha
            (by positivity : 0 ≤ c_ker * Real.exp (B / 2) *
              Real.exp (-(1 / 4 : ℝ) * ∑ i : Fin m, (Λ⁻¹ *ᵥ (z - y)) i ^ 2))
          nlinarith [hb]
      _ = bound z := by dsimp only [bound, Cbound]; ring
  · refine ae_of_all _ fun z u _ ↦ ?_
    have hK_deriv := mvGaussianKernel_hasFDerivAt_y Λ hΛ u z
    have hP_deriv := mvPolynomial_comp_inv_hasFDerivAt Λ P u z
    have htot := (hP_deriv.mul hK_deriv).const_mul (g z)
    have hfun : (fun y_1 ↦ g z * ((fun u ↦ MvPolynomial.eval (Λ⁻¹ *ᵥ (z - u)) P) *
        fun u ↦ mvGaussianKernel Λ hΛ u z) y_1) = fun u ↦ F u z := by
      ext w; dsimp only [F]; simp [mul_assoc]
    rw [hfun] at htot; refine htot.congr_fderiv ?_; ext v
    simp only [F', smul_apply, add_apply, neg_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_eq_mul, Q, CLM, L_inv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      map_sub, map_mul, MvPolynomial.eval_X, Finset.mul_sum,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]
    rw [mul_add, Finset.mul_sum, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma differentiableAt_poly_mul_mvGaussianKernel {m : ℕ}
    {g : (Fin m → ℝ) → ℝ} (hcont : Continuous g) (hg : HasMvPolyGrowth g)
    (Λ : Matrix (Fin m) (Fin m) ℝ) (hΛ : IsUnit Λ.det)
    (P : MvPolynomial (Fin m) ℝ) (y : Fin m → ℝ) :
    DifferentiableAt ℝ
      (fun u : Fin m → ℝ ↦
        ∫ z : Fin m → ℝ,
          g z * MvPolynomial.eval (Λ⁻¹ *ᵥ (z - u)) P * mvGaussianKernel Λ hΛ u z ∂volume) y :=
  (hasFDerivAt_poly_mul_mvGaussianKernel hcont hg Λ hΛ P y).differentiableAt

private lemma fderiv_poly_mul_mvGaussianKernel_eq {m : ℕ}
    {g : (Fin m → ℝ) → ℝ} (hcont : Continuous g) (hg : HasMvPolyGrowth g)
    (Λ : Matrix (Fin m) (Fin m) ℝ) (hΛ : IsUnit Λ.det)
    (P : MvPolynomial (Fin m) ℝ) :
    fderiv ℝ
        (fun u : Fin m → ℝ ↦
          ∫ z : Fin m → ℝ,
            g z * MvPolynomial.eval (Λ⁻¹ *ᵥ (z - u)) P * mvGaussianKernel Λ hΛ u z ∂volume) =
      fun u : Fin m → ℝ ↦
        ∑ i : Fin m,
          (∫ z : Fin m → ℝ,
            g z *
              MvPolynomial.eval (Λ⁻¹ *ᵥ (z - u)) (P * MvPolynomial.X i - MvPolynomial.pderiv i P) *
              mvGaussianKernel Λ hΛ u z ∂volume) •
            ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ ↦ ℝ) i).comp
              (Matrix.mulVecLin Λ⁻¹).toContinuousLinearMap) := by
  let L_inv : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := (Matrix.mulVecLin Λ⁻¹).toContinuousLinearMap
  let CLM : Fin m → ((Fin m → ℝ) →L[ℝ] ℝ) := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ ↦ ℝ) i).comp L_inv
  ext u v; rw [(hasFDerivAt_poly_mul_mvGaussianKernel hcont hg Λ hΛ P u).fderiv]
  have hint_term : ∀ i : Fin m,
      Integrable (fun z : Fin m → ℝ ↦
        (g z * MvPolynomial.eval (Λ⁻¹ *ᵥ (z - u)) (P * MvPolynomial.X i - MvPolynomial.pderiv i P) *
          mvGaussianKernel Λ hΛ u z) • CLM i) volume := fun i ↦
    (integrable_poly_mul_mvGaussianKernel hcont hg Λ hΛ
      (P * MvPolynomial.X i - MvPolynomial.pderiv i P) u).smul_const (CLM i)
  have hdist : (fun z : Fin m → ℝ ↦
      (g z * mvGaussianKernel Λ hΛ u z) •
        (∑ i : Fin m, MvPolynomial.eval (Λ⁻¹ *ᵥ (z - u))
          (P * MvPolynomial.X i - MvPolynomial.pderiv i P) • CLM i)) =
      fun z ↦ ∑ i : Fin m,
        (g z * MvPolynomial.eval (Λ⁻¹ *ᵥ (z - u)) (P * MvPolynomial.X i - MvPolynomial.pderiv i P) *
          mvGaussianKernel Λ hΛ u z) • CLM i := by
    ext z w; simp only [Finset.smul_sum, smul_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdist, integral_finsetSum Finset.univ fun i _ ↦ hint_term i, FunLike.coe_sum,
    Finset.sum_apply, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hint_sc : (∫ z : Fin m → ℝ, (g z * MvPolynomial.eval (Λ⁻¹ *ᵥ (z - u))
        (P * MvPolynomial.X i - MvPolynomial.pderiv i P) *
        mvGaussianKernel Λ hΛ u z) • CLM i ∂volume) =
      (∫ z : Fin m → ℝ, g z * MvPolynomial.eval (Λ⁻¹ *ᵥ (z - u))
        (P * MvPolynomial.X i - MvPolynomial.pderiv i P) *
        mvGaussianKernel Λ hΛ u z ∂volume) • CLM i := integral_smul_const _ (CLM i)
  rw [hint_sc, smul_apply]

private lemma contDiff_poly_mul_mvGaussianKernel_nat {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hcont : Continuous g) (hg : HasMvPolyGrowth g)
    (Λ : Matrix (Fin m) (Fin m) ℝ) (hΛ : IsUnit Λ.det) :
    ∀ (n : ℕ) (P : MvPolynomial (Fin m) ℝ),
      ContDiff ℝ n (fun u : Fin m → ℝ ↦
        ∫ z : Fin m → ℝ,
          g z * MvPolynomial.eval (Λ⁻¹ *ᵥ (z - u)) P * mvGaussianKernel Λ hΛ u z ∂volume) := by
  intro n; induction n with
  | zero =>
    intro P; rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun u ↦
      (hasFDerivAt_poly_mul_mvGaussianKernel hcont hg Λ hΛ P u).continuousAt
  | succ n ih =>
    intro P; rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨differentiableAt_poly_mul_mvGaussianKernel hcont hg Λ hΛ P, by simp, ?_⟩
    rw [fderiv_poly_mul_mvGaussianKernel_eq hcont hg Λ hΛ P]
    exact ContDiff.sum (𝕜 := ℝ) (E := Fin m → ℝ) (F := (Fin m → ℝ) →L[ℝ] ℝ) fun i _ ↦
      (ih (P * MvPolynomial.X i - MvPolynomial.pderiv i P)).smul contDiff_const

private lemma hasMvPolyGrowth_inv_coord {m : ℕ} (Λ : Matrix (Fin m) (Fin m) ℝ)
    (y : Fin m → ℝ) (i : Fin m) :
    HasMvPolyGrowth (fun w : Fin m → ℝ ↦ (Λ⁻¹ *ᵥ (w - y)) i) := by
  have hconst : (fun w : Fin m → ℝ ↦ (Λ⁻¹ *ᵥ (w - y)) i) =
      fun w ↦ ∑ j : Fin m, Λ⁻¹ i j * (w j - y j) := by
    ext w; simp [Matrix.mulVec, dotProduct]
  rw [hconst]
  have hterm : ∀ j : Fin m, HasMvPolyGrowth (fun w : Fin m → ℝ ↦ Λ⁻¹ i j * (w j - y j)) :=
    fun j ↦ ((hasMvPolyGrowth_coord j).sub (hasMvPolyGrowth_const (y j))).const_mul (Λ⁻¹ i j)
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simpa using hasMvPolyGrowth_zero
  | @insert a s ha ih =>
      have hfn : (fun w : Fin m → ℝ ↦ ∑ j ∈ insert a s, Λ⁻¹ i j * (w j - y j)) =
          fun w ↦ Λ⁻¹ i a * (w a - y a) + ∑ j ∈ s, Λ⁻¹ i j * (w j - y j) := by
        ext w; rw [Finset.sum_insert ha]
      rw [hfn]; exact (hterm a).add ih

/-- **$C^\infty$ smoothing under invertible `Λ`**: for *any* continuous `g : (Fin m → ℝ) → ℝ`
with multivariate polynomial growth (`HasMvPolyGrowth g`) and any invertible covariance factor `Λ`
(`IsUnit Λ.det`), `y ↦ mvGaussianConv g y Λ` belongs to `C^∞(ℝ^m)`. -/
theorem contDiff_mvGaussianConv_of_isUnit {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hcont : Continuous g) (hg : HasMvPolyGrowth g)
    {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : IsUnit Λ.det) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin m → ℝ ↦ mvGaussianConv g y Λ) := by
  have heq : (fun y : Fin m → ℝ ↦ mvGaussianConv g y Λ) =
      fun y ↦ ∫ z : Fin m → ℝ,
        g z * MvPolynomial.eval (Λ⁻¹ *ᵥ (z - y)) (1 : MvPolynomial (Fin m) ℝ) *
          mvGaussianKernel Λ hΛ y z ∂volume := by
    ext y; rw [mvGaussianConv_eq_integral_gaussianKernel hcont hg y hΛ]
    simp only [map_one, mul_one]
  rw [heq, contDiff_infty]
  exact fun n ↦ contDiff_poly_mul_mvGaussianKernel_nat hcont hg Λ hΛ n 1

/-- **Fréchet derivative under nondegenerate smoothing** (without differentiability of `g`):
for continuous `g` of polynomial growth and invertible `Λ`, `y ↦ mvGaussianConv g y Λ` is
everywhere Fréchet differentiable with derivative expressed against the Gaussian kernel. -/
theorem hasFDerivAt_mvGaussianConv_of_isUnit {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hcont : Continuous g) (hg : HasMvPolyGrowth g) (y : Fin m → ℝ)
    {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : IsUnit Λ.det) :
    HasFDerivAt (fun u : Fin m → ℝ ↦ mvGaussianConv g u Λ)
      (∑ i : Fin m,
        (∫ ξ : Fin m → ℝ, g (y + Λ *ᵥ ξ) * ξ i ∂γ[m]) •
          ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ ↦ ℝ) i).comp
            (Matrix.mulVecLin Λ⁻¹).toContinuousLinearMap)) y := by
  have heq : (fun u : Fin m → ℝ ↦ mvGaussianConv g u Λ) =
      fun u ↦ ∫ z : Fin m → ℝ,
        g z * MvPolynomial.eval (Λ⁻¹ *ᵥ (z - u)) (1 : MvPolynomial (Fin m) ℝ) *
          mvGaussianKernel Λ hΛ u z ∂volume := by
    ext u; rw [mvGaussianConv_eq_integral_gaussianKernel hcont hg u hΛ]
    simp only [map_one, mul_one]
  have hd : HasFDerivAt
      (fun u : Fin m → ℝ ↦ ∫ z : Fin m → ℝ,
        g z * MvPolynomial.eval (Λ⁻¹ *ᵥ (z - u)) (1 : MvPolynomial (Fin m) ℝ) *
          mvGaussianKernel Λ hΛ u z ∂volume)
      (fderiv ℝ (fun u : Fin m → ℝ ↦ ∫ z : Fin m → ℝ,
        g z * MvPolynomial.eval (Λ⁻¹ *ᵥ (z - u)) (1 : MvPolynomial (Fin m) ℝ) *
          mvGaussianKernel Λ hΛ u z ∂volume) y) y :=
    (hasFDerivAt_poly_mul_mvGaussianKernel hcont hg Λ hΛ 1 y).differentiableAt.hasFDerivAt
  rw [fderiv_poly_mul_mvGaussianKernel_eq hcont hg Λ hΛ 1] at hd
  rw [heq]; refine hd.congr_fderiv (Finset.sum_congr rfl fun i _ ↦ congrArg (· • _) ?_)
  have hpg_lin : HasMvPolyGrowth (fun w : Fin m → ℝ ↦ g w * (Λ⁻¹ *ᵥ (w - y)) i) :=
    hg.mul (hasMvPolyGrowth_inv_coord Λ y i)
  have hcont_lin : Continuous (fun w : Fin m → ℝ ↦ g w * (Λ⁻¹ *ᵥ (w - y)) i) :=
    hcont.mul ((continuous_apply i).comp
      ((Matrix.mulVecLin Λ⁻¹).continuous_of_finiteDimensional.comp
        (continuous_id.sub continuous_const)))
  have hconv := mvGaussianConv_eq_integral_gaussianKernel hcont_lin hpg_lin y hΛ
  have hres : mvGaussianConv (fun w : Fin m → ℝ ↦ g w * (Λ⁻¹ *ᵥ (w - y)) i) y Λ =
      ∫ ξ : Fin m → ℝ, g (y + Λ *ᵥ ξ) * ξ i ∂γ[m] := by
    rw [mvGaussianConv_apply]
    exact integral_congr_ae (ae_of_all _ fun ξ ↦ by
      simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Λ hΛ])
  calc (∫ z : Fin m → ℝ,
          g z * MvPolynomial.eval (Λ⁻¹ *ᵥ (z - y))
            (1 * MvPolynomial.X i - MvPolynomial.pderiv i 1) *
            mvGaussianKernel Λ hΛ y z ∂volume)
      = ∫ z : Fin m → ℝ, (g z * (Λ⁻¹ *ᵥ (z - y)) i) * mvGaussianKernel Λ hΛ y z ∂volume := by
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          have hp1 : MvPolynomial.pderiv i (1 : MvPolynomial (Fin m) ℝ) = 0 := by simp
          simp only [one_mul, MvPolynomial.eval_X, hp1, sub_zero]
    _ = mvGaussianConv (fun w : Fin m → ℝ ↦ g w * (Λ⁻¹ *ᵥ (w - y)) i) y Λ := hconv.symm
    _ = ∫ ξ : Fin m → ℝ, g (y + Λ *ᵥ ξ) * ξ i ∂γ[m] := hres

theorem fderiv_mvGaussianConv_of_isUnit_apply {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hcont : Continuous g) (hg : HasMvPolyGrowth g) (y : Fin m → ℝ)
    {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : IsUnit Λ.det) (v : Fin m → ℝ) :
    fderiv ℝ (fun u : Fin m → ℝ ↦ mvGaussianConv g u Λ) y v =
      ∑ i : Fin m, (∫ ξ : Fin m → ℝ, g (y + Λ *ᵥ ξ) * ξ i ∂γ[m]) * (Λ⁻¹ *ᵥ v) i := by
  rw [(hasFDerivAt_mvGaussianConv_of_isUnit hcont hg y hΛ).fderiv]
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

/-- **Kernel Stein identity for partial derivatives** (for continuous `g` of polynomial growth):
`∂_a (mvGaussianConv g · Λ)(y) = ∑ i, Λ⁻¹ i a * exactFHCoeffB y Λ g i`. -/
theorem partial_mvGaussianConv_of_isUnit {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hcont : Continuous g) (hg : HasMvPolyGrowth g) (y : Fin m → ℝ)
    {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : IsUnit Λ.det) (a : Fin m) :
    fderiv ℝ (fun u : Fin m → ℝ ↦ mvGaussianConv g u Λ) y (Pi.single a 1) =
      ∑ i : Fin m, Λ⁻¹ i a * Quadrature.exactFHCoeffB y Λ g i := by
  rw [fderiv_mvGaussianConv_of_isUnit_apply hcont hg y hΛ (Pi.single a 1)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcol : (Λ⁻¹ *ᵥ Pi.single a 1) i = Λ⁻¹ i a := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hcol, Quadrature.exactFHCoeffB_apply, mul_comm]

/-- **Kernel Stein identity for second partial derivatives** (for continuous `g` of polynomial
growth and invertible `Λ`):
`∂_b ∂_a (mvGaussianConv g · Λ)(y) = ∑ i, ∑ j, Λ⁻¹ i a * Λ⁻¹ j b * exactFHCoeffC y Λ g i j`. -/
theorem second_partial_mvGaussianConv_of_isUnit {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hcont : Continuous g) (hg : HasMvPolyGrowth g) (y : Fin m → ℝ)
    {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : IsUnit Λ.det) (a b : Fin m) :
    fderiv ℝ (fun u : Fin m → ℝ ↦
        fderiv ℝ (fun w : Fin m → ℝ ↦ mvGaussianConv g w Λ) u (Pi.single a 1)) y (Pi.single b 1) =
      ∑ i : Fin m, ∑ j : Fin m, Λ⁻¹ i a * Λ⁻¹ j b * Quadrature.exactFHCoeffC y Λ g i j := by
  have hfn : (fun u : Fin m → ℝ ↦
      fderiv ℝ (fun w : Fin m → ℝ ↦ mvGaussianConv g w Λ) u (Pi.single a 1)) =
      fun u ↦ ∑ i : Fin m, Λ⁻¹ i a *
        ∫ z : Fin m → ℝ, g z * MvPolynomial.eval (Λ⁻¹ *ᵥ (z - u)) (MvPolynomial.X i) *
          mvGaussianKernel Λ hΛ u z ∂volume := by
    ext u; rw [partial_mvGaussianConv_of_isUnit hcont hg u hΛ a]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (Λ⁻¹ i a * ·) ?_
    have hcont_i : Continuous (fun w : Fin m → ℝ ↦ g w * (Λ⁻¹ *ᵥ (w - u)) i) :=
      hcont.mul ((continuous_apply i).comp
        ((Matrix.mulVecLin Λ⁻¹).continuous_of_finiteDimensional.comp
          (continuous_id.sub continuous_const)))
    have hpg_i : HasMvPolyGrowth (fun w : Fin m → ℝ ↦ g w * (Λ⁻¹ *ᵥ (w - u)) i) :=
      hg.mul (hasMvPolyGrowth_inv_coord Λ u i)
    have hconv := mvGaussianConv_eq_integral_gaussianKernel hcont_i hpg_i u hΛ
    have hres : mvGaussianConv (fun w : Fin m → ℝ ↦ g w * (Λ⁻¹ *ᵥ (w - u)) i) u Λ =
        Quadrature.exactFHCoeffB u Λ g i := by
      rw [mvGaussianConv_apply, Quadrature.exactFHCoeffB_apply]
      exact integral_congr_ae (ae_of_all _ fun ξ ↦ by
        simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Λ hΛ])
    rw [← hres, hconv]; exact integral_congr_ae (ae_of_all _ fun z ↦ by simp)
  rw [hfn]
  have hterm_diff : ∀ i : Fin m, DifferentiableAt ℝ
      (fun u : Fin m → ℝ ↦ Λ⁻¹ i a *
        ∫ z : Fin m → ℝ, g z * MvPolynomial.eval (Λ⁻¹ *ᵥ (z - u)) (MvPolynomial.X i) *
          mvGaussianKernel Λ hΛ u z ∂volume) y := fun i ↦
    (differentiableAt_poly_mul_mvGaussianKernel hcont hg Λ hΛ (MvPolynomial.X i) y).const_mul _
  rw [fderiv_fun_sum (fun i _ ↦ hterm_diff i)]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdm := differentiableAt_poly_mul_mvGaussianKernel hcont hg Λ hΛ (MvPolynomial.X i) y
  rw [fderiv_const_mul hdm, smul_apply, smul_eq_mul,
    fderiv_poly_mul_mvGaussianKernel_eq hcont hg Λ hΛ (MvPolynomial.X i)]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcol : (Matrix.mulVecLin Λ⁻¹).toContinuousLinearMap (Pi.single b 1) j = Λ⁻¹ j b := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hpg_ij : HasMvPolyGrowth (fun w : Fin m → ℝ ↦
      g w * ((Λ⁻¹ *ᵥ (w - y)) i * (Λ⁻¹ *ᵥ (w - y)) j - (1 : Matrix (Fin m) (Fin m) ℝ) i j)) :=
    hg.mul (((hasMvPolyGrowth_inv_coord Λ y i).mul (hasMvPolyGrowth_inv_coord Λ y j)).sub
      (hasMvPolyGrowth_const _))
  have hcont_ij : Continuous (fun w : Fin m → ℝ ↦
      g w * ((Λ⁻¹ *ᵥ (w - y)) i * (Λ⁻¹ *ᵥ (w - y)) j - (1 : Matrix (Fin m) (Fin m) ℝ) i j)) :=
    hcont.mul ((((continuous_apply i).comp
      ((Matrix.mulVecLin Λ⁻¹).continuous_of_finiteDimensional.comp
        (continuous_id.sub continuous_const))).mul ((continuous_apply j).comp
      ((Matrix.mulVecLin Λ⁻¹).continuous_of_finiteDimensional.comp
        (continuous_id.sub continuous_const)))).sub continuous_const)
  have hconv := mvGaussianConv_eq_integral_gaussianKernel hcont_ij hpg_ij y hΛ
  have hres : mvGaussianConv (fun w : Fin m → ℝ ↦
      g w * ((Λ⁻¹ *ᵥ (w - y)) i * (Λ⁻¹ *ᵥ (w - y)) j - (1 : Matrix (Fin m) (Fin m) ℝ) i j)) y Λ =
      Quadrature.exactFHCoeffC y Λ g i j := by
    rw [mvGaussianConv_apply, Quadrature.exactFHCoeffC_apply]
    exact integral_congr_ae (ae_of_all _ fun ξ ↦ by
      simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Λ hΛ])
  have hint_eq : (∫ z : Fin m → ℝ, g z * MvPolynomial.eval (Λ⁻¹ *ᵥ (z - y))
        (MvPolynomial.X i * MvPolynomial.X j - MvPolynomial.pderiv j (MvPolynomial.X i)) *
        mvGaussianKernel Λ hΛ y z ∂volume) = Quadrature.exactFHCoeffC y Λ g i j := by
    rw [← hres, hconv]; refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    by_cases hij : i = j
    · subst hij; simp [MvPolynomial.pderiv_X]
    · have hp_ne : MvPolynomial.pderiv j (MvPolynomial.X i : MvPolynomial (Fin m) ℝ) = 0 := by
        simp [MvPolynomial.pderiv_X, hij]
      simp only [map_mul, MvPolynomial.eval_X, hp_ne, sub_zero, Matrix.one_apply_ne hij]
  rw [hcol, hint_eq]; ring

/-- **First-order Stein identity without differentiability of `g`**: if `g` is continuous with
multivariate polynomial growth and `Λ` is invertible (`IsUnit Λ.det`), then
`exactFHCoeffB y Λ g = Λᵀ *ᵥ ∇_y (mvGaussianConv g y Λ)`. -/
theorem exactFHCoeffB_eq_mulVec_grad_of_isUnit {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hcont : Continuous g) (hg : HasMvPolyGrowth g) (y : Fin m → ℝ)
    {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : IsUnit Λ.det) (j : Fin m) :
    Quadrature.exactFHCoeffB y Λ g j =
      ∑ a : Fin m, Λ a j * fderiv ℝ (fun u ↦ mvGaussianConv g u Λ) y (Pi.single a 1) := by
  simp_rw [partial_mvGaussianConv_of_isUnit hcont hg y hΛ, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcol : ∀ i : Fin m, ∑ a : Fin m, Λ a j * Λ⁻¹ i a = (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
    intro i; have hmul : Λ⁻¹ * Λ = 1 := Matrix.nonsing_inv_mul Λ hΛ
    simpa [Matrix.mul_apply, mul_comm] using congr_fun (congr_fun hmul i) j
  have h1 : (∑ i : Fin m, ∑ a : Fin m, Λ a j * (Λ⁻¹ i a * Quadrature.exactFHCoeffB y Λ g i)) =
      ∑ i : Fin m, (∑ a : Fin m, Λ a j * Λ⁻¹ i a) * Quadrature.exactFHCoeffB y Λ g i :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  have h2 : (∑ i : Fin m, (∑ a : Fin m, Λ a j * Λ⁻¹ i a) * Quadrature.exactFHCoeffB y Λ g i) =
      ∑ i : Fin m, (1 : Matrix (Fin m) (Fin m) ℝ) i j * Quadrature.exactFHCoeffB y Λ g i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hcol i]
  exact (h1.trans h2 |>.trans (by simp [Matrix.one_apply, eq_comm])).symm

/-- **Second-order Stein identity without differentiability of `g`**: if `g` is continuous with
multivariate polynomial growth and `Λ` is invertible (`IsUnit Λ.det`), then
`exactFHCoeffC y Λ g = Λᵀ * H_y(mvGaussianConv g y Λ) * Λ`. -/
theorem exactFHCoeffC_eq_transpose_mul_hessian_mul_of_isUnit {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hcont : Continuous g) (hg : HasMvPolyGrowth g) (y : Fin m → ℝ)
    {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : IsUnit Λ.det) (j k : Fin m) :
    Quadrature.exactFHCoeffC y Λ g j k =
      ∑ a : Fin m, ∑ b : Fin m, Λ a j * Λ b k *
        fderiv ℝ (fun u ↦ fderiv ℝ (fun w ↦ mvGaussianConv g w Λ) u (Pi.single a 1)) y
          (Pi.single b 1) := by
  simp_rw [second_partial_mvGaussianConv_of_isUnit hcont hg y hΛ]
  have hcol : ∀ u v : Fin m,
      ∑ w : Fin m, Λ w u * Λ⁻¹ v w = (1 : Matrix (Fin m) (Fin m) ℝ) v u := by
    intro u v; have hmul : Λ⁻¹ * Λ = 1 := Matrix.nonsing_inv_mul Λ hΛ
    simpa [Matrix.mul_apply, mul_comm] using congr_fun (congr_fun hmul v) u
  let F : Fin m → Fin m → Fin m → Fin m → ℝ := fun a b i l ↦
    Λ a j * Λ b k * (Λ⁻¹ i a * Λ⁻¹ l b * Quadrature.exactFHCoeffC y Λ g i l)
  have hswap1 : ∀ a : Fin m, (∑ b : Fin m, ∑ i : Fin m, ∑ l : Fin m, F a b i l) =
      ∑ i : Fin m, ∑ l : Fin m, ∑ b : Fin m, F a b i l := fun a ↦
    Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm)
  have h1 : (∑ a : Fin m, ∑ b : Fin m, Λ a j * Λ b k *
        ∑ i : Fin m, ∑ l : Fin m, Λ⁻¹ i a * Λ⁻¹ l b * Quadrature.exactFHCoeffC y Λ g i l) =
      ∑ i : Fin m, ∑ l : Fin m,
        (∑ a : Fin m, Λ a j * Λ⁻¹ i a) * (∑ b : Fin m, Λ b k * Λ⁻¹ l b) *
          Quadrature.exactFHCoeffC y Λ g i l := by
    calc (∑ a : Fin m, ∑ b : Fin m, Λ a j * Λ b k *
          ∑ i : Fin m, ∑ l : Fin m, Λ⁻¹ i a * Λ⁻¹ l b * Quadrature.exactFHCoeffC y Λ g i l)
        = ∑ a : Fin m, ∑ b : Fin m, ∑ i : Fin m, ∑ l : Fin m, F a b i l := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          simp_rw [Finset.mul_sum]; rfl
      _ = ∑ a : Fin m, ∑ i : Fin m, ∑ l : Fin m, ∑ b : Fin m, F a b i l :=
          Finset.sum_congr rfl fun a _ ↦ hswap1 a
      _ = ∑ i : Fin m, ∑ l : Fin m, ∑ a : Fin m, ∑ b : Fin m, F a b i l :=
          Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm)
      _ = ∑ i : Fin m, ∑ l : Fin m,
            (∑ a : Fin m, Λ a j * Λ⁻¹ i a) * (∑ b : Fin m, Λ b k * Λ⁻¹ l b) *
              Quadrature.exactFHCoeffC y Λ g i l := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          symm; rw [mul_assoc, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ ↦ by dsimp only [F]; ring
  have h2 : (∑ i : Fin m, ∑ l : Fin m,
        (∑ a : Fin m, Λ a j * Λ⁻¹ i a) * (∑ b : Fin m, Λ b k * Λ⁻¹ l b) *
          Quadrature.exactFHCoeffC y Λ g i l) =
      Quadrature.exactFHCoeffC y Λ g j k := by
    have h3 : (∑ i : Fin m, ∑ l : Fin m,
          (∑ a : Fin m, Λ a j * Λ⁻¹ i a) * (∑ b : Fin m, Λ b k * Λ⁻¹ l b) *
            Quadrature.exactFHCoeffC y Λ g i l) =
        ∑ i : Fin m, ∑ l : Fin m,
          (1 : Matrix (Fin m) (Fin m) ℝ) i j * (1 : Matrix (Fin m) (Fin m) ℝ) l k *
            Quadrature.exactFHCoeffC y Λ g i l :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [hcol j i, hcol k l]
    exact h3.trans (by simp [Matrix.one_apply, eq_comm])
  exact (h1.trans h2).symm

/-- **Exact Second-Order Fourier--Hermite vs Taylor Matching Theorem for Nonsmooth Continuous `g`**:
assuming only `Continuous g`, `HasMvPolyGrowth g`, and invertible `Λ` (`IsUnit Λ.det`),
`fhSecondOrderApprox g y Λ hΛ y'` equals `taylorSecondOrderApprox (mvGaussianConv g · Λ) y y'`. -/
theorem fhSecondOrderApprox_eq_taylor_of_isUnit {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hcont : Continuous g) (hg : HasMvPolyGrowth g) (y : Fin m → ℝ)
    {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : IsUnit Λ.det) (y' : Fin m → ℝ) :
    fhSecondOrderApprox g y Λ hΛ y' =
      taylorSecondOrderApprox (fun u ↦ mvGaussianConv g u Λ) y y' := by
  let gbar : (Fin m → ℝ) → ℝ := fun u ↦ mvGaussianConv g u Λ
  let z : Fin m → ℝ := Λ⁻¹ *ᵥ (y' - y)
  have hΛz : ∀ a : Fin m, ∑ j : Fin m, Λ a j * z j = y' a - y a := fun a ↦ by
    have hmul : Λ *ᵥ z = y' - y := by
      dsimp only [z]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Λ hΛ, Matrix.one_mulVec]
    simpa [Matrix.mulVec, dotProduct] using congr_fun hmul a
  have hB : ∑ j : Fin m, Quadrature.exactFHCoeffB y Λ g j * z j =
      ∑ a : Fin m, fderiv ℝ gbar y (Pi.single a 1) * (y' a - y a) := by
    simp_rw [exactFHCoeffB_eq_mulVec_grad_of_isUnit hcont hg y hΛ, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [show ∑ j : Fin m, Λ a j * fderiv ℝ gbar y (Pi.single a 1) * z j =
        fderiv ℝ gbar y (Pi.single a 1) * ∑ j : Fin m, Λ a j * z j from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hΛz a]
  let F : Fin m → Fin m → Fin m → Fin m → ℝ := fun j k a b ↦
    (Λ a j * z j) * fderiv ℝ (fun u ↦ fderiv ℝ gbar u (Pi.single a 1)) y (Pi.single b 1) *
      (Λ b k * z k)
  have hC_term : ∀ j k : Fin m, z j * Quadrature.exactFHCoeffC y Λ g j k * z k =
      ∑ a : Fin m, ∑ b : Fin m, F j k a b := fun j k ↦ by
    rw [exactFHCoeffC_eq_transpose_mul_hessian_mul_of_isUnit hcont hg y hΛ j k,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ ↦ by dsimp only [F]; ring
  have hC_swap : (∑ j : Fin m, ∑ k : Fin m, ∑ a : Fin m, ∑ b : Fin m, F j k a b) =
      ∑ a : Fin m, ∑ b : Fin m, ∑ j : Fin m, ∑ k : Fin m, F j k a b :=
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans <| Finset.sum_comm.trans <|
      Finset.sum_congr rfl fun _ _ ↦
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  have hC : ∑ j : Fin m, ∑ k : Fin m, z j * Quadrature.exactFHCoeffC y Λ g j k * z k =
      ∑ a : Fin m, ∑ b : Fin m,
        (y' a - y a) * fderiv ℝ (fun u ↦ fderiv ℝ gbar u (Pi.single a 1)) y (Pi.single b 1) *
          (y' b - y b) := by
    simp_rw [hC_term]; rw [hC_swap]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    calc ∑ j : Fin m, ∑ k : Fin m, F j k a b
        = (∑ j : Fin m, Λ a j * z j) *
            fderiv ℝ (fun u ↦ fderiv ℝ gbar u (Pi.single a 1)) y (Pi.single b 1) *
            (∑ k : Fin m, Λ b k * z k) := by
          have h1 : ∀ j : Fin m, ∑ k : Fin m, F j k a b = (Λ a j * z j) *
              fderiv ℝ (fun u ↦ fderiv ℝ gbar u (Pi.single a 1)) y (Pi.single b 1) *
              (∑ k : Fin m, Λ b k * z k) := fun j ↦ by dsimp only [F]; rw [← Finset.mul_sum]
          simp_rw [h1, ← Finset.sum_mul]
      _ = (y' a - y a) * fderiv ℝ (fun u ↦ fderiv ℝ gbar u (Pi.single a 1)) y (Pi.single b 1) *
            (y' b - y b) := by rw [hΛz a, hΛz b]
  rw [fhSecondOrderApprox_apply, taylorSecondOrderApprox_apply]
  dsimp only; rw [← mvGaussianConv_eq_exactFHCoeffA, hB, hC]

/-- **Centered Hermite vs Taylor Matching Theorem for Nonsmooth Continuous `g`**: under
`Continuous g`, `HasMvPolyGrowth g`, and `IsUnit Λ.det`, the centered Fourier--Hermite expansion
equals `taylorSecondOrderApprox (mvGaussianConv g · Λ) y y' - (1/2) tr(C_G)`. -/
theorem fhHermiteSecondOrderApprox_eq_taylor_sub_trace_of_isUnit {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hcont : Continuous g) (hg : HasMvPolyGrowth g) (y : Fin m → ℝ)
    {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : IsUnit Λ.det) (y' : Fin m → ℝ) :
    fhHermiteSecondOrderApprox g y Λ hΛ y' =
      taylorSecondOrderApprox (fun u ↦ mvGaussianConv g u Λ) y y' -
        (1 / 2 : ℝ) * Matrix.trace (Quadrature.exactFHCoeffC y Λ g) := by
  rw [fhHermiteSecondOrderApprox_apply,
    fhSecondOrderApprox_eq_taylor_of_isUnit hcont hg y hΛ y']

/-- **Trace identity for nonsmooth continuous `g` with invertible `Λ`**:
`tr(C_G) = tr(H_y(mvGaussianConv g · Λ) * (Λ * Λᵀ))`. -/
theorem trace_exactFHCoeffC_eq_trace_hessian_mul_cov_of_isUnit {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hcont : Continuous g) (hg : HasMvPolyGrowth g) (y : Fin m → ℝ)
    {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : IsUnit Λ.det) :
    Matrix.trace (Quadrature.exactFHCoeffC y Λ g) =
      Matrix.trace (mvHessian (fun u ↦ mvGaussianConv g u Λ) y * (Λ * Λᵀ)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    mvHessian_apply, exactFHCoeffC_eq_transpose_mul_hessian_mul_of_isUnit hcont hg y hΛ]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Concrete non-smooth witness (`m = 1`, `g(x) = |x₀|`, `y = 0`, `Λ = I₁`, `y' = 1`):
`g` is continuous with polynomial growth yet fails to be differentiable at `0`, while
`mvGaussianConv g · I₁` is `C^∞` and satisfies exact Fourier--Hermite vs Taylor matching and
the Stein Hessian trace identity. -/
theorem fhSecondOrderApprox_abs_witness :
    let g : (Fin 1 → ℝ) → ℝ := fun x ↦ |x 0|
    let y : Fin 1 → ℝ := 0
    let Λ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let y' : Fin 1 → ℝ := fun _ ↦ 1
    Continuous g ∧ HasMvPolyGrowth g ∧ ¬ DifferentiableAt ℝ g 0 ∧
      ∃ hΛ : IsUnit Λ.det,
        ContDiff ℝ (⊤ : ℕ∞) (fun u ↦ mvGaussianConv g u Λ) ∧
        fhSecondOrderApprox g y Λ hΛ y' =
          taylorSecondOrderApprox (fun u ↦ mvGaussianConv g u Λ) y y' ∧
        Matrix.trace (Quadrature.exactFHCoeffC y Λ g) =
          Matrix.trace (mvHessian (fun u ↦ mvGaussianConv g u Λ) y * (Λ * Λᵀ)) ∧
        fhHermiteSecondOrderApprox g y Λ hΛ y' =
          taylorSecondOrderApprox (fun u ↦ mvGaussianConv g u Λ) y y' -
            (1 / 2 : ℝ) * Matrix.trace (Quadrature.exactFHCoeffC y Λ g) := by
  intro g y Λ y'
  have hcont : Continuous g := (continuous_apply 0).abs
  have hg : HasMvPolyGrowth g := by
    obtain ⟨C, hC, q, hq, hbd⟩ := (hasMvPolyGrowth_iff _).mp (hasMvPolyGrowth_coord (m := 1) 0)
    exact (hasMvPolyGrowth_iff _).mpr ⟨C, hC, q, hq, fun x ↦ by simpa [g, abs_abs] using hbd x⟩
  have hndiff : ¬ DifferentiableAt ℝ g 0 := by
    intro hd
    let e : ℝ → Fin 1 → ℝ := fun t _ ↦ t
    have hcomp : DifferentiableAt ℝ (g ∘ e) 0 :=
      hd.comp 0 (differentiableAt_pi.mpr fun _ ↦ differentiableAt_id)
    rw [show (g ∘ e) = abs by ext t; simp [g, e]] at hcomp
    have h1 := congrArg (· 1) ((uniqueDiffWithinAt_Ici 0).eq
      (hcomp.hasDerivAt.hasDerivWithinAt (s := Set.Ici 0))
      ((hasDerivWithinAt_id 0 (Set.Ici 0)).congr (fun x hx ↦ abs_of_nonneg hx) (by simp)))
    have h2 := congrArg (· 1) ((uniqueDiffWithinAt_Iic 0).eq
      (hcomp.hasDerivAt.hasDerivWithinAt (s := Set.Iic 0))
      (((hasDerivWithinAt_id 0 (Set.Iic 0)).neg).congr (fun x hx ↦ abs_of_nonpos hx) (by simp)))
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_one] at h1 h2
    linarith
  have hdet : IsUnit Λ.det := by simp [Λ]
  exact ⟨hcont, hg, hndiff, hdet,
    contDiff_mvGaussianConv_of_isUnit hcont hg hdet,
    fhSecondOrderApprox_eq_taylor_of_isUnit hcont hg y hdet y',
    trace_exactFHCoeffC_eq_trace_hessian_mul_cov_of_isUnit hcont hg y hdet,
    fhHermiteSecondOrderApprox_eq_taylor_sub_trace_of_isUnit hcont hg y hdet y'⟩

end NondegenerateSmoothing

end ProbabilityTheory
