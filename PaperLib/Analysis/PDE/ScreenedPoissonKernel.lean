module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic

import PaperLib.Analysis.PDE.Biharmonic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Three-Dimensional Screened Poisson (Yukawa) Kernel and Potential

For a positive screening length `l > 0`, the three-dimensional Yukawa (screened Poisson) kernel
on `ℝ³ = EuclideanSpace ℝ (Fin 3)` is
$$
  H_l(x) = \frac{e^{-\|x\| / l}}{4 \pi \|x\|} = G_3(x)\, e^{-\|x\| / l},
$$
where `G_3 = TauCeti.newtonianKernel 3` is the three-dimensional Newtonian kernel. Away from the
origin, `H_l` is `C^∞` and satisfies `(1 - l² Δ) H_l(x) = 0`, i.e., `Δ H_l(x) = l⁻² H_l(x)`. In the
sense of distributions on `ℝ³`, `(1 - l² Δ) H_l = l² δ₀`: for every `C²` test function `φ` with
compact support,
$$
  \int_{\mathbb{R}^3} \bigl(\varphi(x) - l^2 \Delta \varphi(x)\bigr)\, H_l(x)\, dx = l^2 \varphi(0).
$$
Consequently, for any complete normed real vector space `F` and any `C²` function `f : ℝ³ → F`
with compact support, the Yukawa potential `u = H_l ⋆ f` solves the inhomogeneous modified
Helmholtz (screened Poisson) equation
$$
  (1 - l^2 \Delta)(H_l \star f) = l^2 f.
$$

## Main declarations

* `ScreenedPoisson.yukawaKernel3`: the three-dimensional Yukawa kernel `H_l(x)`.
* `ScreenedPoisson.locallyIntegrable_yukawaKernel3`: `H_l` is locally integrable on `ℝ³` for
  `0 < l`.
* `ScreenedPoisson.contDiffAt_yukawaKernel3`: `H_l` is `C^n` away from the origin.
* `ScreenedPoisson.laplacian_yukawaKernel3`: `Δ H_l(x) = (l⁻¹)^2 * H_l(x)` for `l ≠ 0` and
  `x ≠ 0`.
* `ScreenedPoisson.integral_sub_sq_mul_laplacian_mul_yukawaKernel3`: distributional screened
  Poisson identity `∫ (φ x - l^2 * Δ φ x) * H_l x = l^2 * φ 0`.
* `ScreenedPoisson.integral_sub_sq_mul_laplacian_mul_yukawaKernel3_sub`: shifted distributional
  identity with pole at `a`.
* `ScreenedPoisson.contDiff_yukawaKernel3_convolution`: `H_l ⋆ f` is `C^k` when `f` is `C^k` with
  compact support.
* `ScreenedPoisson.yukawaKernel3_convolution_sub_sq_smul_laplacian`: `(1 - l^2 Δ)(H_l ⋆ f) = l^2 f`.
-/

public section

noncomputable section

namespace ScreenedPoisson

open ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory Metric
  PaperLib.Analysis.PDE Set Topology
open scoped ContDiff Convolution RealInnerProductSpace

/-- The three-dimensional Yukawa (screened Poisson) kernel at screening length `l`, defined on
`ℝ³ = EuclideanSpace ℝ (Fin 3)` by `H_l(x) = G_3(x) * exp(-‖x‖ / l)`, with `H_l(0) = 0`. -/
@[expose] def yukawaKernel3 (l : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  TauCeti.newtonianKernel 3 x * Real.exp (-‖x‖ / l)

/-- Definitional unfolding of `yukawaKernel3`. -/
theorem yukawaKernel3_def (l : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    yukawaKernel3 l x = TauCeti.newtonianKernel 3 x * Real.exp (-‖x‖ / l) := rfl

/-- At the origin, `yukawaKernel3 l 0 = 0`. -/
@[simp, grind =]
theorem yukawaKernel3_zero (l : ℝ) : yukawaKernel3 l 0 = 0 := by
  simp [yukawaKernel3]

/-- Explicit radial formula `H_l(x) = (4 * π * ‖x‖)⁻¹ * exp(-‖x‖ / l)` on `ℝ³`. -/
theorem yukawaKernel3_three_eq (l : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    yukawaKernel3 l x = (4 * Real.pi * ‖x‖)⁻¹ * Real.exp (-‖x‖ / l) := by
  rw [yukawaKernel3, TauCeti.newtonianKernel_three]

/-- Symmetry `H_l(x - a) = H_l(a - x)`. -/
theorem yukawaKernel3_sub_comm (l : ℝ) (x a : EuclideanSpace ℝ (Fin 3)) :
    yukawaKernel3 l (x - a) = yukawaKernel3 l (a - x) := by
  simp [yukawaKernel3, TauCeti.newtonianKernel_sub_comm, norm_sub_rev]

/-- Nonnegativity of `yukawaKernel3`. -/
theorem yukawaKernel3_nonneg (l : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ yukawaKernel3 l x := by
  rw [yukawaKernel3_three_eq]
  positivity

/-- Positivity of `yukawaKernel3 l x` away from the origin. -/
theorem yukawaKernel3_pos (l : ℝ) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    0 < yukawaKernel3 l x := by
  rw [yukawaKernel3_three_eq]
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  positivity

/-- For `0 < l`, the Yukawa kernel is bounded above by the Newtonian kernel `G_3`. -/
theorem yukawaKernel3_le_newtonianKernel {l : ℝ} (hl : 0 < l)
    (x : EuclideanSpace ℝ (Fin 3)) :
    yukawaKernel3 l x ≤ TauCeti.newtonianKernel 3 x := by
  rw [yukawaKernel3]
  have hG : 0 ≤ TauCeti.newtonianKernel 3 x := by
    rw [TauCeti.newtonianKernel_three]
    positivity
  have hexp : Real.exp (-‖x‖ / l) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (norm_nonneg x)) hl.le)
  exact mul_le_of_le_one_right hG hexp

/-- Away from the origin, `yukawaKernel3 l` is `C^n` for every `n : WithTop ℕ∞`. -/
theorem contDiffAt_yukawaKernel3 {n : WithTop ℕ∞} {l : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ 0) : ContDiffAt ℝ n (yukawaKernel3 l) x := by
  have hnorm : ContDiffAt ℝ n (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) x :=
    contDiffAt_id.norm ℝ hx
  have hG : ContDiffAt ℝ n (fun y : EuclideanSpace ℝ (Fin 3) ↦ (4 * Real.pi * ‖y‖)⁻¹) x := by
    refine (contDiffAt_const.mul hnorm).inv ?_
    have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    positivity
  have hexp : ContDiffAt ℝ n (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖y‖ / l)) x :=
    ((hnorm.neg).div_const l).exp
  exact (hG.mul hexp).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ yukawaKernel3_three_eq l y)

/-- Continuity of `yukawaKernel3 l` away from the origin. -/
private lemma continuousOn_yukawaKernel3_compl_zero (l : ℝ) :
    ContinuousOn (yukawaKernel3 l) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := fun _ hx ↦
  (contDiffAt_yukawaKernel3 (n := 0) hx).continuousAt.continuousWithinAt

/-- For `0 < l`, `yukawaKernel3 l` is locally integrable on `ℝ³`. -/
theorem locallyIntegrable_yukawaKernel3 {l : ℝ} (hl : 0 < l) :
    LocallyIntegrable (yukawaKernel3 l) := by
  have hae : AEStronglyMeasurable (yukawaKernel3 l) volume :=
    (TauCeti.locallyIntegrable_newtonianKernel 3).aestronglyMeasurable.mul
      ((Real.continuous_exp.comp (continuous_norm.neg.div_const l)).aestronglyMeasurable)
  refine (TauCeti.locallyIntegrable_newtonianKernel 3).mono hae (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (yukawaKernel3_nonneg l x),
    Real.norm_of_nonneg (by rw [TauCeti.newtonianKernel_three]; positivity)]
  exact yukawaKernel3_le_newtonianKernel hl x

private lemma hasFDerivAt_norm_pos {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖)
      ((1 / (2 * ‖x‖)) • (2 • innerSL ℝ x)) x := by
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsqrt := hsq.sqrt (sq_pos_of_pos hnx).ne'
  rw [Real.sqrt_sq hnx.le] at hsqrt
  exact hsqrt.congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ (Real.sqrt_sq (norm_nonneg y)).symm)

private lemma hasFDerivAt_exp_neg_norm_div (l : ℝ) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖y‖ / l))
      ((Real.exp (-‖x‖ / l) * (-l⁻¹)) • ((1 / (2 * ‖x‖)) • (2 • innerSL ℝ x))) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ -‖y‖ / l)
      ((-l⁻¹) • ((1 / (2 * ‖x‖)) • (2 • innerSL ℝ x))) x := by
    convert ((hasFDerivAt_norm_pos hx).neg).mul_const l⁻¹ using 1
    · ext v; simp; ring
    · ext y; simp [div_eq_inv_mul]
  convert h1.exp using 1
  ext v; simp; ring

private lemma partialDeriv_norm_apply {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) (i : Fin 3) :
    PaperLib.Analysis.PDE.partialDeriv i (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) x =
      x i / ‖x‖ := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [PaperLib.Analysis.PDE.partialDeriv_apply, (hasFDerivAt_norm_pos hx).fderiv]
  simp [smul_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right, smul_eq_mul]
  field_simp

private lemma partialDeriv_yukawaKernel3 {l : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (i : Fin 3) :
    PaperLib.Analysis.PDE.partialDeriv i (yukawaKernel3 l) x =
      -((4 * Real.pi * ‖x‖ ^ 3)⁻¹ + (4 * Real.pi * l * ‖x‖ ^ 2)⁻¹) *
        Real.exp (-‖x‖ / l) * x i := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hpi : (4 * Real.pi * ‖x‖) ≠ 0 := by positivity
  have heq : yukawaKernel3 l = fun y ↦ (4 * Real.pi * ‖y‖)⁻¹ * Real.exp (-‖y‖ / l) :=
    funext (yukawaKernel3_three_eq l)
  rw [heq]
  have hnorm : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) x :=
    (hasFDerivAt_norm_pos hx).differentiableAt
  have hf1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (4 * Real.pi * ‖y‖)⁻¹) x :=
    (hnorm.const_mul (4 * Real.pi)).inv hpi
  have hf2 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖y‖ / l)) x :=
    (hasFDerivAt_exp_neg_norm_div l hx).differentiableAt
  rw [PaperLib.Analysis.PDE.partialDeriv_fun_mul i hf1 hf2]
  have hp1 :
      PaperLib.Analysis.PDE.partialDeriv i
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ (4 * Real.pi * ‖y‖)⁻¹) x =
        -(4 * Real.pi * ‖x‖ ^ 3)⁻¹ * x i := by
    have hd := (hasFDerivAt_inv hpi).comp x ((hasFDerivAt_norm_pos hx).const_mul (4 * Real.pi))
    change PaperLib.Analysis.PDE.partialDeriv i ((fun z ↦ z⁻¹) ∘ fun y ↦ 4 * Real.pi * ‖y‖) x = _
    rw [PaperLib.Analysis.PDE.partialDeriv_apply, hd.fderiv]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, toSpanSingleton_apply,
      smul_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right, starRingEnd_apply,
      star_trivial, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp
  have hp2 :
      PaperLib.Analysis.PDE.partialDeriv i
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖y‖ / l)) x =
        -(l * ‖x‖)⁻¹ * Real.exp (-‖x‖ / l) * x i := by
    rw [PaperLib.Analysis.PDE.partialDeriv_apply, (hasFDerivAt_exp_neg_norm_div l hx).fderiv]
    simp only [smul_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right,
      starRingEnd_apply, star_trivial, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    by_cases hl : l = 0
    · subst hl; simp
    · field_simp
  rw [hp1, hp2]
  by_cases hl : l = 0
  · subst hl; simp
  · field_simp
    ring

/-- Away from the origin, `yukawaKernel3 l` satisfies `Δ H_l(x) = (l⁻¹)^2 * H_l(x)`. -/
theorem laplacian_yukawaKernel3 {l : ℝ} (hl : l ≠ 0) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ 0) :
    Δ (yukawaKernel3 l) x = (l⁻¹) ^ 2 * yukawaKernel3 l x := by
  have hc2 : ContDiffAt ℝ 2 (yukawaKernel3 l) x := contDiffAt_yukawaKernel3 hx
  rw [PaperLib.Analysis.PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt hc2, Fin.sum_univ_three]
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hsum_sq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = ‖x‖ ^ 2 := by
    have h := EuclideanSpace.real_norm_sq_eq x
    rw [Fin.sum_univ_three] at h
    exact h.symm
  have h2nd : ∀ i : Fin 3,
      PaperLib.Analysis.PDE.partialDeriv i
        (PaperLib.Analysis.PDE.partialDeriv i (yukawaKernel3 l)) x =
        -((4 * Real.pi * ‖x‖ ^ 3)⁻¹ + (4 * Real.pi * l * ‖x‖ ^ 2)⁻¹) *
            Real.exp (-‖x‖ / l) +
          (3 * (4 * Real.pi * ‖x‖ ^ 5)⁻¹ + 3 * (4 * Real.pi * l * ‖x‖ ^ 4)⁻¹ +
            (4 * Real.pi * l ^ 2 * ‖x‖ ^ 3)⁻¹) * Real.exp (-‖x‖ / l) * x i ^ 2 := by
    intro i
    have hev : PaperLib.Analysis.PDE.partialDeriv i (yukawaKernel3 l) =ᶠ[𝓝 x]
        fun y ↦ -((4 * Real.pi * ‖y‖ ^ 3)⁻¹ + (4 * Real.pi * l * ‖y‖ ^ 2)⁻¹) *
          Real.exp (-‖y‖ / l) * y i := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      exact partialDeriv_yukawaKernel3 hy i
    rw [PaperLib.Analysis.PDE.partialDeriv_congr_nhds i hev]
    have hnorm : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) x :=
      (hasFDerivAt_norm_pos hx).differentiableAt
    have hcoord : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i) x :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt
    have hcoeff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦
        -((4 * Real.pi * ‖y‖ ^ 3)⁻¹ + (4 * Real.pi * l * ‖y‖ ^ 2)⁻¹)) x := by
      have hd1 : 4 * Real.pi * ‖x‖ ^ 3 ≠ 0 := by positivity
      have hd2 : 4 * Real.pi * l * ‖x‖ ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by positivity) hl) (pow_ne_zero 2 hnx)
      exact (((hnorm.pow 3).const_mul (4 * Real.pi)).inv hd1).add
        (((hnorm.pow 2).const_mul (4 * Real.pi * l)).inv hd2) |>.neg
    have hexp : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖y‖ / l)) x :=
      (hasFDerivAt_exp_neg_norm_div l hx).differentiableAt
    let fCoeff : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦
      -((4 * Real.pi * ‖z‖ ^ 3)⁻¹ + (4 * Real.pi * l * ‖z‖ ^ 2)⁻¹)
    let fExp : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ Real.exp (-‖z‖ / l)
    change PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ (fCoeff * fExp) y * y i) x = _
    rw [PaperLib.Analysis.PDE.partialDeriv_fun_mul i (hcoeff.mul hexp) hcoord]
    change PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ fCoeff y * fExp y) x * x i +
      (fCoeff * fExp) x * PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ y i) x = _
    rw [PaperLib.Analysis.PDE.partialDeriv_fun_mul i hcoeff hexp]
    have hp_coord :
        PaperLib.Analysis.PDE.partialDeriv i (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i) x = 1 := by
      change PaperLib.Analysis.PDE.partialDeriv i
        (fun y ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) y) x = 1
      rw [PaperLib.Analysis.PDE.partialDeriv_clm]
      simp
    have hp_exp :
        PaperLib.Analysis.PDE.partialDeriv i
          (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖y‖ / l)) x =
          -(l * ‖x‖)⁻¹ * Real.exp (-‖x‖ / l) * x i := by
      rw [PaperLib.Analysis.PDE.partialDeriv_apply, (hasFDerivAt_exp_neg_norm_div l hx).fderiv]
      simp only [smul_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right,
        starRingEnd_apply, star_trivial, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      field_simp
    have hp_coeff : PaperLib.Analysis.PDE.partialDeriv i (fun y : EuclideanSpace ℝ (Fin 3) ↦
        -((4 * Real.pi * ‖y‖ ^ 3)⁻¹ + (4 * Real.pi * l * ‖y‖ ^ 2)⁻¹)) x =
        (3 * (4 * Real.pi * ‖x‖ ^ 5)⁻¹ + 2 * (4 * Real.pi * l * ‖x‖ ^ 4)⁻¹) * x i := by
      have hd1_ne : 4 * Real.pi * ‖x‖ ^ 3 ≠ 0 := by positivity
      have hd2_ne : 4 * Real.pi * l * ‖x‖ ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by positivity) hl) (pow_ne_zero 2 hnx)
      have hd1 := (hasFDerivAt_inv hd1_ne).comp x
        (((hasFDerivAt_norm_pos hx).pow 3).const_mul (4 * Real.pi))
      have hd2 := (hasFDerivAt_inv hd2_ne).comp x
        (((hasFDerivAt_norm_pos hx).pow 2).const_mul (4 * Real.pi * l))
      change PaperLib.Analysis.PDE.partialDeriv i
        (-(((fun z ↦ z⁻¹) ∘ fun y ↦ 4 * Real.pi * ‖y‖ ^ 3) +
          ((fun z ↦ z⁻¹) ∘ fun y ↦ 4 * Real.pi * l * ‖y‖ ^ 2))) x = _
      rw [PaperLib.Analysis.PDE.partialDeriv_apply, (hd1.add hd2).neg.fderiv]
      simp only [neg_apply, add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
        toSpanSingleton_apply, smul_apply, innerSL_apply_apply,
        EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, smul_eq_mul,
        nsmul_eq_mul, Nat.cast_ofNat]
      field_simp
      ring
    rw [hp_coord, hp_exp, hp_coeff]
    dsimp only [Pi.mul_apply, fCoeff, fExp]
    field_simp
    ring
  rw [h2nd 0, h2nd 1, h2nd 2, yukawaKernel3_three_eq]
  calc
    _ = -3 * ((4 * Real.pi * ‖x‖ ^ 3)⁻¹ + (4 * Real.pi * l * ‖x‖ ^ 2)⁻¹) *
          Real.exp (-‖x‖ / l) +
        (3 * (4 * Real.pi * ‖x‖ ^ 5)⁻¹ + 3 * (4 * Real.pi * l * ‖x‖ ^ 4)⁻¹ +
          (4 * Real.pi * l ^ 2 * ‖x‖ ^ 3)⁻¹) * Real.exp (-‖x‖ / l) *
          (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by ring
    _ = -3 * ((4 * Real.pi * ‖x‖ ^ 3)⁻¹ + (4 * Real.pi * l * ‖x‖ ^ 2)⁻¹) *
          Real.exp (-‖x‖ / l) +
        (3 * (4 * Real.pi * ‖x‖ ^ 5)⁻¹ + 3 * (4 * Real.pi * l * ‖x‖ ^ 4)⁻¹ +
          (4 * Real.pi * l ^ 2 * ‖x‖ ^ 3)⁻¹) * Real.exp (-‖x‖ / l) * ‖x‖ ^ 2 := by rw [hsum_sq]
    _ = l⁻¹ ^ 2 * ((4 * Real.pi * ‖x‖)⁻¹ * Real.exp (-‖x‖ / l)) := by
        field_simp
        ring

/-- Smooth exponential regularization `w_t(x) = exp(-√(‖x‖² + t) / l)` for `t > 0`. -/
private def regExp (l t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.exp (-Real.sqrt (‖x‖ ^ 2 + t) / l)

private lemma contDiff_regExp {l t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (regExp l t) := by
  have hpos : ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ^ 2 + t ≠ 0 := fun x ↦
    (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) ht).ne'
  have hsq : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2 + t) :=
    (contDiff_norm_sq ℝ).add contDiff_const
  exact (((hsq.sqrt hpos).neg).div_const l).exp

private lemma regExp_nonneg (l t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ regExp l t x :=
  Real.exp_nonneg _

private lemma regExp_le_one {l t : ℝ} (hl : 0 < l) (_ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin 3)) : regExp l t x ≤ 1 := by
  refine Real.exp_le_one_iff.mpr ?_
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _)) hl.le

private lemma tendsto_regExp {l : ℝ} (_hl : 0 < l) (x : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun t ↦ regExp l t x) (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (-‖x‖ / l))) := by
  have h1 : Tendsto (fun t : ℝ ↦ ‖x‖ ^ 2 + t) (𝓝[>] (0 : ℝ)) (𝓝 (‖x‖ ^ 2 + 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_const_nhds.add tendsto_id)
  rw [add_zero] at h1
  have h2 : Tendsto (fun t : ℝ ↦ Real.sqrt (‖x‖ ^ 2 + t)) (𝓝[>] (0 : ℝ)) (𝓝 ‖x‖) := by
    simpa [Real.sqrt_sq (norm_nonneg x)] using h1.sqrt
  exact Real.continuous_exp.continuousAt.tendsto.comp ((h2.neg).div_const l)

private lemma partialDeriv_regExp {l t : ℝ} (hl : l ≠ 0) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    PaperLib.Analysis.PDE.partialDeriv i (regExp l t) x =
      -(l * Real.sqrt (‖x‖ ^ 2 + t))⁻¹ * regExp l t x * x i := by
  have hs_pos : 0 < Real.sqrt (‖x‖ ^ 2 + t) :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) ht)
  have hs_ne : Real.sqrt (‖x‖ ^ 2 + t) ≠ 0 := hs_pos.ne'
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2 + t)
      (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const t
  have hsqrt : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt (‖y‖ ^ 2 + t))
      ((1 / (2 * Real.sqrt (‖x‖ ^ 2 + t))) • (2 • innerSL ℝ x)) x :=
    hsq.sqrt (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) ht).ne'
  have hdiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ -Real.sqrt (‖y‖ ^ 2 + t) / l)
      ((-l⁻¹) • ((1 / (2 * Real.sqrt (‖x‖ ^ 2 + t))) • (2 • innerSL ℝ x))) x := by
    convert (hsqrt.neg).mul_const l⁻¹ using 1
    · ext v; simp; ring
    · ext y; simp [div_eq_inv_mul]
  have hexp : HasFDerivAt (regExp l t)
      (Real.exp (-Real.sqrt (‖x‖ ^ 2 + t) / l) •
        ((-l⁻¹) • ((1 / (2 * Real.sqrt (‖x‖ ^ 2 + t))) • (2 • innerSL ℝ x)))) x :=
    hdiv.exp
  rw [PaperLib.Analysis.PDE.partialDeriv_apply, hexp.fderiv]
  simp only [regExp, smul_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat]
  field_simp

private lemma laplacian_regExp {l t : ℝ} (hl : l ≠ 0) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Δ (regExp l t) x =
      (‖x‖ ^ 2 / (l ^ 2 * (‖x‖ ^ 2 + t)) -
        (2 * ‖x‖ ^ 2 + 3 * t) / (l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3)) * regExp l t x := by
  have hc2 : ContDiffAt ℝ 2 (regExp l t) x :=
    ((contDiff_regExp ht).of_le (by norm_num)).contDiffAt
  rw [PaperLib.Analysis.PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt hc2, Fin.sum_univ_three]
  have hsum_sq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = ‖x‖ ^ 2 := by
    have h := EuclideanSpace.real_norm_sq_eq x
    rw [Fin.sum_univ_three] at h
    exact h.symm
  have hs_pos : 0 < Real.sqrt (‖x‖ ^ 2 + t) :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) ht)
  have hs_ne : Real.sqrt (‖x‖ ^ 2 + t) ≠ 0 := hs_pos.ne'
  have hs_sq : Real.sqrt (‖x‖ ^ 2 + t) ^ 2 = ‖x‖ ^ 2 + t :=
    Real.sq_sqrt (add_nonneg (sq_nonneg ‖x‖) ht.le)
  have h2nd : ∀ i : Fin 3,
      PaperLib.Analysis.PDE.partialDeriv i (PaperLib.Analysis.PDE.partialDeriv i (regExp l t)) x =
        (-(l * Real.sqrt (‖x‖ ^ 2 + t))⁻¹ +
          x i ^ 2 / (l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3) +
          x i ^ 2 / (l ^ 2 * (‖x‖ ^ 2 + t))) * regExp l t x := by
    intro i
    have heq : PaperLib.Analysis.PDE.partialDeriv i (regExp l t) =
        fun y ↦ -(l * Real.sqrt (‖y‖ ^ 2 + t))⁻¹ * regExp l t y * y i :=
      funext fun y ↦ partialDeriv_regExp hl ht y i
    rw [heq]
    have hsq : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2 + t) x :=
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const t).differentiableAt
    have hsqrt :
        DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt (‖y‖ ^ 2 + t)) x :=
      hsq.sqrt (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) ht).ne'
    have hcoeff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦
        -(l * Real.sqrt (‖y‖ ^ 2 + t))⁻¹) x :=
      ((hsqrt.const_mul l).inv (mul_ne_zero hl hs_ne)).neg
    have hexp : DifferentiableAt ℝ (regExp l t) x :=
      ((contDiff_regExp ht).differentiable (by simp)) x
    have hcoord : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i) x :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt
    let fCoeff : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ -(l * Real.sqrt (‖z‖ ^ 2 + t))⁻¹
    change PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ (fCoeff * regExp l t) y * y i) x = _
    rw [PaperLib.Analysis.PDE.partialDeriv_fun_mul i (hcoeff.mul hexp) hcoord]
    change PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ fCoeff y * regExp l t y) x * x i +
      (fCoeff * regExp l t) x * PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ y i) x = _
    rw [PaperLib.Analysis.PDE.partialDeriv_fun_mul i hcoeff hexp]
    have hp_coord :
        PaperLib.Analysis.PDE.partialDeriv i (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i) x = 1 := by
      change PaperLib.Analysis.PDE.partialDeriv i
        (fun y ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) y) x = 1
      rw [PaperLib.Analysis.PDE.partialDeriv_clm]
      simp
    have hp_exp : PaperLib.Analysis.PDE.partialDeriv i (regExp l t) x =
        -(l * Real.sqrt (‖x‖ ^ 2 + t))⁻¹ * regExp l t x * x i :=
      partialDeriv_regExp hl ht x i
    have hp_coeff : PaperLib.Analysis.PDE.partialDeriv i (fun y : EuclideanSpace ℝ (Fin 3) ↦
        -(l * Real.sqrt (‖y‖ ^ 2 + t))⁻¹) x =
        x i / (l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3) := by
      have hsq' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2 + t)
          (2 • innerSL ℝ x) x :=
        (hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const t
      have hsqrt' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt (‖y‖ ^ 2 + t))
          ((1 / (2 * Real.sqrt (‖x‖ ^ 2 + t))) • (2 • innerSL ℝ x)) x :=
        hsq'.sqrt (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) ht).ne'
      have hd := ((hasFDerivAt_inv (mul_ne_zero hl hs_ne)).comp x (hsqrt'.const_mul l)).neg
      change PaperLib.Analysis.PDE.partialDeriv i
        (-(fun z ↦ z⁻¹) ∘ fun y ↦ l * Real.sqrt (‖y‖ ^ 2 + t)) x = _
      rw [PaperLib.Analysis.PDE.partialDeriv_apply, hd.fderiv]
      simp only [neg_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
        toSpanSingleton_apply, smul_apply, innerSL_apply_apply,
        EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, smul_eq_mul,
        nsmul_eq_mul, Nat.cast_ofNat]
      field_simp
    rw [hp_coord, hp_exp, hp_coeff]
    dsimp only [Pi.mul_apply, fCoeff]
    have hden1 : l * Real.sqrt (‖x‖ ^ 2 + t) ≠ 0 := mul_ne_zero hl hs_ne
    have hden2 : l ^ 2 * (‖x‖ ^ 2 + t) ≠ 0 := by positivity
    calc
      _ = (-(l * Real.sqrt (‖x‖ ^ 2 + t))⁻¹ +
            x i ^ 2 / (l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3) +
            x i ^ 2 / (l ^ 2 * Real.sqrt (‖x‖ ^ 2 + t) ^ 2)) * regExp l t x := by
          field_simp; ring
      _ = _ := by rw [hs_sq]
  rw [h2nd 0, h2nd 1, h2nd 2]
  calc
    _ = (-3 * (l * Real.sqrt (‖x‖ ^ 2 + t))⁻¹ +
          (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / (l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3) +
          (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / (l ^ 2 * (‖x‖ ^ 2 + t))) * regExp l t x := by ring
    _ = (-3 * (l * Real.sqrt (‖x‖ ^ 2 + t))⁻¹ +
          ‖x‖ ^ 2 / (l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3) +
          ‖x‖ ^ 2 / (l ^ 2 * (‖x‖ ^ 2 + t))) * regExp l t x := by rw [hsum_sq]
    _ = _ := by
        have h1 : (l * Real.sqrt (‖x‖ ^ 2 + t))⁻¹ =
            Real.sqrt (‖x‖ ^ 2 + t) ^ 2 / (l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3) := by
          field_simp
        rw [h1, hs_sq]
        ring

/-- **Distributional screened Poisson identity on `ℝ³`.** For `0 < l` and every `C²` function
`φ : ℝ³ → ℝ` with compact support, `∫ (φ x - l² Δ φ x) H_l(x) dx = l² φ(0)`. -/
theorem integral_sub_sq_mul_laplacian_mul_yukawaKernel3 {l : ℝ} (hl : 0 < l)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ∫ x, (φ x - l ^ 2 * Δ φ x) * yukawaKernel3 l x = l ^ 2 * φ 0 := by
  have hl_ne : l ≠ 0 := hl.ne'
  -- Step 1: For each `t > 0`, apply `-Δ G_3 = δ₀` to `φ * regExp l t`.
  have hstep : ∀ t : ℝ, 0 < t →
      ∫ x, (Δ φ x * regExp l t x +
        φ x * (-(‖x‖ ^ 2 / (l ^ 2 * (‖x‖ ^ 2 + t)) -
          t / (l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3)) * regExp l t x)) *
        TauCeti.newtonianKernel 3 x = -(φ 0 * regExp l t 0) := by
    intro t ht
    have hw_c : ContDiff ℝ ∞ (regExp l t) := contDiff_regExp ht
    have hw_c2 : ContDiff ℝ 2 (regExp l t) := hw_c.of_le (by norm_num)
    have hψ_c2 : ContDiff ℝ 2 (fun x ↦ φ x * regExp l t x) := hφ.mul hw_c2
    have hψ_cs : HasCompactSupport (fun x ↦ φ x * regExp l t x) := hc.mul_right
    have hG0 :=
      TauCeti.integral_laplacian_mul_newtonianKernel (by decide : 3 ≠ 2) (by decide : 3 ≠ 0)
        hψ_c2 hψ_cs
    have hexpand : ∀ x : EuclideanSpace ℝ (Fin 3),
        Δ (fun y ↦ φ y * regExp l t y) x =
          Δ φ x * regExp l t x +
            2 * ∑ i : Fin 3, PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ φ y *
              PaperLib.Analysis.PDE.partialDeriv i (regExp l t) y) x -
            φ x * Δ (regExp l t) x := by
      intro x
      rw [PaperLib.Analysis.PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt hψ_c2.contDiffAt,
        PaperLib.Analysis.PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt hφ.contDiffAt,
        PaperLib.Analysis.PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt hw_c2.contDiffAt,
        Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
      have hw1 : ContDiff ℝ 1 (regExp l t) := hw_c.of_le (by norm_num)
      have hφd : DifferentiableAt ℝ φ x := (hφ1.differentiable one_ne_zero) x
      have hwd : DifferentiableAt ℝ (regExp l t) x := (hw1.differentiable one_ne_zero) x
      have hφd' : DifferentiableAt ℝ (PaperLib.Analysis.PDE.partialDeriv i φ) x :=
        ((ContDiff.partialDeriv hφ (by norm_num) i).differentiable one_ne_zero) x
      have hwd' : DifferentiableAt ℝ (PaperLib.Analysis.PDE.partialDeriv i (regExp l t)) x :=
        ((ContDiff.partialDeriv hw_c2 (by norm_num) i).differentiable one_ne_zero) x
      have h1 : PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ φ y * regExp l t y) =
          fun y ↦ (PaperLib.Analysis.PDE.partialDeriv i φ * regExp l t) y +
            (φ * PaperLib.Analysis.PDE.partialDeriv i (regExp l t)) y := funext fun y ↦
        PaperLib.Analysis.PDE.partialDeriv_fun_mul i ((hφ1.differentiable one_ne_zero) y)
          ((hw1.differentiable one_ne_zero) y)
      rw [h1, PaperLib.Analysis.PDE.partialDeriv_add i (hφd'.mul hwd) (hφd.mul hwd')]
      change PaperLib.Analysis.PDE.partialDeriv i
            (fun y ↦ PaperLib.Analysis.PDE.partialDeriv i φ y * regExp l t y) x +
          PaperLib.Analysis.PDE.partialDeriv i
            (fun y ↦ φ y * PaperLib.Analysis.PDE.partialDeriv i (regExp l t) y) x =
        PaperLib.Analysis.PDE.partialDeriv i
            (PaperLib.Analysis.PDE.partialDeriv i φ) x * regExp l t x +
          2 * PaperLib.Analysis.PDE.partialDeriv i
            (fun y ↦ φ y * PaperLib.Analysis.PDE.partialDeriv i (regExp l t) y) x -
          φ x * PaperLib.Analysis.PDE.partialDeriv i
            (PaperLib.Analysis.PDE.partialDeriv i (regExp l t)) x
      rw [PaperLib.Analysis.PDE.partialDeriv_fun_mul i hφd' hwd,
        PaperLib.Analysis.PDE.partialDeriv_fun_mul i hφd hwd']
      ring
    have hint1 : Integrable (fun x ↦ Δ φ x * regExp l t x * TauCeti.newtonianKernel 3 x) := by
      simpa [mul_comm, mul_left_comm] using
        (TauCeti.locallyIntegrable_newtonianKernel 3).integrable_smul_right_of_hasCompactSupport
          (hφ.continuous_laplacian.mul hw_c.continuous) (hc.laplacian.mul_right)
    have hint3 : Integrable (fun x ↦ φ x * Δ (regExp l t) x * TauCeti.newtonianKernel 3 x) := by
      simpa [mul_comm, mul_left_comm] using
        (TauCeti.locallyIntegrable_newtonianKernel 3).integrable_smul_right_of_hasCompactSupport
          (hφ.continuous.mul hw_c2.continuous_laplacian) hc.mul_right
    have hint_ibp : ∀ i : Fin 3,
        Integrable (fun x ↦ PaperLib.Analysis.PDE.partialDeriv i
          (fun y ↦ φ y * PaperLib.Analysis.PDE.partialDeriv i (regExp l t) y) x *
          TauCeti.newtonianKernel 3 x) := by
      intro i
      have hgi_c1 : ContDiff ℝ 1 (fun y ↦ φ y * PaperLib.Analysis.PDE.partialDeriv i (regExp l t) y)
        :=
        (hφ.of_le (by norm_num)).mul (ContDiff.partialDeriv (m := 1) hw_c2 (by norm_num) i)
      have hgi_cs :
          HasCompactSupport (fun y ↦ φ y * PaperLib.Analysis.PDE.partialDeriv i (regExp l t) y) :=
        hc.mul_right
      have hgi_cs' : HasCompactSupport (PaperLib.Analysis.PDE.partialDeriv i
          (fun y ↦ φ y * PaperLib.Analysis.PDE.partialDeriv i (regExp l t) y)) :=
        (hgi_cs.fderiv ℝ).comp_left
          (g := fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) rfl
      simpa [mul_comm, mul_left_comm] using
        (TauCeti.locallyIntegrable_newtonianKernel 3).integrable_smul_right_of_hasCompactSupport
          (ContDiff.partialDeriv (m := 0) hgi_c1 le_rfl i).continuous hgi_cs'
    have hibp_sum :
        ∫ x, (2 * ∑ i : Fin 3, PaperLib.Analysis.PDE.partialDeriv i
          (fun y ↦ φ y * PaperLib.Analysis.PDE.partialDeriv i (regExp l t) y) x) *
          TauCeti.newtonianKernel 3 x =
        ∫ x, φ x * (-2 * ∑ i : Fin 3,
          PaperLib.Analysis.PDE.partialDeriv i (TauCeti.newtonianKernel 3) x *
            PaperLib.Analysis.PDE.partialDeriv i (regExp l t) x) := by
      have hsum3 : (fun x ↦ ∑ i : Fin 3, PaperLib.Analysis.PDE.partialDeriv i
            (fun y ↦ φ y * PaperLib.Analysis.PDE.partialDeriv i (regExp l t) y) x *
            TauCeti.newtonianKernel 3 x) =
          fun x ↦ (PaperLib.Analysis.PDE.partialDeriv 0
            (fun y ↦ φ y * PaperLib.Analysis.PDE.partialDeriv 0 (regExp l t) y) x *
            TauCeti.newtonianKernel 3 x +
          PaperLib.Analysis.PDE.partialDeriv 1
            (fun y ↦ φ y * PaperLib.Analysis.PDE.partialDeriv 1 (regExp l t) y) x *
            TauCeti.newtonianKernel 3 x) +
          PaperLib.Analysis.PDE.partialDeriv 2
            (fun y ↦ φ y * PaperLib.Analysis.PDE.partialDeriv 2 (regExp l t) y) x *
            TauCeti.newtonianKernel 3 x := by
        ext x; simp [Fin.sum_univ_three]
      have hint01 : Integrable (fun x ↦
          PaperLib.Analysis.PDE.partialDeriv 0
            (fun y ↦ φ y * PaperLib.Analysis.PDE.partialDeriv 0 (regExp l t) y) x *
            TauCeti.newtonianKernel 3 x +
          PaperLib.Analysis.PDE.partialDeriv 1
            (fun y ↦ φ y * PaperLib.Analysis.PDE.partialDeriv 1 (regExp l t) y) x *
            TauCeti.newtonianKernel 3 x) :=
        (hint_ibp 0).add (hint_ibp 1)
      simp_rw [mul_assoc (2 : ℝ), Finset.sum_mul]
      rw [integral_const_mul, hsum3, integral_add hint01 (hint_ibp 2),
        integral_add (hint_ibp 0) (hint_ibp 1)]
      have hibp_i : ∀ i : Fin 3,
          ∫ x, PaperLib.Analysis.PDE.partialDeriv i
            (fun y ↦ φ y * PaperLib.Analysis.PDE.partialDeriv i (regExp l t) y) x *
            TauCeti.newtonianKernel 3 x =
          -∫ x, PaperLib.Analysis.PDE.partialDeriv i (TauCeti.newtonianKernel 3) x *
            (φ x * PaperLib.Analysis.PDE.partialDeriv i (regExp l t) x) := by
        intro i
        have hgi_c1 :
            ContDiff ℝ 1 (fun y ↦ φ y * PaperLib.Analysis.PDE.partialDeriv i (regExp l t) y) :=
          (hφ.of_le (by norm_num)).mul (ContDiff.partialDeriv (m := 1) hw_c2 (by norm_num) i)
        have h := TauCeti.integral_newtonianKernel_mul_fderiv_eq_neg_fderiv_mul
          hgi_c1 hc.mul_right (EuclideanSpace.single i 1)
        simpa only [PaperLib.Analysis.PDE.partialDeriv_apply, mul_comm] using h
      have hint_r : ∀ i : Fin 3,
          Integrable (fun x ↦ PaperLib.Analysis.PDE.partialDeriv i (TauCeti.newtonianKernel 3) x *
            (φ x * PaperLib.Analysis.PDE.partialDeriv i (regExp l t) x)) := by
        intro i
        have hwi_c : Continuous (fun x ↦ φ x * PaperLib.Analysis.PDE.partialDeriv i (regExp l t) x)
          :=
          hφ.continuous.mul (ContDiff.partialDeriv (m := 1) hw_c2 (by norm_num) i).continuous
        have hloc := TauCeti.locallyIntegrable_fderiv_newtonianKernel 3
        simpa [PaperLib.Analysis.PDE.partialDeriv_apply, mul_comm, mul_left_comm, mul_assoc] using
          (hloc.integrable_smul_left_of_hasCompactSupport
            hwi_c hc.mul_right).apply_continuousLinearMap (EuclideanSpace.single i 1)
      have hint_r01 : Integrable (fun x ↦
          PaperLib.Analysis.PDE.partialDeriv 0 (TauCeti.newtonianKernel 3) x *
            (φ x * PaperLib.Analysis.PDE.partialDeriv 0 (regExp l t) x) +
          PaperLib.Analysis.PDE.partialDeriv 1 (TauCeti.newtonianKernel 3) x *
            (φ x * PaperLib.Analysis.PDE.partialDeriv 1 (regExp l t) x)) :=
        (hint_r 0).add (hint_r 1)
      rw [hibp_i 0, hibp_i 1, hibp_i 2, ← neg_add, ← neg_add,
        ← integral_add (hint_r 0) (hint_r 1),
        ← integral_add hint_r01 (hint_r 2),
        mul_neg, ← integral_const_mul, ← integral_neg]
      have hfun : (fun x ↦ -(2 *
          (PaperLib.Analysis.PDE.partialDeriv 0 (TauCeti.newtonianKernel 3) x *
              (φ x * PaperLib.Analysis.PDE.partialDeriv 0 (regExp l t) x) +
            PaperLib.Analysis.PDE.partialDeriv 1 (TauCeti.newtonianKernel 3) x *
              (φ x * PaperLib.Analysis.PDE.partialDeriv 1 (regExp l t) x) +
            PaperLib.Analysis.PDE.partialDeriv 2 (TauCeti.newtonianKernel 3) x *
              (φ x * PaperLib.Analysis.PDE.partialDeriv 2 (regExp l t) x)))) =
          fun x ↦ φ x * (-2 * ∑ i : Fin 3,
            PaperLib.Analysis.PDE.partialDeriv i (TauCeti.newtonianKernel 3) x *
              PaperLib.Analysis.PDE.partialDeriv i (regExp l t) x) := by
        ext x; simp [Fin.sum_univ_three]; ring
      rw [hfun]
    have hae_eval :
        (fun x ↦ φ x * (-2 * ∑ i : Fin 3,
          PaperLib.Analysis.PDE.partialDeriv i (TauCeti.newtonianKernel 3) x *
            PaperLib.Analysis.PDE.partialDeriv i (regExp l t) x) -
          φ x * Δ (regExp l t) x * TauCeti.newtonianKernel 3 x) =ᵐ[volume]
        fun x ↦ φ x * (-(‖x‖ ^ 2 / (l ^ 2 * (‖x‖ ^ 2 + t)) -
          t / (l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3)) * regExp l t x) *
          TauCeti.newtonianKernel 3 x := by
      have hae0 : ∀ᵐ x : EuclideanSpace ℝ (Fin 3) ∂volume, x ≠ 0 :=
        compl_mem_ae_iff.mpr (measure_singleton 0)
      filter_upwards [hae0] with x hx
      have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      have hs_pos : 0 < Real.sqrt (‖x‖ ^ 2 + t) :=
        Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) ht)
      have hs_ne : Real.sqrt (‖x‖ ^ 2 + t) ≠ 0 := hs_pos.ne'
      have hs_sq : Real.sqrt (‖x‖ ^ 2 + t) ^ 2 = ‖x‖ ^ 2 + t :=
        Real.sq_sqrt (add_nonneg (sq_nonneg ‖x‖) ht.le)
      have hsum_sq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = ‖x‖ ^ 2 := by
        have h := EuclideanSpace.real_norm_sq_eq x
        rw [Fin.sum_univ_three] at h
        exact h.symm
      have hdG : ∀ i : Fin 3, PaperLib.Analysis.PDE.partialDeriv i (TauCeti.newtonianKernel 3) x =
          -(4 * Real.pi * ‖x‖ ^ 3)⁻¹ * x i := by
        intro i
        rw [PaperLib.Analysis.PDE.partialDeriv_apply,
          TauCeti.fderiv_newtonianKernel_apply 3 (by norm_num)]
        have hvol : ((3 : ℕ) : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) =
            4 * Real.pi := by
          have h3 : (((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 2) *
              volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1))⁻¹ *
              ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ^ (2 - ((3 : ℕ) : ℝ)) =
              (4 * Real.pi * ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖)⁻¹ := by
            simpa [TauCeti.newtonianKernel_def, TauCeti.newtonianKernel_three] using
              TauCeti.newtonianKernel_three (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
          simp only [Nat.cast_ofNat] at h3
          norm_num at h3
          have hvol_ne : volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ≠ 0 := by
            intro h0; rw [h0] at h3; norm_num [Real.pi_ne_zero] at h3
          field_simp [hvol_ne, Real.pi_ne_zero] at h3
          norm_num; linarith
        rw [hvol]
        simp only [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial]
        have hrpow : ‖x‖ ^ (-((3 : ℕ) : ℝ)) = (‖x‖ ^ 3)⁻¹ := by
          rw [Real.rpow_neg (norm_nonneg x), Real.rpow_natCast]
        rw [hrpow]
        ring
      rw [Fin.sum_univ_three, hdG 0, hdG 1, hdG 2,
        partialDeriv_regExp hl_ne ht x 0, partialDeriv_regExp hl_ne ht x 1,
        partialDeriv_regExp hl_ne ht x 2, laplacian_regExp hl_ne ht x,
        TauCeti.newtonianKernel_three]
      calc
        _ = φ x * (-2 * (-(4 * Real.pi * ‖x‖ ^ 3)⁻¹ * -(l * Real.sqrt (‖x‖ ^ 2 + t))⁻¹ *
              regExp l t x * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) -
            (‖x‖ ^ 2 / (l ^ 2 * (‖x‖ ^ 2 + t)) -
              (2 * ‖x‖ ^ 2 + 3 * t) / (l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3)) * regExp l t x *
              (4 * Real.pi * ‖x‖)⁻¹) := by ring
        _ = φ x * (-2 * (-(4 * Real.pi * ‖x‖ ^ 3)⁻¹ * -(l * Real.sqrt (‖x‖ ^ 2 + t))⁻¹ *
              regExp l t x * ‖x‖ ^ 2) -
            (‖x‖ ^ 2 / (l ^ 2 * (‖x‖ ^ 2 + t)) -
              (2 * ‖x‖ ^ 2 + 3 * t) / (l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3)) * regExp l t x *
              (4 * Real.pi * ‖x‖)⁻¹) := by rw [hsum_sq]
        _ = _ := by
            have h1 : (l * Real.sqrt (‖x‖ ^ 2 + t))⁻¹ =
                Real.sqrt (‖x‖ ^ 2 + t) ^ 2 / (l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3) := by
              field_simp
            rw [h1, hs_sq]
            have hden : 4 * Real.pi * ‖x‖ ^ 3 * (l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3) *
                (l ^ 2 * (‖x‖ ^ 2 + t)) ≠ 0 := by positivity
            field_simp
            ring
    have hint_sum2 : Integrable (fun x ↦ (2 * ∑ i : Fin 3, PaperLib.Analysis.PDE.partialDeriv i
        (fun y ↦ φ y * PaperLib.Analysis.PDE.partialDeriv i (regExp l t) y) x) *
        TauCeti.newtonianKernel 3 x) := by
      simp_rw [mul_assoc (2 : ℝ), Fin.sum_univ_three, add_mul]
      exact (((hint_ibp 0).add (hint_ibp 1)).add (hint_ibp 2)).const_mul 2
    have hsplit : (fun x ↦ Δ (fun y ↦ φ y * regExp l t y) x * TauCeti.newtonianKernel 3 x) =
        fun x ↦ (Δ φ x * regExp l t x * TauCeti.newtonianKernel 3 x +
          (2 * ∑ i : Fin 3, PaperLib.Analysis.PDE.partialDeriv i
            (fun y ↦ φ y * PaperLib.Analysis.PDE.partialDeriv i (regExp l t) y) x) *
            TauCeti.newtonianKernel 3 x) -
          φ x * Δ (regExp l t) x * TauCeti.newtonianKernel 3 x := by
      ext x; simp [hexpand, sub_mul, add_mul]
    have hint12 : Integrable (fun x ↦ Δ φ x * regExp l t x * TauCeti.newtonianKernel 3 x +
        (2 * ∑ i : Fin 3, PaperLib.Analysis.PDE.partialDeriv i
          (fun y ↦ φ y * PaperLib.Analysis.PDE.partialDeriv i (regExp l t) y) x) *
          TauCeti.newtonianKernel 3 x) :=
      hint1.add hint_sum2
    have hint_rhs : Integrable (fun x ↦ φ x * (-2 * ∑ i : Fin 3,
        PaperLib.Analysis.PDE.partialDeriv i (TauCeti.newtonianKernel 3) x *
          PaperLib.Analysis.PDE.partialDeriv i (regExp l t) x)) := by
      have hint_r : ∀ i : Fin 3,
          Integrable (fun x ↦ PaperLib.Analysis.PDE.partialDeriv i (TauCeti.newtonianKernel 3) x *
            (φ x * PaperLib.Analysis.PDE.partialDeriv i (regExp l t) x)) := by
        intro i
        have hwi_c : Continuous (fun x ↦ φ x * PaperLib.Analysis.PDE.partialDeriv i (regExp l t) x)
          :=
          hφ.continuous.mul (ContDiff.partialDeriv (m := 1) hw_c2 (by norm_num) i).continuous
        have hloc := TauCeti.locallyIntegrable_fderiv_newtonianKernel 3
        simpa [PaperLib.Analysis.PDE.partialDeriv_apply, mul_comm, mul_left_comm, mul_assoc] using
          (hloc.integrable_smul_left_of_hasCompactSupport
            hwi_c hc.mul_right).apply_continuousLinearMap (EuclideanSpace.single i 1)
      have h1 : (fun x ↦ φ x * (-2 * ∑ i : Fin 3,
            PaperLib.Analysis.PDE.partialDeriv i (TauCeti.newtonianKernel 3) x *
              PaperLib.Analysis.PDE.partialDeriv i (regExp l t) x)) =
          fun x ↦ (-2) *
            ((PaperLib.Analysis.PDE.partialDeriv 0 (TauCeti.newtonianKernel 3) x *
                (φ x * PaperLib.Analysis.PDE.partialDeriv 0 (regExp l t) x) +
              PaperLib.Analysis.PDE.partialDeriv 1 (TauCeti.newtonianKernel 3) x *
                (φ x * PaperLib.Analysis.PDE.partialDeriv 1 (regExp l t) x)) +
              PaperLib.Analysis.PDE.partialDeriv 2 (TauCeti.newtonianKernel 3) x *
                (φ x * PaperLib.Analysis.PDE.partialDeriv 2 (regExp l t) x)) := by
        funext x; simp [Fin.sum_univ_three]; ring
      rw [h1]
      exact (((hint_r 0).add (hint_r 1)).add (hint_r 2)).const_mul (-2)
    have hint1_rhs : Integrable (fun x ↦ Δ φ x * regExp l t x * TauCeti.newtonianKernel 3 x +
        φ x * (-2 * ∑ i : Fin 3,
          PaperLib.Analysis.PDE.partialDeriv i (TauCeti.newtonianKernel 3) x *
            PaperLib.Analysis.PDE.partialDeriv i (regExp l t) x)) :=
      hint1.add hint_rhs
    have hae_eval' :
        (fun x ↦ Δ φ x * regExp l t x * TauCeti.newtonianKernel 3 x +
          φ x * (-2 * ∑ i : Fin 3,
            PaperLib.Analysis.PDE.partialDeriv i (TauCeti.newtonianKernel 3) x *
              PaperLib.Analysis.PDE.partialDeriv i (regExp l t) x) -
          φ x * Δ (regExp l t) x * TauCeti.newtonianKernel 3 x) =ᵐ[volume]
        fun x ↦ (Δ φ x * regExp l t x +
          φ x * (-(‖x‖ ^ 2 / (l ^ 2 * (‖x‖ ^ 2 + t)) -
            t / (l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3)) * regExp l t x)) *
          TauCeti.newtonianKernel 3 x := by
      filter_upwards [hae_eval] with x hx
      linear_combination hx
    rw [← hG0, hsplit, integral_sub hint12 hint3, integral_add hint1 hint_sum2,
      hibp_sum, ← integral_add hint1 hint_rhs, ← integral_sub hint1_rhs hint3,
      integral_congr_ae hae_eval']
  -- Step 2: Pass to the limit `t → 0⁺` via dominated convergence.
  have hdom_bound : ∀ t : ℝ, 0 < t → ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 →
      ‖(Δ φ x * regExp l t x +
        φ x * (-(‖x‖ ^ 2 / (l ^ 2 * (‖x‖ ^ 2 + t)) -
          t / (l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3)) * regExp l t x)) *
        TauCeti.newtonianKernel 3 x‖ ≤
      (|Δ φ x| + l⁻¹ ^ 2 * |φ x|) * TauCeti.newtonianKernel 3 x +
        (2 * Real.pi / l) * (|φ x| * ‖fderiv ℝ (TauCeti.newtonianKernel 3) x‖) := by
    intro t ht x hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hG_pos : 0 < TauCeti.newtonianKernel 3 x :=
      TauCeti.newtonianKernel_pos 3 le_rfl hx
    have hw_nonneg : 0 ≤ regExp l t x := regExp_nonneg l t x
    have hw_le : regExp l t x ≤ 1 := regExp_le_one hl ht.le x
    have hs_pos : 0 < Real.sqrt (‖x‖ ^ 2 + t) :=
      Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) ht)
    have h1 : ‖x‖ ^ 2 / (l ^ 2 * (‖x‖ ^ 2 + t)) ≤ l⁻¹ ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      calc ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 + t := le_add_of_nonneg_right ht.le
        _ = l⁻¹ ^ 2 * (l ^ 2 * (‖x‖ ^ 2 + t)) := by field_simp
    have hamgm : 2 * ‖x‖ * Real.sqrt t ≤ ‖x‖ ^ 2 + t := by
      have hsq : 0 ≤ (‖x‖ - Real.sqrt t) ^ 2 := sq_nonneg _
      nlinarith [Real.sq_sqrt ht.le]
    have h2 : t / (l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3) * TauCeti.newtonianKernel 3 x ≤
        (2 * Real.pi / l) * ‖fderiv ℝ (TauCeti.newtonianKernel 3) x‖ := by
      rw [TauCeti.newtonianKernel_three, TauCeti.norm_fderiv_newtonianKernel 3 (by norm_num) hx]
      have hvol : ((3 : ℕ) : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) =
          4 * Real.pi := by
        have h3 : (((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 2) *
            volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1))⁻¹ *
            ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ^ (2 - ((3 : ℕ) : ℝ)) =
            (4 * Real.pi * ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖)⁻¹ := by
          simpa [TauCeti.newtonianKernel_def, TauCeti.newtonianKernel_three] using
            TauCeti.newtonianKernel_three (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        simp only [Nat.cast_ofNat] at h3
        norm_num at h3
        have hvol_ne : volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ≠ 0 := by
          intro h0; rw [h0] at h3; norm_num [Real.pi_ne_zero] at h3
        field_simp [hvol_ne, Real.pi_ne_zero] at h3
        norm_num; linarith
      have hnorm_fd : (((3 : ℕ) : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1))⁻¹ *
          ‖x‖ ^ (1 - ((3 : ℕ) : ℝ)) = (4 * Real.pi)⁻¹ * (‖x‖ ^ 2)⁻¹ := by
        rw [hvol, show (1 : ℝ) - ((3 : ℕ) : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg hnx.le, Real.rpow_natCast]
      rw [hnorm_fd]
      have hs3 : 2 * ‖x‖ * t ≤ Real.sqrt (‖x‖ ^ 2 + t) ^ 3 := by
        have hsq_le : Real.sqrt t ≤ Real.sqrt (‖x‖ ^ 2 + t) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg ‖x‖))
        calc 2 * ‖x‖ * t = (2 * ‖x‖ * Real.sqrt t) * Real.sqrt t := by
              nlinarith [Real.sq_sqrt ht.le]
          _ ≤ (‖x‖ ^ 2 + t) * Real.sqrt (‖x‖ ^ 2 + t) :=
              mul_le_mul hamgm hsq_le (Real.sqrt_nonneg t) (by positivity)
          _ = Real.sqrt (‖x‖ ^ 2 + t) ^ 3 := by
              have hsq' := Real.sq_sqrt (add_nonneg (sq_nonneg ‖x‖) ht.le)
              calc (‖x‖ ^ 2 + t) * Real.sqrt (‖x‖ ^ 2 + t)
                  = Real.sqrt (‖x‖ ^ 2 + t) ^ 2 * Real.sqrt (‖x‖ ^ 2 + t) := by rw [hsq']
                _ = Real.sqrt (‖x‖ ^ 2 + t) ^ 3 := by ring
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_inv_le_iff₀ (by positivity)]
      have heq : (2 * Real.pi / l) * ((4 * Real.pi)⁻¹ * (‖x‖ ^ 2)⁻¹) *
          (l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3) * (4 * Real.pi * ‖x‖) =
          2 * Real.pi * Real.sqrt (‖x‖ ^ 2 + t) ^ 3 / ‖x‖ := by
        field_simp
      rw [heq, le_div_iff₀ hnx]
      have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
      nlinarith [pow_nonneg hs_pos.le 3]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hG_pos]
    calc
      _ ≤ (|Δ φ x * regExp l t x| +
            |φ x| * ((‖x‖ ^ 2 / (l ^ 2 * (‖x‖ ^ 2 + t)) +
              t / (l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3)) * regExp l t x)) *
            TauCeti.newtonianKernel 3 x := by
          gcongr
          calc |Δ φ x * regExp l t x + φ x * (-(‖x‖ ^ 2 / (l ^ 2 * (‖x‖ ^ 2 + t)) -
                t / (l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3)) * regExp l t x)|
              ≤ |Δ φ x * regExp l t x| + |φ x * (-(‖x‖ ^ 2 / (l ^ 2 * (‖x‖ ^ 2 + t)) -
                t / (l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3)) * regExp l t x)| := abs_add_le _ _
            _ = |Δ φ x * regExp l t x| + |φ x| *
                (|‖x‖ ^ 2 / (l ^ 2 * (‖x‖ ^ 2 + t)) -
                  t / (l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3)| * regExp l t x) := by
                simp only [abs_mul, abs_neg, abs_of_nonneg hw_nonneg]
            _ ≤ |Δ φ x * regExp l t x| + |φ x| *
                ((‖x‖ ^ 2 / (l ^ 2 * (‖x‖ ^ 2 + t)) +
                  t / (l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3)) * regExp l t x) := by
                gcongr
                calc |‖x‖ ^ 2 / (l ^ 2 * (‖x‖ ^ 2 + t)) -
                      t / (l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3)|
                    ≤ |‖x‖ ^ 2 / (l ^ 2 * (‖x‖ ^ 2 + t))| +
                      |t / (l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3)| := abs_sub _ _
                  _ = _ := by
                      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      _ ≤ (|Δ φ x| * 1 + |φ x| * (l⁻¹ ^ 2 * 1 +
            t / (l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3) * 1)) * TauCeti.newtonianKernel 3 x := by
          rw [abs_mul, abs_of_nonneg hw_nonneg]
          gcongr
          rw [add_mul]
          gcongr
      _ ≤ _ := by
          have : |φ x| * (t / (l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3)) * TauCeti.newtonianKernel 3 x ≤
              (2 * Real.pi / l) * (|φ x| * ‖fderiv ℝ (TauCeti.newtonianKernel 3) x‖) := by
            calc |φ x| * (t / (l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3)) * TauCeti.newtonianKernel 3 x
                = |φ x| * (t / (l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3) *
                    TauCeti.newtonianKernel 3 x) := by ring
              _ ≤ |φ x| * ((2 * Real.pi / l) * ‖fderiv ℝ (TauCeti.newtonianKernel 3) x‖) := by
                    gcongr
              _ = _ := by ring
          linarith
  have hdom_int : Integrable (fun x ↦
      (|Δ φ x| + l⁻¹ ^ 2 * |φ x|) * TauCeti.newtonianKernel 3 x +
        (2 * Real.pi / l) * (|φ x| * ‖fderiv ℝ (TauCeti.newtonianKernel 3) x‖)) := by
    have hloc_fd : LocallyIntegrable (fun x ↦ ‖fderiv ℝ (TauCeti.newtonianKernel 3) x‖) :=
      fun x ↦ (TauCeti.locallyIntegrable_fderiv_newtonianKernel 3 x).norm
    refine Integrable.add ?_ ?_
    · convert
          (TauCeti.locallyIntegrable_newtonianKernel 3).integrable_smul_right_of_hasCompactSupport
            (hφ.continuous_laplacian.abs.add
              ((continuous_const (y := l⁻¹ ^ 2)).mul hφ.continuous.abs))
            (hc.laplacian.norm.add hc.norm.mul_left) using 2
      dsimp only [Pi.add_apply, Pi.mul_apply]
      ring
    · refine Integrable.const_mul ?_ _
      simpa [mul_comm] using
        hloc_fd.integrable_smul_right_of_hasCompactSupport hφ.continuous.abs hc.norm
  have hlim_pt : ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 →
      Tendsto (fun t ↦ (Δ φ x * regExp l t x +
        φ x * (-(‖x‖ ^ 2 / (l ^ 2 * (‖x‖ ^ 2 + t)) -
          t / (l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3)) * regExp l t x)) *
        TauCeti.newtonianKernel 3 x) (𝓝[>] (0 : ℝ))
      (𝓝 ((Δ φ x - l⁻¹ ^ 2 * φ x) * yukawaKernel3 l x)) := by
    intro x hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h1 : Tendsto (fun t : ℝ ↦ ‖x‖ ^ 2 / (l ^ 2 * (‖x‖ ^ 2 + t))) (𝓝[>] (0 : ℝ))
        (𝓝 (l⁻¹ ^ 2)) := by
      have ht1 : Tendsto (fun t : ℝ ↦ ‖x‖ ^ 2 + t) (𝓝[>] (0 : ℝ)) (𝓝 (‖x‖ ^ 2 + 0)) :=
        tendsto_nhdsWithin_of_tendsto_nhds (tendsto_const_nhds.add tendsto_id)
      rw [add_zero] at ht1
      have ht2 := (tendsto_const_nhds (x := ‖x‖ ^ 2)).div (ht1.const_mul (l ^ 2)) (by positivity)
      convert ht2 using 1
      field_simp
    have h2 : Tendsto (fun t : ℝ ↦ t / (l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3)) (𝓝[>] (0 : ℝ))
        (𝓝 0) := by
      have ht1 : Tendsto (fun t : ℝ ↦ ‖x‖ ^ 2 + t) (𝓝[>] (0 : ℝ)) (𝓝 (‖x‖ ^ 2 + 0)) :=
        tendsto_nhdsWithin_of_tendsto_nhds (tendsto_const_nhds.add tendsto_id)
      rw [add_zero] at ht1
      have ht2 := (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).div
        ((ht1.sqrt.pow 3).const_mul l) (by positivity)
      convert ht2 using 1
      · rfl
      · simp
    have hlim := (((tendsto_regExp hl x).const_mul (Δ φ x)).add
      ((((h1.sub h2).neg).mul (tendsto_regExp hl x)).const_mul (φ x))).mul_const
      (TauCeti.newtonianKernel 3 x)
    convert hlim using 1
    rw [yukawaKernel3_def]
    ring_nf
  have hae_meas : Filter.Eventually (fun t ↦ AEStronglyMeasurable
      (fun x ↦ (Δ φ x * regExp l t x +
        φ x * (-(‖x‖ ^ 2 / (l ^ 2 * (‖x‖ ^ 2 + t)) -
          t / (l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3)) * regExp l t x)) *
        TauCeti.newtonianKernel 3 x) volume) (𝓝[>] (0 : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hw_c : ContDiff ℝ ∞ (regExp l t) := contDiff_regExp ht
    have hcont : Continuous (fun x ↦ Δ φ x * regExp l t x +
        φ x * (-(‖x‖ ^ 2 / (l ^ 2 * (‖x‖ ^ 2 + t)) -
          t / (l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3)) * regExp l t x)) := by
      refine (hφ.continuous_laplacian.mul hw_c.continuous).add (hφ.continuous.mul ?_)
      have hsq : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2 + t) :=
        (continuous_norm.pow 2).add continuous_const
      have hden3 : ∀ x : EuclideanSpace ℝ (Fin 3), l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3 ≠ 0 := by
        intro x
        have hs : 0 < Real.sqrt (‖x‖ ^ 2 + t) :=
          Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) ht)
        positivity
      refine ((((continuous_norm.pow 2).div (hsq.const_mul (l ^ 2)) fun _ ↦ by positivity).sub
        (continuous_const.div ((hsq.sqrt.pow 3).const_mul l) hden3)).neg).mul hw_c.continuous
    have hcs : HasCompactSupport (fun x ↦ Δ φ x * regExp l t x +
        φ x * (-(‖x‖ ^ 2 / (l ^ 2 * (‖x‖ ^ 2 + t)) -
          t / (l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3)) * regExp l t x)) :=
      (hc.laplacian.mul_right).add hc.mul_right
    simpa [mul_comm] using
      ((TauCeti.locallyIntegrable_newtonianKernel 3).integrable_smul_right_of_hasCompactSupport
        hcont hcs).aestronglyMeasurable
  have hae0 : ∀ᵐ x : EuclideanSpace ℝ (Fin 3) ∂volume, x ≠ 0 :=
    compl_mem_ae_iff.mpr (measure_singleton 0)
  have hdom_ae : Filter.Eventually (fun t ↦ ∀ᵐ x ∂volume,
      ‖(Δ φ x * regExp l t x +
        φ x * (-(‖x‖ ^ 2 / (l ^ 2 * (‖x‖ ^ 2 + t)) -
          t / (l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3)) * regExp l t x)) *
        TauCeti.newtonianKernel 3 x‖ ≤
      (|Δ φ x| + l⁻¹ ^ 2 * |φ x|) * TauCeti.newtonianKernel 3 x +
        (2 * Real.pi / l) * (|φ x| * ‖fderiv ℝ (TauCeti.newtonianKernel 3) x‖)) (𝓝[>] (0 : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    filter_upwards [hae0] with x hx
    exact hdom_bound t ht x hx
  have hlim_ae : ∀ᵐ x ∂volume,
      Tendsto (fun t ↦ (Δ φ x * regExp l t x +
        φ x * (-(‖x‖ ^ 2 / (l ^ 2 * (‖x‖ ^ 2 + t)) -
          t / (l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3)) * regExp l t x)) *
        TauCeti.newtonianKernel 3 x) (𝓝[>] (0 : ℝ))
      (𝓝 ((Δ φ x - l⁻¹ ^ 2 * φ x) * yukawaKernel3 l x)) := by
    filter_upwards [hae0] with x hx
    exact hlim_pt x hx
  have ht_int :=
    tendsto_integral_filter_of_dominated_convergence _ hae_meas hdom_ae hdom_int hlim_ae
  have ht_rhs : Tendsto (fun t ↦ -(φ 0 * regExp l t 0)) (𝓝[>] (0 : ℝ)) (𝓝 (-φ 0)) := by
    simpa using ((tendsto_regExp hl 0).const_mul (φ 0)).neg
  have ht_lhs : Tendsto (fun t ↦ ∫ x, (Δ φ x * regExp l t x +
      φ x * (-(‖x‖ ^ 2 / (l ^ 2 * (‖x‖ ^ 2 + t)) -
        t / (l * Real.sqrt (‖x‖ ^ 2 + t) ^ 3)) * regExp l t x)) *
      TauCeti.newtonianKernel 3 x) (𝓝[>] (0 : ℝ)) (𝓝 (-φ 0)) :=
    ht_rhs.congr' (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ (hstep t ht).symm)
  have heq_limit : ∫ x, (Δ φ x - l⁻¹ ^ 2 * φ x) * yukawaKernel3 l x = -φ 0 :=
    tendsto_nhds_unique ht_int ht_lhs
  calc
    ∫ x, (φ x - l ^ 2 * Δ φ x) * yukawaKernel3 l x
        = ∫ x, (-l ^ 2) * ((Δ φ x - l⁻¹ ^ 2 * φ x) * yukawaKernel3 l x) := by
          refine integral_congr_ae (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))))
            (Eventually.of_forall fun x ↦ ?_)
          field_simp
          ring
    _ = (-l ^ 2) * ∫ x, (Δ φ x - l⁻¹ ^ 2 * φ x) * yukawaKernel3 l x := integral_const_mul _ _
    _ = (-l ^ 2) * (-φ 0) := by rw [heq_limit]
    _ = l ^ 2 * φ 0 := by ring

/-- Shifted distributional screened Poisson identity with pole at `a`:
`∫ (φ x - l² Δ φ x) H_l(x - a) dx = l² φ(a)`. -/
theorem integral_sub_sq_mul_laplacian_mul_yukawaKernel3_sub {l : ℝ} (hl : 0 < l)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (a : EuclideanSpace ℝ (Fin 3)) :
    ∫ x, (φ x - l ^ 2 * Δ φ x) * yukawaKernel3 l (x - a) = l ^ 2 * φ a := by
  have h := integral_sub_sq_mul_laplacian_mul_yukawaKernel3 hl
    (φ := fun y ↦ φ (y + a)) (hφ.comp (contDiff_id.add contDiff_const))
    (hc.comp_homeomorph (Homeomorph.addRight a))
  rw [TauCeti.laplacian_comp_add_right, zero_add] at h
  rw [← h, ← integral_add_right_eq_self _ a]
  simp

section Convolution

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For `0 < l`, the Yukawa potential `H_l ⋆ f` of a `C^k` function `f : ℝ³ → F` with compact
support is `C^k`. -/
theorem contDiff_yukawaKernel3_convolution {k : ℕ∞} {l : ℝ} (hl : 0 < l)
    {f : EuclideanSpace ℝ (Fin 3) → F} (hf : ContDiff ℝ k f) (hc : HasCompactSupport f) :
    ContDiff ℝ k (yukawaKernel3 l ⋆ f) :=
  hc.contDiff_convolution_right _ (locallyIntegrable_yukawaKernel3 hl) hf

/-- **The Yukawa potential solves the inhomogeneous modified Helmholtz equation.** For `0 < l` and
every `C²` function `f : ℝ³ → F` with compact support into a complete normed real vector space,
`(H_l ⋆ f) x - l² Δ (H_l ⋆ f) x = l² f x` at every `x ∈ ℝ³`. -/
theorem yukawaKernel3_convolution_sub_sq_smul_laplacian [CompleteSpace F]
    {l : ℝ} (hl : 0 < l) {f : EuclideanSpace ℝ (Fin 3) → F}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (x : EuclideanSpace ℝ (Fin 3)) :
    (yukawaKernel3 l ⋆ f) x - l ^ 2 • Δ (yukawaKernel3 l ⋆ f) x = l ^ 2 • f x := by
  have hK := locallyIntegrable_yukawaKernel3 hl
  rw [hc.laplacian_convolution_right (lsmul ℝ ℝ) hK hf]
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun φ ↦ ?_
  have hφf : ContDiff ℝ 2 (φ ∘ f) := φ.contDiff.comp hf
  have hint0 := hc.convolutionExists_right (lsmul ℝ ℝ) hK hf.continuous x
  have hintΔ := hc.laplacian.convolutionExists_right (lsmul ℝ ℝ) hK hf.continuous_laplacian x
  rw [map_sub, map_smul, map_smul, convolution_def, convolution_def,
    ← φ.integral_comp_comm hint0, ← φ.integral_comp_comm hintΔ]
  simp only [lsmul_apply, smul_eq_mul, map_smul]
  have hintA : Integrable (fun t ↦ yukawaKernel3 l t * φ (f (x - t))) := by
    refine (hint0.norm.const_mul ‖φ‖).mono'
      (hK.aestronglyMeasurable.mul (φ.continuous.comp (hf.continuous.comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable) (ae_of_all _ fun t ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul, lsmul_apply, norm_smul]
    calc |yukawaKernel3 l t| * |φ (f (x - t))|
        ≤ |yukawaKernel3 l t| * (‖φ‖ * ‖f (x - t)‖) := by gcongr; exact φ.le_opNorm _
      _ = ‖φ‖ * (|yukawaKernel3 l t| * ‖f (x - t)‖) := by ring
  have hintB : Integrable (fun t ↦ l ^ 2 * (yukawaKernel3 l t * φ (Δ f (x - t)))) := by
    refine (hintΔ.norm.const_mul (|l ^ 2| * ‖φ‖)).mono'
      ((hK.aestronglyMeasurable.mul (φ.continuous.comp (hf.continuous_laplacian.comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable).const_mul (l ^ 2))
      (ae_of_all _ fun t ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul, lsmul_apply, norm_smul]
    calc |l ^ 2| * (|yukawaKernel3 l t| * |φ (Δ f (x - t))|)
        ≤ |l ^ 2| * (|yukawaKernel3 l t| * (‖φ‖ * ‖Δ f (x - t)‖)) := by gcongr; exact φ.le_opNorm _
      _ = |l ^ 2| * ‖φ‖ * (|yukawaKernel3 l t| * ‖Δ f (x - t)‖) := by ring
  have hsub : (∫ t, yukawaKernel3 l t * φ (f (x - t))) -
      l ^ 2 * ∫ t, yukawaKernel3 l t * φ (Δ f (x - t)) =
      ∫ y, ((φ ∘ f) y - l ^ 2 * Δ (φ ∘ f) y) * yukawaKernel3 l (x - y) := by
    rw [← integral_const_mul, ← integral_sub hintA hintB, ← integral_sub_left_eq_self _ volume x]
    congr 1 with y
    rw [sub_sub_cancel, hf.contDiffAt.laplacian_CLM_comp_left]
    simp only [Function.comp_apply]
    ring
  rw [hsub]
  simp_rw [yukawaKernel3_sub_comm l x]
  rw [integral_sub_sq_mul_laplacian_mul_yukawaKernel3_sub hl hφf (hc.comp_left φ.map_zero) x,
    Function.comp_apply]

end Convolution

end ScreenedPoisson
