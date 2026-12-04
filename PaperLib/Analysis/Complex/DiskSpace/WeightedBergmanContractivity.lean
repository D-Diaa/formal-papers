/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergman

import PaperLib.Analysis.Complex.DiskSpace.KulikovContractivity
import PaperLib.Analysis.Complex.DiskSpace.WeightedBergmanComposition
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Contractive Inclusions Between Weighted Bergman Spaces $A_\beta^p(\mathbb{D})$

Develops reproducing-kernel norm identities, sharpness counterexamples, and Banach-space
step-inclusion operators for the contractive weighted Bergman embeddings on
`Complex.weightedDiskAreaMeasure` across the full canonical range $0 < p < \infty$ and $\beta > -1$
from `Complex.kulikov_weightedBergman_contractivity`.

## Main declarations (in `PaperLib.Analysis.Complex.DiskSpace`)

* `differentiableOn_const_mul_one_sub_conj_mul_cpow`,
  `memLp_const_mul_one_sub_conj_mul_cpow_weightedDiskAreaMeasure`,
  `integral_norm_rpow_const_mul_one_sub_conj_mul_cpow_weightedDiskAreaMeasure`,
  `integral_weightedDiskAreaMeasure_succ_eq_of_isKernel`:
  reproducing-kernel norm evaluation and exact equality in the contractive weighted Bergman
  inequality for $f(z) = c (1 - \bar\zeta z)^{-2(\beta + 2)/p}$ across all $0 < p < \infty$,
  $\beta > -1$, $c \in \mathbb{C}$, and $\zeta \in \mathbb{D}$.
* `exists_smooth_memLp_not_weightedBergman_contractivity`,
  `not_memLp_one_sub_cpow_weightedDiskAreaMeasure`:
  sharpness counterexamples showing that the contractive inequality fails for a smooth function in
  $L^1(\mathbb{D}, \mathrm{d}A_0) \cap L^{3/2}(\mathbb{D}, \mathrm{d}A_1)$ when holomorphicity is
  dropped, and that $z \mapsto (1 - z)^{-2(\beta + 2)/p}$ fails
  $L^p(\mathbb{D}, \mathrm{d}A_\beta)$ membership at the boundary point $\zeta = 1$.
* `memLp_weightedDiskAreaMeasure_succ`,
  `integral_weightedDiskAreaMeasure_succ_le`,
  `integral_weightedDiskAreaMeasure_succ_eq_iff`,
  `rpow_integral_weightedDiskAreaMeasure_step_le`,
  `bbhop_weightedBergman_contractivity`:
  weighted Bergman membership, contractive inequality, equality characterization, exponent-step
  monotonicity along $\beta(p) = \frac{p}{2}(\alpha + 2) - 2$, and the historical specialization
  to $\beta > (\sqrt{17} - 7) / 4$.
* `DiskWeightedBergmanSpace.one_le_stepExponent`,
  `DiskWeightedBergmanSpace.memLp_succ`,
  `DiskWeightedBergmanSpace.stepInclusionLinearMap`,
  `DiskWeightedBergmanSpace.norm_stepInclusionLinearMap_le`,
  `DiskWeightedBergmanSpace.stepInclusion`,
  `DiskWeightedBergmanSpace.stepInclusion_apply`,
  `DiskWeightedBergmanSpace.norm_stepInclusion`:
  the sharp bounded $\mathbb{C}$-linear step inclusion
  $A_\beta^p(\mathbb{D}) \hookrightarrow A_{\beta + 1}^{p(\beta + 3)/(\beta + 2)}(\mathbb{D})$ of
  exact operator norm $(\beta + 1)^{1/p} (\beta + 2)^{-1/q}$ for all $1 \le p < \infty$ and
  $\beta > -1$.

## References

* Aleksei Kulikov, *Functionals with extrema at reproducing kernels*, Geom. Funct. Anal. **32**
  (2022), 938–949 (`DOI:10.1007/s00039-022-00608-5`).
* Frédéric Bayart, Ole Fredrik Brevig, Antti Haimi, Joaquim Ortega-Cerdà, and Karl-Mikael Perfekt,
  *Contractive inequalities for Bergman spaces and multiplicative Hankel forms*, Trans. Amer. Math.
  Soc. **371** (2019), no. 1, 681–707 (`DOI:10.1090/tran/7290`).
* Cheng Chu, *Hilbert spaces contractively contained in weighted Bergman spaces on the unit disk*,
  J. Math. Anal. Appl. **472** (2019), 524–545 (`DOI:10.1016/j.jmaa.2018.11.030`).
* Håkan Hedenmalm, Boris Korenblum, and Kehe Zhu, *Theory of Bergman Spaces*, Graduate Texts in
  Mathematics, Springer, 2000 (`DOI:10.1007/978-1-4612-0497-8`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

namespace PaperLib.Analysis.Complex.DiskSpace

/-! ### 1. Reproducing-Kernel Norm Identities and Sharpness Counterexamples -/

section KernelAndSharpness

private lemma one_sub_conj_mul_mem_slitPlane' {ζ z : ℂ} (hζ : ‖ζ‖ < 1)
    (hz : z ∈ ball (0 : ℂ) 1) : 1 - (starRingEnd ℂ) ζ * z ∈ slitPlane := by
  refine Or.inl ?_
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hprod : ‖(starRingEnd ℂ) ζ * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg ζ, norm_nonneg z]
  have hre : ((starRingEnd ℂ) ζ * z).re ≤ ‖(starRingEnd ℂ) ζ * z‖ := Complex.re_le_norm _
  simp only [sub_re, one_re]
  linarith

private lemma one_sub_norm_moebius_sq' {ζ z : ℂ} (hden : 1 - (starRingEnd ℂ) ζ * z ≠ 0) :
    1 - ‖(z - ζ) / (1 - (starRingEnd ℂ) ζ * z)‖ ^ 2 =
      (1 - ‖ζ‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - (starRingEnd ℂ) ζ * z‖ ^ 2 := by
  have hden_pos : 0 < ‖1 - (starRingEnd ℂ) ζ * z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden)
  rw [norm_div, div_pow, one_sub_div hden_pos.ne']
  congr 1
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_im, Complex.one_im,
    Complex.mul_im]
  ring

private lemma moebius_differentiableOn {a : ℂ} (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ (fun z ↦ (z - a) / (1 - (starRingEnd ℂ) a * z)) (ball (0 : ℂ) 1) :=
  fun _ hz ↦
    ((differentiableAt_id.sub_const a).div
      ((differentiableAt_const 1).sub ((differentiableAt_const _).mul differentiableAt_id))
      (slitPlane_ne_zero (one_sub_conj_mul_mem_slitPlane' ha hz))).differentiableWithinAt

private lemma moebius_mapsTo_ball {a : ℂ} (ha : ‖a‖ < 1) :
    MapsTo (fun z ↦ (z - a) / (1 - (starRingEnd ℂ) a * z)) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  intro z hz
  rw [mem_ball_zero_iff]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden : 1 - (starRingEnd ℂ) a * z ≠ 0 :=
    slitPlane_ne_zero (one_sub_conj_mul_mem_slitPlane' ha hz)
  have hsq_pos : 0 < ‖1 - (starRingEnd ℂ) a * z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden)
  have h1a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hpos : 0 < 1 - ‖(z - a) / (1 - (starRingEnd ℂ) a * z)‖ ^ 2 := by
    rw [one_sub_norm_moebius_sq' hden]
    exact div_pos (mul_pos h1a h1z) hsq_pos
  nlinarith [norm_nonneg ((z - a) / (1 - (starRingEnd ℂ) a * z))]

private lemma moebius_leftInvOn {a : ℂ} (ha : ‖a‖ < 1) :
    LeftInvOn (fun z ↦ (z - -a) / (1 - (starRingEnd ℂ) (-a) * z))
      (fun z ↦ (z - a) / (1 - (starRingEnd ℂ) a * z)) (ball (0 : ℂ) 1) := by
  intro z hz
  have h1 : 1 - (starRingEnd ℂ) a * z ≠ 0 :=
    slitPlane_ne_zero (one_sub_conj_mul_mem_slitPlane' ha hz)
  have h1a : 1 - (starRingEnd ℂ) a * a ≠ 0 := by
    have ha_sq : ‖(starRingEnd ℂ) a * a‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      nlinarith [norm_nonneg a]
    intro heq
    rw [← sub_eq_zero.mp heq, norm_one] at ha_sq
    exact lt_irrefl 1 ha_sq
  have hnum : (z - a) / (1 - (starRingEnd ℂ) a * z) - -a =
      ((z - a) + a * (1 - (starRingEnd ℂ) a * z)) / (1 - (starRingEnd ℂ) a * z) := by
    rw [sub_neg_eq_add, div_add' _ _ _ h1]
  have hden : 1 - (starRingEnd ℂ) (-a) * ((z - a) / (1 - (starRingEnd ℂ) a * z)) =
      ((1 - (starRingEnd ℂ) a * z) + (starRingEnd ℂ) a * (z - a)) /
        (1 - (starRingEnd ℂ) a * z) := by
    simp only [map_neg, neg_mul, sub_neg_eq_add]
    rw [← mul_div_assoc, add_div' _ _ _ h1]
    congr 1
    ring
  dsimp only
  rw [hnum, hden, div_div_div_cancel_right₀ h1]
  have heq : (z - a) + a * (1 - (starRingEnd ℂ) a * z) = z * (1 - (starRingEnd ℂ) a * a) := by
    ring
  have heq2 : (1 - (starRingEnd ℂ) a * z) + (starRingEnd ℂ) a * (z - a) =
      1 - (starRingEnd ℂ) a * a := by
    ring
  rw [heq, heq2, mul_div_cancel_right₀ _ h1a]

private lemma moebius_hasDerivAt (a p : ℂ) (hp : 1 - (starRingEnd ℂ) a * p ≠ 0) :
    HasDerivAt (fun z ↦ (z - a) / (1 - (starRingEnd ℂ) a * z))
      ((1 - (starRingEnd ℂ) a * a) / (1 - (starRingEnd ℂ) a * p) ^ 2) p := by
  have hd := ((hasDerivAt_id p).sub_const a).div
    ((hasDerivAt_const p 1).sub ((hasDerivAt_id p).const_mul ((starRingEnd ℂ) a))) hp
  refine hd.congr_deriv ?_
  dsimp only [id_eq, Pi.sub_apply]
  field_simp [hp]
  ring

private lemma integral_image_eq_integral_norm_deriv_sq_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set ℂ} {f : ℂ → ℂ}
    (hf : ∀ z ∈ s, DifferentiableAt ℂ f z) (hs : MeasurableSet s) (hinj : InjOn f s)
    (g : ℂ → E) :
    ∫ w in f '' s, g w = ∫ z in s, ‖deriv f z‖ ^ 2 • g (f z) := by
  let f' : ℂ → ℂ →L[ℝ] ℂ := fun z ↦
    (ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)).restrictScalars ℝ
  have hf' : ∀ z ∈ s, HasFDerivWithinAt f (f' z) s z := fun z hz ↦
    ((hf z hz).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hs hf' hinj g]
  refine setIntegral_congr_fun hs fun z _ ↦ ?_
  have hdet : (f' z).det = ‖deriv f z‖ ^ 2 := by
    have hmat : (f' z).det =
        (LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (f' z : ℂ →ₗ[ℝ] ℂ)).det :=
      (LinearMap.det_toMatrix Complex.basisOneI (f' z : ℂ →ₗ[ℝ] ℂ)).symm
    have h0 : Complex.basisOneI 0 = 1 := by
      simp [Complex.basisOneI, Module.Basis.coe_ofEquivFun]
    have h1 : Complex.basisOneI 1 = I := by
      simp [Complex.basisOneI, Module.Basis.coe_ofEquivFun]
    have hr0 : ∀ w : ℂ, Complex.basisOneI.repr w 0 = w.re := fun w ↦ by
      simp [Complex.basisOneI]
    have hr1 : ∀ w : ℂ, Complex.basisOneI.repr w 1 = w.im := fun w ↦ by
      simp [Complex.basisOneI]
    have hf0 : (f' z : ℂ →ₗ[ℝ] ℂ) 1 = deriv f z := by
      change (ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)) 1 = deriv f z
      simp
    have hf1 : (f' z : ℂ →ₗ[ℝ] ℂ) I = deriv f z * I := by
      change (ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)) I = deriv f z * I
      simp [smul_eq_mul, mul_comm]
    rw [hmat, Matrix.det_fin_two, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
      LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, h0, h1, hf0, hf1, hr0, hr1, hr0, hr1,
      mul_I_re, mul_I_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hdet, abs_of_nonneg (sq_nonneg _)]

/-- Holomorphicity on `Metric.ball (0 : ℂ) 1` of the weighted Bergman reproducing-kernel power
`z ↦ c * (1 - conj ζ * z) ^ (-2 * (β + 2) / p)` for any `ζ ∈ Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_const_mul_one_sub_conj_mul_cpow (p β : ℝ) (c : ℂ) {ζ : ℂ}
    (hζ : ζ ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ
      (fun z ↦ c * (1 - (starRingEnd ℂ) ζ * z) ^ ((-(2 * (β + 2) / p) : ℝ) : ℂ))
      (ball (0 : ℂ) 1) := fun _ hz ↦
  ((differentiableAt_const c).mul (((differentiableAt_const 1).sub
    ((differentiableAt_const _).mul differentiableAt_id)).cpow_const
    (one_sub_conj_mul_mem_slitPlane' (mem_ball_zero_iff.mp hζ) hz))).differentiableWithinAt

/-- For all `0 < p`, `-1 < β`, `c : ℂ`, and `ζ ∈ Metric.ball (0 : ℂ) 1`, the reproducing-kernel
power `z ↦ c * (1 - conj ζ * z) ^ (-2 * (β + 2) / p)` belongs to
`MemLp _ (ENNReal.ofReal p) (weightedDiskAreaMeasure β)`. -/
theorem memLp_const_mul_one_sub_conj_mul_cpow_weightedDiskAreaMeasure {p β : ℝ} (hp : 0 < p)
    (hβ : -1 < β) (c : ℂ) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    MemLp (fun z ↦ c * (1 - (starRingEnd ℂ) ζ * z) ^ ((-(2 * (β + 2) / p) : ℝ) : ℂ))
      (ENNReal.ofReal p) (weightedDiskAreaMeasure β) := by
  let _ : Fact (-1 < β) := ⟨hβ⟩
  have hζ_lt : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
  have h1ζ_pos : 0 < 1 - ‖ζ‖ := sub_pos.mpr hζ_lt
  have hexp_np : -(2 * (β + 2) / p) ≤ 0 :=
    neg_nonpos.mpr (div_nonneg (by linarith) hp.le)
  refine MemLp.of_bound
    (aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
      (differentiableOn_const_mul_one_sub_conj_mul_cpow p β c hζ).continuousOn)
    (‖c‖ * (1 - ‖ζ‖) ^ (-(2 * (β + 2) / p))) ?_
  filter_upwards [ae_mem_ball_weightedDiskAreaMeasure β] with z hz
  have hden_ne : 1 - (starRingEnd ℂ) ζ * z ≠ 0 :=
    slitPlane_ne_zero (one_sub_conj_mul_mem_slitPlane' hζ_lt hz)
  have hden_lo : 1 - ‖ζ‖ ≤ ‖1 - (starRingEnd ℂ) ζ * z‖ := by
    have h1 : ‖(1 : ℂ)‖ - ‖(starRingEnd ℂ) ζ * z‖ ≤ ‖1 - (starRingEnd ℂ) ζ * z‖ :=
      norm_sub_norm_le _ _
    have h2 : ‖(starRingEnd ℂ) ζ * z‖ ≤ ‖ζ‖ := by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_of_le_one_right (norm_nonneg ζ) (mem_ball_zero_iff.mp hz).le
    simp only [norm_one] at h1
    linarith
  rw [norm_mul, Complex.norm_cpow_of_ne_zero hden_ne]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h1ζ_pos hden_lo hexp_np)
    (norm_nonneg c)

/-- **Reproducing-kernel weighted Bergman integral identity**: for all `0 < p`, `-1 < β`, `c : ℂ`,
and `ζ ∈ Metric.ball (0 : ℂ) 1`,
`(β + 1) * ∫ ‖c * (1 - conj ζ * z) ^ (-2(β + 2)/p)‖ ^ p dA_β(z) =
  ‖c‖ ^ p * (1 - ‖ζ‖ ^ 2) ^ -(β + 2)`. -/
theorem integral_norm_rpow_const_mul_one_sub_conj_mul_cpow_weightedDiskAreaMeasure {p β : ℝ}
    (hp : 0 < p) (hβ : -1 < β) (c : ℂ) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    (β + 1) * ∫ z, ‖c * (1 - (starRingEnd ℂ) ζ * z) ^ ((-(2 * (β + 2) / p) : ℝ) : ℂ)‖ ^ p
        ∂weightedDiskAreaMeasure β =
      ‖c‖ ^ p * (1 - ‖ζ‖ ^ 2) ^ (-(β + 2)) := by
  let _ : Fact (-1 < β) := ⟨hβ⟩
  have hβ1 : 0 < β + 1 := by linarith
  have hζ_lt : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
  have h1ζ : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
  let ψ : ℂ → ℂ := fun z ↦ (z - ζ) / (1 - (starRingEnd ℂ) ζ * z)
  have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) := moebius_differentiableOn hζ_lt
  have hψ_maps : MapsTo ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := moebius_mapsTo_ball hζ_lt
  have hψ_bij : BijOn ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    refine ⟨hψ_maps, (moebius_leftInvOn hζ_lt).injOn, ?_⟩
    intro u hu
    refine ⟨(u - (-ζ)) / (1 - (starRingEnd ℂ) (-ζ) * u),
      moebius_mapsTo_ball (by simpa using hζ_lt) hu, ?_⟩
    simpa [ψ] using moebius_leftInvOn (a := -ζ) (by simpa using hζ_lt) hu
  have hpt : ∀ z ∈ ball (0 : ℂ) 1,
      ((1 - ‖z‖ ^ 2) ^ β) *
        ‖c * (1 - (starRingEnd ℂ) ζ * z) ^ ((-(2 * (β + 2) / p) : ℝ) : ℂ)‖ ^ p =
        ‖c‖ ^ p * (1 - ‖ζ‖ ^ 2) ^ (-(β + 2)) *
          ((1 - ‖ψ z‖ ^ 2) ^ β * ‖deriv ψ z‖ ^ 2) := fun z hz ↦ by
    have hden_ne : 1 - (starRingEnd ℂ) ζ * z ≠ 0 :=
      slitPlane_ne_zero (one_sub_conj_mul_mem_slitPlane' hζ_lt hz)
    have hden_pos : 0 < ‖1 - (starRingEnd ℂ) ζ * z‖ := norm_pos_iff.mpr hden_ne
    have hden_sq_pos : 0 < ‖1 - (starRingEnd ℂ) ζ * z‖ ^ 2 := sq_pos_of_pos hden_pos
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hcpow : ‖(1 - (starRingEnd ℂ) ζ * z) ^ ((-(2 * (β + 2) / p) : ℝ) : ℂ)‖ =
        ‖1 - (starRingEnd ℂ) ζ * z‖ ^ (-(2 * (β + 2) / p)) := by
      rw [Complex.norm_cpow_of_ne_zero hden_ne]
      simp
    have hnorm_p :
        ‖c * (1 - (starRingEnd ℂ) ζ * z) ^ ((-(2 * (β + 2) / p) : ℝ) : ℂ)‖ ^ p =
          ‖c‖ ^ p * ‖1 - (starRingEnd ℂ) ζ * z‖ ^ (-(2 * (β + 2))) := by
      rw [norm_mul, hcpow, Real.mul_rpow (norm_nonneg c) (Real.rpow_nonneg hden_pos.le _),
        ← Real.rpow_mul hden_pos.le, neg_mul, div_mul_cancel₀ (2 * (β + 2)) hp.ne']
    have hψ_1sq : 1 - ‖ψ z‖ ^ 2 =
        (1 - ‖ζ‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - (starRingEnd ℂ) ζ * z‖ ^ 2 :=
      one_sub_norm_moebius_sq' hden_ne
    have hderiv_ψ : ‖deriv ψ z‖ = (1 - ‖ζ‖ ^ 2) / ‖1 - (starRingEnd ℂ) ζ * z‖ ^ 2 := by
      rw [(moebius_hasDerivAt ζ z hden_ne).deriv, norm_div, norm_pow]
      congr 1
      have hζζ : (starRingEnd ℂ) ζ * ζ = ((‖ζ‖ ^ 2 : ℝ) : ℂ) := by simp [Complex.conj_mul']
      rw [hζζ, show (1 : ℂ) - ((‖ζ‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_of_nonneg h1ζ.le]
    rw [hnorm_p, hψ_1sq, hderiv_ψ,
      Real.div_rpow (mul_nonneg h1ζ.le h1z_pos.le) hden_sq_pos.le,
      Real.mul_rpow h1ζ.le h1z_pos.le, div_pow,
      Real.rpow_neg h1ζ.le,
      show (1 - ‖ζ‖ ^ 2) ^ (β + 2) = (1 - ‖ζ‖ ^ 2) ^ β * (1 - ‖ζ‖ ^ 2) ^ 2 by
        rw [Real.rpow_add h1ζ, Real.rpow_two],
      show ‖1 - (starRingEnd ℂ) ζ * z‖ ^ (-(2 * (β + 2))) =
        ((‖1 - (starRingEnd ℂ) ζ * z‖ ^ 2) ^ β * (‖1 - (starRingEnd ℂ) ζ * z‖ ^ 2) ^ 2)⁻¹ by
        rw [← Real.rpow_natCast ‖1 - (starRingEnd ℂ) ζ * z‖ 2,
          ← Real.rpow_mul hden_pos.le, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hden_pos.le,
          ← Real.rpow_add hden_pos, ← Real.rpow_neg hden_pos.le]
        congr 1
        ring]
    have hd1 : (‖1 - (starRingEnd ℂ) ζ * z‖ ^ 2) ^ β ≠ 0 :=
      (Real.rpow_pos_of_pos hden_sq_pos _).ne'
    have hζ1 : (1 - ‖ζ‖ ^ 2) ^ β ≠ 0 := (Real.rpow_pos_of_pos h1ζ _).ne'
    field_simp [hd1, hden_sq_pos.ne', hζ1, h1ζ.ne']
  rw [integral_weightedDiskAreaMeasure_eq]
  have hcongr : ∫ z, ((1 - ‖z‖ ^ 2) ^ β) •
        ‖c * (1 - (starRingEnd ℂ) ζ * z) ^ ((-(2 * (β + 2) / p) : ℝ) : ℂ)‖ ^ p ∂diskAreaMeasure =
      ‖c‖ ^ p * (1 - ‖ζ‖ ^ 2) ^ (-(β + 2)) *
        ∫ z, (1 - ‖ψ z‖ ^ 2) ^ β * ‖deriv ψ z‖ ^ 2 ∂diskAreaMeasure := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ by
      dsimp only
      rw [smul_eq_mul, hpt z hz])
  rw [hcongr, integral_diskAreaMeasure_eq]
  have hψ_at : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ ψ z :=
    fun z hz ↦ hψ_diff.differentiableAt (isOpen_ball.mem_nhds hz)
  have himg : ∫ z in ball (0 : ℂ) 1, (1 - ‖ψ z‖ ^ 2) ^ β * ‖deriv ψ z‖ ^ 2 =
      ∫ u in ball (0 : ℂ) 1, (1 - ‖u‖ ^ 2) ^ β := by
    conv_rhs => rw [← hψ_bij.image_eq]
    rw [integral_image_eq_integral_norm_deriv_sq_smul hψ_at
      isOpen_ball.measurableSet hψ_bij.injOn]
    exact setIntegral_congr_fun isOpen_ball.measurableSet fun z _ ↦ by
      simp [smul_eq_mul, mul_comm]
  rw [himg, ← integral_diskAreaMeasure_eq, integral_one_sub_norm_sq_rpow_diskAreaMeasure β]
  field_simp [hβ1.ne']

/-- **Equality on the extremal reproducing-kernel family**: for all `0 < p`, `-1 < β`, `c : ℂ`,
and `ζ ∈ Metric.ball (0 : ℂ) 1`, the function `f(z) = c * (1 - conj ζ * z) ^ (-2 * (β + 2) / p)`
satisfies exact equality in the contractive weighted Bergman inequality between
`weightedDiskAreaMeasure β` and `weightedDiskAreaMeasure (β + 1)`. -/
theorem integral_weightedDiskAreaMeasure_succ_eq_of_isKernel {p β : ℝ} (hp : 0 < p)
    (hβ : -1 < β) (c : ℂ) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    (β + 2) * ∫ z,
        ‖c * (1 - (starRingEnd ℂ) ζ * z) ^ ((-(2 * (β + 2) / p) : ℝ) : ℂ)‖ ^
          (p * (β + 3) / (β + 2)) ∂weightedDiskAreaMeasure (β + 1) =
      ((β + 1) * ∫ z,
        ‖c * (1 - (starRingEnd ℂ) ζ * z) ^ ((-(2 * (β + 2) / p) : ℝ) : ℂ)‖ ^ p
          ∂weightedDiskAreaMeasure β) ^ ((β + 3) / (β + 2)) := by
  have hβ2 : 0 < β + 2 := by linarith
  have hβ3 : 0 < β + 3 := by linarith
  have hq : 0 < p * (β + 3) / (β + 2) := div_pos (mul_pos hp hβ3) hβ2
  have hβ' : -1 < β + 1 := by linarith
  have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
  have h1ζ : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
  have hexp : (-(2 * ((β + 1) + 2) / (p * (β + 3) / (β + 2))) : ℝ) = -(2 * (β + 2) / p) := by
    field_simp [hp.ne', hβ2.ne', hβ3.ne']
    ring
  have hlhs :=
    integral_norm_rpow_const_mul_one_sub_conj_mul_cpow_weightedDiskAreaMeasure hq hβ' c hζ
  rw [hexp, show (β + 1) + 1 = β + 2 by ring, show (β + 1) + 2 = β + 3 by ring] at hlhs
  rw [hlhs, integral_norm_rpow_const_mul_one_sub_conj_mul_cpow_weightedDiskAreaMeasure hp hβ c hζ,
    Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) p) (Real.rpow_nonneg h1ζ.le _),
    ← Real.rpow_mul (norm_nonneg c), ← Real.rpow_mul h1ζ.le, mul_div_assoc]
  congr 2
  field_simp [hβ2.ne']

/-- **Sharpness of holomorphicity**: at `p = 1` and `β = 0`, there exists a smooth radial function
`f : ℂ → ℂ` (`f z = 1 - ‖z‖ ^ 2`) belonging to both `L^1(dA_0)` and `L^{3/2}(dA_1)` that
strictly violates the contractive weighted Bergman inequality
`2 * ∫ ‖f‖ ^ (3 / 2) dA_1 ≤ (∫ ‖f‖ dA_0) ^ (3 / 2)`. -/
theorem exists_smooth_memLp_not_weightedBergman_contractivity :
    ∃ f : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) f ∧
      MemLp f (ENNReal.ofReal 1) (weightedDiskAreaMeasure 0) ∧
      MemLp f (ENNReal.ofReal (3 / 2)) (weightedDiskAreaMeasure 1) ∧
      (∫ z, ‖f z‖ ∂weightedDiskAreaMeasure 0) ^ (3 / 2 : ℝ) <
        2 * ∫ z, ‖f z‖ ^ (3 / 2 : ℝ) ∂weightedDiskAreaMeasure 1 := by
  refine ⟨fun z ↦ ((1 - (z.re ^ 2 + z.im ^ 2) : ℝ) : ℂ), ?_, ?_, ?_, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp
      (contDiff_const.sub ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)))
  · let _ : Fact (-1 < (0 : ℝ)) := ⟨by norm_num⟩
    have hcont : Continuous (fun z : ℂ ↦ ((1 - (z.re ^ 2 + z.im ^ 2) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (continuous_const.sub ((Complex.continuous_re.pow 2).add (Complex.continuous_im.pow 2)))
    refine MemLp.of_bound
      (aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn hcont.continuousOn) 1 ?_
    filter_upwards [ae_mem_ball_weightedDiskAreaMeasure 0] with z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hnorm : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hnorm, Complex.norm_real, Real.norm_of_nonneg (by nlinarith [norm_nonneg z])]
    nlinarith [norm_nonneg z]
  · let _ : Fact (-1 < (1 : ℝ)) := ⟨by norm_num⟩
    have hcont : Continuous (fun z : ℂ ↦ ((1 - (z.re ^ 2 + z.im ^ 2) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (continuous_const.sub ((Complex.continuous_re.pow 2).add (Complex.continuous_im.pow 2)))
    refine MemLp.of_bound
      (aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn hcont.continuousOn) 1 ?_
    filter_upwards [ae_mem_ball_weightedDiskAreaMeasure 1] with z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hnorm : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hnorm, Complex.norm_real, Real.norm_of_nonneg (by nlinarith [norm_nonneg z])]
    nlinarith [norm_nonneg z]
  · have hnorm_eq : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := fun z ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hi0 : ∫ z, ‖(((1 - (z.re ^ 2 + z.im ^ 2) : ℝ) : ℂ))‖ ∂weightedDiskAreaMeasure 0 =
        1 / 2 := by
      let _ : Fact (-1 < (1 : ℝ)) := ⟨by norm_num⟩
      rw [weightedDiskAreaMeasure_zero]
      have hc : ∫ z, ‖(((1 - (z.re ^ 2 + z.im ^ 2) : ℝ) : ℂ))‖ ∂diskAreaMeasure =
          ∫ z, (1 - ‖z‖ ^ 2) ^ (1 : ℝ) ∂diskAreaMeasure :=
        integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ by
          dsimp only
          have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
          rw [hnorm_eq z, Complex.norm_real, Real.norm_of_nonneg (by nlinarith [norm_nonneg z]),
            Real.rpow_one])
      rw [hc, integral_one_sub_norm_sq_rpow_diskAreaMeasure 1]
      norm_num
    have hi1 : ∫ z, ‖(((1 - (z.re ^ 2 + z.im ^ 2) : ℝ) : ℂ))‖ ^ (3 / 2 : ℝ)
        ∂weightedDiskAreaMeasure 1 = 2 / 7 := by
      let _ : Fact (-1 < (5 / 2 : ℝ)) := ⟨by norm_num⟩
      rw [integral_weightedDiskAreaMeasure_eq]
      have hc : ∫ z, ((1 - ‖z‖ ^ 2) ^ (1 : ℝ)) •
            (‖(((1 - (z.re ^ 2 + z.im ^ 2) : ℝ) : ℂ))‖ ^ (3 / 2 : ℝ)) ∂diskAreaMeasure =
          ∫ z, (1 - ‖z‖ ^ 2) ^ (5 / 2 : ℝ) ∂diskAreaMeasure :=
        integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ by
          dsimp only
          have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
          have hpos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
          rw [smul_eq_mul, hnorm_eq z, Complex.norm_real, Real.norm_of_nonneg hpos.le,
            ← Real.rpow_add hpos]
          congr 1
          norm_num)
      rw [hc, integral_one_sub_norm_sq_rpow_diskAreaMeasure (5 / 2)]
      norm_num
    dsimp only
    rw [hi0, hi1]
    have hsq : ((1 / 2 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) < (2 * (2 / 7 : ℝ)) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq

/-- **Sharpness of the interior kernel condition `ζ ∈ Metric.ball (0 : ℂ) 1`**: for all
`0 < p` and `-1 < β`, at the boundary point `ζ = 1 ∈ Metric.sphere (0 : ℂ) 1` the holomorphic
function `z ↦ (1 - z) ^ (-2 * (β + 2) / p)` does not belong to
`MemLp _ (ENNReal.ofReal p) (weightedDiskAreaMeasure β)`. -/
theorem not_memLp_one_sub_cpow_weightedDiskAreaMeasure {p β : ℝ} (hp : 0 < p) (hβ : -1 < β) :
    ¬ MemLp (fun z : ℂ ↦ (1 - z) ^ ((-(2 * (β + 2) / p) : ℝ) : ℂ))
      (ENNReal.ofReal p) (weightedDiskAreaMeasure β) := by
  intro hmem
  have hpi : 0 < Real.pi := Real.pi_pos
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hint := hmem.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le, integrable_weightedDiskAreaMeasure_iff,
    integrable_diskAreaMeasure_iff] at hint
  have hball0 : IntegrableOn
      (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ β * ‖1 - z‖ ^ (-(2 * (β + 2)))) (ball (0 : ℂ) 1) volume := by
    refine hint.congr_fun (fun z hz ↦ ?_) isOpen_ball.measurableSet
    dsimp only
    have hne : 1 - z ≠ 0 := by
      intro heq
      have hz1 : z = 1 := (sub_eq_zero.mp heq).symm
      have h1 : ‖z‖ = 1 := by rw [hz1, norm_one]
      exact (mem_ball_zero_iff.mp hz).ne h1
    have hpos : 0 < ‖1 - z‖ := norm_pos_iff.mpr hne
    rw [smul_eq_mul, Complex.norm_cpow_of_ne_zero hne]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one]
    rw [← Real.rpow_mul hpos.le, neg_mul, div_mul_cancel₀ (2 * (β + 2)) hp.ne']
  have hball1 : IntegrableOn
      (fun w : ℂ ↦ (1 - ‖1 - w‖ ^ 2) ^ β * ‖w‖ ^ (-(2 * (β + 2)))) (ball (1 : ℂ) 1) volume := by
    have hmp : MeasurePreserving (fun w : ℂ ↦ 1 - w) volume volume :=
      Measure.measurePreserving_sub_left (volume : Measure ℂ) (1 : ℂ)
    have hemb : MeasurableEmbedding (fun w : ℂ ↦ 1 - w) :=
      (Homeomorph.subLeft (1 : ℂ)).measurableEmbedding
    have hpre : (fun w : ℂ ↦ 1 - w) ⁻¹' ball (0 : ℂ) 1 = ball (1 : ℂ) 1 := by
      ext w; simp [mem_ball, dist_eq_norm, norm_sub_rev]
    rw [IntegrableOn, ← hpre]
    have hcomp := (hmp.integrableOn_comp_preimage hemb).mpr hball0
    exact hcomp.congr_fun (fun w _ ↦ by simp) (isOpen_ball.measurableSet.preimage hemb.measurable)
  let cβ : ℝ := min 1 ((2 : ℝ) ^ β)
  have hcβ_pos : 0 < cβ := lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two β)
  let S : Set (ℝ × ℝ) := Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (-(Real.pi / 6)) (Real.pi / 6)
  have hS_sub : S ⊆ polarCoord.target :=
    Set.prod_mono Ioo_subset_Ioi_self (Ioo_subset_Ioo (by linarith) (by linarith))
  have hS_est : ∀ q ∈ S,
      Complex.polarCoord.symm q ∈ ball (1 : ℂ) 1 ∧
        q.1 ≤ 1 - ‖1 - Complex.polarCoord.symm q‖ ^ 2 ∧
        1 - ‖1 - Complex.polarCoord.symm q‖ ^ 2 ≤ 2 * q.1 := fun q ⟨⟨hr0, hr_half⟩, hθ⟩ ↦ by
    have hcos : 3 / 4 < Real.cos q.2 := by
      have habs : |q.2| < Real.pi / 6 := abs_lt.mpr hθ
      have hcos6 : Real.cos (Real.pi / 6) < Real.cos q.2 := by
        rw [← Real.cos_abs q.2]
        exact Real.strictAntiOn_cos ⟨abs_nonneg _, (habs.trans (by linarith)).le⟩
          ⟨by linarith, by linarith⟩ habs
      rw [Real.cos_pi_div_six] at hcos6
      have hsq3 : (3 / 2 : ℝ) < Real.sqrt 3 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have hcos_le : Real.cos q.2 ≤ 1 := Real.cos_le_one q.2
    have h1sub : 1 - ‖1 - Complex.polarCoord.symm q‖ ^ 2 =
        2 * q.1 * Real.cos q.2 - q.1 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.polarCoord_symm_apply, Complex.normSq_apply]
      have hre : (1 - (q.1 : ℂ) * ((Real.cos q.2 : ℂ) + (Real.sin q.2 : ℂ) * Complex.I)).re =
          1 - q.1 * Real.cos q.2 := by
        simp only [sub_re, mul_re, ofReal_re, ofReal_im, add_re, I_re, I_im, one_re, mul_im,
          add_im]
        ring
      have him : (1 - (q.1 : ℂ) * ((Real.cos q.2 : ℂ) + (Real.sin q.2 : ℂ) * Complex.I)).im =
          -(q.1 * Real.sin q.2) := by
        simp only [sub_im, mul_im, ofReal_re, ofReal_im, add_im, I_re, I_im, one_im, mul_re,
          add_re]
        ring
      rw [hre, him]
      nlinarith [Real.sin_sq_add_cos_sq q.2]
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, norm_sub_rev, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow]
      nlinarith
    · rw [h1sub]; nlinarith
    · rw [h1sub]; nlinarith [sq_nonneg q.1]
  have hfin : ∫⁻ w in ball (1 : ℂ) 1,
      ENNReal.ofReal ((1 - ‖1 - w‖ ^ 2) ^ β * ‖w‖ ^ (-(2 * (β + 2)))) < ∞ := by
    have hhf := hball1.hasFiniteIntegral
    rw [hasFiniteIntegral_def] at hhf
    refine (setLIntegral_congr_fun isOpen_ball.measurableSet fun w hw ↦ ?_).trans_lt hhf
    have hw1 : ‖1 - w‖ < 1 := by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hw
    have h1w : 0 ≤ 1 - ‖1 - w‖ ^ 2 := by nlinarith [norm_nonneg (1 - w)]
    rw [← ofReal_norm, Real.norm_of_nonneg
      (mul_nonneg (Real.rpow_nonneg h1w _) (Real.rpow_nonneg (norm_nonneg _) _))]
  have hlow_lt : ∫⁻ q in S, ENNReal.ofReal (cβ * q.1 ^ (-β - 3)) < ∞ := by
    refine (?_ : ∫⁻ q in S, ENNReal.ofReal (cβ * q.1 ^ (-β - 3)) ≤ _).trans_lt hfin
    calc
      ∫⁻ q in S, ENNReal.ofReal (cβ * q.1 ^ (-β - 3))
          = ∫⁻ q in polarCoord.target,
              S.indicator (fun q : ℝ × ℝ ↦ ENNReal.ofReal (cβ * q.1 ^ (-β - 3))) q := by
            rw [setLIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
              inter_eq_left.mpr hS_sub]
      _ ≤ ∫⁻ q in polarCoord.target,
            ENNReal.ofReal q.1 •
              (ball (1 : ℂ) 1).indicator
                (fun w : ℂ ↦ ENNReal.ofReal ((1 - ‖1 - w‖ ^ 2) ^ β * ‖w‖ ^ (-(2 * (β + 2)))))
                (Complex.polarCoord.symm q) := by
            refine setLIntegral_mono' polarCoord.open_target.measurableSet fun q _ ↦ ?_
            by_cases hqS : q ∈ S
            · obtain ⟨hmem1, hlo, hhi⟩ := hS_est q hqS
              have hr0 : 0 < q.1 := hqS.1.1
              rw [indicator_of_mem hqS, indicator_of_mem hmem1, smul_eq_mul,
                Complex.norm_polarCoord_symm, abs_of_pos hr0, ← ENNReal.ofReal_mul hr0.le]
              refine ENNReal.ofReal_le_ofReal ?_
              have hw_lb : cβ * q.1 ^ β ≤ (1 - ‖1 - Complex.polarCoord.symm q‖ ^ 2) ^ β := by
                by_cases hβ0 : 0 ≤ β
                · calc cβ * q.1 ^ β ≤ 1 * q.1 ^ β :=
                        mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hr0.le _)
                    _ = q.1 ^ β := one_mul _
                    _ ≤ (1 - ‖1 - Complex.polarCoord.symm q‖ ^ 2) ^ β :=
                        Real.rpow_le_rpow hr0.le hlo hβ0
                · push Not at hβ0
                  calc cβ * q.1 ^ β ≤ (2 : ℝ) ^ β * q.1 ^ β :=
                        mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hr0.le _)
                    _ = (2 * q.1) ^ β := (Real.mul_rpow zero_le_two hr0.le).symm
                    _ ≤ (1 - ‖1 - Complex.polarCoord.symm q‖ ^ 2) ^ β :=
                        Real.rpow_le_rpow_of_nonpos (hr0.trans_le hlo) hhi hβ0.le
              have hr_alg : q.1 * ((cβ * q.1 ^ β) * q.1 ^ (-(2 * (β + 2)))) =
                  cβ * q.1 ^ (-β - 3) := by
                calc q.1 * ((cβ * q.1 ^ β) * q.1 ^ (-(2 * (β + 2))))
                    = cβ * (q.1 ^ (1 : ℝ) * q.1 ^ β * q.1 ^ (-(2 * (β + 2)))) := by
                      rw [Real.rpow_one]; ring
                  _ = cβ * q.1 ^ (-β - 3) := by
                      rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]
                      congr 2; ring
              rw [← hr_alg]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hw_lb (Real.rpow_nonneg hr0.le _)) hr0.le
            · rw [indicator_of_notMem hqS]; exact bot_le
      _ = ∫⁻ w in ball (1 : ℂ) 1,
            ENNReal.ofReal ((1 - ‖1 - w‖ ^ 2) ^ β * ‖w‖ ^ (-(2 * (β + 2)))) := by
            rw [Complex.lintegral_comp_polarCoord_symm,
              lintegral_indicator isOpen_ball.measurableSet]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hlow_lt
  have hm : Measurable (fun q : ℝ × ℝ ↦ ENNReal.ofReal (cβ * q.1 ^ (-β - 3))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_fst.pow_const _))
  rw [lintegral_prod _ hm.aemeasurable] at hlow_lt
  simp_rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add] at hlow_lt
  have hmul_const : ∫⁻ r in Ioo (0 : ℝ) (1 / 2),
      ENNReal.ofReal (cβ * r ^ (-β - 3)) * ENNReal.ofReal (Real.pi / 6 + Real.pi / 6) =
      (∫⁻ r in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (cβ * r ^ (-β - 3))) *
        ENNReal.ofReal (Real.pi / 6 + Real.pi / 6) :=
    lintegral_mul_const _
      (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const _)))
  rw [hmul_const] at hlow_lt
  have hpi6 : ENNReal.ofReal (Real.pi / 6 + Real.pi / 6) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hrad_lt : ∫⁻ r in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (cβ * r ^ (-β - 3)) < ∞ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_mul hpi6] at hlow_lt
    exact lt_irrefl ⊤ hlow_lt
  have hrad_int : IntegrableOn (fun r : ℝ ↦ cβ * r ^ (-β - 3)) (Ioo (0 : ℝ) (1 / 2)) volume := by
    refine ⟨(measurable_const.mul (measurable_id.pow_const _)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    refine (setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_).trans_lt hrad_lt
    rw [← ofReal_norm, Real.norm_of_nonneg
      (mul_nonneg hcβ_pos.le (Real.rpow_nonneg hr.1.le _))]
  have hrad_int' : IntegrableOn (fun r : ℝ ↦ r ^ (-β - 3)) (Ioo (0 : ℝ) (1 / 2)) volume :=
    IntegrableOn.congr_fun (hrad_int.const_mul cβ⁻¹)
      (fun r _ ↦ by simp [inv_mul_cancel_left₀ hcβ_pos.ne']) measurableSet_Ioo
  have hlt := (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp
    hrad_int'
  linarith

end KernelAndSharpness

/-! ### 2. Contractive Weighted Bergman Corollaries (-1 < β) and BBHOP Specialization -/

section ContractiveCorollaries

/-- Target weighted Bergman `MemLp` membership from
`Complex.kulikov_weightedBergman_contractivity` for all `0 < p` and `-1 < β`. -/
theorem memLp_weightedDiskAreaMeasure_succ {p β : ℝ} (hp : 0 < p) (hβ : -1 < β) {f : ℂ → ℂ}
    (hf_holo : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf_lp : MemLp f (ENNReal.ofReal p) (weightedDiskAreaMeasure β)) :
    MemLp f (ENNReal.ofReal (p * (β + 3) / (β + 2))) (weightedDiskAreaMeasure (β + 1)) :=
  (kulikov_weightedBergman_contractivity hp hβ hf_holo hf_lp).1

/-- Contractive weighted Bergman integral inequality from
`Complex.kulikov_weightedBergman_contractivity` for all `0 < p` and `-1 < β`. -/
theorem integral_weightedDiskAreaMeasure_succ_le {p β : ℝ} (hp : 0 < p) (hβ : -1 < β) {f : ℂ → ℂ}
    (hf_holo : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf_lp : MemLp f (ENNReal.ofReal p) (weightedDiskAreaMeasure β)) :
    (β + 2) * ∫ z, ‖f z‖ ^ (p * (β + 3) / (β + 2)) ∂weightedDiskAreaMeasure (β + 1) ≤
      ((β + 1) * ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure β) ^ ((β + 3) / (β + 2)) :=
  (kulikov_weightedBergman_contractivity hp hβ hf_holo hf_lp).2.1

/-- Characterization of equality in the contractive weighted Bergman integral inequality from
`Complex.kulikov_weightedBergman_contractivity` for all `0 < p` and `-1 < β`. -/
theorem integral_weightedDiskAreaMeasure_succ_eq_iff {p β : ℝ} (hp : 0 < p) (hβ : -1 < β)
    {f : ℂ → ℂ} (hf_holo : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf_lp : MemLp f (ENNReal.ofReal p) (weightedDiskAreaMeasure β)) :
    (β + 2) * ∫ z, ‖f z‖ ^ (p * (β + 3) / (β + 2)) ∂weightedDiskAreaMeasure (β + 1) =
        ((β + 1) * ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure β) ^ ((β + 3) / (β + 2)) ↔
      ∃ c : ℂ, ∃ ζ ∈ ball (0 : ℂ) 1, ∀ z ∈ ball (0 : ℂ) 1,
        f z = c * (1 - (starRingEnd ℂ) ζ * z) ^ ((-(2 * (β + 2) / p) : ℝ) : ℂ) :=
  (kulikov_weightedBergman_contractivity hp hβ hf_holo hf_lp).2.2

/-- **Exponent-step monotonicity along `β(p) = (p / 2) * (α + 2) - 2`**: for `-1 < α`, `0 < p`,
and `-1 < (p / 2) * (α + 2) - 2`, any holomorphic `f` in
`L^p(weightedDiskAreaMeasure ((p / 2) * (α + 2) - 2))` belongs to
`L^{p + 2 / (α + 2)}(weightedDiskAreaMeasure (((p + 2 / (α + 2)) / 2) * (α + 2) - 2))` with
probability-normalized `L^{p'}` norm bounded by its probability-normalized `L^p` norm. -/
theorem rpow_integral_weightedDiskAreaMeasure_step_le {α p : ℝ} (hα : -1 < α) (hp : 0 < p)
    (hβ : -1 < p / 2 * (α + 2) - 2) {f : ℂ → ℂ}
    (hf_holo : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf_lp : MemLp f (ENNReal.ofReal p) (weightedDiskAreaMeasure (p / 2 * (α + 2) - 2))) :
    MemLp f (ENNReal.ofReal (p + 2 / (α + 2)))
        (weightedDiskAreaMeasure ((p + 2 / (α + 2)) / 2 * (α + 2) - 2)) ∧
      (((p + 2 / (α + 2)) / 2 * (α + 2) - 2 + 1) *
          ∫ z, ‖f z‖ ^ (p + 2 / (α + 2))
            ∂weightedDiskAreaMeasure ((p + 2 / (α + 2)) / 2 * (α + 2) - 2)) ^
          (1 / (p + 2 / (α + 2))) ≤
        ((p / 2 * (α + 2) - 2 + 1) *
          ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure (p / 2 * (α + 2) - 2)) ^ (1 / p) := by
  set p' : ℝ := p + 2 / (α + 2)
  set β : ℝ := p / 2 * (α + 2) - 2
  set β' : ℝ := p' / 2 * (α + 2) - 2
  have hα2 : 0 < α + 2 := by linarith
  have hβ1 : 0 < β + 1 := by linarith [hβ]
  have hβ2 : 0 < β + 2 := by linarith
  have hp' : 0 < p' := add_pos hp (div_pos zero_lt_two hα2)
  have hβ'_eq : β' = β + 1 := by
    dsimp only [β', β, p']
    field_simp [hα2.ne']
    ring
  have hq_eq : p * (β + 3) / (β + 2) = p' := by
    dsimp only [β, p']
    rw [show p / 2 * (α + 2) - 2 + 2 = p / 2 * (α + 2) by ring,
      show p / 2 * (α + 2) - 2 + 3 = p / 2 * (α + 2) + 1 by ring]
    field_simp [hp.ne', hα2.ne']
  obtain ⟨hmem, hle, _⟩ := kulikov_weightedBergman_contractivity hp hβ hf_holo hf_lp
  rw [hq_eq, ← hβ'_eq] at hmem
  refine ⟨hmem, ?_⟩
  have hle' : (β' + 1) * ∫ z, ‖f z‖ ^ p' ∂weightedDiskAreaMeasure β' ≤
      ((β + 1) * ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure β) ^ ((β + 3) / (β + 2)) := by
    rw [hβ'_eq, show β + 1 + 1 = β + 2 by ring, ← hq_eq]
    exact hle
  have hlhs_nn : 0 ≤ (β' + 1) * ∫ z, ‖f z‖ ^ p' ∂weightedDiskAreaMeasure β' :=
    mul_nonneg (by linarith [hβ'_eq, hβ1])
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hrhs_nn : 0 ≤ (β + 1) * ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure β :=
    mul_nonneg hβ1.le (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  calc ((β' + 1) * ∫ z, ‖f z‖ ^ p' ∂weightedDiskAreaMeasure β') ^ (1 / p')
      ≤ (((β + 1) * ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure β) ^ ((β + 3) / (β + 2))) ^
          (1 / p') :=
        Real.rpow_le_rpow hlhs_nn hle' (one_div_nonneg.mpr hp'.le)
    _ = ((β + 1) * ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure β) ^ (1 / p) := by
        rw [← Real.rpow_mul hrhs_nn]
        congr 1
        have hexp : (β + 3) / (β + 2) = p' / p := by
          rw [← hq_eq]
          field_simp [hp.ne', hβ2.ne']
        rw [hexp]
        field_simp [hp.ne', hp'.ne']

/-- **Historical specialization (Bayart–Brevig–Haimi–Ortega-Cerdà–Perfekt 2019, Theorem 19)**:
specializes `Complex.kulikov_weightedBergman_contractivity` from `-1 < β` to
`(Real.sqrt 17 - 7) / 4 < β`. -/
theorem bbhop_weightedBergman_contractivity {p β : ℝ} (hp : 0 < p)
    (hβ : (Real.sqrt 17 - 7) / 4 < β) {f : ℂ → ℂ}
    (hf_holo : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf_lp : MemLp f (ENNReal.ofReal p) (weightedDiskAreaMeasure β)) :
    MemLp f (ENNReal.ofReal (p * (β + 3) / (β + 2))) (weightedDiskAreaMeasure (β + 1)) ∧
      (β + 2) * ∫ z, ‖f z‖ ^ (p * (β + 3) / (β + 2)) ∂weightedDiskAreaMeasure (β + 1) ≤
        ((β + 1) * ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure β) ^ ((β + 3) / (β + 2)) ∧
      ((β + 2) * ∫ z, ‖f z‖ ^ (p * (β + 3) / (β + 2)) ∂weightedDiskAreaMeasure (β + 1) =
          ((β + 1) * ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure β) ^ ((β + 3) / (β + 2)) ↔
        ∃ c : ℂ, ∃ ζ ∈ ball (0 : ℂ) 1, ∀ z ∈ ball (0 : ℂ) 1,
          f z = c * (1 - (starRingEnd ℂ) ζ * z) ^ ((-(2 * (β + 2) / p) : ℝ) : ℂ)) := by
  have h4 : (4 : ℝ) < Real.sqrt 17 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact kulikov_weightedBergman_contractivity hp (by linarith) hf_holo hf_lp

end ContractiveCorollaries

/-! ### 3. Sharp Banach-Space Step Inclusion on `DiskWeightedBergmanSpace` -/

namespace DiskWeightedBergmanSpace

section StepInclusion

/-- When `1 ≤ p` and `-1 < β`, the target exponent `p * (β + 3) / (β + 2)` satisfies
`1 ≤ p * (β + 3) / (β + 2)`. -/
theorem one_le_stepExponent (p β : ℝ) [Fact (1 ≤ p)] (hβ : -1 < β) :
    1 ≤ p * (β + 3) / (β + 2) := by
  have hp1 : 1 ≤ p := Fact.out
  have hβ2 : 0 < β + 2 := by linarith
  rw [le_div_iff₀ hβ2]
  nlinarith

/-- Every `f : Complex.DiskWeightedBergmanSpace p β` (`1 ≤ p`, `-1 < β`) belongs to
`MemLp f (ENNReal.ofReal (p * (β + 3) / (β + 2))) (weightedDiskAreaMeasure (β + 1))`. -/
theorem memLp_succ (p β : ℝ) [Fact (1 ≤ p)] (hβ : -1 < β)
    (f : Complex.DiskWeightedBergmanSpace p β) :
    MemLp f (ENNReal.ofReal (p * (β + 3) / (β + 2))) (weightedDiskAreaMeasure (β + 1)) :=
  memLp_weightedDiskAreaMeasure_succ (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)) hβ
    f.differentiableOn f.memLp

/-- Underlying linear inclusion map from `Complex.DiskWeightedBergmanSpace p β` into
`Complex.DiskWeightedBergmanSpace (p * (β + 3) / (β + 2)) (β + 1)` for `-1 < β`. -/
@[expose] def stepInclusionLinearMap (p β : ℝ) [Fact (1 ≤ p)] (hβ : -1 < β) :
    Complex.DiskWeightedBergmanSpace p β →ₗ[ℂ]
      Complex.DiskWeightedBergmanSpace (p * (β + 3) / (β + 2)) (β + 1) where
  toFun f := ⟨f, f.differentiableOn, memLp_succ p β hβ f, fun _ hz ↦ f.eq_zero_of_notMem hz⟩
  map_add' _ _ := by ext z _; simp
  map_smul' _ _ := by ext z _; simp

variable (p β : ℝ) [Fact (1 ≤ p)] [Fact (1 ≤ p * (β + 3) / (β + 2))]

/-- Pointwise norm bound for `stepInclusionLinearMap`:
`‖ι(f)‖ ≤ (β + 1) ^ (1 / p) * (β + 2) ^ (-(1 / q)) * ‖f‖` where `q = p * (β + 3) / (β + 2)`. -/
theorem norm_stepInclusionLinearMap_le (hβ : -1 < β) (f : Complex.DiskWeightedBergmanSpace p β) :
    ‖stepInclusionLinearMap p β hβ f‖ ≤
      (β + 1) ^ (1 / p) * (β + 2) ^ (-(1 / (p * (β + 3) / (β + 2)))) * ‖f‖ := by
  set q : ℝ := p * (β + 3) / (β + 2)
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one (one_le_stepExponent p β hβ)
  have hβ1 : 0 < β + 1 := by linarith
  have hβ2 : 0 < β + 2 := by linarith
  have hβ3 : 0 < β + 3 := by linarith
  have hle := integral_weightedDiskAreaMeasure_succ_le hp0 hβ f.differentiableOn f.memLp
  have hlhs : ∫ z, ‖f z‖ ^ q ∂weightedDiskAreaMeasure (β + 1) =
      ‖stepInclusionLinearMap p β hβ f‖ ^ q := by
    rw [Complex.DiskWeightedBergmanSpace.norm_rpow_eq_integral]
    rfl
  have hrhs : ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure β = ‖f‖ ^ p :=
    (Complex.DiskWeightedBergmanSpace.norm_rpow_eq_integral f).symm
  rw [hlhs, hrhs] at hle
  have hpow_le : ‖stepInclusionLinearMap p β hβ f‖ ^ q ≤
      (β + 2)⁻¹ * (((β + 1) * ‖f‖ ^ p) ^ ((β + 3) / (β + 2))) := by
    rw [inv_mul_eq_div, le_div_iff₀ hβ2, mul_comm]
    exact hle
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) q) hpow_le
    (one_div_nonneg.mpr hq0.le)
  rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq0.ne', Real.rpow_one] at h1
  refine h1.trans_eq ?_
  have hexp_q : (β + 3) / (β + 2) * (1 / q) = 1 / p := by
    dsimp only [q]
    field_simp [hp0.ne', hβ2.ne', hβ3.ne']
  rw [Real.mul_rpow (inv_nonneg.mpr hβ2.le)
      (Real.rpow_nonneg (mul_nonneg hβ1.le (Real.rpow_nonneg (norm_nonneg f) p)) _),
    Real.inv_rpow hβ2.le, ← Real.rpow_neg hβ2.le,
    ← Real.rpow_mul (mul_nonneg hβ1.le (Real.rpow_nonneg (norm_nonneg f) p)),
    hexp_q, Real.mul_rpow hβ1.le (Real.rpow_nonneg (norm_nonneg f) p),
    ← Real.rpow_mul (norm_nonneg f), mul_one_div_cancel hp0.ne', Real.rpow_one]
  ring

/-- **Bounded $\mathbb{C}$-linear weighted Bergman step inclusion**
$\iota_{p, \beta} : A_\beta^p(\mathbb{D}) \hookrightarrow
  A_{\beta + 1}^{p(\beta + 3)/(\beta + 2)}(\mathbb{D})$
for `1 ≤ p` and `-1 < β`. -/
@[expose] def stepInclusion (hβ : -1 < β) :
    Complex.DiskWeightedBergmanSpace p β →L[ℂ]
      Complex.DiskWeightedBergmanSpace (p * (β + 3) / (β + 2)) (β + 1) :=
  (stepInclusionLinearMap p β hβ).mkContinuous
    ((β + 1) ^ (1 / p) * (β + 2) ^ (-(1 / (p * (β + 3) / (β + 2)))))
    (norm_stepInclusionLinearMap_le p β hβ)

/-- Pointwise evaluation of `DiskWeightedBergmanSpace.stepInclusion`. -/
@[simp]
theorem stepInclusion_apply (hβ : -1 < β)
    (f : Complex.DiskWeightedBergmanSpace p β) (z : ℂ) :
    stepInclusion p β hβ f z = f z := rfl

/-- **Exact operator norm of `DiskWeightedBergmanSpace.stepInclusion`**:
`‖stepInclusion p β hβ‖ = (β + 1) ^ (1 / p) * (β + 2) ^ (-(1 / (p * (β + 3) / (β + 2))))`. -/
theorem norm_stepInclusion (hβ : -1 < β) :
    ‖stepInclusion p β hβ‖ =
      (β + 1) ^ (1 / p) * (β + 2) ^ (-(1 / (p * (β + 3) / (β + 2)))) := by
  set q : ℝ := p * (β + 3) / (β + 2)
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one (one_le_stepExponent p β hβ)
  have hβ1 : 0 < β + 1 := by linarith
  have hβ2 : 0 < β + 2 := by linarith
  have : Fact (-1 < β) := ⟨by linarith⟩
  have : Fact (-1 < β + 1) := ⟨by linarith⟩
  have hhi : ‖stepInclusion p β hβ‖ ≤
      (β + 1) ^ (1 / p) * (β + 2) ^ (-(1 / q)) :=
    LinearMap.mkContinuous_norm_le _
      (mul_nonneg (Real.rpow_nonneg hβ1.le _) (Real.rpow_nonneg hβ2.le _)) _
  refine le_antisymm hhi ?_
  let k : Complex.DiskWeightedBergmanSpace p β :=
    Complex.DiskWeightedBergmanSpace.compTestKernel p β (mem_ball_self zero_lt_one)
  have hk_norm : ‖k‖ = 1 :=
    Complex.DiskWeightedBergmanSpace.norm_compTestKernel p β (mem_ball_self zero_lt_one)
  have hk_img_pow : ‖stepInclusion p β hβ k‖ ^ q =
      ((β + 1) ^ (1 / p) * (β + 2) ^ (-(1 / q))) ^ q := by
    rw [Complex.DiskWeightedBergmanSpace.norm_rpow_eq_integral]
    have hc : ∫ z, ‖stepInclusion p β hβ k z‖ ^ q ∂weightedDiskAreaMeasure (β + 1) =
        ∫ z, ((β + 1) ^ (q / p)) * (1 : ℝ) ∂weightedDiskAreaMeasure (β + 1) :=
      integral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure (β + 1)).mono fun z hz ↦ by
        dsimp only
        rw [stepInclusion_apply,
          Complex.DiskWeightedBergmanSpace.compTestKernel_apply_of_mem
            p β (mem_ball_self zero_lt_one) hz]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
          Real.one_rpow, mul_one, map_zero, zero_mul, one_cpow]
        rw [Complex.norm_of_nonneg (Real.rpow_nonneg hβ1.le _), ← Real.rpow_mul hβ1.le,
          one_div_mul_eq_div])
    rw [hc, integral_const_mul, integral_weightedDiskAreaMeasure_eq,
      show (fun z : ℂ ↦ ((1 - ‖z‖ ^ 2) ^ (β + 1)) • (1 : ℝ)) =
        fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ (β + 1) by ext z; simp,
      integral_one_sub_norm_sq_rpow_diskAreaMeasure (β + 1),
      show (β + 1) + 1 = β + 2 by ring,
      Real.mul_rpow (Real.rpow_nonneg hβ1.le _) (Real.rpow_nonneg hβ2.le _),
      ← Real.rpow_mul hβ1.le, one_div_mul_eq_div, ← Real.rpow_mul hβ2.le,
      neg_mul, one_div_mul_cancel hq0.ne', Real.rpow_neg hβ2.le, Real.rpow_one]
  have hk_img : ‖stepInclusion p β hβ k‖ = (β + 1) ^ (1 / p) * (β + 2) ^ (-(1 / q)) :=
    Real.rpow_left_injOn hq0.ne' (norm_nonneg _)
      (mul_nonneg (Real.rpow_nonneg hβ1.le _) (Real.rpow_nonneg hβ2.le _)) hk_img_pow
  calc (β + 1) ^ (1 / p) * (β + 2) ^ (-(1 / q))
      = ‖stepInclusion p β hβ k‖ := hk_img.symm
    _ ≤ ‖stepInclusion p β hβ‖ * ‖k‖ := (stepInclusion p β hβ).le_opNorm k
    _ = ‖stepInclusion p β hβ‖ := by rw [hk_norm, mul_one]

end StepInclusion

end DiskWeightedBergmanSpace

end PaperLib.Analysis.Complex.DiskSpace
