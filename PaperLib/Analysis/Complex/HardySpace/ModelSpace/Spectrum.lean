/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.ModelSpace.CompressedShift

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Spectrum of the Compressed Shift (Livšic–Moeller Theorem)

This module proves the Livšic–Moeller spectral description for the compressed shift $S_\theta$
associated to an inner multiplier $\theta \in H^\infty(\mathbb{T})$:
1. $\sigma(S_\theta) \subseteq \overline{\mathbb{D}}$.
2. Inside the open disk $\mathbb{D}$, $\overline{w} \in \sigma_p(S_\theta^*) \iff
   w \in \sigma_p(S_\theta) \iff w \in \sigma(S_\theta) \iff F_{T_\theta e_0}(w) = 0$.
3. On the unit circle $\partial\mathbb{D}$, any point $w_0 \in S^1$ across which $F_{T_\theta e_0}$
   admits a holomorphic continuation lies outside $\sigma(S_\theta)$.
4. Concrete spectra for $\theta = 1$, monomials $e_n$, and atomic singular inner functions
   $S_c$ ($c > 0$).

## Main declarations

- `HardyModelSpace.spectrum_compressedShift_subset_closedBall`:
  $\sigma(S_\theta) \subseteq \overline{\mathbb{D}}$.
- `HardyModelSpace.mem_pointSpectrum_adjoint_compressedShift_iff_of_norm_lt_one`:
  $\overline{w} \in \sigma_p(S_\theta^*) \iff F_{T_\theta e_0}(w) = 0$ for $|w| < 1$.
- `HardyModelSpace.mem_pointSpectrum_compressedShift_iff_of_norm_lt_one`:
  $w \in \sigma_p(S_\theta) \iff F_{T_\theta e_0}(w) = 0$ for $|w| < 1$.
- `HardyModelSpace.mem_spectrum_compressedShift_iff_of_norm_lt_one`:
  $w \in \sigma(S_\theta) \iff F_{T_\theta e_0}(w) = 0$ for $|w| < 1$.
- `HardyModelSpace.not_mem_spectrum_compressedShift_of_analyticAt_sphere`:
  analytic continuation across $w_0 \in S^1$ excludes $w_0$ from $\sigma(S_\theta)$.
- `HardyModelSpace.spectrum_compressedShift_one`,
  `HardyModelSpace.spectrum_compressedShift_fourierLp_natCast`,
  `HardyModelSpace.spectrum_compressedShift_atomicSingularInner`.
-/

public section
noncomputable section

open MeasureTheory Filter Metric Set
open scoped ENNReal InnerProductSpace ComplexConjugate Topology

namespace HardyModelSpace

open TauCeti

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev LinfT := Lp ℂ ∞ μT

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma cont_toC : Continuous toC :=
  continuous_subtype_val.comp (AddCircle.continuous_toCircle (T := 1))

private def radialSeq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private lemma radialSeq_pos (n : ℕ) : 0 < radialSeq n := by
  dsimp only [radialSeq]
  have h : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [sub_pos, div_lt_one (by linarith)]
  linarith

private lemma radialSeq_lt_one (n : ℕ) : radialSeq n < 1 := by
  dsimp only [radialSeq]
  linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]

private lemma tendsto_radialSeq : Tendsto radialSeq atTop (𝓝 1) := by
  change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

private lemma coe_toeplitz_hardyBasis_zero_ae {θ : LinfT} (hθ : θ ∈ hardyMultiplierAlgebra) :
    ((toeplitz θ (hardyBasis 0) : HardySpace) : L2T) =ᵐ[μT] (θ : UnitAddCircle → ℂ) := by
  rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ]
  filter_upwards [Lp.multiplicationOperator_ae θ ((hardyBasis 0 : HardySpace) : L2T),
    coeFn_fourierLp (T := 1) 2 0] with t ht h0
  rw [ht, coe_hardyBasis, coe_fourierBasis]
  simp only [Nat.cast_zero]
  rw [h0, fourier_zero, smul_eq_mul, mul_one]

private lemma exists_radialSeq_diskFunction_tendsto_ae {θ : LinfT}
    (hθ : θ ∈ hardyMultiplierAlgebra) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ t : UnitAddCircle ∂μT,
        Tendsto (fun k ↦ (toeplitz θ (hardyBasis 0)).diskFunction
          ((radialSeq (ns k) : ℂ) * toC t)) atTop (𝓝 (θ t)) := by
  let x := toeplitz θ (hardyBasis 0)
  have hlim : Tendsto (fun n : ℕ ↦
      eLpNorm (fun t ↦ x.diskFunction (radialSeq n * toC t) -
        ((x : HardySpace) : L2T) t) 2 μT) atTop (𝓝 0) :=
    x.tendsto_eLpNorm_diskFunction_sub.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within radialSeq tendsto_radialSeq
        (Eventually.of_forall fun n ↦ radialSeq_lt_one n))
  have hmeas : TendstoInMeasure μT
      (fun n t ↦ x.diskFunction (radialSeq n * toC t)) atTop (x : L2T) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero hlim
  obtain ⟨ns, hns_mono, hns_ae⟩ := hmeas.exists_seq_tendsto_ae
  refine ⟨ns, hns_mono, ?_⟩
  filter_upwards [hns_ae, coe_toeplitz_hardyBasis_zero_ae hθ] with t htn htx
  dsimp only [x] at htn
  simpa [htx] using htn

private lemma diskFunction_hardyBasis_zero (w : ℂ) :
    (hardyBasis 0).diskFunction w = 1 := by
  simp [HardySpace.diskFunction_hardyBasis]

private lemma diskFunction_sub {x y : HardySpace} {w : ℂ} (hw : ‖w‖ < 1) :
    (x - y).diskFunction w = x.diskFunction w - y.diskFunction w := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ y, HardySpace.diskFunction_add _ _ hw,
    HardySpace.diskFunction_smul, neg_one_mul, sub_eq_add_neg]

private lemma algebraMap_sub_compressedShift_eq_compressedMultiplier
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (w₀ : ℂ) :
    algebraMap ℂ (hardyModelSpace θ →L[ℂ] hardyModelSpace θ) w₀ - compressedShift θ =
      compressedMultiplier θ (algebraMap ℂ LinfT w₀ - fourierLp (T := 1) ∞ 1) := by
  refine ContinuousLinearMap.ext fun v ↦ Subtype.ext ?_
  rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
    Submodule.coe_sub, Submodule.coe_smul, coe_compressedShift_apply,
    compressedMultiplier_apply, Submodule.coe_orthogonalProjectionOnto_apply]
  have htoe : toeplitz (algebraMap ℂ LinfT w₀ - fourierLp (T := 1) ∞ 1) (v : HardySpace) =
      w₀ • (v : HardySpace) - hardyShift (v : HardySpace) := by
    rw [map_sub, sub_apply, toeplitz_algebraMap, smul_apply,
      ContinuousLinearMap.id_apply, hardyShift_def]
  rw [htoe, map_sub, map_smul, Submodule.starProjection_mem_subspace_eq_self v]

private lemma not_mem_spectrum_compressedShift_of_sub_mul_eq
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    {w₀ c : ℂ} (hc : c ≠ 0) {ψ : LinfT} (hψ : ψ ∈ hardyMultiplierAlgebra)
    (hmul : (algebraMap ℂ LinfT w₀ - fourierLp (T := 1) ∞ 1) * ψ =
      algebraMap ℂ LinfT c - θ) :
    w₀ ∉ spectrum ℂ (compressedShift θ) := by
  rw [spectrum.mem_iff, not_not, algebraMap_sub_compressedShift_eq_compressedMultiplier w₀]
  have hfw : algebraMap ℂ LinfT w₀ - fourierLp (T := 1) ∞ 1 ∈ hardyMultiplierAlgebra :=
    sub_mem (algebraMap_mem hardyMultiplierAlgebra w₀)
      ((fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one)
  have hrhs : compressedMultiplier θ (algebraMap ℂ LinfT c - θ) =
      c • ContinuousLinearMap.id ℂ (hardyModelSpace θ) := by
    have hsub : compressedMultiplier θ (algebraMap ℂ LinfT c - θ) =
        compressedMultiplier θ (algebraMap ℂ LinfT c) - compressedMultiplier θ θ := by
      refine ContinuousLinearMap.ext fun v ↦ Subtype.ext ?_
      rw [sub_apply, compressedMultiplier_apply, compressedMultiplier_apply,
        compressedMultiplier_apply, Submodule.coe_sub,
        Submodule.coe_orthogonalProjectionOnto_apply,
        Submodule.coe_orthogonalProjectionOnto_apply,
        Submodule.coe_orthogonalProjectionOnto_apply,
        map_sub (toeplitz : LinfT →L[ℂ] HardySpace →L[ℂ] HardySpace),
        sub_apply, map_sub]
    rw [hsub, compressedMultiplier_algebraMap, compressedMultiplier_self, sub_zero]
  have hAB : compressedMultiplier θ (algebraMap ℂ LinfT w₀ - fourierLp (T := 1) ∞ 1) *
      (c⁻¹ • compressedMultiplier θ ψ) = 1 := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_smul,
      ← ContinuousLinearMap.mul_def,
      ← compressedMultiplier_mul hθ.mem_hardyMultiplierAlgebra hfw hψ,
      hmul, hrhs, smul_smul, inv_mul_cancel₀ hc, one_smul, ContinuousLinearMap.one_def]
  have hBA : (c⁻¹ • compressedMultiplier θ ψ) *
      compressedMultiplier θ (algebraMap ℂ LinfT w₀ - fourierLp (T := 1) ∞ 1) = 1 := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.smul_comp,
      ← ContinuousLinearMap.mul_def,
      ← compressedMultiplier_mul hθ.mem_hardyMultiplierAlgebra hψ hfw,
      mul_comm ψ _, hmul, hrhs, smul_smul, inv_mul_cancel₀ hc, one_smul,
      ContinuousLinearMap.one_def]
  exact ⟨⟨_, _, hAB, hBA⟩, rfl⟩

/-! ### Livšic–Moeller Spectrum Theorem for Compressed Shifts -/

section Spectrum

/-- The spectrum of every compressed shift $S_\theta$ lies inside the closed unit disk
$\overline{\mathbb{D}}$. -/
theorem spectrum_compressedShift_subset_closedBall
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    spectrum ℂ (compressedShift θ) ⊆ Metric.closedBall 0 1 := by
  refine (spectrum.subset_closedBall_norm_mul (compressedShift θ)).trans
    (Metric.closedBall_subset_closedBall ?_)
  have h1 : ‖(1 : hardyModelSpace θ →L[ℂ] hardyModelSpace θ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  calc ‖compressedShift θ‖ * ‖(1 : hardyModelSpace θ →L[ℂ] hardyModelSpace θ)‖
      ≤ 1 * 1 := mul_le_mul (norm_compressedShift_le θ) h1 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Inside $\mathbb{D}$, $\overline{w}$ is an eigenvalue of $S_\theta^*$ if and only if
$F_{T_\theta e_0}(w) = 0$. -/
theorem mem_pointSpectrum_adjoint_compressedShift_iff_of_norm_lt_one
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : θ ∈ hardyMultiplierAlgebra)
    {w : ℂ} (hw : ‖w‖ < 1) :
    (∃ v : hardyModelSpace θ, v ≠ 0 ∧
      ContinuousLinearMap.adjoint (compressedShift θ) v = starRingEnd ℂ w • v) ↔
        (toeplitz θ (hardyBasis 0)).diskFunction w = 0 := by
  let wBall : Metric.ball (0 : ℂ) 1 := ⟨w, mem_ball_zero_iff.mpr hw⟩
  constructor
  · rintro ⟨v, hv_ne, hv_eq⟩
    have hv_adj : ContinuousLinearMap.adjoint hardyShift (v : HardySpace) =
        starRingEnd ℂ w • (v : HardySpace) := by
      have h := congrArg (fun x : hardyModelSpace θ ↦ (x : HardySpace)) hv_eq
      rwa [coe_adjoint_compressedShift_apply hθ] at h
    have hcoeff (n : ℕ) :
        hardyBasis.repr (v : HardySpace) n =
          (starRingEnd ℂ w) ^ n * hardyBasis.repr (v : HardySpace) 0 := by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [← hardyBasis_repr_adjoint_hardyShift, hv_adj, map_smul, lp.coeFn_smul,
          Pi.smul_apply, smul_eq_mul, ih, pow_succ']
        ring
    let c0 : ℂ := hardyBasis.repr (v : HardySpace) 0
    have hv_eq_k : (v : HardySpace) = c0 • HardySpace.reproducingKernel wBall := by
      apply hardyBasis.repr.injective
      ext n
      rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        HardySpace.hardyBasis_repr_reproducingKernel, hcoeff n, mul_comm]
    have hc0 : c0 ≠ 0 := by
      intro h0
      apply hv_ne
      apply Subtype.ext
      rw [hv_eq_k, h0, zero_smul, Submodule.coe_zero]
    have hmem : HardySpace.reproducingKernel wBall ∈ hardyModelSpace θ := by
      have hv_mem := (hardyModelSpace θ).smul_mem c0⁻¹ v.property
      rw [hv_eq_k, smul_smul, inv_mul_cancel₀ hc0, one_smul] at hv_mem
      exact hv_mem
    exact (reproducingKernel_mem_hardyModelSpace_iff hθ wBall).mp hmem
  · intro h0
    have hmem := (reproducingKernel_mem_hardyModelSpace_iff hθ wBall).mpr h0
    refine ⟨⟨HardySpace.reproducingKernel wBall, hmem⟩, ?_, ?_⟩
    · intro hz
      apply HardySpace.reproducingKernel_ne_zero wBall
      exact congrArg (fun x : hardyModelSpace θ ↦ (x : HardySpace)) hz
    · apply Subtype.ext
      rw [coe_adjoint_compressedShift_apply hθ]
      apply hardyBasis.repr.injective
      ext n
      rw [hardyBasis_repr_adjoint_hardyShift, Submodule.coe_smul, map_smul, lp.coeFn_smul,
        Pi.smul_apply, smul_eq_mul, HardySpace.hardyBasis_repr_reproducingKernel,
        HardySpace.hardyBasis_repr_reproducingKernel, pow_succ']

/-- Inside $\mathbb{D}$, $w$ is an eigenvalue of $S_\theta$ if and only if
$F_{T_\theta e_0}(w) = 0$. -/
theorem mem_pointSpectrum_compressedShift_iff_of_norm_lt_one
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    {w : ℂ} (hw : ‖w‖ < 1) :
    (∃ v : hardyModelSpace θ, v ≠ 0 ∧ compressedShift θ v = w • v) ↔
      (toeplitz θ (hardyBasis 0)).diskFunction w = 0 := by
  rw [← mem_pointSpectrum_adjoint_compressedShift_iff_of_norm_lt_one
    hθ.mem_hardyMultiplierAlgebra hw]
  constructor
  · rintro ⟨v, hv_ne, hv_eq⟩
    refine ⟨modelConjugation θ hθ v, ?_, ?_⟩
    · intro hz
      apply hv_ne
      have hnorm : ‖v‖ = 0 := by rw [← (modelConjugation θ hθ).norm_map, hz, norm_zero]
      exact norm_eq_zero.mp hnorm
    · rw [← modelConjugation_compressedShift, hv_eq, map_smulₛₗ]
  · rintro ⟨u, hu_ne, hu_eq⟩
    refine ⟨modelConjugation θ hθ u, ?_, ?_⟩
    · intro hz
      apply hu_ne
      have h := congrArg (modelConjugation θ hθ) hz
      simpa only [modelConjugation_modelConjugation, map_zero] using h
    · have h := congrArg (modelConjugation θ hθ) (modelConjugation_compressedShift hθ
        (modelConjugation θ hθ u))
      rw [modelConjugation_modelConjugation, modelConjugation_modelConjugation] at h
      rw [h, hu_eq, map_smulₛₗ, Complex.conj_conj]

/-- **Livšic–Moeller theorem inside $\mathbb{D}$.** For $|w| < 1$,
$w \in \sigma(S_\theta) \iff w \in \sigma_p(S_\theta) \iff F_{T_\theta e_0}(w) = 0$. -/
theorem mem_spectrum_compressedShift_iff_of_norm_lt_one
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    {w : ℂ} (hw : ‖w‖ < 1) :
    w ∈ spectrum ℂ (compressedShift θ) ↔ (toeplitz θ (hardyBasis 0)).diskFunction w = 0 := by
  constructor
  · intro hw_spec
    by_contra hne
    let Fθ : ℂ → ℂ := (toeplitz θ (hardyBasis 0)).diskFunction
    have hFθ_diff : DifferentiableOn ℂ Fθ (Metric.ball 0 1) :=
      HardySpace.differentiableOn_diskFunction _
    have hFθ_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖Fθ z‖ ≤ 1 := fun z hz ↦ by
      simpa [hθ.norm_eq_one] using
        norm_diskFunction_toeplitz_hardyBasis_zero_le hθ.mem_hardyMultiplierAlgebra hz
    let Q' : ℂ → ℂ := dslope Fθ w
    have hQ'_diff : DifferentiableOn ℂ Q' (Metric.ball 0 1) :=
      (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds
        (mem_ball_zero_iff.mpr hw))).mpr hFθ_diff
    have hQ'_eq (z : ℂ) (hz : z ≠ w) : Q' z = (Fθ w - Fθ z) / (w - z) := by
      dsimp only [Q']
      rw [dslope_of_ne Fθ hz, slope_def_field, ← neg_div_neg_eq, neg_sub, neg_sub]
    obtain ⟨r, hr0, hr_ball⟩ : ∃ r : ℝ, 0 < r ∧ Metric.closedBall w r ⊆ Metric.ball 0 1 := by
      refine ⟨(1 - ‖w‖) / 2, by linarith, fun z hz ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      rw [mem_ball_zero_iff]
      linarith [norm_le_norm_add_norm_sub' z w]
    obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall w r).bddAbove_image
      (hQ'_diff.continuousOn.mono hr_ball).norm
    let M : ℝ := max M₁ (2 / r)
    have hQ'_bound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖Q' z‖ ≤ M := by
      intro z hz
      by_cases hzr : z ∈ Metric.closedBall w r
      · exact (hM₁ ⟨z, hzr, rfl⟩).trans (le_max_left _ _)
      · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hzr
        have hzw : z ≠ w := fun h0 ↦ by rw [h0, sub_self, norm_zero] at hzr; linarith
        rw [hQ'_eq z hzw, norm_div]
        have hnum : ‖Fθ w - Fθ z‖ ≤ 2 := by
          calc ‖Fθ w - Fθ z‖ ≤ ‖Fθ w‖ + ‖Fθ z‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := add_le_add (hFθ_le w (mem_ball_zero_iff.mpr hw)) (hFθ_le z hz)
            _ = 2 := by norm_num
        have hdiv : ‖Fθ w - Fθ z‖ / ‖w - z‖ ≤ 2 / r :=
          div_le_div₀ (by positivity) hnum hr0 (by rw [norm_sub_rev]; exact hzr.le)
        exact hdiv.trans (le_max_right _ _)
    let ψ_fn : UnitAddCircle → ℂ := fun t ↦ (Fθ w - θ t) / (w - toC t)
    have hden_pos (t : UnitAddCircle) : 1 - ‖w‖ ≤ ‖w - toC t‖ := by
      have := norm_sub_norm_le (toC t) w
      rw [Circle.norm_coe, norm_sub_rev] at this
      exact this
    have hden_ne (t : UnitAddCircle) : w - toC t ≠ 0 := by
      intro h0
      have hpos : 0 < 1 - ‖w‖ := by linarith
      have hle := hden_pos t
      rw [h0, norm_zero] at hle
      linarith
    have hψ_meas : AEStronglyMeasurable ψ_fn μT :=
      ((aestronglyMeasurable_const.sub (Lp.aestronglyMeasurable θ)).aemeasurable.div
        (continuous_const.sub cont_toC).measurable.aemeasurable).aestronglyMeasurable
    have hψ_memLp : MemLp ψ_fn ∞ μT := by
      refine memLp_top_of_bound hψ_meas (2 / (1 - ‖w‖)) ?_
      filter_upwards [hθ.ae_norm_eq_one] with t ht
      dsimp only [ψ_fn]
      rw [norm_div]
      have hnum : ‖Fθ w - θ t‖ ≤ 2 := by
        calc ‖Fθ w - θ t‖ ≤ ‖Fθ w‖ + ‖θ t‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (hFθ_le w (mem_ball_zero_iff.mpr hw)) ht.le
          _ = 2 := by norm_num
      exact div_le_div₀ (by positivity) hnum (by linarith) (hden_pos t)
    let ψ : LinfT := hψ_memLp.toLp ψ_fn
    obtain ⟨ns, hns_mono, hns_ae⟩ := exists_radialSeq_diskFunction_tendsto_ae
      hθ.mem_hardyMultiplierAlgebra
    let rn (k : ℕ) : ℝ := radialSeq (ns k)
    have hrn_pos (k : ℕ) : 0 < rn k := radialSeq_pos (ns k)
    have hrn_lt (k : ℕ) : rn k < 1 := radialSeq_lt_one (ns k)
    have hrn_lim : Tendsto rn atTop (𝓝 1) := tendsto_radialSeq.comp hns_mono.tendsto_atTop
    have hae_lim : ∀ᵐ t : UnitAddCircle ∂μT,
        Tendsto (fun k ↦ Q' ((rn k : ℂ) * toC t)) atTop (𝓝 (ψ t)) := by
      filter_upwards [hns_ae, hψ_memLp.coeFn_toLp] with t htn htψ
      have hlim_sub : Tendsto (fun k ↦ w - (rn k : ℂ) * toC t) atTop (𝓝 (w - toC t)) := by
        simpa using tendsto_const_nhds.sub
          ((Complex.continuous_ofReal.tendsto 1 |>.comp hrn_lim).mul_const (toC t))
      have hlim_div : Tendsto (fun k ↦ (Fθ w - Fθ ((rn k : ℂ) * toC t)) /
          (w - (rn k : ℂ) * toC t)) atTop (𝓝 (ψ_fn t)) :=
        (tendsto_const_nhds.sub htn).div hlim_sub (hden_ne t)
      have hev_ne : ∀ᶠ k in atTop, (rn k : ℂ) * toC t ≠ w := by
        have hlt : ∀ᶠ k in atTop, ‖w‖ < rn k :=
          hrn_lim.eventually (eventually_gt_nhds hw)
        refine hlt.mono fun k hk heq ↦ ?_
        have hnorm : ‖(rn k : ℂ) * toC t‖ = rn k := by
          rw [norm_mul, Complex.norm_of_nonneg (hrn_pos k).le, Circle.norm_coe, mul_one]
        rw [← heq, hnorm] at hk
        exact lt_irrefl _ hk
      have hev_eq : (fun k ↦ Q' ((rn k : ℂ) * toC t)) =ᶠ[atTop]
          fun k ↦ (Fθ w - Fθ ((rn k : ℂ) * toC t)) / (w - (rn k : ℂ) * toC t) :=
        hev_ne.mono fun k hk ↦ hQ'_eq _ hk
      rw [htψ]
      exact hlim_div.congr' hev_eq.symm
    obtain ⟨hψ_alg, _⟩ := mem_hardyMultiplierAlgebra_and_diskFunction_eq_of_tendsto_ae
      hQ'_diff hQ'_bound hrn_pos hrn_lt hrn_lim hae_lim
    have hmul : (algebraMap ℂ LinfT w - fourierLp (T := 1) ∞ 1) * ψ =
        algebraMap ℂ LinfT (Fθ w) - θ := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_mul (algebraMap ℂ LinfT w - fourierLp (T := 1) ∞ 1) ψ,
        Lp.coeFn_sub (algebraMap ℂ LinfT w) (fourierLp (T := 1) ∞ 1),
        Lp.coeFn_sub (algebraMap ℂ LinfT (Fθ w)) θ,
        Lp.coeFn_algebraMap (R := ℂ) (μ := μT) w,
        Lp.coeFn_algebraMap (R := ℂ) (μ := μT) (Fθ w),
        coeFn_fourierLp (T := 1) ∞ 1, hψ_memLp.coeFn_toLp]
        with t hpm hsub1 hsub2 hcw hcf hfl hψt
      rw [hpm, Pi.mul_apply, hsub1, Pi.sub_apply, hsub2, Pi.sub_apply]
      have hcw' : (algebraMap ℂ LinfT w : UnitAddCircle → ℂ) t = w := hcw
      have hcf' : (algebraMap ℂ LinfT (Fθ w) : UnitAddCircle → ℂ) t = Fθ w := hcf
      rw [hcw', hcf', hfl, fourier_one, hψt]
      change (w - toC t) * ((Fθ w - θ t) / (w - toC t)) = Fθ w - θ t
      exact mul_div_cancel₀ _ (hden_ne t)
    exact not_mem_spectrum_compressedShift_of_sub_mul_eq hθ hne hψ_alg hmul hw_spec
  · intro hzero
    obtain ⟨v, hv_ne, hv_eq⟩ :=
      (mem_pointSpectrum_compressedShift_iff_of_norm_lt_one hθ hw).mpr hzero
    by_contra hnot
    rw [spectrum.mem_iff, not_not] at hnot
    obtain ⟨u, hu⟩ := hnot
    have hv0 : (algebraMap ℂ (hardyModelSpace θ →L[ℂ] hardyModelSpace θ) w - compressedShift θ) v =
        0 := by
      rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
        hv_eq, sub_self]
    have hzero' : v = 0 := by
      have hu_inv := congrArg (fun T : hardyModelSpace θ →L[ℂ] hardyModelSpace θ ↦ T v) u.inv_mul
      rw [hu] at hu_inv
      change (↑(u⁻¹) : hardyModelSpace θ →L[ℂ] hardyModelSpace θ)
        ((algebraMap ℂ (hardyModelSpace θ →L[ℂ] hardyModelSpace θ) w - compressedShift θ) v) = v
        at hu_inv
      rw [hv0, map_zero] at hu_inv
      exact hu_inv.symm
    exact hv_ne hzero'

/-- Boundary analyticity criterion: if $F_{T_\theta e_0}$ extends holomorphically to an open
neighborhood $U$ of $w_0 \in S^1$, then $w_0 \notin \sigma(S_\theta)$. -/
theorem not_mem_spectrum_compressedShift_of_analyticAt_sphere
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    {w₀ : ℂ} (hw₀ : w₀ ∈ Metric.sphere (0 : ℂ) 1) {U : Set ℂ} (hU : IsOpen U) (hw₀U : w₀ ∈ U)
    {Θ : ℂ → ℂ} (hΘ_diff : DifferentiableOn ℂ Θ U)
    (hΘ_eq : Set.EqOn (toeplitz θ (hardyBasis 0)).diskFunction Θ (Metric.ball 0 1 ∩ U)) :
    w₀ ∉ spectrum ℂ (compressedShift θ) := by
  let Fθ : ℂ → ℂ := (toeplitz θ (hardyBasis 0)).diskFunction
  have hw₀_norm : ‖w₀‖ = 1 := mem_sphere_zero_iff_norm.mp hw₀
  have hFθ_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖Fθ z‖ ≤ 1 := fun z hz ↦ by
    simpa [hθ.norm_eq_one] using
      norm_diskFunction_toeplitz_hardyBasis_zero_le hθ.mem_hardyMultiplierAlgebra hz
  have hΘ_cont : ContinuousAt Θ w₀ := hΘ_diff.continuousOn.continuousAt (hU.mem_nhds hw₀U)
  obtain ⟨ns, hns_mono, hns_ae⟩ := exists_radialSeq_diskFunction_tendsto_ae
    hθ.mem_hardyMultiplierAlgebra
  let rn (k : ℕ) : ℝ := radialSeq (ns k)
  have hrn_pos (k : ℕ) : 0 < rn k := radialSeq_pos (ns k)
  have hrn_lt (k : ℕ) : rn k < 1 := radialSeq_lt_one (ns k)
  have hrn_lim : Tendsto rn atTop (𝓝 1) := tendsto_radialSeq.comp hns_mono.tendsto_atTop
  have hΘ_norm_le : ‖Θ w₀‖ ≤ 1 := by
    have hlim_w₀ : Tendsto (fun k ↦ (rn k : ℂ) * w₀) atTop (𝓝 w₀) := by
      simpa using (Complex.continuous_ofReal.tendsto 1 |>.comp hrn_lim).mul_const w₀
    have hev_in : ∀ᶠ k in atTop, (rn k : ℂ) * w₀ ∈ Metric.ball 0 1 ∩ U := by
      refine (hlim_w₀.eventually (hU.mem_nhds hw₀U)).and (Eventually.of_forall fun k ↦ ?_) |>.mono
        fun k ⟨hkU, hkBall⟩ ↦ ⟨hkBall, hkU⟩
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hrn_pos k).le, hw₀_norm, mul_one]
      exact hrn_lt k
    have hev_le : ∀ᶠ k in atTop, ‖Θ ((rn k : ℂ) * w₀)‖ ≤ 1 := hev_in.mono fun k hk ↦ by
      rw [← hΘ_eq hk]; exact hFθ_le _ hk.1
    exact le_of_tendsto (hΘ_cont.norm.tendsto.comp hlim_w₀) hev_le
  have hΘ_norm_eq : ‖Θ w₀‖ = 1 := by
    refine le_antisymm hΘ_norm_le ?_
    by_contra hlt
    rw [not_le] at hlt
    let c := (1 + ‖Θ w₀‖) / 2
    have hc_lt : ‖Θ w₀‖ < c := by dsimp [c]; linarith
    have hc_lt1 : c < 1 := by dsimp [c]; linarith
    obtain ⟨δ, hδ0, hδU⟩ := Metric.isOpen_iff.mp hU w₀ hw₀U
    obtain ⟨δ₁, hδ₁0, hδ₁⟩ := Metric.mem_nhds_iff.mp (hΘ_cont.norm.tendsto.eventually
      (eventually_lt_nhds hc_lt))
    let δ' := min δ δ₁
    have hδ'0 : 0 < δ' := lt_min hδ0 hδ₁0
    let A : Set UnitAddCircle := {t : UnitAddCircle | toC t ∈ Metric.ball w₀ (δ' / 2)}
    have hA_open : IsOpen A := isOpen_ball.preimage cont_toC
    have hA_ne : A.Nonempty := by
      let t₀ : UnitAddCircle :=
        (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm ⟨w₀, hw₀⟩
      refine ⟨t₀, ?_⟩
      have ht₀ : toC t₀ = w₀ := by
        have h := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).apply_symm_apply
          ⟨w₀, hw₀⟩
        simpa [t₀, toC, AddCircle.homeomorphCircle_apply] using congrArg Subtype.val h
      rw [Set.mem_ofPred_eq, ht₀]
      exact Metric.mem_ball_self (by linarith)
    have hA_pos : 0 < μT A := hA_open.measure_pos μT hA_ne
    have hbad : ∀ᵐ t ∂μT, t ∈ A → ‖θ t‖ ≤ c := by
      filter_upwards [hns_ae] with t htn htA
      have hlim_t : Tendsto (fun k ↦ (rn k : ℂ) * toC t) atTop (𝓝 (toC t)) := by
        simpa using (Complex.continuous_ofReal.tendsto 1 |>.comp hrn_lim).mul_const (toC t)
      have hev_ball : ∀ᶠ k in atTop,
          (rn k : ℂ) * toC t ∈ Metric.ball 0 1 ∩ Metric.ball w₀ δ' := by
        have hev1 : ∀ᶠ k in atTop, dist ((rn k : ℂ) * toC t) (toC t) < δ' / 2 :=
          Metric.tendsto_nhds.mp hlim_t (δ' / 2) (by linarith)
        refine hev1.mono fun k hk ↦ ⟨?_, ?_⟩
        · rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hrn_pos k).le,
            Circle.norm_coe, mul_one]
          exact hrn_lt k
        · change toC t ∈ Metric.ball w₀ (δ' / 2) at htA
          rw [Metric.mem_ball] at htA ⊢
          exact lt_of_le_of_lt (dist_triangle _ (toC t) _) (by linarith)
      have hev_norm : ∀ᶠ k in atTop, ‖Fθ ((rn k : ℂ) * toC t)‖ ≤ c := by
        refine hev_ball.mono fun k hk ↦ ?_
        have hkU : (rn k : ℂ) * toC t ∈ Metric.ball 0 1 ∩ U :=
          ⟨hk.1, hδU (Metric.ball_subset_ball (min_le_left _ _) hk.2)⟩
        dsimp only [Fθ]
        rw [hΘ_eq hkU]
        exact (hδ₁ (Metric.ball_subset_ball (min_le_right _ _) hk.2)).le
      exact le_of_tendsto htn.norm hev_norm
    obtain ⟨t, htA, ht1, htc⟩ : ∃ t ∈ A, ‖θ t‖ = 1 ∧ ‖θ t‖ ≤ c := by
      by_contra hnone
      push Not at hnone
      have hnull : A ⊆ {t | ¬ (‖θ t‖ = 1 ∧ (t ∈ A → ‖θ t‖ ≤ c))} := fun t ht hboth ↦
        (hnone t ht hboth.1).not_ge (hboth.2 ht)
      exact hA_pos.ne' (measure_mono_null hnull (ae_iff.mp (hθ.ae_norm_eq_one.and hbad)))
    linarith
  have hΘ_ne : Θ w₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hΘ_norm_eq; norm_num at hΘ_norm_eq
  obtain ⟨R, hR0, hRU⟩ := Metric.isOpen_iff.mp hU w₀ hw₀U
  let r := R / 2
  have hr0 : 0 < r := by positivity
  have hrU : Metric.closedBall w₀ r ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hR0)).trans hRU
  let Q : ℂ → ℂ := fun z ↦ (Θ w₀ - Fθ z) / (w₀ - z)
  have hQ_diff : DifferentiableOn ℂ Q (Metric.ball 0 1) := by
    have hFθ_diff : DifferentiableOn ℂ Fθ (Metric.ball 0 1) :=
      HardySpace.differentiableOn_diskFunction _
    refine ((differentiableOn_const _).sub hFθ_diff).div
      ((differentiableOn_const _).sub differentiableOn_id) fun z hz h0 ↦ ?_
    rw [sub_eq_zero] at h0
    rw [← h0, mem_ball_zero_iff, hw₀_norm] at hz
    exact lt_irrefl 1 hz
  have hds_cont : ContinuousOn (dslope Θ w₀) U :=
    ((Complex.differentiableOn_dslope (hU.mem_nhds hw₀U)).mpr hΘ_diff).continuousOn
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall w₀ r).bddAbove_image (hds_cont.mono hrU).norm
  let M : ℝ := max M₁ (2 / r)
  have hQ_eq_dslope (z : ℂ) (hz : z ∈ Metric.ball 0 1 ∩ U) : Q z = dslope Θ w₀ z := by
    have hzw : z ≠ w₀ := fun h0 ↦ by
      have hz1 := mem_ball_zero_iff.mp hz.1
      rw [h0, hw₀_norm] at hz1; exact lt_irrefl 1 hz1
    dsimp only [Q, Fθ]
    rw [hΘ_eq hz, dslope_of_ne Θ hzw, slope_def_field, ← neg_div_neg_eq, neg_sub, neg_sub]
  have hQ_bound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖Q z‖ ≤ M := by
    intro z hz
    by_cases hzr : z ∈ Metric.closedBall w₀ r
    · rw [hQ_eq_dslope z ⟨hz, hrU hzr⟩]
      exact (hM₁ ⟨z, hzr, rfl⟩).trans (le_max_left _ _)
    · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hzr
      dsimp only [Q]
      rw [norm_div]
      have hnum : ‖Θ w₀ - Fθ z‖ ≤ 2 := by
        calc ‖Θ w₀ - Fθ z‖ ≤ ‖Θ w₀‖ + ‖Fθ z‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add hΘ_norm_eq.le (hFθ_le z hz)
          _ = 2 := by norm_num
      have hdiv : ‖Θ w₀ - Fθ z‖ / ‖w₀ - z‖ ≤ 2 / r :=
        div_le_div₀ (by positivity) hnum hr0 (by rw [norm_sub_rev]; exact hzr.le)
      exact hdiv.trans (le_max_right _ _)
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : UnitAddCircle, toC t₀ = w₀ := by
    let t₀ : UnitAddCircle :=
      (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm ⟨w₀, hw₀⟩
    refine ⟨t₀, ?_⟩
    have h := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).apply_symm_apply
      ⟨w₀, hw₀⟩
    simpa [t₀, toC, AddCircle.homeomorphCircle_apply] using congrArg Subtype.val h
  have ht₀_eq (t : UnitAddCircle) : toC t = w₀ ↔ t = t₀ := by
    constructor
    · intro h
      apply (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).injective
      apply Circle.ext
      simpa [AddCircle.homeomorphCircle_apply, toC, ht₀] using h
    · rintro rfl; exact ht₀
  have hae_ne : ∀ᵐ t : UnitAddCircle ∂μT, t ≠ t₀ := by
    rw [ae_iff]
    simp
  let ψ_fn : UnitAddCircle → ℂ := fun t ↦
    if t = t₀ then deriv Θ w₀ else (Θ w₀ - θ t) / (w₀ - toC t)
  have hψ_meas : AEStronglyMeasurable ψ_fn μT := by
    refine AEStronglyMeasurable.piecewise (measurableSet_singleton t₀).nullMeasurableSet
      aestronglyMeasurable_const ?_
    exact (((aestronglyMeasurable_const.sub (Lp.aestronglyMeasurable θ)).aemeasurable.div
      (continuous_const.sub cont_toC).measurable.aemeasurable).aestronglyMeasurable).mono_measure
      Measure.restrict_le_self
  have hθ_ball_ae : ∀ᵐ t : UnitAddCircle ∂μT,
      toC t ∈ Metric.closedBall w₀ r → θ t = Θ (toC t) := by
    filter_upwards [hns_ae] with t htn htr
    have hlim_t : Tendsto (fun k ↦ (rn k : ℂ) * toC t) atTop (𝓝 (toC t)) := by
      simpa using (Complex.continuous_ofReal.tendsto 1 |>.comp hrn_lim).mul_const (toC t)
    have htU : toC t ∈ U := hrU htr
    have hev : ∀ᶠ k in atTop, (rn k : ℂ) * toC t ∈ Metric.ball 0 1 ∩ U := by
      refine (hlim_t.eventually (hU.mem_nhds htU)).and (Eventually.of_forall fun k ↦ ?_) |>.mono
        fun k ⟨hkU, hkBall⟩ ↦ ⟨hkBall, hkU⟩
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hrn_pos k).le,
        Circle.norm_coe, mul_one]
      exact hrn_lt k
    have hΘ_t : ContinuousAt Θ (toC t) := hΘ_diff.continuousOn.continuousAt (hU.mem_nhds htU)
    have hlim_Θ : Tendsto (fun k ↦ Fθ ((rn k : ℂ) * toC t)) atTop (𝓝 (Θ (toC t))) :=
      (hΘ_t.tendsto.comp hlim_t).congr' (hev.mono fun k hk ↦ (hΘ_eq hk).symm)
    exact tendsto_nhds_unique htn hlim_Θ
  have hψ_memLp : MemLp ψ_fn ∞ μT := by
    refine memLp_top_of_bound hψ_meas M ?_
    filter_upwards [hθ.ae_norm_eq_one, hθ_ball_ae] with t ht1 htΘ
    dsimp only [ψ_fn]
    split_ifs with hteq
    · have h0 : deriv Θ w₀ = dslope Θ w₀ w₀ := by rw [dslope_same]
      rw [h0]
      exact (hM₁ ⟨w₀, Metric.mem_closedBall_self hr0.le, rfl⟩).trans (le_max_left _ _)
    · have hne_toC : toC t ≠ w₀ := fun h ↦ hteq ((ht₀_eq t).mp h)
      by_cases htr : toC t ∈ Metric.closedBall w₀ r
      · rw [htΘ htr]
        have hEq : (Θ w₀ - Θ (toC t)) / (w₀ - toC t) = dslope Θ w₀ (toC t) := by
          rw [dslope_of_ne Θ hne_toC, slope_def_field, ← neg_div_neg_eq, neg_sub, neg_sub]
        rw [hEq]
        exact (hM₁ ⟨toC t, htr, rfl⟩).trans (le_max_left _ _)
      · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at htr
        rw [norm_div]
        have hnum : ‖Θ w₀ - θ t‖ ≤ 2 := by
          calc ‖Θ w₀ - θ t‖ ≤ ‖Θ w₀‖ + ‖θ t‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := add_le_add hΘ_norm_eq.le ht1.le
            _ = 2 := by norm_num
        have hdiv : ‖Θ w₀ - θ t‖ / ‖w₀ - toC t‖ ≤ 2 / r :=
          div_le_div₀ (by positivity) hnum hr0 (by rw [norm_sub_rev]; exact htr.le)
        exact hdiv.trans (le_max_right _ _)
  let ψ : LinfT := hψ_memLp.toLp ψ_fn
  have hae_lim : ∀ᵐ t : UnitAddCircle ∂μT,
      Tendsto (fun k ↦ Q ((rn k : ℂ) * toC t)) atTop (𝓝 (ψ t)) := by
    filter_upwards [hns_ae, hae_ne, hψ_memLp.coeFn_toLp] with t htn htne htψ
    have hne_toC : w₀ - toC t ≠ 0 := sub_ne_zero.mpr fun h ↦ htne ((ht₀_eq t).mp h.symm)
    have hlim_sub : Tendsto (fun k ↦ w₀ - (rn k : ℂ) * toC t) atTop (𝓝 (w₀ - toC t)) := by
      simpa using tendsto_const_nhds.sub
        ((Complex.continuous_ofReal.tendsto 1 |>.comp hrn_lim).mul_const (toC t))
    have hlim_div : Tendsto (fun k ↦ (Θ w₀ - Fθ ((rn k : ℂ) * toC t)) /
        (w₀ - (rn k : ℂ) * toC t)) atTop (𝓝 ((Θ w₀ - θ t) / (w₀ - toC t))) :=
      (tendsto_const_nhds.sub htn).div hlim_sub hne_toC
    rw [htψ]
    dsimp only [ψ_fn]
    simp only [htne, ↓reduceIte]
    exact hlim_div
  obtain ⟨hψ_alg, _⟩ := mem_hardyMultiplierAlgebra_and_diskFunction_eq_of_tendsto_ae
    hQ_diff hQ_bound hrn_pos hrn_lt hrn_lim hae_lim
  have hmul : (algebraMap ℂ LinfT w₀ - fourierLp (T := 1) ∞ 1) * ψ =
      algebraMap ℂ LinfT (Θ w₀) - θ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_mul (algebraMap ℂ LinfT w₀ - fourierLp (T := 1) ∞ 1) ψ,
      Lp.coeFn_sub (algebraMap ℂ LinfT w₀) (fourierLp (T := 1) ∞ 1),
      Lp.coeFn_sub (algebraMap ℂ LinfT (Θ w₀)) θ,
      Lp.coeFn_algebraMap (R := ℂ) (μ := μT) w₀,
      Lp.coeFn_algebraMap (R := ℂ) (μ := μT) (Θ w₀),
      coeFn_fourierLp (T := 1) ∞ 1, hψ_memLp.coeFn_toLp, hae_ne]
      with t hpm hsub1 hsub2 hcw hcf hfl hψt htne
    rw [hpm, Pi.mul_apply, hsub1, Pi.sub_apply, hsub2, Pi.sub_apply]
    have hcw' : (algebraMap ℂ LinfT w₀ : UnitAddCircle → ℂ) t = w₀ := hcw
    have hcf' : (algebraMap ℂ LinfT (Θ w₀) : UnitAddCircle → ℂ) t = Θ w₀ := hcf
    have hne_toC : w₀ - toC t ≠ 0 := sub_ne_zero.mpr fun h ↦ htne ((ht₀_eq t).mp h.symm)
    rw [hcw', hcf', hfl, fourier_one, hψt]
    dsimp only [ψ_fn]
    simp only [htne, ↓reduceIte]
    change (w₀ - toC t) * ((Θ w₀ - θ t) / (w₀ - toC t)) = Θ w₀ - θ t
    exact mul_div_cancel₀ _ hne_toC
  exact not_mem_spectrum_compressedShift_of_sub_mul_eq hθ hΘ_ne hψ_alg hmul

/-- The spectrum of $S_1$ is empty (since $K_1 = \{0\}$). -/
@[simp]
theorem spectrum_compressedShift_one :
    spectrum ℂ (compressedShift (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) = ∅ := by
  have : Subsingleton (hardyModelSpace (1 : LinfT)) := by
    rw [hardyModelSpace_one]
    exact inferInstance
  ext w
  rw [spectrum.mem_iff, Set.mem_empty_iff_false, iff_false, not_not]
  exact ⟨⟨_, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, rfl⟩

/-- The spectrum of the compressed shift on the monomial model space $K_{e_n}$ is $\emptyset$ for
$n = 0$ and $\{0\}$ for $n \ge 1$. -/
theorem spectrum_compressedShift_fourierLp_natCast (n : ℕ) :
    spectrum ℂ (compressedShift (fourierLp (T := 1) ∞ (n : ℤ))) =
      if n = 0 then ∅ else {0} := by
  split_ifs with hn
  · subst hn
    have h01 : fourierLp (T := 1) ∞ (0 : ℤ) = 1 := by
      apply Lp.ext
      filter_upwards [coeFn_fourierLp (T := 1) ∞ 0, Lp.coeFn_one (E := ℂ) (μ := μT)]
        with t h0 h1
      rw [h0, h1, fourier_zero, Pi.one_apply]
    rw [show fourierLp (T := 1) ∞ ((0 : ℕ) : ℤ) = 1 from h01, spectrum_compressedShift_one]
  · have hθ : IsInnerMultiplier (fourierLp (T := 1) ∞ (n : ℤ)) :=
      isInnerMultiplier_iff.mpr
        ⟨(fourierLp_mem_hardyMultiplierAlgebra_iff (n : ℤ)).mpr (Int.natCast_nonneg n),
          ae_norm_fourierLp_eq_one ∞ (n : ℤ)⟩
    have hF (z : ℂ) (hz : ‖z‖ < 1) :
        (toeplitz (fourierLp (T := 1) ∞ (n : ℤ)) (hardyBasis 0)).diskFunction z = z ^ n := by
      rw [toeplitz_fourierLp_natCast_hardyBasis, Nat.add_zero, HardySpace.diskFunction_hardyBasis]
    ext w
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hw
      have hw_le : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp
        (spectrum_compressedShift_subset_closedBall _ hw)
      rcases lt_or_eq_of_le hw_le with hw_lt | hw_eq
      · rw [mem_spectrum_compressedShift_iff_of_norm_lt_one hθ hw_lt, hF w hw_lt] at hw
        exact eq_zero_of_pow_eq_zero hw
      · exfalso
        refine not_mem_spectrum_compressedShift_of_analyticAt_sphere hθ
          (mem_sphere_zero_iff_norm.mpr hw_eq) isOpen_univ (Set.mem_univ w)
          (differentiableOn_id.pow n) (fun z hz ↦ hF z (mem_ball_zero_iff.mp hz.1)) hw
    · rintro rfl
      rw [mem_spectrum_compressedShift_iff_of_norm_lt_one hθ (by norm_num),
        hF 0 (by norm_num)]
      exact zero_pow hn

/-- The spectrum of $S_{S_c}$ for the atomic singular inner function $S_c$ ($c > 0$) is $\{1\}$. -/
theorem spectrum_compressedShift_atomicSingularInner {c : ℝ} (hc : 0 < c) :
    spectrum ℂ (compressedShift (atomicSingularInner c)) = {1} := by
  let θ := atomicSingularInner c
  have hθ : IsInnerMultiplier θ := isInnerMultiplier_atomicSingularInner c hc.le
  have hsub : spectrum ℂ (compressedShift θ) ⊆ {1} := by
    intro w hw
    rw [Set.mem_singleton_iff]
    have hw_le : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp
      (spectrum_compressedShift_subset_closedBall _ hw)
    rcases lt_or_eq_of_le hw_le with hw_lt | hw_eq
    · exfalso
      rw [mem_spectrum_compressedShift_iff_of_norm_lt_one hθ hw_lt,
        diskFunction_toeplitz_atomicSingularInner c hc.le (hardyBasis 0) hw_lt,
        diskFunction_hardyBasis_zero, mul_one] at hw
      exact Complex.exp_ne_zero _ hw
    · by_contra hw1
      let U : Set ℂ := {(1 : ℂ)}ᶜ
      let Θ : ℂ → ℂ := fun z ↦ Complex.exp (-(c : ℂ) * (1 + z) / (1 - z))
      have hU : IsOpen U := isClosed_singleton.isOpen_compl
      have hΘ_diff : DifferentiableOn ℂ Θ U :=
        ((((differentiableOn_const _).mul ((differentiableOn_const 1).add differentiableOn_id)).div
          ((differentiableOn_const 1).sub differentiableOn_id) fun z hz h0 ↦
            (Set.mem_compl_singleton_iff.mp hz) (sub_eq_zero.mp h0).symm).cexp)
      have hΘ_eq : Set.EqOn (toeplitz θ (hardyBasis 0)).diskFunction Θ (Metric.ball 0 1 ∩ U) := by
        intro z hz
        rw [diskFunction_toeplitz_atomicSingularInner c hc.le (hardyBasis 0)
          (mem_ball_zero_iff.mp hz.1), diskFunction_hardyBasis_zero, mul_one]
      exact not_mem_spectrum_compressedShift_of_analyticAt_sphere hθ
        (mem_sphere_zero_iff_norm.mpr hw_eq) hU hw1 hΘ_diff hΘ_eq hw
  have hne : (modelReproducingKernel θ ⟨0, Metric.mem_ball_self zero_lt_one⟩) ≠ 0 := by
    intro hk0
    have hsq := norm_modelReproducingKernel_sq_of_isInnerMultiplier hθ
      ⟨0, Metric.mem_ball_self zero_lt_one⟩
    rw [hk0, norm_zero, zero_pow (by norm_num),
      diskFunction_toeplitz_atomicSingularInner c hc.le (hardyBasis 0) (by norm_num),
      diskFunction_hardyBasis_zero, mul_one] at hsq
    simp only [add_zero, mul_one, sub_zero, div_one] at hsq
    have hnorm : ‖Complex.exp (-(c : ℂ))‖ = Real.exp (-c) := by
      simp [Complex.norm_exp]
    rw [norm_zero, zero_pow (by norm_num), sub_zero, div_one, hnorm, ← Real.exp_nat_mul] at hsq
    have hexp : Real.exp ((2 : ℕ) * -c) < 1 :=
      Real.exp_lt_one_iff.mpr (by norm_num; linarith)
    linarith
  have : Nontrivial (hardyModelSpace θ) := ⟨⟨_, 0, hne⟩⟩
  have : Nontrivial (hardyModelSpace θ →L[ℂ] hardyModelSpace θ) :=
    ⟨⟨1, 0, fun h ↦ hne (by simpa using congrArg (fun T : _ →L[ℂ] _ ↦
      T (modelReproducingKernel θ ⟨0, Metric.mem_ball_self zero_lt_one⟩)) h)⟩⟩
  obtain ⟨w₀, hw₀⟩ := spectrum.nonempty (compressedShift θ)
  have hw₀_eq : w₀ = 1 := hsub hw₀
  exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr (hw₀_eq ▸ hw₀))

end Spectrum

end HardyModelSpace
