/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.RadonTransform.DiskSVD.Transform
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Weighted Backprojection and Exact Hilbert-Space Adjoint on the Unit Disk

This module defines the weighted spherical backprojection operator
`MeasureTheory.radonDiskBackprojection` on $\mathbb{S}^1 \times \mathbb{R}$, proves its
$L^1(\mathbb{D})$ integrability via Tonelli and Cauchy–Schwarz, establishes Fubini adjoint duality
against $L^2(\mathbb{D})$ functions, and identifies the Hilbert-space adjoint `radonDiskCLM†`
almost everywhere on $\mathbb{D}$ with `radonDiskBackprojection`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `MeasureTheory.radonDiskBackprojection`: weighted backprojection of a function on
  $\mathbb{S}^1 \times \mathbb{R}$ by integrating against
  $(1 - \langle x, \omega \rangle^2)^{-1/2}$.

## Main results

- `MeasureTheory.radonDiskBackprojection_eq_realDualRadonTransform`: identification with
  `realDualRadonTransform` of the weighted profile.
- `MeasureTheory.ae_radonDiskBackprojection_congr` and
  `MeasureTheory.aestronglyMeasurable_radonDiskBackprojection`: a.e. congruence and strong
  measurability from `radonDiskMeasure` to `diskMeasure`.
- `MeasureTheory.integrableOn_ball_radonDiskBackprojection`: $L^1(\mathbb{D})$ integrability for
  $g \in L^2(\mathbb{S}^1 \times \mathbb{R}, \mu_{\mathrm{R}, \mathbb{D}})$.
- `MeasureTheory.integral_radonDiskFun_mul_eq_integral_mul_backprojection`: exact Fubini adjoint
  identity between `radonDiskFun` and `radonDiskBackprojection`.
- `MeasureTheory.radonDiskBackprojection_ae_eq_adjoint`,
  `MeasureTheory.coeFn_adjoint_radonDiskCLM_toLp`, `MeasureTheory.norm_adjoint_radonDiskCLM_le`,
  `MeasureTheory.norm_adjoint_radonDiskCLM_apply_le`, and
  `MeasureTheory.memLp_radonDiskBackprojection`: exact Hilbert-space adjoint identification,
  operator norm bound $\sqrt{4\pi}$, and $L^2(\mathbb{D})$ regularity.

## References

- M. E. Davison, *A singular value decomposition for the Radon transform in $n$-dimensional
  Euclidean space*, Numer. Funct. Anal. Optim. **3** (1981), no. 3, 321–340,
  `doi:10.1080/01630568108816093`.
- E. T. Quinto, *Singular value decompositions and inversion methods for the exterior Radon
  transform and a spherical transform*, J. Math. Anal. Appl. **95** (1983), no. 2, 437–448,
  `doi:10.1016/0022-247x(83)90118-x`.
- F. Natterer, *The Mathematics of Computerized Tomography*, SIAM, 2001,
  `doi:10.1137/1.9780898719284`.
- P. Kuchment, *The Radon Transform and Medical Imaging*, SIAM, 2013,
  `doi:10.1137/1.9781611973297`.

## Tags

Radon transform, backprojection, adjoint, unit disk, singular value decomposition
-/

public section

namespace MeasureTheory

open InnerProductSpace Real
open scoped ENNReal NNReal InnerProductSpace InnerProduct

section WeightedBackprojectionAndAdjoint

private lemma rpow_neg_half_eq_inv_sqrt {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 - s ^ 2))⁻¹ := by
  rw [Real.sqrt_eq_rpow, Real.rpow_neg (by nlinarith [hs.1, hs.2])]

private lemma measurable_planarSlicePoint :
    Measurable (fun q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ) × ℝ ↦
      q.1.2 • q.1.1.1 + q.2 • perpUnit2 q.1.1.1) :=
  (measurable_fst.snd.smul (measurable_subtype_coe.comp measurable_fst.fst)).add
    (measurable_snd.smul (continuous_perpUnit2.measurable.comp
      (measurable_subtype_coe.comp measurable_fst.fst)))

private lemma stronglyMeasurable_realRadonTransform_indicator
    {f₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hf₀ : StronglyMeasurable f₀) :
    StronglyMeasurable (Function.uncurry
      (realRadonTransform ((Metric.ball 0 1).indicator f₀))) := by
  have h_joint : StronglyMeasurable
      (fun q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ) × ℝ ↦
        (Metric.ball 0 1).indicator f₀ (q.1.2 • q.1.1.1 + q.2 • perpUnit2 q.1.1.1)) :=
    (hf₀.indicator measurableSet_ball).comp_measurable measurable_planarSlicePoint
  have heq : Function.uncurry (realRadonTransform ((Metric.ball 0 1).indicator f₀)) =
      fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
        ∫ t : ℝ, (Metric.ball 0 1).indicator f₀ (q.2 • q.1.1 + t • perpUnit2 q.1.1) := by
    ext q
    exact realRadonTransform_apply _ q.1 q.2
  rw [heq]
  exact h_joint.integral_prod_right'

private lemma measurable_radonWeightDensity :
    Measurable ((Set.Ioo (-1 : ℝ) 1).indicator
      fun s : ℝ ↦ ENNReal.ofReal ((1 - s ^ 2) ^ (-(1 / 2 : ℝ)))) :=
  (ENNReal.measurable_ofReal.comp
    ((measurable_const.sub (measurable_id.pow_const 2)).pow_const _)).indicator measurableSet_Ioo

private lemma lintegral_sq_enorm_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ < ⊤ := by
  have h := hf.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable,
    ENNReal.toReal_ofNat, one_div] at h
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at h
  exact lt_irrefl ⊤ h

/-- Weighted unit-disk Radon backprojection
$(R_{\mathbb{D}}^* g)(x) = \int_{\mathbb{S}^1}
\frac{g(\omega, \langle x, \omega \rangle)}{\sqrt{1 - \langle x, \omega \rangle^2}}\,
d\sigma(\omega)$. -/
@[expose] noncomputable def radonDiskBackprojection
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
    g ω ⟪x, ω.1⟫_ℝ / Real.sqrt (1 - ⟪x, ω.1⟫_ℝ ^ 2) ∂Measure.toSphere volume

/-- Function-level unfolding of `MeasureTheory.radonDiskBackprojection`. -/
lemma radonDiskBackprojection_def
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ) :
    radonDiskBackprojection g = fun x : EuclideanSpace ℝ (Fin 2) ↦
      ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        g ω ⟪x, ω.1⟫_ℝ / Real.sqrt (1 - ⟪x, ω.1⟫_ℝ ^ 2) ∂Measure.toSphere volume := rfl

/-- Pointwise evaluation of `MeasureTheory.radonDiskBackprojection`. -/
@[simp, grind =]
theorem radonDiskBackprojection_apply
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    radonDiskBackprojection g x =
      ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        g ω ⟪x, ω.1⟫_ℝ / Real.sqrt (1 - ⟪x, ω.1⟫_ℝ ^ 2) ∂Measure.toSphere volume := rfl

/-- Identification of `radonDiskBackprojection` with `realDualRadonTransform` of the weighted
profile $(\omega, s) \mapsto g(\omega, s) / \sqrt{1 - s^2}$. -/
theorem radonDiskBackprojection_eq_realDualRadonTransform
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    radonDiskBackprojection g x =
      realDualRadonTransform (fun ω s ↦ g ω s / Real.sqrt (1 - s ^ 2)) x := rfl

private lemma inner_mem_Ioo_of_mem_ball {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : ⟪x, ω.1⟫_ℝ ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hle : |⟪x, ω.1⟫_ℝ| ≤ ‖x‖ := by
    simpa [norm_eq_of_mem_sphere] using abs_real_inner_le_norm x ω.1
  exact Set.mem_Ioo.mpr (abs_lt.mp (hle.trans_lt hx))

private lemma stronglyMeasurable_weighted_slice
    {g₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ}
    (hg₀ : StronglyMeasurable (Function.uncurry g₀)) :
    StronglyMeasurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
      (Set.Ioo (-1 : ℝ) 1).indicator (fun s ↦ g₀ p.1 s / Real.sqrt (1 - s ^ 2)) p.2) := by
  have hw : Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
      Real.sqrt (1 - p.2 ^ 2)) := by fun_prop
  have heq : (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
        (Set.Ioo (-1 : ℝ) 1).indicator (fun s ↦ g₀ p.1 s / Real.sqrt (1 - s ^ 2)) p.2) =
      (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1).indicator
        (fun p ↦ Function.uncurry g₀ p / Real.sqrt (1 - p.2 ^ 2)) := by
    ext p
    by_cases hs : p.2 ∈ Set.Ioo (-1 : ℝ) 1 <;> simp [hs, Function.uncurry]
  rw [heq]
  exact (hg₀.div hw.stronglyMeasurable).indicator (MeasurableSet.univ.prod measurableSet_Ioo)

/-- If `Function.uncurry g₁ =ᵐ[radonDiskMeasure] Function.uncurry g₂`, then
`radonDiskBackprojection g₁ =ᵐ[diskMeasure] radonDiskBackprojection g₂`. -/
theorem ae_radonDiskBackprojection_congr
    {g₁ g₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ}
    (hg : Function.uncurry g₁ =ᵐ[radonDiskMeasure] Function.uncurry g₂) :
    radonDiskBackprojection g₁ =ᵐ[diskMeasure] radonDiskBackprojection g₂ := by
  -- Step 1: Isolate a measurable `radonDiskMeasure`-null superset on `𝕊¹ × (-1, 1)`.
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hg
  let N' := N ∩ (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)
  have hN'_meas : MeasurableSet N' := hN_meas.inter (MeasurableSet.univ.prod measurableSet_Ioo)
  -- Step 2: Because `(1 - s ^ 2) ^ (-1/2) ≥ 1` on `(-1, 1)`, `N'` is also `radonMeasure2`-null.
  have hN'_radon2 : radonMeasure2 N' = 0 := by
    have h_le : radonMeasure2 N' ≤ radonDiskMeasure N' := by
      have hm_ind :
          Measurable (N'.indicator (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
            (1 : ℝ≥0∞))) :=
        measurable_const.indicator hN'_meas
      have heq_m : ∀ μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ),
          μ N' = ∫⁻ p, N'.indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂μ := fun μ ↦
        (lintegral_indicator_one hN'_meas).symm
      rw [heq_m radonMeasure2, heq_m radonDiskMeasure, radonMeasure2_def, radonDiskMeasure_def,
        lintegral_prod _ hm_ind.aemeasurable, lintegral_prod _ hm_ind.aemeasurable]
      refine lintegral_mono fun ω ↦ ?_
      have hm_ω : Measurable (fun s : ℝ ↦ N'.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω, s)) :=
        hm_ind.comp (measurable_const.prodMk measurable_id)
      rw [radonWeightMeasure1D_def,
        lintegral_withDensity_eq_lintegral_mul _ measurable_radonWeightDensity hm_ω]
      refine lintegral_mono fun s ↦ ?_
      by_cases hmem : (ω, s) ∈ N'
      · have hs : s ∈ Set.Ioo (-1 : ℝ) 1 := hmem.2.2
        have h0 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
        have hle1 : (1 : ℝ) ≤ (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg h0.le]
          exact one_le_inv_iff₀.mpr ⟨Real.rpow_pos_of_pos h0 _,
            (Real.rpow_le_rpow h0.le (by linarith [sq_nonneg s]) (by norm_num)).trans_eq
              (Real.one_rpow _)⟩
        simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hs, Pi.mul_apply, mul_one]
        simpa using ENNReal.ofReal_le_ofReal hle1
      · simp [Set.indicator_of_notMem hmem]
    exact le_antisymm (h_le.trans (measure_mono_null Set.inter_subset_left hN_zero).le) zero_le
  -- Step 3: Transfer `radonMeasure2`-a.e. agreement of `(-1, 1)`-truncated slices to `diskMeasure`.
  let h₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ :=
    fun ω s ↦ (Set.Ioo (-1 : ℝ) 1).indicator (fun s ↦ g₁ ω s / Real.sqrt (1 - s ^ 2)) s
  let h₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ :=
    fun ω s ↦ (Set.Ioo (-1 : ℝ) 1).indicator (fun s ↦ g₂ ω s / Real.sqrt (1 - s ^ 2)) s
  have hh_ae : Function.uncurry h₁ =ᵐ[radonMeasure2] Function.uncurry h₂ :=
    (by rw [ae_iff]; simpa using hN'_radon2 : ∀ᵐ p ∂radonMeasure2, p ∉ N').mono fun p hp ↦ by
      by_cases hs : p.2 ∈ Set.Ioo (-1 : ℝ) 1
      · have hgeq : g₁ p.1 p.2 = g₂ p.1 p.2 := by_contra fun hne ↦ hp ⟨hN_sub hne, trivial, hs⟩
        simp [Function.uncurry, h₁, h₂, hs, hgeq]
      · simp [Function.uncurry, h₁, h₂, hs]
  rw [Filter.EventuallyEq, diskMeasure_def, ae_restrict_iff' measurableSet_ball]
  refine (ae_realDualRadonTransform_congr hh_ae).mono fun x hx hball ↦ ?_
  have heq₁ : radonDiskBackprojection g₁ x = realDualRadonTransform h₁ x :=
    integral_congr_ae (.of_forall fun ω ↦ by simp [h₁, inner_mem_Ioo_of_mem_ball hball ω])
  have heq₂ : radonDiskBackprojection g₂ x = realDualRadonTransform h₂ x :=
    integral_congr_ae (.of_forall fun ω ↦ by simp [h₂, inner_mem_Ioo_of_mem_ball hball ω])
  rw [heq₁, heq₂, hx]

/-- `radonDiskBackprojection g` is `AEStronglyMeasurable` with respect to `diskMeasure` whenever
`Function.uncurry g` is `AEStronglyMeasurable` with respect to `radonDiskMeasure`. -/
theorem aestronglyMeasurable_radonDiskBackprojection
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ}
    (hg : AEStronglyMeasurable (Function.uncurry g) radonDiskMeasure) :
    AEStronglyMeasurable (radonDiskBackprojection g) diskMeasure := by
  let g₀ := Function.curry (hg.mk (Function.uncurry g))
  have hg₀_eq : Function.uncurry g₀ =ᵐ[radonDiskMeasure] Function.uncurry g := by
    simpa [g₀] using hg.ae_eq_mk.symm
  let h₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ :=
    fun ω s ↦ (Set.Ioo (-1 : ℝ) 1).indicator (fun s ↦ g₀ ω s / Real.sqrt (1 - s ^ 2)) s
  have hh₀_sm : AEStronglyMeasurable (Function.uncurry h₀) radonMeasure2 :=
    (stronglyMeasurable_weighted_slice
      (by simpa [g₀] using hg.stronglyMeasurable_mk)).aestronglyMeasurable
  refine (aestronglyMeasurable_realDualRadonTransform hh₀_sm).restrict.congr ?_
  have h_pt : realDualRadonTransform h₀ =ᵐ[diskMeasure] radonDiskBackprojection g₀ := by
    rw [Filter.EventuallyEq, diskMeasure_def, ae_restrict_iff' measurableSet_ball]
    exact .of_forall fun x hx ↦
      integral_congr_ae (.of_forall fun ω ↦ by simp [h₀, inner_mem_Ioo_of_mem_ball hx ω])
  exact h_pt.trans (ae_radonDiskBackprojection_congr hg₀_eq)

private lemma lintegral_ball_mul_weighted_dual_eq
    {F : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞} (hF : Measurable F)
    {G : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ x in Metric.ball 0 1, F x * ∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ENNReal.ofReal ((1 - ⟪x, ω.1⟫_ℝ ^ 2) ^ (-(1 / 2 : ℝ))) * G (ω, ⟪x, ω.1⟫_ℝ)
        ∂Measure.toSphere volume) =
      ∫⁻ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ,
        (∫⁻ t : ℝ, (Metric.ball 0 1).indicator F (p.2 • p.1.1 + t • perpUnit2 p.1.1)) * G p
        ∂radonDiskMeasure := by
  let Fb := (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator F
  have hFb : Measurable Fb := hF.indicator measurableSet_ball
  let W : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → ℝ≥0∞ := fun p ↦
    (Set.Ioo (-1 : ℝ) 1).indicator (fun s ↦ ENNReal.ofReal ((1 - s ^ 2) ^ (-(1 / 2 : ℝ)))) p.2 *
      G p
  have hW : Measurable W := (measurable_radonWeightDensity.comp measurable_snd).mul hG
  -- Step 1: Rewrite the restricted integral over `B(0, 1)` using `Fb` and `W`,
  -- then swap `x` and `ω`.
  have h_lhs : (∫⁻ x in Metric.ball 0 1, F x *
      ∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ENNReal.ofReal ((1 - ⟪x, ω.1⟫_ℝ ^ 2) ^ (-(1 / 2 : ℝ))) * G (ω, ⟪x, ω.1⟫_ℝ)
        ∂Measure.toSphere volume) =
      ∫⁻ x : EuclideanSpace ℝ (Fin 2), Fb x *
        ∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          W (ω, ⟪x, ω.1⟫_ℝ) ∂Measure.toSphere volume := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    · rw [Set.indicator_of_mem hx]
      simp only [Fb, Set.indicator_of_mem hx]
      congr 1
      exact lintegral_congr fun ω ↦ by
        simp only [W, Set.indicator_of_mem (inner_mem_Ioo_of_mem_ball hx ω)]
    · simp [Fb, hx]
  have h_inner_m : Measurable (fun q : EuclideanSpace ℝ (Fin 2) ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ Fb q.1 * W (q.2, ⟪q.1, q.2.1⟫_ℝ)) :=
    (hFb.comp measurable_fst).mul
      (hW.comp (measurable_snd.prodMk (Continuous.measurable (by fun_prop))))
  rw [h_lhs]
  have h_mul : (∫⁻ x : EuclideanSpace ℝ (Fin 2), Fb x *
      ∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        W (ω, ⟪x, ω.1⟫_ℝ) ∂Measure.toSphere volume) =
      ∫⁻ x : EuclideanSpace ℝ (Fin 2), ∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Fb x * W (ω, ⟪x, ω.1⟫_ℝ) ∂Measure.toSphere volume :=
    lintegral_congr fun x ↦ (lintegral_const_mul _
      (hW.comp (measurable_id.prodMk (Continuous.measurable
        (continuous_const.inner continuous_subtype_val))))).symm
  rw [h_mul, lintegral_lintegral_swap h_inner_m.aemeasurable]
  -- Step 2: For fixed `ω`, apply `planarFrameEquiv ω` and absorb `(1 - s ^ 2) ^ (-1/2)` into `ν₁`.
  have h_omega : ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (∫⁻ x : EuclideanSpace ℝ (Fin 2), Fb x * W (ω, ⟪x, ω.1⟫_ℝ)) =
      ∫⁻ s : ℝ, (∫⁻ t : ℝ, Fb (s • ω.1 + t • perpUnit2 ω.1)) * G (ω, s)
        ∂radonWeightMeasure1D := by
    intro ω
    rw [← (measurePreserving_planarFrameEquiv ω).lintegral_comp_emb
      (planarFrameEquiv ω).measurableEmbedding (fun x ↦ Fb x * W (ω, ⟪x, ω.1⟫_ℝ))]
    have h_in : ∀ q : ℝ × ℝ, ⟪planarFrameEquiv ω q, ω.1⟫_ℝ = q.1 := fun q ↦ by
      have h_eq : planarFrameEquiv ω q = q.1 • ω.1 + q.2 • perpUnit2 ω.1 := rfl
      rw [h_eq, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_one,
        inner_perpUnit2_left, mul_zero, add_zero]
    have hpm : Measurable (fun q : ℝ × ℝ ↦ Fb (planarFrameEquiv ω q) * W (ω, q.1)) :=
      (hFb.comp (planarFrameEquiv ω).measurable).mul
        (hW.comp (measurable_const.prodMk measurable_fst))
    simp_rw [h_in]
    rw [lintegral_prod _ hpm.aemeasurable]
    have h_slice : ∀ s : ℝ, (∫⁻ t : ℝ, Fb (planarFrameEquiv ω (s, t)) * W (ω, s)) =
        ((Set.Ioo (-1 : ℝ) 1).indicator
          (fun s ↦ ENNReal.ofReal ((1 - s ^ 2) ^ (-(1 / 2 : ℝ)))) s) *
          ((∫⁻ t : ℝ, Fb (s • ω.1 + t • perpUnit2 ω.1)) * G (ω, s)) := fun s ↦ by
      have hm_t : Measurable (fun t : ℝ ↦ Fb (planarFrameEquiv ω (s, t))) :=
        hFb.comp ((planarFrameEquiv ω).measurable.comp (measurable_const.prodMk measurable_id))
      have hpf_t : ∀ t : ℝ, planarFrameEquiv ω (s, t) = s • ω.1 + t • perpUnit2 ω.1 :=
        fun _ ↦ rfl
      rw [lintegral_mul_const _ hm_t]
      simp_rw [hpf_t]
      dsimp only [W]
      ring
    simp_rw [h_slice]
    have hslice_m : Measurable (fun s : ℝ ↦
        (∫⁻ t : ℝ, Fb (s • ω.1 + t • perpUnit2 ω.1)) * G (ω, s)) :=
      ((hFb.comp ((measurable_fst.smul_const ω.1).add
        (measurable_snd.smul_const (perpUnit2 ω.1)))).lintegral_prod_right').mul
        (hG.comp (measurable_const.prodMk measurable_id))
    rw [radonWeightMeasure1D_def,
      lintegral_withDensity_eq_lintegral_mul _ measurable_radonWeightDensity hslice_m]
    rfl
  -- Step 3: Reassemble the product integral with respect to `radonDiskMeasure`.
  simp_rw [h_omega]
  have hrhs_m : Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
      (∫⁻ t : ℝ, Fb (p.2 • p.1.1 + t • perpUnit2 p.1.1)) * G p) :=
    ((hFb.comp measurable_planarSlicePoint).lintegral_prod_right').mul hG
  rw [radonDiskMeasure_def, lintegral_prod _ hrhs_m.aemeasurable]

private lemma lintegral_ball_mul_weighted_dual_lt_top
    {f₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hf₀ : MemLp f₀ 2 diskMeasure)
    (hf₀_m : Measurable (fun x ↦ ‖f₀ x‖ₑ))
    {g₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ}
    (hg₀ : MemLp (Function.uncurry g₀) 2 radonDiskMeasure)
    (hg₀_m : Measurable (fun p ↦ ‖Function.uncurry g₀ p‖ₑ)) :
    (∫⁻ x in Metric.ball 0 1, ‖f₀ x‖ₑ *
      ∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ENNReal.ofReal ((1 - ⟪x, ω.1⟫_ℝ ^ 2) ^ (-(1 / 2 : ℝ))) *
          ‖Function.uncurry g₀ (ω, ⟪x, ω.1⟫_ℝ)‖ₑ ∂Measure.toSphere volume) < ⊤ := by
  rw [lintegral_ball_mul_weighted_dual_eq hf₀_m hg₀_m]
  have h1m : Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
      ∫⁻ t : ℝ, (Metric.ball 0 1).indicator
        (fun x ↦ ‖f₀ x‖ₑ) (p.2 • p.1.1 + t • perpUnit2 p.1.1)) :=
    ((hf₀_m.indicator measurableSet_ball).comp measurable_planarSlicePoint).lintegral_prod_right'
  have hconj : Real.HolderConjugate (2 : ℝ) 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq radonDiskMeasure hconj
    h1m.aemeasurable hg₀_m.aemeasurable
  refine hcs.trans_lt (ENNReal.mul_lt_top ?_ ?_)
  · refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
    have h_l2 := lintegral_sq_radonDisk_slice_le hf₀_m
    rw [← diskMeasure_def] at h_l2
    exact (h_l2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lintegral_sq_enorm_lt_top hf₀))).ne
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lintegral_sq_enorm_lt_top hg₀).ne

/-- For every $g \in L^2(\mathbb{S}^1 \times \mathbb{R}, \mu_{\mathrm{R}, \mathbb{D}})$, the
weighted backprojection $R_{\mathbb{D}}^* g$ is integrable on the open unit disk $B(0, 1)$. -/
theorem integrableOn_ball_radonDiskBackprojection
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ}
    (hg : MemLp (Function.uncurry g) 2 radonDiskMeasure) :
    IntegrableOn (radonDiskBackprojection g)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) volume := by
  refine ⟨aestronglyMeasurable_radonDiskBackprojection hg.aestronglyMeasurable, ?_⟩
  let g₀ := Function.curry (hg.aestronglyMeasurable.mk (Function.uncurry g))
  have hg₀_eq : Function.uncurry g₀ =ᵐ[radonDiskMeasure] Function.uncurry g := by
    simpa [g₀] using hg.aestronglyMeasurable.ae_eq_mk.symm
  have hg₀_mem : MemLp (Function.uncurry g₀) 2 radonDiskMeasure := hg.ae_eq hg₀_eq.symm
  have hg₀_meas : Measurable (fun p ↦ ‖Function.uncurry g₀ p‖ₑ) := by
    simpa [g₀] using hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable.eNorm
  rw [HasFiniteIntegral, ← diskMeasure_def,
    lintegral_congr_ae ((ae_radonDiskBackprojection_congr hg₀_eq).symm.mono fun x hx ↦
      congrArg ENorm.eNorm hx), diskMeasure_def]
  have h_pt : (∫⁻ x in Metric.ball 0 1, ‖radonDiskBackprojection g₀ x‖ₑ) ≤
      ∫⁻ x in Metric.ball 0 1, ‖(1 : ℝ)‖ₑ *
        ∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ENNReal.ofReal ((1 - ⟪x, ω.1⟫_ℝ ^ 2) ^ (-(1 / 2 : ℝ))) *
            ‖Function.uncurry g₀ (ω, ⟪x, ω.1⟫_ℝ)‖ₑ ∂Measure.toSphere volume := by
    refine setLIntegral_mono_ae' measurableSet_ball (.of_forall fun x hx ↦ ?_)
    rw [eNorm_one, one_mul, radonDiskBackprojection_apply]
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun ω ↦ ?_)
    have hs := inner_mem_Ioo_of_mem_ball hx ω
    rw [div_eq_mul_inv, eNorm_mul, mul_comm, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), ← rpow_neg_half_eq_inv_sqrt hs]
    rfl
  exact h_pt.trans_lt (lintegral_ball_mul_weighted_dual_lt_top (memLp_const 1) measurable_const
    hg₀_mem hg₀_meas)

private lemma integrable_ball_weighted_dual_pair
    {f₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hf₀ : MemLp f₀ 2 diskMeasure)
    (hf₀_sm : StronglyMeasurable f₀)
    {g₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ}
    (hg₀ : MemLp (Function.uncurry g₀) 2 radonDiskMeasure)
    (hg₀_sm : StronglyMeasurable (Function.uncurry g₀)) :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin 2) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        (Metric.ball 0 1).indicator f₀ p.1 * (Set.Ioo (-1 : ℝ) 1).indicator
          (fun s ↦ g₀ p.2 s / Real.sqrt (1 - s ^ 2)) ⟪p.1, p.2.1⟫_ℝ)
      (volume.prod (Measure.toSphere volume)) := by
  let f₁ := (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator f₀
  let h₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ :=
    fun ω s ↦ (Set.Ioo (-1 : ℝ) 1).indicator (fun s ↦ g₀ ω s / Real.sqrt (1 - s ^ 2)) s
  have hf₁_sm : StronglyMeasurable f₁ := hf₀_sm.indicator measurableSet_ball
  have hh₀_sm := stronglyMeasurable_weighted_slice hg₀_sm
  have hmap : Measurable (fun p : EuclideanSpace ℝ (Fin 2) ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (p.2, ⟪p.1, p.2.1⟫_ℝ)) :=
    measurable_snd.prodMk (Continuous.measurable (by fun_prop))
  -- Step 1: Joint strong measurability on `ℝ² × 𝕊¹`.
  refine ⟨((hf₁_sm.comp_measurable measurable_fst).mul
    (hh₀_sm.comp_measurable hmap)).aestronglyMeasurable, ?_⟩
  -- Step 2: Factor the joint `eNorm` integral via Tonelli and bound by Cauchy–Schwarz.
  rw [HasFiniteIntegral]
  have hm_en : Measurable (fun p : EuclideanSpace ℝ (Fin 2) ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ ‖f₁ p.1 * h₀ p.2 ⟪p.1, p.2.1⟫_ℝ‖ₑ) :=
    ((hf₁_sm.measurable.comp measurable_fst).mul (hh₀_sm.measurable.comp hmap)).eNorm
  have h_eq_enorm :
      (∫⁻ p : EuclideanSpace ℝ (Fin 2) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖f₁ p.1 * h₀ p.2 ⟪p.1, p.2.1⟫_ℝ‖ₑ ∂(volume.prod (Measure.toSphere volume))) =
      ∫⁻ x in Metric.ball 0 1, ‖f₀ x‖ₑ *
        ∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ENNReal.ofReal ((1 - ⟪x, ω.1⟫_ℝ ^ 2) ^ (-(1 / 2 : ℝ))) *
            ‖Function.uncurry g₀ (ω, ⟪x, ω.1⟫_ℝ)‖ₑ ∂Measure.toSphere volume := by
    rw [lintegral_prod _ hm_en.aemeasurable, ← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    · rw [Set.indicator_of_mem hx]
      have h_ω : (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          ‖f₁ x * h₀ ω ⟪x, ω.1⟫_ℝ‖ₑ) = fun ω ↦ ‖f₀ x‖ₑ *
          (ENNReal.ofReal ((1 - ⟪x, ω.1⟫_ℝ ^ 2) ^ (-(1 / 2 : ℝ))) *
            ‖Function.uncurry g₀ (ω, ⟪x, ω.1⟫_ℝ)‖ₑ) := by
        ext ω
        have hs := inner_mem_Ioo_of_mem_ball hx ω
        have h0 : 0 < 1 - ⟪x, ω.1⟫_ℝ ^ 2 := by nlinarith [hs.1, hs.2]
        simp only [f₁, h₀, Set.indicator_of_mem hx, Set.indicator_of_mem hs, div_eq_mul_inv,
          eNorm_mul, Real.eNorm_eq_ofReal_abs, ← rpow_neg_half_eq_inv_sqrt hs, Function.uncurry]
        rw [abs_of_nonneg (Real.rpow_nonneg h0.le _),
          mul_comm (ENNReal.ofReal |g₀ ω ⟪x, ω.1⟫_ℝ|) _]
      have hinner : Continuous (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          ⟪x, ω.1⟫_ℝ) := continuous_const.inner continuous_subtype_val
      have hm_ω : Measurable (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          ENNReal.ofReal ((1 - ⟪x, ω.1⟫_ℝ ^ 2) ^ (-(1 / 2 : ℝ))) *
            ‖Function.uncurry g₀ (ω, ⟪x, ω.1⟫_ℝ)‖ₑ) :=
        (ENNReal.measurable_ofReal.comp
          ((measurable_const.sub (hinner.measurable.pow_const 2)).pow_const _)).mul
          (hg₀_sm.measurable.eNorm.comp (measurable_id.prodMk hinner.measurable))
      rw [h_ω, lintegral_const_mul _ hm_ω]
    · simp [f₁, hx]
  rw [h_eq_enorm]
  exact lintegral_ball_mul_weighted_dual_lt_top hf₀ hf₀_sm.measurable.eNorm
    hg₀ hg₀_sm.measurable.eNorm

private lemma integrable_radonMeasure2_of_radonDiskMeasure
    {R g₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ}
    (hR_sm : StronglyMeasurable (Function.uncurry R))
    (hg₀_sm : StronglyMeasurable (Function.uncurry g₀))
    (hRg_int : Integrable (fun p ↦ R p.1 p.2 * g₀ p.1 p.2) radonDiskMeasure) :
    Integrable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
      R p.1 p.2 * (Set.Ioo (-1 : ℝ) 1).indicator
        (fun s ↦ g₀ p.1 s / Real.sqrt (1 - s ^ 2)) p.2) radonMeasure2 := by
  have hh_sm := stronglyMeasurable_weighted_slice hg₀_sm
  refine ⟨(hR_sm.mul hh_sm).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hm1 : Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
      ‖R p.1 p.2 * (Set.Ioo (-1 : ℝ) 1).indicator
        (fun s ↦ g₀ p.1 s / Real.sqrt (1 - s ^ 2)) p.2‖ₑ) := (hR_sm.mul hh_sm).measurable.eNorm
  have hm2 : Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
      ‖R p.1 p.2 * g₀ p.1 p.2‖ₑ) := (hR_sm.mul hg₀_sm).measurable.eNorm
  have h_l_eq :
      (∫⁻ p, ‖R p.1 p.2 * (Set.Ioo (-1 : ℝ) 1).indicator
        (fun s ↦ g₀ p.1 s / Real.sqrt (1 - s ^ 2)) p.2‖ₑ ∂radonMeasure2) =
      ∫⁻ p, ‖R p.1 p.2 * g₀ p.1 p.2‖ₑ ∂radonDiskMeasure := by
    rw [radonMeasure2_def, radonDiskMeasure_def,
      lintegral_prod _ hm1.aemeasurable, lintegral_prod _ hm2.aemeasurable]
    refine lintegral_congr fun ω ↦ ?_
    have hm_s : Measurable (fun s : ℝ ↦ ‖R ω s * g₀ ω s‖ₑ) :=
      hm2.comp (measurable_const.prodMk measurable_id)
    rw [radonWeightMeasure1D_def,
      lintegral_withDensity_eq_lintegral_mul _ measurable_radonWeightDensity hm_s]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : s ∈ Set.Ioo (-1 : ℝ) 1
    · have h0 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have h_ab : ‖(1 - s ^ 2) ^ (-(1 / 2 : ℝ))‖ₑ =
          ENNReal.ofReal ((1 - s ^ 2) ^ (-(1 / 2 : ℝ))) := by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg h0.le _)]
      dsimp only [Pi.mul_apply]
      rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, div_eq_mul_inv, eNorm_mul, eNorm_mul,
        eNorm_mul, ← rpow_neg_half_eq_inv_sqrt hs, h_ab]
      ac_rfl
    · simp [hs]
  rw [h_l_eq]
  exact hRg_int.2

/-- Exact Fubini adjoint identity between `radonDiskFun` and `radonDiskBackprojection` for
$f \in L^2(\mathbb{D})$ and
$g \in L^2(\mathbb{S}^1 \times \mathbb{R}, \mu_{\mathrm{R}, \mathbb{D}})$. -/
theorem integral_radonDiskFun_mul_eq_integral_mul_backprojection
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : MemLp f 2 diskMeasure)
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ}
    (hg : MemLp (Function.uncurry g) 2 radonDiskMeasure) :
    ∫ p, radonDiskFun f p.1 p.2 * g p.1 p.2 ∂radonDiskMeasure =
      ∫ x, f x * radonDiskBackprojection g x ∂diskMeasure := by
  -- Step 1: Replace `f` and `g` by strongly measurable a.e.-representatives `f₀` and `g₀`.
  let f₀ := hf.aestronglyMeasurable.mk f
  let g₀ := Function.curry (hg.aestronglyMeasurable.mk (Function.uncurry g))
  have hf₀_eq : f =ᵐ[diskMeasure] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hg₀_eq : Function.uncurry g =ᵐ[radonDiskMeasure] Function.uncurry g₀ := by
    simpa [g₀] using hg.aestronglyMeasurable.ae_eq_mk
  have hf₀_mem : MemLp f₀ 2 diskMeasure := hf.ae_eq hf₀_eq
  have hg₀_mem : MemLp (Function.uncurry g₀) 2 radonDiskMeasure := hg.ae_eq hg₀_eq
  have hf₀_sm := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hg₀_sm : StronglyMeasurable (Function.uncurry g₀) := by
    simpa [g₀] using hg.aestronglyMeasurable.stronglyMeasurable_mk
  have hlhs_eq : ∫ p, radonDiskFun f p.1 p.2 * g p.1 p.2 ∂radonDiskMeasure =
      ∫ p, radonDiskFun f₀ p.1 p.2 * g₀ p.1 p.2 ∂radonDiskMeasure :=
    integral_congr_ae ((ae_radonDiskFun_congr hf₀_eq).mul hg₀_eq)
  have hrhs_eq : ∫ x, f x * radonDiskBackprojection g x ∂diskMeasure =
      ∫ x, f₀ x * radonDiskBackprojection g₀ x ∂diskMeasure :=
    integral_congr_ae (hf₀_eq.mul (ae_radonDiskBackprojection_congr hg₀_eq))
  rw [hlhs_eq, hrhs_eq]
  -- Step 2: Establish Fubini integrability on both `ℝ² × 𝕊¹` and `(𝕊¹ × ℝ, radonMeasure2)`.
  let f₁ := (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator f₀
  let h₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ :=
    fun ω s ↦ (Set.Ioo (-1 : ℝ) 1).indicator (fun s ↦ g₀ ω s / Real.sqrt (1 - s ^ 2)) s
  have h_prod_int : Integrable (fun p ↦ realRadonTransform f₁ p.1 p.2 * g₀ p.1 p.2)
      radonDiskMeasure :=
    ((memLp_radonDiskFun hf₀_mem).integrable_mul hg₀_mem).congr
      (.of_forall fun p ↦ by simp [Function.uncurry, radonDiskFun_apply, f₁])
  have hfg_int := integrable_ball_weighted_dual_pair hf₀_mem hf₀_sm hg₀_mem hg₀_sm
  have hRfg_int := integrable_radonMeasure2_of_radonDiskMeasure
    (stronglyMeasurable_realRadonTransform_indicator hf₀_sm) hg₀_sm h_prod_int
  -- Step 3: Rewrite both sides as `radonMeasure2` / `volume` integrals and apply planar duality.
  have hlhs_fub : ∫ p, radonDiskFun f₀ p.1 p.2 * g₀ p.1 p.2 ∂radonDiskMeasure =
      ∫ p, realRadonTransform f₁ p.1 p.2 * h₀ p.1 p.2 ∂radonMeasure2 := by
    rw [radonDiskMeasure_def, integral_prod (fun p ↦ radonDiskFun f₀ p.1 p.2 * g₀ p.1 p.2)
        ((memLp_radonDiskFun hf₀_mem).integrable_mul hg₀_mem),
      radonMeasure2_def, integral_prod _ hRfg_int]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [integral_radonWeightMeasure1D, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    by_cases hs : s ∈ Set.Ioo (-1 : ℝ) 1
    · dsimp only [h₀]
      rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, smul_eq_mul,
        radonDiskFun_apply, rpow_neg_half_eq_inv_sqrt hs, div_eq_mul_inv]
      ring
    · simp [hs]
  have hrhs_fub : ∫ x, f₀ x * radonDiskBackprojection g₀ x ∂diskMeasure =
      ∫ x, f₁ x * realDualRadonTransform h₀ x := by
    rw [diskMeasure_def, ← integral_indicator measurableSet_ball]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    · rw [Set.indicator_of_mem hx]
      dsimp only
      have hf₁x : f₁ x = f₀ x := by simp [f₁, hx]
      rw [hf₁x]
      congr 1
      exact integral_congr_ae (.of_forall fun ω ↦ by
        simp [h₀, inner_mem_Ioo_of_mem_ball hx ω])
    · simp [f₁, hx]
  rw [hlhs_fub, hrhs_fub, integral_mul_realDualRadonTransform hfg_int hRfg_int]

/-- Exact Hilbert-space adjoint identification: for every
$g \in L^2(\mathbb{S}^1 \times \mathbb{R}, \mu_{\mathrm{R}, \mathbb{D}})$,
`radonDiskBackprojection (Function.curry g)` agrees almost everywhere on $\mathbb{D}$ with
`(radonDiskCLM†) g`. -/
theorem radonDiskBackprojection_ae_eq_adjoint (g : Lp ℝ 2 radonDiskMeasure) :
    radonDiskBackprojection (Function.curry g) =ᵐ[diskMeasure] ⇑((radonDiskCLM†) g) := by
  -- Step 1: Verify `diskMeasure`-integrability of both sides and reduce to set-integral equality.
  have h1 : Integrable (radonDiskBackprojection (Function.curry g)) diskMeasure :=
    integrableOn_ball_radonDiskBackprojection (by simpa using Lp.memLp g)
  have h2 : Integrable (⇑((radonDiskCLM†) g)) diskMeasure :=
    integrableOn_univ.mp (integrableOn_Lp_of_measure_ne_top ((radonDiskCLM†) g)
      fact_one_le_two_ennreal.elim (measure_ne_top diskMeasure Set.univ))
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ h1 h2 fun E hE _ ↦ ?_
  -- Step 2: Test against `indicatorConstLp 2 hE 1` via adjointness and Fubini duality.
  let u : Lp ℝ 2 diskMeasure := indicatorConstLp 2 hE (measure_ne_top diskMeasure E) (1 : ℝ)
  let fE : EuclideanSpace ℝ (Fin 2) → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  have hfE_mem : MemLp fE 2 diskMeasure :=
    memLp_indicator_const _ hE.nullMeasurableSet 1 (Or.inr (measure_ne_top diskMeasure E))
  have hu_ae : (u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[diskMeasure] fE := indicatorConstLp_coeFn
  have h_adj : ∫ x in E, (radonDiskCLM†) g x ∂diskMeasure = ⟪u, (radonDiskCLM†) g⟫_ℝ :=
    (L2.inner_indicatorConstLp_one hE (measure_ne_top diskMeasure E) ((radonDiskCLM†) g)).symm
  rw [h_adj, ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  have h_lhs : ∫ p, g p * (radonDiskCLM u) p ∂radonDiskMeasure =
      ∫ p, radonDiskFun fE p.1 p.2 * (Function.curry g) p.1 p.2 ∂radonDiskMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_radonDiskCLM u, ae_radonDiskFun_congr hu_ae] with p hp₁ hp₂
    simp only [Function.curry_apply]
    rw [hp₁, hp₂, mul_comm]
    rfl
  have h_rhs : ∫ x in E, radonDiskBackprojection (Function.curry g) x ∂diskMeasure =
      ∫ x, fE x * radonDiskBackprojection (Function.curry g) x ∂diskMeasure := by
    rw [← integral_indicator hE]
    exact integral_congr_ae (.of_forall fun x ↦ by by_cases hx : x ∈ E <;> simp [fE, hx])
  calc
    ∫ x in E, radonDiskBackprojection (Function.curry g) x ∂diskMeasure
      = ∫ x, fE x * radonDiskBackprojection (Function.curry g) x ∂diskMeasure := h_rhs
    _ = ∫ p, radonDiskFun fE p.1 p.2 * (Function.curry g) p.1 p.2 ∂radonDiskMeasure :=
        (integral_radonDiskFun_mul_eq_integral_mul_backprojection hfE_mem
          (by simpa using Lp.memLp g)).symm
    _ = ∫ p, ⟪(radonDiskCLM u) p, g p⟫_ℝ ∂radonDiskMeasure := by
        rw [← h_lhs]
        exact integral_congr_ae (.of_forall fun p ↦ by simp)

/-- Almost-everywhere evaluation of the adjoint `radonDiskCLM†` on `MemLp.toLp` representatives. -/
theorem coeFn_adjoint_radonDiskCLM_toLp
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ}
    (hg : MemLp (Function.uncurry g) 2 radonDiskMeasure) :
    ((radonDiskCLM†) (hg.toLp (Function.uncurry g)) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
      diskMeasure] radonDiskBackprojection g := by
  have h1 := (radonDiskBackprojection_ae_eq_adjoint (hg.toLp (Function.uncurry g))).symm
  have h2 := ae_radonDiskBackprojection_congr (g₁ := Function.curry (hg.toLp (Function.uncurry g)))
    (g₂ := g) (by simpa only [Function.uncurry_curry] using hg.coeFn_toLp)
  exact h1.trans h2

/-- Operator norm bound $\|R_{\mathbb{D}}^\dagger\| \le \sqrt{4\pi}$. -/
theorem norm_adjoint_radonDiskCLM_le : ‖radonDiskCLM†‖ ≤ Real.sqrt (4 * Real.pi) := by
  rw [LinearIsometryEquiv.norm_map]
  exact norm_radonDiskCLM_le

/-- Pointwise $L^2$ operator norm estimate $\|R_{\mathbb{D}}^\dagger g\| \le \sqrt{4\pi}\,\|g\|$. -/
theorem norm_adjoint_radonDiskCLM_apply_le (g : Lp ℝ 2 radonDiskMeasure) :
    ‖(radonDiskCLM†) g‖ ≤ Real.sqrt (4 * Real.pi) * ‖g‖ :=
  ((radonDiskCLM†).le_opNorm g).trans
    (mul_le_mul_of_nonneg_right norm_adjoint_radonDiskCLM_le (norm_nonneg g))

/-- If $g \in L^2(\mathbb{S}^1 \times \mathbb{R}, \mu_{\mathrm{R}, \mathbb{D}})$, then
`radonDiskBackprojection g` belongs to $L^2(\mathbb{D})$. -/
theorem memLp_radonDiskBackprojection
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ}
    (hg : MemLp (Function.uncurry g) 2 radonDiskMeasure) :
    MemLp (radonDiskBackprojection g) 2 diskMeasure :=
  (Lp.memLp ((radonDiskCLM†) (hg.toLp (Function.uncurry g)))).ae_eq
    (coeFn_adjoint_radonDiskCLM_toLp hg)

end WeightedBackprojectionAndAdjoint

end MeasureTheory
