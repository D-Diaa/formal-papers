/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergmanComposition
public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergmanDensity

import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Isometric Möbius Equivalences and Exact Norms of Affine Composition Operators on $A_\alpha^p$

Develops the isometric rotation and Möbius weighted composition equivalences on
`Complex.DiskWeightedBergmanSpace p α` ($1 \le p < \infty$, $\alpha > -1$), together with the
exact operator (quasi-)norm of affine composition operators $C_{\rho z + c}$ whenever $\rho \neq 0$
and $|\rho| + |c| \le 1$ across the full range $0 < p < \infty$ (and as a `ContinuousLinearMap` for
$1 \le p < \infty$).

## Main declarations

* `Complex.DiskWeightedBergmanSpace.rotIso`, `rotIso_def`, `rotIso_apply_of_mem`,
  `rotIso_apply_of_notMem`, `rotIso_symm`: isometric rotation equivalences on $A_\alpha^p$.
* `Complex.DiskWeightedBergmanSpace.moebiusWeightedIso`, `moebiusWeightedIso_def`,
  `moebiusWeightedIso_apply_of_mem`, `moebiusWeightedIso_apply_of_notMem`,
  `moebiusWeightedIso_symm`: isometric involutive Möbius weighted composition equivalences on
  $A_\alpha^p$.
* `Complex.DiskWeightedBergmanSpace.mapsTo_ball_affine`: disc self-map criterion
  $|\rho| + |c| \le 1$ ($\rho \neq 0$) for $\varphi(z) = \rho z + c$.
* `Complex.DiskWeightedBergmanSpace.memLp_comp_affine`, `integral_comp_affine_rpow_le`,
  `sSup_comp_affine_rpow_root_eq`: $L^p(A_\alpha)$ membership, sharp integral inequality, and exact
  closed-form operator (quasi-)norm for affine composition operators across the full range
  $0 < p < \infty$, $-1 < \alpha$.
* `Complex.DiskWeightedBergmanSpace.norm_compOp_affine_of_add_eq_one`, `norm_compOp_affine`,
  `norm_compOp_affine_zero`, `norm_compOp_affine_half`: exact closed-form `ContinuousLinearMap`
  operator norm of affine composition operators on $A_\alpha^p$ ($1 \le p < \infty$) and concrete
  radial/boundary witnesses.
-/

@[expose] public section
noncomputable section
open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real
namespace Complex
namespace DiskWeightedBergmanSpace
/-! ### 1. Rotation and Möbius Weighted Composition Isometries -/
section Helpers
private lemma p_pos_affine {p : ℝ} [Fact (1 ≤ p)] : 0 < p :=
  lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
private lemma one_sub_norm_sq_pos_affine {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  nlinarith only [norm_nonneg z, mem_ball_zero_iff.mp hz]
private lemma one_sub_conj_mul_mem_slitPlane_affine {a w : ℂ} (ha : ‖a‖ < 1)
    (hw : w ∈ ball (0 : ℂ) 1) : 1 - (starRingEnd ℂ) a * w ∈ slitPlane := by
  refine Or.inl ?_
  have hmul : ‖(starRingEnd ℂ) a * w‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith only [norm_nonneg a, norm_nonneg w, ha, mem_ball_zero_iff.mp hw]
  have hre := Complex.re_le_norm ((starRingEnd ℂ) a * w)
  simp only [Complex.sub_re, Complex.one_re]; linarith
private lemma ofReal_div_cpow_of_pos_of_mem_slitPlane {r : ℝ} (hr : 0 < r) {u : ℂ}
    (hu : u ∈ slitPlane) (s : ℂ) : ((r : ℂ) / u) ^ s = (r : ℂ) ^ s * (u ^ s)⁻¹ := by
  have hu_ne : u ≠ 0 := slitPlane_ne_zero hu
  have hdiv_ne : (r : ℂ) / u ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hu_ne
  rw [div_eq_mul_inv, Complex.cpow_def_of_ne_zero (by simpa [div_eq_mul_inv] using hdiv_ne),
    Complex.log_ofReal_mul hr (inv_ne_zero hu_ne),
    Complex.log_inv u (Complex.slitPlane_arg_ne_pi hu),
    Complex.ofReal_log hr.le, show (Complex.log (r : ℂ) + -Complex.log u) * s =
      Complex.log (r : ℂ) * s + -(Complex.log u * s) by ring, Complex.exp_add, Complex.exp_neg,
    ← Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    ← Complex.cpow_def_of_ne_zero hu_ne]
private lemma mul_cpow_cancel_mid {A B C D x : ℂ} (hB : B ≠ 0) :
    (A * B) * ((C * (D * B⁻¹)) * x) = (A * D * C) * x := by
  calc (A * B) * ((C * (D * B⁻¹)) * x) = (A * D * C) * (B * B⁻¹) * x := by ring
    _ = (A * D * C) * x := by rw [mul_inv_cancel₀ hB, mul_one]
private lemma norm_mkOfDifferentiableOn_eq {p α : ℝ} [Fact (1 ≤ p)] {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_mem : MemLp g (ENNReal.ofReal p) (weightedDiskAreaMeasure α))
    {f : DiskWeightedBergmanSpace p α}
    (heq : ∫ z, ‖g z‖ ^ p ∂weightedDiskAreaMeasure α = ‖f‖ ^ p) :
    ‖mkOfDifferentiableOn p α g hg_diff hg_mem‖ = ‖f‖ := by
  let F := mkOfDifferentiableOn p α g hg_diff hg_mem
  have hpow : ‖F‖ ^ p = ‖f‖ ^ p := by
    rw [norm_rpow_eq_integral, show ∫ z, ‖F z‖ ^ p ∂weightedDiskAreaMeasure α =
      ∫ z, ‖g z‖ ^ p ∂weightedDiskAreaMeasure α from
      integral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ by simp [F, hz]),
      heq]
  exact Real.rpow_left_injOn (p_pos_affine (p := p)).ne' (norm_nonneg F) (norm_nonneg f) hpow
private lemma integrable_norm_rpow_of_pos {p α : ℝ} (hp0 : 0 < p)
    (f : DiskWeightedBergmanSpace p α) :
    Integrable (fun z ↦ ‖f z‖ ^ p) (weightedDiskAreaMeasure α) := by
  simpa [ENNReal.toReal_ofReal hp0.le] using
    f.memLp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
private lemma ofReal_integral_rpow_eq_lintegral {p α : ℝ} (hp0 : 0 < p) {g : ℂ → ℂ}
    (hg : MemLp g (ENNReal.ofReal p) (weightedDiskAreaMeasure α)) :
    ENNReal.ofReal (∫ z, ‖g z‖ ^ p ∂weightedDiskAreaMeasure α) =
      ∫⁻ z, ‖g z‖ₑ ^ p ∂weightedDiskAreaMeasure α := by
  have hint : Integrable (fun z ↦ ‖g z‖ ^ p) (weightedDiskAreaMeasure α) := by
    simpa [ENNReal.toReal_ofReal hp0.le] using
      hg.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦
    Real.rpow_nonneg (norm_nonneg _) _)]
  exact lintegral_congr fun z ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
private lemma circleAverage_norm_rpow_eq_radialMean_of_pos (p : ℝ) (g : ℂ → ℂ) (r : ℝ) :
    Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 r = DiskHardySpace.radialMean p g r := by
  rw [DiskHardySpace.radialMean_eq_intervalIntegral, Real.circleAverage_def, smul_eq_mul]
  congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ by
    simp only [circleMap, zero_add, mul_comm (θ : ℂ) Complex.I]
private lemma radialMean_zero_eq (p : ℝ) (g : ℂ → ℂ) :
    DiskHardySpace.radialMean p g 0 = ‖g 0‖ ^ p := by
  rw [DiskHardySpace.radialMean_eq_intervalIntegral]; simp; field_simp
private lemma memLp_radDil_of_pos {p α : ℝ} [Fact (-1 < α)] {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (f : DiskWeightedBergmanSpace p α) :
    MemLp (fun z ↦ f ((r : ℂ) * z)) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) := by
  have hdiff : DifferentiableOn ℂ (fun z ↦ f ((r : ℂ) * z)) (ball (0 : ℂ) 1) :=
    f.differentiableOn.comp ((differentiableOn_const _).mul differentiableOn_id) fun z hz ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0]
      exact (mul_le_of_le_one_left (norm_nonneg z) hr1).trans_lt (mem_ball_zero_iff.mp hz)
  rcases hr1.eq_or_lt with rfl | hr_lt
  · simpa using f.memLp
  · obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
      (f.continuousOn.mono (closedBall_subset_ball hr_lt))
    refine MemLp.of_bound (aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
      hdiff.continuousOn) (max C 0) ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ ?_)
    have hrz : (r : ℂ) * z ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hr0]
      exact mul_le_of_le_one_right hr0 (mem_ball_zero_iff.mp hz).le
    exact (hC _ hrz).trans (le_max_left C 0)
private lemma integral_radDil_rpow_le_of_pos {p α : ℝ} (hp0 : 0 < p) [Fact (-1 < α)] {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (f : DiskWeightedBergmanSpace p α) :
    ∫ z, ‖f ((r : ℂ) * z)‖ ^ p ∂weightedDiskAreaMeasure α ≤
      ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α := by
  have hmem := memLp_radDil_of_pos hr0 hr1 f
  have hint_r : Integrable (fun z ↦ ‖f ((r : ℂ) * z)‖ ^ p) (weightedDiskAreaMeasure α) := by
    simpa [ENNReal.toReal_ofReal hp0.le] using
      hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  rw [integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real hint_r,
    integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real
      (integrable_norm_rpow_of_pos hp0 f)]
  refine setIntegral_mono_on (integrableOn_radial_circleAverage_weighted hint_r)
    (integrableOn_radial_circleAverage_weighted (integrable_norm_rpow_of_pos hp0 f))
    measurableSet_Ioo fun ρ ⟨hρ0, hρ1⟩ ↦ ?_
  have hrad : Real.circleAverage (fun z ↦ ‖f ((r : ℂ) * z)‖ ^ p) 0 ρ =
      DiskHardySpace.radialMean p f (r * ρ) := by
    rw [circleAverage_norm_rpow_eq_radialMean_of_pos, DiskHardySpace.radialMean_eq_intervalIntegral,
      DiskHardySpace.radialMean_eq_intervalIntegral]
    congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ by simp [mul_assoc]
  rw [hrad, circleAverage_norm_rpow_eq_radialMean_of_pos]
  exact mul_le_mul_of_nonneg_left (DiskHardySpace.radialMean_mono hp0 f.differentiableOn
    (mul_nonneg hr0 hρ0.le) (mul_le_of_le_one_left hρ0.le hr1) hρ1)
    (mul_nonneg (by positivity) (Real.rpow_nonneg (by nlinarith) _))
private lemma norm_apply_zero_rpow_le_integral_of_pos {p α : ℝ} (hp0 : 0 < p) [Fact (-1 < α)]
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hgp : Integrable (fun z ↦ ‖g z‖ ^ p) (weightedDiskAreaMeasure α)) :
    ‖g 0‖ ^ p ≤ (α + 1) * ∫ z, ‖g z‖ ^ p ∂weightedDiskAreaMeasure α := by
  have hα1 : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  have hconst_int : Integrable (fun _ : ℂ ↦ ‖g 0‖ ^ p) (weightedDiskAreaMeasure α) :=
    integrable_const _
  have hint_const : ∫ _z, ‖g 0‖ ^ p ∂weightedDiskAreaMeasure α = (α + 1)⁻¹ * ‖g 0‖ ^ p := by
    rw [integral_const, weightedDiskAreaMeasure_real_univ, one_div, smul_eq_mul]
  have hint_mono : (α + 1)⁻¹ * ‖g 0‖ ^ p ≤ ∫ z, ‖g z‖ ^ p ∂weightedDiskAreaMeasure α := by
    rw [← hint_const, integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real hconst_int,
      integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real hgp]
    refine setIntegral_mono_on (integrableOn_radial_circleAverage_weighted hconst_int)
      (integrableOn_radial_circleAverage_weighted hgp) measurableSet_Ioo fun r hr ↦ ?_
    rw [Real.circleAverage_const, circleAverage_norm_rpow_eq_radialMean_of_pos,
      ← radialMean_zero_eq p g]
    exact mul_le_mul_of_nonneg_left (DiskHardySpace.radialMean_mono hp0 hg le_rfl hr.1.le hr.2)
      (mul_nonneg (by linarith [hr.1]) (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) _))
  have hmul := mul_le_mul_of_nonneg_left hint_mono hα1.le
  rwa [← mul_assoc, mul_inv_cancel₀ hα1.ne', one_mul] at hmul
end Helpers

section RotIso
private def rotComplexLIE {u : ℂ} (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := u * z; invFun z := star u * z; map_add' := mul_add u
  map_smul' r z := by simp only [Complex.real_smul, RingHom.id_apply]; ring
  left_inv z := by
    have h : star u * u = 1 := by simp [Complex.conj_mul', hu]
    dsimp only; rw [← mul_assoc, h, one_mul]
  right_inv z := by
    have h : u * star u = 1 := by simp [Complex.mul_conj', hu]
    dsimp only; rw [← mul_assoc, h, one_mul]
  norm_map' z := by change ‖u * z‖ = ‖z‖; rw [norm_mul, hu, one_mul]
private lemma measurePreserving_mul_weightedDiskAreaMeasure (α : ℝ) {u : ℂ} (hu : ‖u‖ = 1) :
    MeasurePreserving (fun z : ℂ ↦ u * z) (weightedDiskAreaMeasure α)
      (weightedDiskAreaMeasure α) := by
  have hvol := (rotComplexLIE hu).measurePreserving
  have hpre : (fun z : ℂ ↦ u * z) ⁻¹' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 := by ext z; simp [hu]
  have hm : Measurable (fun z : ℂ ↦ u * z) := (continuous_const.mul continuous_id).measurable
  have hdisk : MeasurePreserving (fun z : ℂ ↦ u * z) diskAreaMeasure diskAreaMeasure := by
    refine ⟨hm, ?_⟩; ext s hs
    rw [Measure.map_apply hm hs, diskAreaMeasure_def, _root_.smul_apply, _root_.smul_apply,
      Measure.restrict_apply (hm hs), Measure.restrict_apply hs]; congr 1
    calc volume ((fun z : ℂ ↦ u * z) ⁻¹' s ∩ ball (0 : ℂ) 1)
        = volume ((fun z : ℂ ↦ u * z) ⁻¹' (s ∩ ball (0 : ℂ) 1)) := by rw [preimage_inter, hpre]
      _ = volume (s ∩ ball (0 : ℂ) 1) := hvol.measure_preimage
            (hs.inter (isOpen_ball (x := (0 : ℂ)) (ε := 1)).measurableSet).nullMeasurableSet
  refine ⟨hm, ?_⟩; ext s hs
  rw [Measure.map_apply hm hs, weightedDiskAreaMeasure_def, withDensity_apply _ (hm hs),
    withDensity_apply _ hs, ← lintegral_indicator (hm hs), ← lintegral_indicator hs,
    ← hdisk.lintegral_comp_emb (rotComplexLIE hu).toHomeomorph.measurableEmbedding
      (s.indicator fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α))]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : u * z ∈ s
  · rw [indicator_of_mem hz, indicator_of_mem (mem_preimage.mpr hz), norm_mul, hu, one_mul]
  · rw [indicator_of_notMem hz, indicator_of_notMem (mem_preimage.not.mpr hz)]
/-- Rotation by a unit complex number `‖u‖ = 1` preserves `L^p(weightedDiskAreaMeasure α)`. -/
theorem memLp_rot {p α : ℝ} (f : DiskWeightedBergmanSpace p α) {u : ℂ} (hu : ‖u‖ = 1) :
    MemLp (fun z ↦ f (u * z)) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) :=
  f.memLp.comp_measurePreserving (measurePreserving_mul_weightedDiskAreaMeasure α hu)
/-- Rotation by a unit complex number `‖u‖ = 1` preserves holomorphicity on `ball 0 1`. -/
theorem differentiableOn_rot {p α : ℝ} (f : DiskWeightedBergmanSpace p α) {u : ℂ} (hu : ‖u‖ = 1) :
    DifferentiableOn ℂ (fun z ↦ f (u * z)) (ball (0 : ℂ) 1) :=
  f.differentiableOn.comp ((differentiableOn_const u).mul differentiableOn_id) fun z hz ↦ by
    simpa [hu] using hz
private def rotBergmanFun {p α : ℝ} (u : ℂ) (hu : ‖u‖ = 1)
    (f : DiskWeightedBergmanSpace p α) : DiskWeightedBergmanSpace p α :=
  mkOfDifferentiableOn p α (fun z ↦ f (u * z)) (differentiableOn_rot f hu) (memLp_rot f hu)
private lemma rotBergmanFun_apply {p α : ℝ} {u : ℂ} (hu : ‖u‖ = 1)
    (f : DiskWeightedBergmanSpace p α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    rotBergmanFun u hu f z = f (u * z) := mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz
private lemma integral_rotBergmanFun {p α : ℝ} {u : ℂ} (hu : ‖u‖ = 1)
    (f : DiskWeightedBergmanSpace p α) :
    ∫ z, ‖rotBergmanFun u hu f z‖ ^ p ∂weightedDiskAreaMeasure α =
      ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α := by
  have h1 : ∫ z, ‖rotBergmanFun u hu f z‖ ^ p ∂weightedDiskAreaMeasure α =
      ∫ z, ‖f (u * z)‖ ^ p ∂weightedDiskAreaMeasure α :=
    integral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ by
      dsimp only; rw [rotBergmanFun_apply hu f hz])
  rw [h1]
  exact (measurePreserving_mul_weightedDiskAreaMeasure α hu).integral_comp
    (rotComplexLIE hu).toHomeomorph.measurableEmbedding (fun z ↦ ‖f z‖ ^ p)
/-- Isometric rotation equivalence `f ↦ (z ↦ f (u * z))` on `DiskWeightedBergmanSpace p α`
for any unit complex number `‖u‖ = 1`. -/
def rotIso (p α : ℝ) [Fact (1 ≤ p)] {u : ℂ} (hu : ‖u‖ = 1) :
    DiskWeightedBergmanSpace p α ≃ₗᵢ[ℂ] DiskWeightedBergmanSpace p α where
  toFun f := mkOfDifferentiableOn p α (fun z ↦ f (u * z))
    (differentiableOn_rot f hu) (memLp_rot f hu)
  invFun f := mkOfDifferentiableOn p α (fun z ↦ f (star u * z))
    (differentiableOn_rot f (by simpa using hu)) (memLp_rot f (by simpa using hu))
  map_add' f g := by ext z hz; simp [hz]
  map_smul' c f := by ext z hz; simp [hz]
  left_inv f := by
    ext z hz; have h : u * star u = 1 := by simp [Complex.mul_conj', hu]
    rw [mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz,
      mkOfDifferentiableOn_apply_of_mem p α _ _ _ (by simpa [hu] using hz), ← mul_assoc, h, one_mul]
  right_inv f := by
    ext z hz; have h : star u * u = 1 := by simp [Complex.conj_mul', hu]
    rw [mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz,
      mkOfDifferentiableOn_apply_of_mem p α _ _ _ (by simpa [hu] using hz), ← mul_assoc, h, one_mul]
  norm_map' f := by
    refine norm_mkOfDifferentiableOn_eq (differentiableOn_rot f hu) (memLp_rot f hu) ?_
    rw [norm_rpow_eq_integral]
    exact (measurePreserving_mul_weightedDiskAreaMeasure α hu).integral_comp
      (rotComplexLIE hu).toHomeomorph.measurableEmbedding (fun z ↦ ‖f z‖ ^ p)
variable {p α : ℝ} [Fact (1 ≤ p)]
/-- Definitional expansion of `DiskWeightedBergmanSpace.rotIso`. -/
theorem rotIso_def {u : ℂ} (hu : ‖u‖ = 1) (f : DiskWeightedBergmanSpace p α) (z : ℂ) :
    rotIso p α hu f z = (ball (0 : ℂ) 1).indicator (fun w ↦ f (u * w)) z :=
  mkOfDifferentiableOn_def p α (fun w ↦ f (u * w)) (differentiableOn_rot f hu) (memLp_rot f hu) z
@[simp, grind =]
theorem rotIso_apply_of_mem {u : ℂ} (hu : ‖u‖ = 1) (f : DiskWeightedBergmanSpace p α)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : rotIso p α hu f z = f (u * z) := by
  rw [rotIso_def, indicator_of_mem hz]
/-- Outside `ball 0 1`, `rotIso p α hu f` vanishes. -/
@[grind =]
theorem rotIso_apply_of_notMem {u : ℂ} (hu : ‖u‖ = 1) (f : DiskWeightedBergmanSpace p α)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) : rotIso p α hu f z = 0 := by
  rw [rotIso_def, indicator_of_notMem hz]
/-- Inverse equivalence formula for `rotIso`. -/
@[simp]
theorem rotIso_symm {u : ℂ} (hu : ‖u‖ = 1) :
    (rotIso p α hu).symm = rotIso p α (by simpa using hu : ‖star u‖ = 1) := by
  refine LinearIsometryEquiv.ext fun f ↦ ?_; rw [LinearIsometryEquiv.symm_apply_eq]; ext z hz
  have h : star u * u = 1 := by simp [Complex.conj_mul', hu]
  rw [rotIso_apply_of_mem _ _ hz, rotIso_apply_of_mem _ _ (by simpa [hu] using hz), ← mul_assoc, h,
    one_mul]
end RotIso

section MoebiusWeightedIso
private lemma mapsTo_ball_moebiusInvolution {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    MapsTo (fun z : ℂ ↦ (a - z) / (1 - (starRingEnd ℂ) a * z)) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  fun z hz ↦ by
    have hmem := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one
      (mem_ball_zero_iff.mp ha) hz
    rw [mem_ball_zero_iff] at hmem ⊢; dsimp only
    rwa [show (a - z) / (1 - (starRingEnd ℂ) a * z) =
      -((z - a) / (1 - (starRingEnd ℂ) a * z)) by ring, norm_neg]
private lemma differentiableOn_moebiusInvolution {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (fun z : ℂ ↦ (a - z) / (1 - (starRingEnd ℂ) a * z)) (ball (0 : ℂ) 1) :=
  (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one
    (mem_ball_zero_iff.mp ha)).neg.congr fun _ _ ↦ by dsimp only [Pi.neg_apply]; ring
private lemma moebiusInvolution_invol {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    let σ : ℂ → ℂ := fun w ↦ (a - w) / (1 - (starRingEnd ℂ) a * w); σ (σ z) = z := by
  intro σ
  have hden_z := slitPlane_ne_zero
    (one_sub_conj_mul_mem_slitPlane_affine (mem_ball_zero_iff.mp ha) hz)
  have hden_z' : 1 - z * (starRingEnd ℂ) a ≠ 0 := by simpa [mul_comm] using hden_z
  have h1a : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (one_sub_norm_sq_pos_affine ha).ne'
  have h1aa : (1 : ℂ) - (starRingEnd ℂ) a * a = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [show (starRingEnd ℂ) a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) by simp [Complex.conj_mul']]; push_cast
    ring
  dsimp only [σ]
  rw [show a - (a - z) / (1 - (starRingEnd ℂ) a * z) =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * z / (1 - (starRingEnd ℂ) a * z) by
      rw [sub_div' hden_z, ← h1aa]; congr 1; ring,
    show 1 - (starRingEnd ℂ) a * ((a - z) / (1 - (starRingEnd ℂ) a * z)) =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - (starRingEnd ℂ) a * z) by
      rw [mul_div_assoc', sub_div' hden_z, ← h1aa]; congr 1; ring]
  field_simp [h1a, hden_z, hden_z']
private lemma bijOn_moebiusInvolution {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    BijOn (fun z : ℂ ↦ (a - z) / (1 - (starRingEnd ℂ) a * z)) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  ⟨mapsTo_ball_moebiusInvolution ha, fun x hx y hy hxy ↦ by
      have h1 := moebiusInvolution_invol ha hx; have h2 := moebiusInvolution_invol ha hy
      dsimp only at h1 h2 hxy; rw [← h1, hxy, h2],
    fun y hy ↦ ⟨(a - y) / (1 - (starRingEnd ℂ) a * y),
      mapsTo_ball_moebiusInvolution ha hy, moebiusInvolution_invol ha hy⟩⟩
private lemma deriv_moebiusInvolution_norm {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv (fun w : ℂ ↦ (a - w) / (1 - (starRingEnd ℂ) a * w)) z‖ =
      (1 - ‖a‖ ^ 2) / ‖1 - (starRingEnd ℂ) a * z‖ ^ 2 := by
  have hden_ne := slitPlane_ne_zero (one_sub_conj_mul_mem_slitPlane_affine
    (mem_ball_zero_iff.mp ha) hz)
  have hder : HasDerivAt (fun w : ℂ ↦ (a - w) / (1 - (starRingEnd ℂ) a * w))
      (-((1 - (starRingEnd ℂ) a * a) / (1 - (starRingEnd ℂ) a * z) ^ 2)) z :=
    (TauCeti.hasDerivAt_unitDiscMoebiusFormula a z hden_ne).neg.congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by dsimp only [Pi.neg_apply]; ring)
  rw [hder.deriv, norm_neg, norm_div, norm_pow]; congr 1
  rw [show (starRingEnd ℂ) a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) by simp [Complex.conj_mul'],
    show (1 : ℂ) - ((‖a‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_of_nonneg (one_sub_norm_sq_pos_affine ha).le]
private lemma one_sub_norm_moebiusInvolution_sq {a z : ℂ} (hden : 1 - (starRingEnd ℂ) a * z ≠ 0) :
    1 - ‖(a - z) / (1 - (starRingEnd ℂ) a * z)‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - (starRingEnd ℂ) a * z‖ ^ 2 := by
  have hden_pos : 0 < ‖1 - (starRingEnd ℂ) a * z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden)
  rw [norm_div, div_pow, one_sub_div hden_pos.ne']; congr 1
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Complex.sub_im, Complex.one_im, Complex.mul_im]; ring
/-- Holomorphicity on `ball 0 1` of the weighted Möbius pullback of `f`. -/
theorem differentiableOn_moebiusWeighted (p α : ℝ) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (f : DiskWeightedBergmanSpace p α) :
    DifferentiableOn ℂ (fun z ↦ (((1 - ‖a‖ ^ 2 : ℝ) ^ ((α + 2) / p) : ℝ) : ℂ) *
        (1 - (starRingEnd ℂ) a * z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ) *
        f ((a - z) / (1 - (starRingEnd ℂ) a * z))) (ball (0 : ℂ) 1) := by
  have hcomp := f.differentiableOn.comp (differentiableOn_moebiusInvolution ha)
    (mapsTo_ball_moebiusInvolution ha)
  have hwt : DifferentiableOn ℂ
      (fun z ↦ (1 - (starRingEnd ℂ) a * z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ)) (ball (0 : ℂ) 1) :=
    fun z hz ↦ (((differentiableAt_const 1).sub
      ((differentiableAt_const _).mul differentiableAt_id)).cpow_const
      (one_sub_conj_mul_mem_slitPlane_affine (mem_ball_zero_iff.mp ha) hz)).differentiableWithinAt
  exact ((differentiableOn_const _).mul hwt).mul hcomp
private lemma norm_moebiusWeighted_pt {p α : ℝ} (hp0 : 0 < p) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (f : DiskWeightedBergmanSpace p α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) ^ α * ‖(((1 - ‖a‖ ^ 2 : ℝ) ^ ((α + 2) / p) : ℝ) : ℂ) *
        (1 - (starRingEnd ℂ) a * z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ) *
        f ((a - z) / (1 - (starRingEnd ℂ) a * z))‖ ^ p =
      ‖f ((a - z) / (1 - (starRingEnd ℂ) a * z)) *
          (((1 - ‖(a - z) / (1 - (starRingEnd ℂ) a * z)‖ ^ 2) ^ (α / p) : ℝ) : ℂ)‖ ^ p *
        ‖deriv (fun w : ℂ ↦ (a - w) / (1 - (starRingEnd ℂ) a * w)) z‖ ^ 2 := by
  set σ : ℂ → ℂ := fun w ↦ (a - w) / (1 - (starRingEnd ℂ) a * w)
  have h1a := one_sub_norm_sq_pos_affine ha; have h1z := one_sub_norm_sq_pos_affine hz
  have h1σ := one_sub_norm_sq_pos_affine (mapsTo_ball_moebiusInvolution ha hz)
  have hden_ne := slitPlane_ne_zero
    (one_sub_conj_mul_mem_slitPlane_affine (mem_ball_zero_iff.mp ha) hz)
  have hden_pos : 0 < ‖1 - (starRingEnd ℂ) a * z‖ := norm_pos_iff.mpr hden_ne
  have hden_sq_pos : 0 < ‖1 - (starRingEnd ℂ) a * z‖ ^ 2 := sq_pos_of_pos hden_pos
  have hcpow : ‖(1 - (starRingEnd ℂ) a * z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ)‖ =
      ‖1 - (starRingEnd ℂ) a * z‖ ^ (-(2 * (α + 2) / p)) := by
    rw [Complex.norm_cpow_of_ne_zero hden_ne]; simp
  have hca_nn : 0 ≤ (1 - ‖a‖ ^ 2) ^ ((α + 2) / p) := Real.rpow_nonneg h1a.le _
  have hgw : ‖(((1 - ‖a‖ ^ 2 : ℝ) ^ ((α + 2) / p) : ℝ) : ℂ) *
        (1 - (starRingEnd ℂ) a * z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ) * f (σ z)‖ ^ p =
      ‖f (σ z)‖ ^ p * (1 - ‖a‖ ^ 2) ^ (α + 2) * ‖1 - (starRingEnd ℂ) a * z‖ ^ (-(2 * (α + 2))) := by
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg hca_nn, hcpow,
      Real.mul_rpow (mul_nonneg hca_nn (Real.rpow_nonneg hden_pos.le _)) (norm_nonneg _),
      Real.mul_rpow hca_nn (Real.rpow_nonneg hden_pos.le _), ← Real.rpow_mul h1a.le,
      div_mul_cancel₀ (α + 2) hp0.ne', ← Real.rpow_mul hden_pos.le, neg_mul,
      div_mul_cancel₀ (2 * (α + 2)) hp0.ne']; ring
  have hh_norm : ‖f (σ z) * (((1 - ‖σ z‖ ^ 2) ^ (α / p) : ℝ) : ℂ)‖ ^ p =
      ‖f (σ z)‖ ^ p * (1 - ‖σ z‖ ^ 2) ^ α := by
    rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg h1σ.le _),
      Real.mul_rpow (norm_nonneg _) (Real.rpow_nonneg h1σ.le _), ← Real.rpow_mul h1σ.le,
      div_mul_cancel₀ α hp0.ne']
  rw [hgw, hh_norm, one_sub_norm_moebiusInvolution_sq hden_ne, deriv_moebiusInvolution_norm ha hz,
    Real.div_rpow (mul_nonneg h1a.le h1z.le) hden_sq_pos.le, Real.mul_rpow h1a.le h1z.le, div_pow,
    show (1 - ‖a‖ ^ 2) ^ (α + 2) = (1 - ‖a‖ ^ 2) ^ α * (1 - ‖a‖ ^ 2) ^ 2 by
      rw [Real.rpow_add h1a, Real.rpow_two],
    show ‖1 - (starRingEnd ℂ) a * z‖ ^ (-(2 * (α + 2))) =
      ((‖1 - (starRingEnd ℂ) a * z‖ ^ 2) ^ α * (‖1 - (starRingEnd ℂ) a * z‖ ^ 2) ^ 2)⁻¹ by
      rw [← Real.rpow_natCast ‖1 - (starRingEnd ℂ) a * z‖ 2, ← Real.rpow_mul hden_pos.le,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul hden_pos.le, ← Real.rpow_add hden_pos,
        ← Real.rpow_neg hden_pos.le]; congr 1; ring]
  field_simp [(Real.rpow_pos_of_pos hden_sq_pos α).ne', hden_sq_pos.ne']
private lemma memLp_and_integral_moebiusWeighted {p α : ℝ} (hp0 : 0 < p)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (f : DiskWeightedBergmanSpace p α) :
    MemLp (fun z ↦ (((1 - ‖a‖ ^ 2 : ℝ) ^ ((α + 2) / p) : ℝ) : ℂ) *
        (1 - (starRingEnd ℂ) a * z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ) *
        f ((a - z) / (1 - (starRingEnd ℂ) a * z))) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) ∧
      ∫ z, ‖(((1 - ‖a‖ ^ 2 : ℝ) ^ ((α + 2) / p) : ℝ) : ℂ) *
          (1 - (starRingEnd ℂ) a * z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ) *
          f ((a - z) / (1 - (starRingEnd ℂ) a * z))‖ ^ p ∂weightedDiskAreaMeasure α =
        ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α := by
  let g : ℂ → ℂ := fun z ↦ (((1 - ‖a‖ ^ 2 : ℝ) ^ ((α + 2) / p) : ℝ) : ℂ) *
    (1 - (starRingEnd ℂ) a * z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ) *
    f ((a - z) / (1 - (starRingEnd ℂ) a * z))
  let σ : ℂ → ℂ := fun w ↦ (a - w) / (1 - (starRingEnd ℂ) a * w)
  let h : ℂ → ℂ := fun u ↦ f u * (((1 - ‖u‖ ^ 2) ^ (α / p) : ℝ) : ℂ)
  have hh_norm : ∀ u ∈ ball (0 : ℂ) 1, ‖h u‖ ^ p = ‖f u‖ ^ p * (1 - ‖u‖ ^ 2) ^ α := fun u hu ↦ by
    have h1u := one_sub_norm_sq_pos_affine hu; dsimp only [h]
    rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg h1u.le _),
      Real.mul_rpow (norm_nonneg _) (Real.rpow_nonneg h1u.le _), ← Real.rpow_mul h1u.le,
      div_mul_cancel₀ α hp0.ne']
  have hh_int : Integrable (fun u ↦ ‖h u‖ ^ p) diskAreaMeasure :=
    ((integrable_weightedDiskAreaMeasure_iff.mp (integrable_norm_rpow_of_pos hp0 f)).congr
      (ae_mem_ball_diskAreaMeasure.mono fun u _ ↦ by simp [smul_eq_mul, mul_comm])).congr
      (ae_mem_ball_diskAreaMeasure.mono fun u hu ↦ (hh_norm u hu).symm)
  have hg_int_disk : Integrable (fun z ↦ ((1 - ‖z‖ ^ 2) ^ α) • ‖g z‖ ^ p) diskAreaMeasure :=
    (integrable_norm_rpow_mul_norm_deriv_sq_of_injOn (p := p)
      (differentiableOn_moebiusInvolution ha) (mapsTo_ball_moebiusInvolution ha)
      (bijOn_moebiusInvolution ha).injOn hh_int).congr
      (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ by
        dsimp only; rw [smul_eq_mul, ← norm_moebiusWeighted_pt hp0 ha f hz])
  have hg_memLp : MemLp g (ENNReal.ofReal p) (weightedDiskAreaMeasure α) := by
    rw [← integrable_norm_rpow_iff (aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
      (differentiableOn_moebiusWeighted p α ha f).continuousOn) (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
    exact integrable_weightedDiskAreaMeasure_iff.mpr hg_int_disk
  have hg_eq : ∫ z, ‖g z‖ ^ p ∂weightedDiskAreaMeasure α =
      ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α := by
    rw [integral_weightedDiskAreaMeasure_eq, integral_weightedDiskAreaMeasure_eq,
      show ∫ z, ((1 - ‖z‖ ^ 2) ^ α) • ‖g z‖ ^ p ∂diskAreaMeasure =
        ∫ z, ‖h (σ z)‖ ^ p * ‖deriv σ z‖ ^ 2 ∂diskAreaMeasure from
        integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ by
          dsimp only; rw [smul_eq_mul, norm_moebiusWeighted_pt hp0 ha f hz]),
      integral_norm_rpow_mul_norm_deriv_sq_eq_of_bijOn (differentiableOn_moebiusInvolution ha)
        (bijOn_moebiusInvolution ha)]
    exact integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun u hu ↦ by
      dsimp only; rw [hh_norm u hu, smul_eq_mul, mul_comm])
  exact ⟨hg_memLp, hg_eq⟩
/-- `L^p(weightedDiskAreaMeasure α)` membership and exact `p`-norm preservation for the
weighted Möbius pullback of `f`. -/
theorem memLp_and_norm_moebiusWeighted {p α : ℝ} [Fact (1 ≤ p)]
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (f : DiskWeightedBergmanSpace p α) :
    MemLp (fun z ↦ (((1 - ‖a‖ ^ 2 : ℝ) ^ ((α + 2) / p) : ℝ) : ℂ) *
        (1 - (starRingEnd ℂ) a * z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ) *
        f ((a - z) / (1 - (starRingEnd ℂ) a * z))) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) ∧
      ∫ z, ‖(((1 - ‖a‖ ^ 2 : ℝ) ^ ((α + 2) / p) : ℝ) : ℂ) *
          (1 - (starRingEnd ℂ) a * z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ) *
          f ((a - z) / (1 - (starRingEnd ℂ) a * z))‖ ^ p ∂weightedDiskAreaMeasure α = ‖f‖ ^ p := by
  have h := memLp_and_integral_moebiusWeighted (p_pos_affine (p := p)) ha f
  rwa [← norm_rpow_eq_integral] at h
private lemma moebiusWeighted_invol_eval (p α : ℝ) [Fact (1 ≤ p)]
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (f : DiskWeightedBergmanSpace p α) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    let F : DiskWeightedBergmanSpace p α := mkOfDifferentiableOn p α
      (fun w ↦ (((1 - ‖a‖ ^ 2 : ℝ) ^ ((α + 2) / p) : ℝ) : ℂ) *
        (1 - (starRingEnd ℂ) a * w) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ) *
        f ((a - w) / (1 - (starRingEnd ℂ) a * w)))
      (differentiableOn_moebiusWeighted p α ha f) (memLp_and_norm_moebiusWeighted ha f).1
    (((1 - ‖a‖ ^ 2 : ℝ) ^ ((α + 2) / p) : ℝ) : ℂ) *
      (1 - (starRingEnd ℂ) a * z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ) *
      F ((a - z) / (1 - (starRingEnd ℂ) a * z)) = f z := by
  intro F; let σ : ℂ → ℂ := fun w ↦ (a - w) / (1 - (starRingEnd ℂ) a * w)
  have h1a := one_sub_norm_sq_pos_affine ha
  have hslit_z := one_sub_conj_mul_mem_slitPlane_affine (mem_ball_zero_iff.mp ha) hz
  have hden_z := slitPlane_ne_zero hslit_z
  have h1aa : (1 : ℂ) - (starRingEnd ℂ) a * a = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [show (starRingEnd ℂ) a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) by simp [Complex.conj_mul']]
    push_cast; ring
  have hden_eq : 1 - (starRingEnd ℂ) a * σ z =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - (starRingEnd ℂ) a * z) := by
    dsimp only [σ]; rw [mul_div_assoc', sub_div' hden_z, ← h1aa]; congr 1; ring
  have hcpow_σ : (1 - (starRingEnd ℂ) a * σ z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ) =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ) *
        ((1 - (starRingEnd ℂ) a * z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ))⁻¹ := by
    rw [hden_eq]; exact ofReal_div_cpow_of_pos_of_mem_slitPlane h1a hslit_z _
  have hr_eq : (((1 - ‖a‖ ^ 2 : ℝ) ^ ((α + 2) / p) : ℝ) : ℂ) *
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ) *
      (((1 - ‖a‖ ^ 2 : ℝ) ^ ((α + 2) / p) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_cpow h1a.le, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Real.rpow_add h1a, ← Real.rpow_add h1a,
      show (α + 2) / p + -(2 * (α + 2) / p) + (α + 2) / p = 0 by ring,
      Real.rpow_zero, Complex.ofReal_one]
  rw [mkOfDifferentiableOn_apply_of_mem p α _ _ _ (mapsTo_ball_moebiusInvolution ha hz)]
  change _ = f z
  rw [show (a - (a - z) / (1 - (starRingEnd ℂ) a * z)) /
    (1 - (starRingEnd ℂ) a * ((a - z) / (1 - (starRingEnd ℂ) a * z))) = z from
      moebiusInvolution_invol ha hz]
  dsimp only [σ] at hcpow_σ
  rw [hcpow_σ, mul_cpow_cancel_mid (Complex.cpow_ne_zero_iff.mpr (Or.inl hden_z)), hr_eq, one_mul]
/-- Isometric involutive Möbius weighted composition equivalence on `DiskWeightedBergmanSpace p α`
sending `f` to `z ↦ (1 - ‖a‖ ^ 2) ^ ((α + 2) / p) * (1 - conj a * z) ^ (-(2 * (α + 2) / p)) *
f ((a - z) / (1 - conj a * z))` on `Metric.ball (0 : ℂ) 1` (and `0` outside). -/
def moebiusWeightedIso (p α : ℝ) [Fact (1 ≤ p)] {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    DiskWeightedBergmanSpace p α ≃ₗᵢ[ℂ] DiskWeightedBergmanSpace p α where
  toFun f := mkOfDifferentiableOn p α
    (fun z ↦ (((1 - ‖a‖ ^ 2 : ℝ) ^ ((α + 2) / p) : ℝ) : ℂ) *
      (1 - (starRingEnd ℂ) a * z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ) *
      f ((a - z) / (1 - (starRingEnd ℂ) a * z)))
    (differentiableOn_moebiusWeighted p α ha f) (memLp_and_norm_moebiusWeighted ha f).1
  invFun f := mkOfDifferentiableOn p α
    (fun z ↦ (((1 - ‖a‖ ^ 2 : ℝ) ^ ((α + 2) / p) : ℝ) : ℂ) *
      (1 - (starRingEnd ℂ) a * z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ) *
      f ((a - z) / (1 - (starRingEnd ℂ) a * z)))
    (differentiableOn_moebiusWeighted p α ha f) (memLp_and_norm_moebiusWeighted ha f).1
  map_add' f g := by ext z hz; simp [hz, mul_add]
  map_smul' c f := by ext z hz; simp [hz]; ring
  left_inv f := by
    ext z hz; rw [mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz]
    exact moebiusWeighted_invol_eval p α ha f hz
  right_inv f := by
    ext z hz; rw [mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz]
    exact moebiusWeighted_invol_eval p α ha f hz
  norm_map' f := by
    exact norm_mkOfDifferentiableOn_eq (differentiableOn_moebiusWeighted p α ha f)
      (memLp_and_norm_moebiusWeighted ha f).1 (memLp_and_norm_moebiusWeighted ha f).2
variable {p α : ℝ} [Fact (1 ≤ p)]
/-- Definitional expansion of `DiskWeightedBergmanSpace.moebiusWeightedIso`. -/
theorem moebiusWeightedIso_def {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (f : DiskWeightedBergmanSpace p α) (z : ℂ) :
    moebiusWeightedIso p α ha f z = (ball (0 : ℂ) 1).indicator
      (fun w ↦ (((1 - ‖a‖ ^ 2 : ℝ) ^ ((α + 2) / p) : ℝ) : ℂ) *
        (1 - (starRingEnd ℂ) a * w) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ) *
        f ((a - w) / (1 - (starRingEnd ℂ) a * w))) z :=
  mkOfDifferentiableOn_def p α _ (differentiableOn_moebiusWeighted p α ha f)
    (memLp_and_norm_moebiusWeighted ha f).1 z
@[simp, grind =]
theorem moebiusWeightedIso_apply_of_mem {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (f : DiskWeightedBergmanSpace p α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    moebiusWeightedIso p α ha f z = (((1 - ‖a‖ ^ 2 : ℝ) ^ ((α + 2) / p) : ℝ) : ℂ) *
      (1 - (starRingEnd ℂ) a * z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ) *
      f ((a - z) / (1 - (starRingEnd ℂ) a * z)) := by
  rw [moebiusWeightedIso_def, indicator_of_mem hz]
/-- Outside `ball 0 1`, `moebiusWeightedIso p α ha f` vanishes. -/
@[grind =]
theorem moebiusWeightedIso_apply_of_notMem {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (f : DiskWeightedBergmanSpace p α) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    moebiusWeightedIso p α ha f z = 0 := by rw [moebiusWeightedIso_def, indicator_of_notMem hz]
/-- Involution inverse formula for `moebiusWeightedIso`. -/
@[simp]
theorem moebiusWeightedIso_symm {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    (moebiusWeightedIso p α ha).symm = moebiusWeightedIso p α ha := rfl
end MoebiusWeightedIso

/-! ### 2. Full Range `0 < p < ∞`: Invariance, Integral Bound, and Exact `sSup` Norm -/
section AffineNormPos
/-- An affine map `z ↦ ρ * z + c` with `‖ρ‖ + ‖c‖ ≤ 1` and `ρ ≠ 0` maps `Metric.ball (0 : ℂ) 1`
into itself. -/
theorem mapsTo_ball_affine {ρ c : ℂ} (hsum : ‖ρ‖ + ‖c‖ ≤ 1) (hρ : ρ ≠ 0) :
    MapsTo (fun z ↦ ρ * z + c) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
  rw [mem_ball_zero_iff] at hz ⊢
  have hmul : ‖ρ‖ * ‖z‖ < ‖ρ‖ * 1 := mul_lt_mul_of_pos_left hz (norm_pos_iff.mpr hρ)
  calc ‖ρ * z + c‖ ≤ ‖ρ * z‖ + ‖c‖ := norm_add_le _ _
    _ = ‖ρ‖ * ‖z‖ + ‖c‖ := by rw [norm_mul]
    _ < 1 := by linarith
private lemma differentiableOn_affine (ρ c : ℂ) :
    DifferentiableOn ℂ (fun z ↦ ρ * z + c) (ball (0 : ℂ) 1) :=
  ((differentiableOn_const ρ).mul differentiableOn_id).add (differentiableOn_const c)
private lemma affine_hrR_eq {ρ c a r P D S : ℝ} (hc_ne : 2 * c ≠ 0) (h1va : 1 - (c + ρ) * a ≠ 0)
    (hP : P = 1 + ρ ^ 2 - c ^ 2) (hD : D = P ^ 2 - 4 * ρ ^ 2) (hD0 : 0 ≤ D)
    (hS : S = Real.sqrt D) (ha : 2 * c * a = 1 + c ^ 2 - ρ ^ 2 - S)
    (hr : r = (c + ρ - a) / (1 - (c + ρ) * a)) : r * ((P + S) / 2) = ρ := by
  have hdiff : (P - S) * (P + S) = 4 * ρ ^ 2 := by
    rw [hS, mul_comm, ← sq_sub_sq, Real.sq_sqrt hD0, hD]; ring
  have hLHS : 2 * c * ((c + ρ - a) * (P + S)) = (2 * ρ * (ρ + c) - (P - S)) * (P + S) := by
    rw [show 2 * c * ((c + ρ - a) * (P + S)) = (2 * c * (c + ρ) - 2 * c * a) * (P + S) by ring,
      ha, hP]; ring
  have hRHS : 2 * c * ((1 - (c + ρ) * a) * (2 * ρ)) = 2 * ρ * (ρ + c) * (P + S) - 4 * ρ ^ 2 := by
    rw [show 2 * c * ((1 - (c + ρ) * a) * (2 * ρ)) = (2 * c - (c + ρ) * (2 * c * a)) * (2 * ρ)
      by ring, ha, hP]; ring
  have hquad : (c + ρ - a) * (P + S) = (1 - (c + ρ) * a) * (2 * ρ) :=
    mul_left_cancel₀ hc_ne (by rw [hLHS, hRHS, sub_mul, hdiff])
  rw [hr, div_mul_div_comm, div_eq_iff (mul_ne_zero h1va two_ne_zero),
    show ρ * ((1 - (c + ρ) * a) * 2) = (1 - (c + ρ) * a) * (2 * ρ) by ring]
  exact hquad
private lemma affine_AB_eq {ρ c u v a r b : ℝ} (hu : u = c - ρ) (hv : v = c + ρ)
    (hb : b = a * r) (h1a2 : 1 - a ^ 2 ≠ 0) (h1b2 : 1 - b ^ 2 ≠ 0) (h1va : 1 - v * a ≠ 0)
    (h1au : 1 - a * u ≠ 0) (h1par : 1 + a * r ≠ 0) (h1mar : 1 - a * r ≠ 0)
    (hr_v : r = (v - a) / (1 - v * a)) (hr_u : r = (a - u) / (1 - a * u)) :
    r * (1 - a ^ 2) / (1 - b ^ 2) = ρ ∧ a * (1 - r ^ 2) / (1 - b ^ 2) = c := by
  have hsum : r * (1 - a ^ 2) / (1 - b ^ 2) + a * (1 - r ^ 2) / (1 - b ^ 2) = v := by
    rw [show r * (1 - a ^ 2) / (1 - b ^ 2) + a * (1 - r ^ 2) / (1 - b ^ 2) =
        (a + r) / (1 + a * r) by
        rw [← add_div, eq_div_iff h1par, div_mul_eq_mul_div, div_eq_iff h1b2, hb]; ring,
      hr_v, show a + (v - a) / (1 - v * a) = v * (1 - a ^ 2) / (1 - v * a) by
        rw [eq_div_iff h1va, add_mul, div_mul_cancel₀ _ h1va]; ring,
      show 1 + a * ((v - a) / (1 - v * a)) = (1 - a ^ 2) / (1 - v * a) by
        rw [eq_div_iff h1va, add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ h1va]; ring,
      div_div_div_cancel_right₀ h1va, mul_div_cancel_right₀ v h1a2]
  have hdiff : -(r * (1 - a ^ 2) / (1 - b ^ 2)) + a * (1 - r ^ 2) / (1 - b ^ 2) = u := by
    rw [show -(r * (1 - a ^ 2) / (1 - b ^ 2)) + a * (1 - r ^ 2) / (1 - b ^ 2) =
        (a - r) / (1 - a * r) by
        rw [← neg_div, ← add_div, eq_div_iff h1mar, div_mul_eq_mul_div, div_eq_iff h1b2, hb]; ring,
      hr_u, show a - (a - u) / (1 - a * u) = u * (1 - a ^ 2) / (1 - a * u) by
        rw [eq_div_iff h1au, sub_mul, div_mul_cancel₀ _ h1au]; ring,
      show 1 - a * ((a - u) / (1 - a * u)) = (1 - a ^ 2) / (1 - a * u) by
        rw [eq_div_iff h1au, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ h1au]; ring,
      div_div_div_cancel_right₀ h1au, mul_div_cancel_right₀ u h1a2]
  exact ⟨by linarith, by linarith⟩
private lemma affine_complex_mobius_id {ρ c a r b : ℝ} (hb : b = a * r)
    (hA : r * (1 - a ^ 2) / (1 - b ^ 2) = ρ) (hB : a * (1 - r ^ 2) / (1 - b ^ 2) = c)
    {z : ℂ} (hz : 1 - (b : ℂ) * z ≠ 0) :
    1 - (a : ℂ) * ((r : ℂ) * (((b : ℂ) - z) / (1 - (b : ℂ) * z))) =
      ((1 - b ^ 2 : ℝ) : ℂ) / (1 - (b : ℂ) * z) ∧
    ((a : ℂ) - (r : ℂ) * (((b : ℂ) - z) / (1 - (b : ℂ) * z))) /
      (1 - (a : ℂ) * ((r : ℂ) * (((b : ℂ) - z) / (1 - (b : ℂ) * z)))) = (ρ : ℂ) * z + (c : ℂ) := by
  have hden : 1 - (a : ℂ) * ((r : ℂ) * (((b : ℂ) - z) / (1 - (b : ℂ) * z))) =
      ((1 - b ^ 2 : ℝ) : ℂ) / (1 - (b : ℂ) * z) := by
    rw [mul_div_assoc', mul_div_assoc', sub_div' hz]; congr 1; rw [hb]; push_cast; ring
  have hA_c : (r : ℂ) * (1 - (a : ℂ) ^ 2) / ((1 - b ^ 2 : ℝ) : ℂ) = (ρ : ℂ) := by
    have := congrArg (Complex.ofReal : ℝ → ℂ) hA; simpa using this
  have hB_c : (a : ℂ) * (1 - (r : ℂ) ^ 2) / ((1 - b ^ 2 : ℝ) : ℂ) = (c : ℂ) := by
    have := congrArg (Complex.ofReal : ℝ → ℂ) hB; simpa using this
  refine ⟨hden, ?_⟩
  rw [hden, show (a : ℂ) - (r : ℂ) * (((b : ℂ) - z) / (1 - (b : ℂ) * z)) =
      ((a : ℂ) * (1 - (b : ℂ) * z) - (r : ℂ) * ((b : ℂ) - z)) / (1 - (b : ℂ) * z) by
      rw [mul_div_assoc', sub_div' hz], div_div_div_cancel_right₀ hz,
    show (a : ℂ) * (1 - (b : ℂ) * z) - (r : ℂ) * ((b : ℂ) - z) =
      (r : ℂ) * (1 - (a : ℂ) ^ 2) * z + (a : ℂ) * (1 - (r : ℂ) ^ 2) by
      rw [hb]; push_cast; ring, add_div, mul_div_right_comm, hA_c, hB_c]
private lemma affine_strict_factor_params {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c) (hsum : ρ + c < 1) :
    let P : ℝ := 1 + ρ ^ 2 - c ^ 2; let D : ℝ := P ^ 2 - 4 * ρ ^ 2
    let R_plus : ℝ := (P + Real.sqrt D) / 2
    ∃ a r b : ℝ, 0 < a ∧ a < 1 ∧ 0 < r ∧ r < 1 ∧ b = a * r ∧ 0 < R_plus ∧
      (1 - a ^ 2) / (1 - b ^ 2) = R_plus ∧
      (∀ z : ℂ, 1 - (b : ℂ) * z ≠ 0 →
        1 - (a : ℂ) * ((r : ℂ) * (((b : ℂ) - z) / (1 - (b : ℂ) * z))) =
          ((1 - b ^ 2 : ℝ) : ℂ) / (1 - (b : ℂ) * z) ∧
        ((a : ℂ) - (r : ℂ) * (((b : ℂ) - z) / (1 - (b : ℂ) * z))) /
          (1 - (a : ℂ) * ((r : ℂ) * (((b : ℂ) - z) / (1 - (b : ℂ) * z)))) =
          (ρ : ℂ) * z + (c : ℂ)) := by
  intro P D R_plus
  set u : ℝ := c - ρ; set v : ℝ := c + ρ; set S : ℝ := Real.sqrt D
  have hD_eq : D = (1 - u ^ 2) * (1 - v ^ 2) := by dsimp [D, P, u, v]; ring
  have hD_eq' : D = (1 + u * v) ^ 2 - (u + v) ^ 2 := by dsimp [D, P, u, v]; ring
  have hv0 : 0 < v := by linarith
  have hv1 : v < 1 := by linarith
  have huv_pos : 0 < u + v := by dsimp [u, v]; linarith
  have hu_sq_lt : u ^ 2 < v ^ 2 := by
    have hdiff : v ^ 2 - u ^ 2 = 4 * ρ * c := by dsimp [u, v]; ring
    nlinarith only [hdiff, hρ, hc]
  have h1v_pos : 0 < 1 - v ^ 2 := by nlinarith only [hv0, hv1]
  have hD_pos : 0 < D := by rw [hD_eq]; exact mul_pos (by linarith) h1v_pos
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hD_pos
  have hS_sq : S ^ 2 = D := Real.sq_sqrt hD_pos.le
  have h1uv_pos : 0 < 1 + u * v := by
    have h1uv : 1 + u * v = 1 + c ^ 2 - ρ ^ 2 := by dsimp [u, v]; ring
    nlinarith only [h1uv, sq_nonneg c, hρ, hc, hsum]
  have hS_lt_1uv : S < 1 + u * v := (sq_lt_sq₀ hS_pos.le h1uv_pos.le).mp
    (by rw [hS_sq, hD_eq']; nlinarith only [sq_pos_of_pos huv_pos])
  have h1u1v_lt_S : (1 - u) * (1 - v) < S := by
    have h1u_gt : 0 < 1 - u := by linarith
    have h1v_gt : 0 < 1 - v := by linarith
    refine (sq_lt_sq₀ (mul_pos h1u_gt h1v_gt).le hS_pos.le).mp ?_; rw [hS_sq, hD_eq]
    have hfac : (1 - u ^ 2) * (1 - v ^ 2) - ((1 - u) * (1 - v)) ^ 2 =
        (1 - u) * (1 - v) * (2 * (u + v)) := by ring
    linarith [mul_pos (mul_pos h1u_gt h1v_gt) (show 0 < 2 * (u + v) by linarith)]
  have h1v2_lt_S : 1 - v ^ 2 < S := by
    refine (sq_lt_sq₀ h1v_pos.le hS_pos.le).mp ?_; rw [hS_sq, hD_eq]
    have hfac : (1 - u ^ 2) * (1 - v ^ 2) - (1 - v ^ 2) ^ 2 = (1 - v ^ 2) * (v ^ 2 - u ^ 2) := by
      ring
    nlinarith only [hfac, h1v_pos, hu_sq_lt]
  set a : ℝ := (1 + u * v - S) / (u + v)
  have ha0 : 0 < a := div_pos (sub_pos.mpr hS_lt_1uv) huv_pos
  have ha1 : a < 1 := (div_lt_one huv_pos).mpr (by linarith)
  have ha_lt_v : a < v := (div_lt_iff₀ huv_pos).mpr (by linarith)
  set r : ℝ := (v - a) / (1 - v * a)
  have h1va_pos : 0 < 1 - v * a := by nlinarith only [hv0, hv1, ha0, ha1]
  have hr0 : 0 < r := div_pos (sub_pos.mpr ha_lt_v) h1va_pos
  have hr1 : r < 1 := (div_lt_one h1va_pos).mpr (by nlinarith only [hv1, ha0])
  set b : ℝ := a * r
  have hb0 : 0 < b := mul_pos ha0 hr0
  have hb1 : b < 1 := by nlinarith only [ha0, ha1, hr0, hr1]
  have ha_quad : 2 * (1 + u * v) * a - (u + v) * (1 + a ^ 2) = 0 := by
    dsimp only [a]
    have h2 : (u + v) * (2 * (1 + u * v) * ((1 + u * v - S) / (u + v)) -
        (u + v) * (1 + ((1 + u * v - S) / (u + v)) ^ 2)) =
        (1 + u * v) ^ 2 - (u + v) ^ 2 - S ^ 2 := by field_simp [huv_pos.ne']; ring
    rw [hS_sq, hD_eq', sub_self] at h2; exact (mul_eq_zero.mp h2).resolve_left huv_pos.ne'
  have h1au_pos : 0 < 1 - a * u := by
    have hu1 : -1 < u := by linarith
    have hu2 : u < 1 := by linarith
    nlinarith only [ha0, ha1, hu1, hu2]
  have hr_u : r = (a - u) / (1 - a * u) := by
    dsimp only [r]; rw [div_eq_div_iff h1va_pos.ne' h1au_pos.ne']; linarith
  obtain ⟨hA_eq, hB_eq⟩ := affine_AB_eq (u := u) (v := v) (a := a) (r := r) (b := b)
    rfl rfl rfl (by nlinarith only [ha0, ha1]) (by nlinarith only [hb0, hb1]) h1va_pos.ne'
    h1au_pos.ne' (by positivity) (by linarith) rfl hr_u
  have hP_pos : 0 < P := by dsimp [P]; nlinarith only [hρ, hc, hsum]
  have hrR : r * R_plus = ρ := by
    have ha_mul : 2 * c * a = 1 + c ^ 2 - ρ ^ 2 - S := by
      dsimp only [a]; rw [show u + v = 2 * c by dsimp [u, v]; ring,
        show 1 + u * v = 1 + c ^ 2 - ρ ^ 2 by dsimp [u, v]; ring,
        mul_div_cancel₀ _ (by linarith : 2 * c ≠ 0)]
    exact affine_hrR_eq (by linarith) h1va_pos.ne' rfl rfl hD_pos.le rfl ha_mul rfl
  have h1 : r * ((1 - a ^ 2) / (1 - b ^ 2)) = ρ := by rw [← mul_div_assoc, hA_eq]
  exact ⟨a, r, b, ha0, ha1, hr0, hr1, rfl, div_pos (add_pos hP_pos hS_pos) two_pos,
    mul_left_cancel₀ hr0.ne' (h1.trans hrR.symm),
    fun z hz ↦ affine_complex_mobius_id rfl hA_eq hB_eq hz⟩
private lemma one_sub_inv_nat_props :
    let t : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    (∀ n, 0 < t n) ∧ (∀ n, t n < 1) ∧ Tendsto t atTop (𝓝 (1 : ℝ)) := by
  intro t; refine ⟨fun n ↦ ?_, fun n ↦ ?_, ?_⟩
  · have hn : (0 : ℝ) < n + 2 := by positivity
    dsimp only [t]; rw [sub_pos, div_lt_one hn]; linarith
  · have hn : (0 : ℝ) < n + 2 := by positivity
    dsimp only [t]; linarith [div_pos one_pos hn]
  · have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (Tendsto.atTop_add tendsto_natCast_atTop_atTop (tendsto_const_nhds (x := (2 : ℝ)))))
    rw [sub_zero] at h1; exact h1
private lemma memLp_and_integral_comp_affine_zero {p α : ℝ} (hp0 : 0 < p) [Fact (-1 < α)]
    {ρ : ℂ} (hρ_le : ‖ρ‖ ≤ 1) (hρ : ρ ≠ 0) (f : DiskWeightedBergmanSpace p α) :
    MemLp (fun z ↦ f (ρ * z)) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) ∧
      ∫ z, ‖f (ρ * z)‖ ^ p ∂weightedDiskAreaMeasure α ≤
        ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α := by
  have hρ_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  let u : ℂ := ρ / (‖ρ‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    dsimp only [u]; rw [norm_div, Complex.norm_of_nonneg hρ_pos.le, div_self hρ_pos.ne']
  let g := rotBergmanFun u hu f
  have hg_eq : ∀ z ∈ ball (0 : ℂ) 1, g ((‖ρ‖ : ℂ) * z) = f (ρ * z) := fun z hz ↦ by
    have hz_mem : (‖ρ‖ : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hρ_pos.le]
      exact (mul_le_of_le_one_left (norm_nonneg z) hρ_le).trans_lt (mem_ball_zero_iff.mp hz)
    have hmul : u * ((‖ρ‖ : ℂ) * z) = ρ * z := by
      dsimp only [u]; rw [← mul_assoc, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hρ_pos.ne')]
    rw [rotBergmanFun_apply hu f hz_mem, hmul]
  refine ⟨(memLp_radDil_of_pos hρ_pos.le hρ_le g).ae_eq
      ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ hg_eq z hz), ?_⟩
  have hcongr : ∫ z, ‖f (ρ * z)‖ ^ p ∂weightedDiskAreaMeasure α =
      ∫ z, ‖g ((‖ρ‖ : ℂ) * z)‖ ^ p ∂weightedDiskAreaMeasure α :=
    integral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ by
      dsimp only; rw [hg_eq z hz])
  exact hcongr ▸ (integral_radDil_rpow_le_of_pos hp0 hρ_pos.le hρ_le g).trans_eq
    (integral_rotBergmanFun hu f)
private lemma memLp_and_integral_comp_affine_real_lt_one {p α : ℝ} (hp0 : 0 < p) [Fact (-1 < α)]
    {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c) (hsum : ρ + c < 1) (f : DiskWeightedBergmanSpace p α) :
    let P : ℝ := 1 + ρ ^ 2 - c ^ 2; let R_plus : ℝ := (P + Real.sqrt (P ^ 2 - 4 * ρ ^ 2)) / 2
    MemLp (fun z ↦ f ((ρ : ℂ) * z + (c : ℂ))) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) ∧
      ∫ z, ‖f ((ρ : ℂ) * z + (c : ℂ))‖ ^ p ∂weightedDiskAreaMeasure α ≤
        R_plus ^ (-(α + 2)) * ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α := by
  intro P R_plus
  obtain ⟨a, r, b, ha0, ha1, hr0, hr1, hb_eq, hR_pos, hratio, hcomp_id⟩ :=
    affine_strict_factor_params hρ hc hsum
  have ha_mem : (a : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg ha0.le]; exact ha1
  have hb0 : 0 < b := by rw [hb_eq]; exact mul_pos ha0 hr0
  have hb_lt : b < 1 := by rw [hb_eq]; nlinarith only [ha0, ha1, hr0, hr1]
  have hb_mem : (b : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hb0.le]; exact hb_lt
  have h1a : 0 < 1 - a ^ 2 := by nlinarith only [ha0, ha1]
  have h1b : 0 < 1 - b ^ 2 := by nlinarith only [hb0, hb_lt]
  let Ua_f : DiskWeightedBergmanSpace p α := mkOfDifferentiableOn p α _
    (differentiableOn_moebiusWeighted p α ha_mem f)
    (memLp_and_integral_moebiusWeighted hp0 ha_mem f).1
  let Dr_Ua_f : DiskWeightedBergmanSpace p α := mkOfDifferentiableOn p α
    (fun z ↦ Ua_f ((r : ℂ) * z)) (differentiableOn_radDil r hr0.le hr1.le Ua_f)
    (memLp_radDil_of_pos hr0.le hr1.le Ua_f)
  let hUb := memLp_and_integral_moebiusWeighted hp0 hb_mem Dr_Ua_f
  have hconst_prod : (((1 - b ^ 2 : ℝ) ^ ((α + 2) / p) : ℝ) : ℂ) *
      ((1 - b ^ 2 : ℝ) : ℂ) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ) *
      (((1 - a ^ 2 : ℝ) ^ ((α + 2) / p) : ℝ) : ℂ) = ((R_plus ^ ((α + 2) / p) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cpow h1b.le, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Real.rpow_add h1b, show (α + 2) / p + -(2 * (α + 2) / p) = -((α + 2) / p) by ring,
      Real.rpow_neg h1b.le, mul_comm ((1 - b ^ 2) ^ ((α + 2) / p))⁻¹, ← div_eq_mul_inv,
      ← Real.div_rpow h1a.le h1b.le, hratio]
  have hpt : ∀ z ∈ ball (0 : ℂ) 1,
      ((R_plus ^ (-((α + 2) / p)) : ℝ) : ℂ) *
        ((((1 - ‖(b : ℂ)‖ ^ 2 : ℝ) ^ ((α + 2) / p) : ℝ) : ℂ) *
          (1 - (starRingEnd ℂ) (b : ℂ) * z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ) *
          Dr_Ua_f (((b : ℂ) - z) / (1 - (starRingEnd ℂ) (b : ℂ) * z))) =
        f ((ρ : ℂ) * z + (c : ℂ)) := fun z hz ↦ by
    have hbz_slit : 1 - (b : ℂ) * z ∈ slitPlane := by
      simpa only [Complex.conj_ofReal] using
        one_sub_conj_mul_mem_slitPlane_affine (mem_ball_zero_iff.mp hb_mem) hz
    have hbz_ne := slitPlane_ne_zero hbz_slit
    let w : ℂ := ((b : ℂ) - z) / (1 - (b : ℂ) * z)
    have hw_mem : w ∈ ball (0 : ℂ) 1 := by simpa [w] using mapsTo_ball_moebiusInvolution hb_mem hz
    have hrw_mem : (r : ℂ) * w ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le]
      exact (mul_le_of_le_one_left (norm_nonneg w) hr1.le).trans_lt (mem_ball_zero_iff.mp hw_mem)
    obtain ⟨hden_rw, harg_rw⟩ := hcomp_id z hbz_ne
    have hcpow_rw : (1 - (a : ℂ) * ((r : ℂ) * w)) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ) =
        ((1 - b ^ 2 : ℝ) : ℂ) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ) *
          ((1 - (b : ℂ) * z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ))⁻¹ := by
      rw [hden_rw]; exact ofReal_div_cpow_of_pos_of_mem_slitPlane h1b hbz_slit _
    rw [Complex.conj_ofReal, Complex.norm_of_nonneg hb0.le]
    change ((R_plus ^ (-((α + 2) / p)) : ℝ) : ℂ) * ((((1 - b ^ 2 : ℝ) ^ ((α + 2) / p) : ℝ) : ℂ) *
        (1 - (b : ℂ) * z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ) * Dr_Ua_f w) = _
    rw [show Dr_Ua_f w = Ua_f ((r : ℂ) * w) from mkOfDifferentiableOn_apply_of_mem p α _ _ _ hw_mem,
      show Ua_f ((r : ℂ) * w) = (((1 - ‖(a : ℂ)‖ ^ 2 : ℝ) ^ ((α + 2) / p) : ℝ) : ℂ) *
          (1 - (starRingEnd ℂ) (a : ℂ) * ((r : ℂ) * w)) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ) *
          f (((a : ℂ) - (r : ℂ) * w) / (1 - (starRingEnd ℂ) (a : ℂ) * ((r : ℂ) * w))) from
        mkOfDifferentiableOn_apply_of_mem p α _ _ _ hrw_mem,
      Complex.conj_ofReal, Complex.norm_of_nonneg ha0.le, harg_rw, hcpow_rw,
      mul_cpow_cancel_mid (Complex.cpow_ne_zero_iff.mpr (Or.inl hbz_ne)), hconst_prod, ← mul_assoc,
      ← Complex.ofReal_mul, ← Real.rpow_add hR_pos, neg_add_cancel, Real.rpow_zero,
      Complex.ofReal_one, one_mul]
  let g_b : ℂ → ℂ := fun z ↦ (((1 - ‖(b : ℂ)‖ ^ 2 : ℝ) ^ ((α + 2) / p) : ℝ) : ℂ) *
    (1 - (starRingEnd ℂ) (b : ℂ) * z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ) *
    Dr_Ua_f (((b : ℂ) - z) / (1 - (starRingEnd ℂ) (b : ℂ) * z))
  refine ⟨(hUb.1.const_smul ((R_plus ^ (-((α + 2) / p)) : ℝ) : ℂ)).ae_eq
      ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ hpt z hz), ?_⟩
  have hint_eq : ∫ z, ‖f ((ρ : ℂ) * z + (c : ℂ))‖ ^ p ∂weightedDiskAreaMeasure α =
      R_plus ^ (-(α + 2)) * ∫ z, ‖g_b z‖ ^ p ∂weightedDiskAreaMeasure α := by
    have hconst : (R_plus ^ (-((α + 2) / p))) ^ p = R_plus ^ (-(α + 2)) := by
      rw [← Real.rpow_mul hR_pos.le, neg_mul, div_mul_cancel₀ (α + 2) hp0.ne']
    rw [← integral_const_mul, ← hconst]
    refine integral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ ?_)
    dsimp only; rw [← hpt z hz, norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hR_pos.le _),
      Real.mul_rpow (Real.rpow_nonneg hR_pos.le _) (norm_nonneg _)]
  have hUa_int : ∫ z, ‖Ua_f z‖ ^ p ∂weightedDiskAreaMeasure α =
      ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α :=
    (integral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ by
      dsimp only [Ua_f]; rw [mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz])).trans
      (memLp_and_integral_moebiusWeighted hp0 ha_mem f).2
  have hDr_int : ∫ z, ‖Dr_Ua_f z‖ ^ p ∂weightedDiskAreaMeasure α ≤
      ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α := by
    have hcongr : ∫ z, ‖Dr_Ua_f z‖ ^ p ∂weightedDiskAreaMeasure α =
        ∫ z, ‖Ua_f ((r : ℂ) * z)‖ ^ p ∂weightedDiskAreaMeasure α :=
      integral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ by
        dsimp only [Dr_Ua_f]; rw [mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz])
    exact hcongr ▸ (integral_radDil_rpow_le_of_pos hp0 hr0.le hr1.le Ua_f).trans_eq hUa_int
  rw [hint_eq, show ∫ z, ‖g_b z‖ ^ p ∂weightedDiskAreaMeasure α =
      ∫ z, ‖Dr_Ua_f z‖ ^ p ∂weightedDiskAreaMeasure α from hUb.2]
  exact mul_le_mul_of_nonneg_left hDr_int (Real.rpow_nonneg hR_pos.le _)
private lemma affine_rot_decomp {ρ c : ℂ} (hρ : ρ ≠ 0) (hc : c ≠ 0) :
    let u_c : ℂ := c / (‖c‖ : ℂ); let u_ρ : ℂ := ρ / (‖ρ‖ : ℂ)
    let v₁ : ℂ := u_c; let v₂ : ℂ := star u_c * u_ρ
    ‖v₁‖ = 1 ∧ ‖v₂‖ = 1 ∧ ∀ z : ℂ, v₁ * ((‖ρ‖ : ℂ) * (v₂ * z) + (‖c‖ : ℂ)) = ρ * z + c := by
  intro u_c u_ρ v₁ v₂
  have hρ_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ; have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hu_c : ‖u_c‖ = 1 := by
    dsimp only [u_c]; rw [norm_div, Complex.norm_of_nonneg hc_pos.le, div_self hc_pos.ne']
  have hu_ρ : ‖u_ρ‖ = 1 := by
    dsimp only [u_ρ]; rw [norm_div, Complex.norm_of_nonneg hρ_pos.le, div_self hρ_pos.ne']
  refine ⟨hu_c, by simp [v₂, hu_c, hu_ρ], fun z ↦ ?_⟩
  have hconj : u_c * star u_c = 1 := by simp [Complex.mul_conj', hu_c]
  rw [show v₁ * ((‖ρ‖ : ℂ) * (v₂ * z) + (‖c‖ : ℂ)) =
      (u_c * star u_c) * (u_ρ * (‖ρ‖ : ℂ)) * z + u_c * (‖c‖ : ℂ) by dsimp only [v₁, v₂]; ring,
    hconj, one_mul, div_mul_cancel₀ ρ (Complex.ofReal_ne_zero.mpr hρ_pos.ne'),
    div_mul_cancel₀ c (Complex.ofReal_ne_zero.mpr hc_pos.ne')]
private lemma affine_denom_nonneg {ρ c : ℂ} (hsum : ‖ρ‖ + ‖c‖ ≤ 1) (hρ : ρ ≠ 0) :
    0 ≤ (1 + ‖ρ‖ ^ 2 - ‖c‖ ^ 2) ^ 2 - 4 * ‖ρ‖ ^ 2 ∧ 0 < 1 + ‖ρ‖ ^ 2 - ‖c‖ ^ 2 := by
  have hfac : (1 + ‖ρ‖ ^ 2 - ‖c‖ ^ 2) ^ 2 - 4 * ‖ρ‖ ^ 2 =
      (1 - (‖c‖ - ‖ρ‖) ^ 2) * (1 - (‖c‖ + ‖ρ‖) ^ 2) := by ring
  have h1 : (‖c‖ - ‖ρ‖) ^ 2 ≤ 1 := by nlinarith [norm_nonneg ρ, norm_nonneg c]
  have h2 : (‖c‖ + ‖ρ‖) ^ 2 ≤ 1 := by nlinarith [norm_nonneg ρ, norm_nonneg c]
  refine ⟨by rw [hfac]; exact mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2), ?_⟩
  have hρ_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ; nlinarith [norm_nonneg c]
private lemma affine_denom_zero_eq {ρ : ℂ} (hρ : ‖ρ‖ ≤ 1) :
    2 / (1 + ‖ρ‖ ^ 2 - ‖(0 : ℂ)‖ ^ 2 +
      Real.sqrt ((1 + ‖ρ‖ ^ 2 - ‖(0 : ℂ)‖ ^ 2) ^ 2 - 4 * ‖ρ‖ ^ 2)) = 1 := by
  have h1ρ : 0 ≤ 1 - ‖ρ‖ ^ 2 := by nlinarith [norm_nonneg ρ]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  rw [show (1 + ‖ρ‖ ^ 2) ^ 2 - 4 * ‖ρ‖ ^ 2 = (1 - ‖ρ‖ ^ 2) ^ 2 by ring, Real.sqrt_sq h1ρ,
    show 1 + ‖ρ‖ ^ 2 + (1 - ‖ρ‖ ^ 2) = 2 by ring, div_self two_ne_zero]
private lemma affine_denom_bdry_eq {ρ c : ℂ} (hsum : ‖ρ‖ + ‖c‖ = 1) (hρ_pos : 0 < ‖ρ‖) :
    2 / (1 + ‖ρ‖ ^ 2 - ‖c‖ ^ 2 +
      Real.sqrt ((1 + ‖ρ‖ ^ 2 - ‖c‖ ^ 2) ^ 2 - 4 * ‖ρ‖ ^ 2)) = ‖ρ‖⁻¹ := by
  have hP : 1 + ‖ρ‖ ^ 2 - ‖c‖ ^ 2 = 2 * ‖ρ‖ := by rw [show ‖c‖ = 1 - ‖ρ‖ by linarith]; ring
  rw [show (1 + ‖ρ‖ ^ 2 - ‖c‖ ^ 2) ^ 2 - 4 * ‖ρ‖ ^ 2 = 0 by rw [hP]; ring,
    Real.sqrt_zero, add_zero, hP]; field_simp [hρ_pos.ne']
private lemma memLp_and_integral_comp_affine_of_add_lt_one {p α : ℝ} (hp0 : 0 < p) [Fact (-1 < α)]
    {ρ c : ℂ} (hsum : ‖ρ‖ + ‖c‖ < 1) (hρ : ρ ≠ 0) (f : DiskWeightedBergmanSpace p α) :
    MemLp (fun z ↦ f (ρ * z + c)) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) ∧
      ∫ z, ‖f (ρ * z + c)‖ ^ p ∂weightedDiskAreaMeasure α ≤
        (2 / (1 + ‖ρ‖ ^ 2 - ‖c‖ ^ 2 +
          Real.sqrt ((1 + ‖ρ‖ ^ 2 - ‖c‖ ^ 2) ^ 2 - 4 * ‖ρ‖ ^ 2))) ^ (α + 2) *
          ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α := by
  by_cases hc : c = 0
  · subst hc; have hρ_le : ‖ρ‖ ≤ 1 := by simpa using hsum.le
    rw [affine_denom_zero_eq hρ_le, Real.one_rpow, one_mul]
    simpa only [add_zero] using memLp_and_integral_comp_affine_zero hp0 hρ_le hρ f
  · have hρ_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ; have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    let v₁ : ℂ := c / (‖c‖ : ℂ); let v₂ : ℂ := star v₁ * (ρ / (‖ρ‖ : ℂ))
    obtain ⟨hv₁, hv₂, hid⟩ := affine_rot_decomp hρ hc
    let g := rotBergmanFun v₁ hv₁ f
    obtain ⟨hg_mem, hg_int⟩ := memLp_and_integral_comp_affine_real_lt_one hp0 hρ_pos hc_pos hsum g
    have hg_eq : ∀ z ∈ ball (0 : ℂ) 1,
        g ((‖ρ‖ : ℂ) * (v₂ * z) + (‖c‖ : ℂ)) = f (ρ * z + c) := fun z hz ↦ by
      have hv₂z : v₂ * z ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, hv₂, one_mul]; exact mem_ball_zero_iff.mp hz
      have hmap : (‖ρ‖ : ℂ) * (v₂ * z) + (‖c‖ : ℂ) ∈ ball (0 : ℂ) 1 :=
        mapsTo_ball_affine (ρ := (‖ρ‖ : ℂ)) (c := (‖c‖ : ℂ)) (by simpa using hsum.le)
          (Complex.ofReal_ne_zero.mpr hρ_pos.ne') hv₂z
      rw [rotBergmanFun_apply hv₁ f hmap, hid z]
    have hmem : MemLp (fun z ↦ f (ρ * z + c)) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) :=
      (hg_mem.comp_measurePreserving (measurePreserving_mul_weightedDiskAreaMeasure α hv₂)).ae_eq
        ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ hg_eq z hz)
    have hrot_int : ∫ z, ‖f (ρ * z + c)‖ ^ p ∂weightedDiskAreaMeasure α =
        ∫ z, ‖g ((‖ρ‖ : ℂ) * z + (‖c‖ : ℂ))‖ ^ p ∂weightedDiskAreaMeasure α := by
      have h1 : ∫ z, ‖f (ρ * z + c)‖ ^ p ∂weightedDiskAreaMeasure α =
          ∫ z, ‖g ((‖ρ‖ : ℂ) * (v₂ * z) + (‖c‖ : ℂ))‖ ^ p ∂weightedDiskAreaMeasure α :=
        integral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ by
          dsimp only; rw [hg_eq z hz])
      rw [h1]
      exact (measurePreserving_mul_weightedDiskAreaMeasure α hv₂).integral_comp
        (rotComplexLIE hv₂).toHomeomorph.measurableEmbedding
        (fun w ↦ ‖g ((‖ρ‖ : ℂ) * w + (‖c‖ : ℂ))‖ ^ p)
    obtain ⟨_, hP_pos⟩ := affine_denom_nonneg hsum.le hρ
    have hden_pos : 0 < (1 + ‖ρ‖ ^ 2 - ‖c‖ ^ 2 +
        Real.sqrt ((1 + ‖ρ‖ ^ 2 - ‖c‖ ^ 2) ^ 2 - 4 * ‖ρ‖ ^ 2)) / 2 :=
      div_pos (add_pos_of_pos_of_nonneg hP_pos (Real.sqrt_nonneg _)) zero_lt_two
    rw [Real.rpow_neg hden_pos.le, ← Real.inv_rpow hden_pos.le, inv_div,
      integral_rotBergmanFun hv₁ f] at hg_int
    simpa only [Complex.norm_of_nonneg hρ_pos.le, Complex.norm_of_nonneg hc_pos.le] using
      ⟨hmem, hrot_int.trans_le hg_int⟩
/-- Membership in $L^p(\mathbb{D}, \mathrm{d}A_\alpha)$ and exact upper integral bound for the
affine composition pullback $z \mapsto f(\rho z + c)$ across the full range `0 < p < ∞`,
`-1 < α`, `‖ρ‖ + ‖c‖ ≤ 1`, `ρ ≠ 0`. -/
theorem memLp_and_integral_comp_affine_le {p α : ℝ} (hp0 : 0 < p) [Fact (-1 < α)]
    {ρ c : ℂ} (hsum : ‖ρ‖ + ‖c‖ ≤ 1) (hρ : ρ ≠ 0) (f : DiskWeightedBergmanSpace p α) :
    MemLp (fun z ↦ f (ρ * z + c)) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) ∧
      ∫ z, ‖f (ρ * z + c)‖ ^ p ∂weightedDiskAreaMeasure α ≤
        (2 / (1 + ‖ρ‖ ^ 2 - ‖c‖ ^ 2 +
          Real.sqrt ((1 + ‖ρ‖ ^ 2 - ‖c‖ ^ 2) ^ 2 - 4 * ‖ρ‖ ^ 2))) ^ (α + 2) *
          ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α := by
  rcases hsum.lt_or_eq with hlt | heq
  · exact memLp_and_integral_comp_affine_of_add_lt_one hp0 hlt hρ f
  · have hρ_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
    rw [affine_denom_bdry_eq heq hρ_pos, Real.inv_rpow hρ_pos.le, ← Real.rpow_neg hρ_pos.le]
    obtain ⟨ht_pos, ht_lt, ht_lim⟩ := one_sub_inv_nat_props
    let t : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    let G : ℝ → ℝ := fun x ↦ (2 / (1 + (x * ‖ρ‖) ^ 2 - (x * ‖c‖) ^ 2 + Real.sqrt
        ((1 + (x * ‖ρ‖) ^ 2 - (x * ‖c‖) ^ 2) ^ 2 - 4 * (x * ‖ρ‖) ^ 2))) ^ (α + 2)
    have hP : 1 + ‖ρ‖ ^ 2 - ‖c‖ ^ 2 = 2 * ‖ρ‖ := by rw [show ‖c‖ = 1 - ‖ρ‖ by linarith]; ring
    have hden_1 : 1 + (1 * ‖ρ‖) ^ 2 - (1 * ‖c‖) ^ 2 + Real.sqrt
        ((1 + (1 * ‖ρ‖) ^ 2 - (1 * ‖c‖) ^ 2) ^ 2 - 4 * (1 * ‖ρ‖) ^ 2) = 2 * ‖ρ‖ := by
      rw [one_mul, one_mul, hP, show (2 * ‖ρ‖) ^ 2 - 4 * ‖ρ‖ ^ 2 = 0 by ring, Real.sqrt_zero,
        add_zero]
    have hG_at1 : G 1 = ‖ρ‖ ^ (-(α + 2)) := by
      dsimp only [G]; rw [hden_1, show (2 : ℝ) / (2 * ‖ρ‖) = ‖ρ‖⁻¹ by field_simp [hρ_pos.ne'],
        Real.rpow_neg_eq_inv_rpow]
    have hG_cont : ContinuousAt G 1 := by
      have hden_cont : Continuous (fun x : ℝ ↦ 1 + (x * ‖ρ‖) ^ 2 - (x * ‖c‖) ^ 2 + Real.sqrt
          ((1 + (x * ‖ρ‖) ^ 2 - (x * ‖c‖) ^ 2) ^ 2 - 4 * (x * ‖ρ‖) ^ 2)) :=
        (by fun_prop : Continuous fun x : ℝ ↦ 1 + (x * ‖ρ‖) ^ 2 - (x * ‖c‖) ^ 2).add
          (Real.continuous_sqrt.comp (by fun_prop))
      have hden_ne : 1 + (1 * ‖ρ‖) ^ 2 - (1 * ‖c‖) ^ 2 + Real.sqrt
          ((1 + (1 * ‖ρ‖) ^ 2 - (1 * ‖c‖) ^ 2) ^ 2 - 4 * (1 * ‖ρ‖) ^ 2) ≠ 0 := by
        rw [hden_1]; exact mul_ne_zero two_ne_zero hρ_pos.ne'
      exact (continuousAt_const.div hden_cont.continuousAt hden_ne).rpow_const
        (Or.inl (div_ne_zero two_ne_zero hden_ne))
    have hG_lim : Tendsto (fun n ↦ G (t n)) atTop (𝓝 (‖ρ‖ ^ (-(α + 2)))) :=
      hG_at1 ▸ hG_cont.tendsto.comp ht_lim
    let φ_n : ℕ → ℂ → ℂ := fun n z ↦ ((t n : ℂ) * ρ) * z + (t n : ℂ) * c
    have hsub_n : ∀ n, MemLp (fun z ↦ f (φ_n n z)) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) ∧
        ∫ z, ‖f (φ_n n z)‖ ^ p ∂weightedDiskAreaMeasure α ≤
          G (t n) * ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α := fun n ↦ by
      have hsum_n : ‖(t n : ℂ) * ρ‖ + ‖(t n : ℂ) * c‖ < 1 := by
        rw [norm_mul, norm_mul, Complex.norm_of_nonneg (ht_pos n).le, ← mul_add, heq, mul_one]
        exact ht_lt n
      have h1 := memLp_and_integral_comp_affine_of_add_lt_one hp0 hsum_n
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr (ht_pos n).ne') hρ) f
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg (ht_pos n).le] at h1
      exact h1
    let g : ℕ → ℂ → ℝ≥0∞ := fun n z ↦ ‖f (φ_n n z)‖ₑ ^ p
    have hae_lim : ∀ᵐ z ∂weightedDiskAreaMeasure α,
        ‖f (ρ * z + c)‖ₑ ^ p = liminf (fun n ↦ g n z) atTop := by
      filter_upwards [ae_mem_ball_weightedDiskAreaMeasure α] with z hz
      have ht_φ : Tendsto (fun n : ℕ ↦ φ_n n z) atTop (𝓝 (ρ * z + c)) := by
        have ht_mul := (Complex.continuous_ofReal.continuousAt.tendsto.comp ht_lim).mul
          (tendsto_const_nhds (x := ρ * z + c))
        rw [Complex.ofReal_one, one_mul] at ht_mul
        exact ht_mul.congr fun n ↦ by dsimp only [φ_n, t, Function.comp_apply]; ring
      have hcomp_tend : Tendsto (fun n ↦ f (φ_n n z)) atTop (𝓝 (f (ρ * z + c))) :=
        (f.continuousOn.continuousAt
          (isOpen_ball.mem_nhds (mapsTo_ball_affine heq.le hρ hz))).tendsto.comp ht_φ
      exact ((ENNReal.continuous_rpow_const.tendsto _).comp
        (continuous_eNorm.tendsto _ |>.comp hcomp_tend)).liminf_eq.symm
    let If : ℝ := ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α
    have hIf_nn : 0 ≤ If := integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hrhs_le : ∀ n : ℕ,
        ∫⁻ z, g n z ∂weightedDiskAreaMeasure α ≤ ENNReal.ofReal (G (t n) * If) := fun n ↦ by
      rw [← ofReal_integral_rpow_eq_lintegral hp0 (hsub_n n).1]
      exact ENNReal.ofReal_le_ofReal (hsub_n n).2
    have hlint_le : ∫⁻ z, ‖f (ρ * z + c)‖ₑ ^ p ∂weightedDiskAreaMeasure α ≤
        ENNReal.ofReal (‖ρ‖ ^ (-(α + 2)) * If) := calc
      ∫⁻ z, ‖f (ρ * z + c)‖ₑ ^ p ∂weightedDiskAreaMeasure α
          = ∫⁻ z, liminf (fun n ↦ g n z) atTop ∂weightedDiskAreaMeasure α :=
            lintegral_congr_ae hae_lim
      _ ≤ liminf (fun n ↦ ∫⁻ z, g n z ∂weightedDiskAreaMeasure α) atTop :=
            MeasureTheory.lintegral_liminf_le' fun n ↦
              (hsub_n n).1.aestronglyMeasurable.eNorm.pow_const p
      _ ≤ liminf (fun n ↦ ENNReal.ofReal (G (t n) * If)) atTop :=
            liminf_le_liminf (Eventually.of_forall hrhs_le)
      _ = ENNReal.ofReal (‖ρ‖ ^ (-(α + 2)) * If) :=
            (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
              (hG_lim.mul tendsto_const_nhds)).liminf_eq
    have hdiff : DifferentiableOn ℂ (fun z ↦ f (ρ * z + c)) (ball (0 : ℂ) 1) :=
      f.differentiableOn.comp (differentiableOn_affine ρ c) (mapsTo_ball_affine heq.le hρ)
    have hmem : MemLp (fun z ↦ f (ρ * z + c)) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) := by
      rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top (aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
          (α := α) hdiff.continuousOn), ENNReal.toReal_ofReal hp0.le]
      exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp0.le)
        (hlint_le.trans_lt ENNReal.ofReal_lt_top).ne
    have hint_le : ∫ z, ‖f (ρ * z + c)‖ ^ p ∂weightedDiskAreaMeasure α ≤ ‖ρ‖ ^ (-(α + 2)) * If := by
      have he : ENNReal.ofReal (∫ z, ‖f (ρ * z + c)‖ ^ p ∂weightedDiskAreaMeasure α) ≤
          ENNReal.ofReal (‖ρ‖ ^ (-(α + 2)) * If) := by
        rw [ofReal_integral_rpow_eq_lintegral hp0 hmem]; exact hlint_le
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hρ_pos.le _) hIf_nn)).mp he
    exact ⟨hmem, hint_le⟩

/-- Membership in $L^p(\mathbb{D}, \mathrm{d}A_\alpha)$ for `z ↦ f (ρ * z + c)` across all `0 < p`,
`-1 < α`, `‖ρ‖ + ‖c‖ ≤ 1`, and `ρ ≠ 0`. -/
theorem memLp_comp_affine {p α : ℝ} (hp0 : 0 < p) [Fact (-1 < α)]
    {ρ c : ℂ} (hsum : ‖ρ‖ + ‖c‖ ≤ 1) (hρ : ρ ≠ 0) (f : DiskWeightedBergmanSpace p α) :
    MemLp (fun z ↦ f (ρ * z + c)) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) :=
  (memLp_and_integral_comp_affine_le hp0 hsum hρ f).1

/-- Sharp integral inequality for affine composition across the full range `0 < p`, `-1 < α`,
`‖ρ‖ + ‖c‖ ≤ 1`, and `ρ ≠ 0`:
$$\int_{\mathbb{D}} |f(\rho z + c)|^p\,\mathrm{d}A_\alpha(z) \le
  \left(\frac{2}{1 + |\rho|^2 - |c|^2 + \sqrt{(1 + |\rho|^2 - |c|^2)^2 - 4|\rho|^2}}
  \right)^{\alpha + 2} \int_{\mathbb{D}} |f(z)|^p\,\mathrm{d}A_\alpha(z).$$ -/
theorem integral_comp_affine_rpow_le {p α : ℝ} (hp0 : 0 < p) [Fact (-1 < α)]
    {ρ c : ℂ} (hsum : ‖ρ‖ + ‖c‖ ≤ 1) (hρ : ρ ≠ 0) (f : DiskWeightedBergmanSpace p α) :
    ∫ z, ‖f (ρ * z + c)‖ ^ p ∂weightedDiskAreaMeasure α ≤
      (2 / (1 + ‖ρ‖ ^ 2 - ‖c‖ ^ 2 +
        Real.sqrt ((1 + ‖ρ‖ ^ 2 - ‖c‖ ^ 2) ^ 2 - 4 * ‖ρ‖ ^ 2))) ^ (α + 2) *
        ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α :=
  (memLp_and_integral_comp_affine_le hp0 hsum hρ f).2

private lemma integral_monomial_zero_of_pos (p α : ℝ) [Fact (-1 < α)] :
    ∫ z, ‖monomial p α 0 z‖ ^ p ∂weightedDiskAreaMeasure α = (α + 1)⁻¹ := by
  have heq : ∫ z, ‖monomial p α 0 z‖ ^ p ∂weightedDiskAreaMeasure α =
      ∫ _z, (1 : ℝ) ∂weightedDiskAreaMeasure α :=
    integral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ by simp [hz])
  rw [heq, integral_const, weightedDiskAreaMeasure_real_univ, one_div, smul_eq_mul, mul_one]

private lemma norm_eval_rpow_le_integral_of_pos {p α : ℝ} (hp0 : 0 < p) [Fact (-1 < α)]
    (f : DiskWeightedBergmanSpace p α) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (1 - ‖w‖ ^ 2) ^ (α + 2) * ‖f w‖ ^ p ≤
      (α + 1) * ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α := by
  have h1w := one_sub_norm_sq_pos_affine hw
  let g : ℂ → ℂ := fun z ↦ (((1 - ‖w‖ ^ 2 : ℝ) ^ ((α + 2) / p) : ℝ) : ℂ) *
    (1 - (starRingEnd ℂ) w * z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ) *
    f ((w - z) / (1 - (starRingEnd ℂ) w * z))
  obtain ⟨hg_mem, hg_int⟩ := memLp_and_integral_moebiusWeighted hp0 hw f
  have hg_int' : Integrable (fun z ↦ ‖g z‖ ^ p) (weightedDiskAreaMeasure α) := by
    have h1 := hg_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp0.le] at h1
  have h0 := norm_apply_zero_rpow_le_integral_of_pos hp0
    (differentiableOn_moebiusWeighted p α hw f) hg_int'
  rw [hg_int] at h0
  have hg0 : ‖g 0‖ ^ p = (1 - ‖w‖ ^ 2) ^ (α + 2) * ‖f w‖ ^ p := by
    dsimp only [g]; simp only [mul_zero, sub_zero, Complex.one_cpow, mul_one, div_one]
    rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg h1w.le _),
      Real.mul_rpow (Real.rpow_nonneg h1w.le _) (norm_nonneg _), ← Real.rpow_mul h1w.le,
      div_mul_cancel₀ (α + 2) hp0.ne']
  rw [← hg0]; exact h0

private lemma testKernelPos_exists {p α : ℝ} (hp0 : 0 < p) [Fact (-1 < α)]
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ∃ k : DiskWeightedBergmanSpace p α,
      (∫ z, ‖k z‖ ^ p ∂weightedDiskAreaMeasure α = 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        k z = (((α + 1) ^ (1 / p) * (1 - ‖a‖ ^ 2) ^ ((α + 2) / p) : ℝ) : ℂ) *
          (1 - (starRingEnd ℂ) a * z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ)) := by
  have hα1 : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  let m0 := monomial p α 0
  let u : ℂ → ℂ := fun z ↦ (((1 - ‖a‖ ^ 2 : ℝ) ^ ((α + 2) / p) : ℝ) : ℂ) *
    (1 - (starRingEnd ℂ) a * z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ) *
    m0 ((a - z) / (1 - (starRingEnd ℂ) a * z))
  obtain ⟨hu_mem, hu_int⟩ := memLp_and_integral_moebiusWeighted hp0 ha m0
  let k := mkOfDifferentiableOn p α (fun z ↦ (((α + 1) ^ (1 / p) : ℝ) : ℂ) * u z)
    ((differentiableOn_const _).mul (differentiableOn_moebiusWeighted p α ha m0))
    (hu_mem.const_smul (((α + 1) ^ (1 / p) : ℝ) : ℂ))
  refine ⟨k, ?_, fun z hz ↦ ?_⟩
  · have hcongr : ∫ z, ‖k z‖ ^ p ∂weightedDiskAreaMeasure α =
        (α + 1) * ∫ z, ‖u z‖ ^ p ∂weightedDiskAreaMeasure α := by
      have hc_eq : ((α + 1) ^ (1 / p)) ^ p = α + 1 := by
        rw [← Real.rpow_mul hα1.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
      rw [← integral_const_mul, ← hc_eq]
      refine integral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ ?_)
      dsimp only [k]; rw [mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz, norm_mul,
        Complex.norm_of_nonneg (Real.rpow_nonneg hα1.le _),
        Real.mul_rpow (Real.rpow_nonneg hα1.le _) (norm_nonneg _)]
    rw [hcongr, hu_int, integral_monomial_zero_of_pos p α, mul_inv_cancel₀ hα1.ne']
  · dsimp only [k]; rw [mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz]
    dsimp only [u, m0]
    rw [monomial_apply_of_mem p α 0 (mapsTo_ball_moebiusInvolution ha hz), pow_zero, mul_one]
    push_cast; ring

private lemma affine_root_ub_of_int {p α : ℝ} (hp0 : 0 < p) [Fact (-1 < α)]
    {ρ c : ℂ} (hsum : ‖ρ‖ + ‖c‖ ≤ 1) (hρ : ρ ≠ 0) :
    let C : ℝ := (2 / (1 + ‖ρ‖ ^ 2 - ‖c‖ ^ 2 +
      Real.sqrt ((1 + ‖ρ‖ ^ 2 - ‖c‖ ^ 2) ^ 2 - 4 * ‖ρ‖ ^ 2))) ^ ((α + 2) / p)
    (∀ f : DiskWeightedBergmanSpace p α,
      ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α ≤ 1 →
      (∫ z, ‖f (ρ * z + c)‖ ^ p ∂weightedDiskAreaMeasure α) ^ (1 / p) ≤ C) ∧
      (0 : ℝ) ∈ {r : ℝ | ∃ f : DiskWeightedBergmanSpace p α,
        ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α ≤ 1 ∧
        r = (∫ z, ‖f (ρ * z + c)‖ ^ p ∂weightedDiskAreaMeasure α) ^ (1 / p)} := by
  intro C
  have hbase_nn : 0 ≤ 2 / (1 + ‖ρ‖ ^ 2 - ‖c‖ ^ 2 +
      Real.sqrt ((1 + ‖ρ‖ ^ 2 - ‖c‖ ^ 2) ^ 2 - 4 * ‖ρ‖ ^ 2)) :=
    div_nonneg zero_le_two (add_nonneg (affine_denom_nonneg hsum hρ).2.le (Real.sqrt_nonneg _))
  have hC_nn : 0 ≤ C := Real.rpow_nonneg hbase_nn _
  have hC_pow : C ^ p = (2 / (1 + ‖ρ‖ ^ 2 - ‖c‖ ^ 2 +
      Real.sqrt ((1 + ‖ρ‖ ^ 2 - ‖c‖ ^ 2) ^ 2 - 4 * ‖ρ‖ ^ 2))) ^ (α + 2) := by
    dsimp only [C]; rw [← Real.rpow_mul hbase_nn, div_mul_cancel₀ (α + 2) hp0.ne']
  have hzero_int : ∫ z, ‖(0 : DiskWeightedBergmanSpace p α) (ρ * z + c)‖ ^ p
      ∂weightedDiskAreaMeasure α = 0 := by simp [Real.zero_rpow hp0.ne']
  refine ⟨fun f hf1 ↦ ?_, ⟨0, by simp [Real.zero_rpow hp0.ne'],
    by rw [hzero_int, one_div, Real.zero_rpow (inv_pos.mpr hp0).ne']⟩⟩
  have hle_Cp : ∫ z, ‖f (ρ * z + c)‖ ^ p ∂weightedDiskAreaMeasure α ≤ C ^ p :=
    (integral_comp_affine_rpow_le hp0 hsum hρ f).trans
      (by rw [hC_pow]; exact mul_le_of_le_one_right (Real.rpow_nonneg hbase_nn _) hf1)
  exact (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hle_Cp
    (one_div_pos.mpr hp0).le).trans_eq (by
      rw [← Real.rpow_mul hC_nn, mul_one_div_cancel hp0.ne', Real.rpow_one])

private lemma sSup_comp_affine_real_lb {p α : ℝ} (hp0 : 0 < p) [Fact (-1 < α)]
    {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c) (hsum : ρ + c ≤ 1) :
    (2 / (1 + ρ ^ 2 - c ^ 2 + Real.sqrt ((1 + ρ ^ 2 - c ^ 2) ^ 2 - 4 * ρ ^ 2))) ^ ((α + 2) / p) ≤
      sSup {r : ℝ | ∃ g : DiskWeightedBergmanSpace p α,
        ∫ z, ‖g z‖ ^ p ∂weightedDiskAreaMeasure α ≤ 1 ∧
        r = (∫ z, ‖g ((ρ : ℂ) * z + (c : ℂ))‖ ^ p ∂weightedDiskAreaMeasure α) ^ (1 / p)} := by
  have hα1 : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  have hsum_c : ‖(ρ : ℂ)‖ + ‖(c : ℂ)‖ ≤ 1 := by
    rwa [Complex.norm_of_nonneg hρ.le, Complex.norm_of_nonneg hc.le]
  let S₀ : Set ℝ := {r : ℝ | ∃ g : DiskWeightedBergmanSpace p α,
    ∫ z, ‖g z‖ ^ p ∂weightedDiskAreaMeasure α ≤ 1 ∧
    r = (∫ z, ‖g ((ρ : ℂ) * z + (c : ℂ))‖ ^ p ∂weightedDiskAreaMeasure α) ^ (1 / p)}
  let C : ℝ :=
    (2 / (1 + ρ ^ 2 - c ^ 2 + Real.sqrt ((1 + ρ ^ 2 - c ^ 2) ^ 2 - 4 * ρ ^ 2))) ^ ((α + 2) / p)
  obtain ⟨hbound0, _⟩ := affine_root_ub_of_int (p := p) (α := α) hp0 hsum_c
    (Complex.ofReal_ne_zero.mpr hρ.ne')
  have hS0_bd : BddAbove S₀ := ⟨C, fun _ ⟨g, hg1, hrg⟩ ↦ by
    have hb := hbound0 g hg1
    rwa [Complex.norm_of_nonneg hρ.le, Complex.norm_of_nonneg hc.le, ← hrg] at hb⟩
  have hC_nn : 0 ≤ C := Real.rpow_nonneg (div_nonneg zero_le_two (add_nonneg (by
    simpa [Complex.norm_of_nonneg hρ.le, Complex.norm_of_nonneg hc.le] using
      (affine_denom_nonneg hsum_c (Complex.ofReal_ne_zero.mpr hρ.ne')).2.le)
    (Real.sqrt_nonneg _))) _
  rcases hsum.lt_or_eq with hlt | heq
  · obtain ⟨a, r, b, ha0, ha1, hr0, hr1, hb_eq, hR_pos, hratio, hcomp_id⟩ :=
      affine_strict_factor_params hρ hc hlt
    have ha_mem : (a : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg ha0.le]; exact ha1
    have hb0 : 0 < b := by rw [hb_eq]; exact mul_pos ha0 hr0
    have hb_lt : b < 1 := by rw [hb_eq]; nlinarith only [ha0, ha1, hr0, hr1]
    have hb_mem : (b : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg hb0.le]; exact hb_lt
    obtain ⟨k, hk_int, hk_eval⟩ := testKernelPos_exists (p := p) (α := α) hp0 ha_mem
    have h1a : 0 < 1 - a ^ 2 := by nlinarith only [ha0, ha1]
    have h1b : 0 < 1 - b ^ 2 := by nlinarith only [hb0, hb_lt]
    let R_plus : ℝ := (1 + ρ ^ 2 - c ^ 2 + Real.sqrt ((1 + ρ ^ 2 - c ^ 2) ^ 2 - 4 * ρ ^ 2)) / 2
    have hk_comp : ∀ z ∈ ball (0 : ℂ) 1,
        k ((ρ : ℂ) * z + (c : ℂ)) = ((R_plus ^ (-((α + 2) / p)) : ℝ) : ℂ) *
          ((((α + 1) ^ (1 / p) * (1 - ‖(b : ℂ)‖ ^ 2) ^ ((α + 2) / p) : ℝ) : ℂ) *
            (1 - (starRingEnd ℂ) (b : ℂ) * z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ)) :=
      fun z hz ↦ by
        have hmap := mapsTo_ball_affine hsum_c (Complex.ofReal_ne_zero.mpr hρ.ne') hz
        have hbz_slit : 1 - (b : ℂ) * z ∈ slitPlane := by
          simpa only [Complex.conj_ofReal] using
            one_sub_conj_mul_mem_slitPlane_affine (mem_ball_zero_iff.mp hb_mem) hz
        have hbz_ne := slitPlane_ne_zero hbz_slit
        let w : ℂ := ((b : ℂ) - z) / (1 - (b : ℂ) * z)
        have hw_mem : w ∈ ball (0 : ℂ) 1 := by
          simpa [w] using mapsTo_ball_moebiusInvolution hb_mem hz
        have hrw_mem : (r : ℂ) * w ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le]
          exact (mul_le_of_le_one_left (norm_nonneg w) hr1.le).trans_lt
            (mem_ball_zero_iff.mp hw_mem)
        obtain ⟨hden_rw, harg_rw⟩ := hcomp_id z hbz_ne
        have hkt := hk_eval ((ρ : ℂ) * z + (c : ℂ)) hmap
        rw [hkt, Complex.conj_ofReal, Complex.conj_ofReal,
          Complex.norm_of_nonneg ha0.le, Complex.norm_of_nonneg hb0.le]
        have hcpow_lhs : (1 - (a : ℂ) * ((ρ : ℂ) * z + (c : ℂ))) ^
            ((-(2 * (α + 2) / p) : ℝ) : ℂ) =
            (((1 - a ^ 2 : ℝ) : ℂ) / ((1 - b ^ 2 : ℝ) : ℂ)) ^
              ((-(2 * (α + 2) / p) : ℝ) : ℂ) *
              (1 - (b : ℂ) * z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ) := by
          have h1aa : 1 - (a : ℂ) * ((ρ : ℂ) * z + (c : ℂ)) =
              ((1 - a ^ 2 : ℝ) : ℂ) / (((1 - b ^ 2 : ℝ) : ℂ) / (1 - (b : ℂ) * z)) := by
            have h1arw : 1 - (a : ℂ) * ((r : ℂ) * w) ≠ 0 := by
              rw [hden_rw]; exact div_ne_zero (Complex.ofReal_ne_zero.mpr h1b.ne') hbz_ne
            calc 1 - (a : ℂ) * ((ρ : ℂ) * z + (c : ℂ))
                = 1 - (a : ℂ) * (((a : ℂ) - (r : ℂ) * w) / (1 - (a : ℂ) * ((r : ℂ) * w))) := by
                    rw [harg_rw]
              _ = ((1 - a ^ 2 : ℝ) : ℂ) / (1 - (a : ℂ) * ((r : ℂ) * w)) := by
                    rw [mul_div_assoc', sub_div' h1arw]; congr 1; push_cast; ring
              _ = ((1 - a ^ 2 : ℝ) : ℂ) / (((1 - b ^ 2 : ℝ) : ℂ) / (1 - (b : ℂ) * z)) := by
                    rw [hden_rw]
          have hdiv_slit : ((1 - b ^ 2 : ℝ) : ℂ) / (1 - (b : ℂ) * z) ∈ slitPlane := by
            rw [← hden_rw]
            simpa only [Complex.conj_ofReal] using
              one_sub_conj_mul_mem_slitPlane_affine (mem_ball_zero_iff.mp ha_mem) hrw_mem
          rw [h1aa, ofReal_div_cpow_of_pos_of_mem_slitPlane h1a hdiv_slit,
            ofReal_div_cpow_of_pos_of_mem_slitPlane h1b hbz_slit ((-(2 * (α + 2) / p) : ℝ) : ℂ),
            mul_inv, inv_inv, ← mul_assoc,
            ← ofReal_div_cpow_of_pos_of_mem_slitPlane h1a (Or.inl (by exact_mod_cast h1b))]
        have hsc_c : (((α + 1) ^ (1 / p) * (1 - a ^ 2) ^ ((α + 2) / p) : ℝ) : ℂ) *
            ((((1 - a ^ 2 : ℝ) : ℂ) / ((1 - b ^ 2 : ℝ) : ℂ)) ^
              ((-(2 * (α + 2) / p) : ℝ) : ℂ)) =
            ((R_plus ^ (-((α + 2) / p)) : ℝ) : ℂ) *
              (((α + 1) ^ (1 / p) * (1 - b ^ 2) ^ ((α + 2) / p) : ℝ) : ℂ) := by
          have hdiv_pos : 0 < (1 - a ^ 2) / (1 - b ^ 2) := div_pos h1a h1b
          have hR_eq : R_plus = (1 - a ^ 2) / (1 - b ^ 2) := hratio.symm
          rw [← Complex.ofReal_div, ← Complex.ofReal_cpow hdiv_pos.le, ← Complex.ofReal_mul,
            ← Complex.ofReal_mul, hR_eq, Real.rpow_neg hdiv_pos.le, Real.div_rpow h1a.le h1b.le,
            inv_div]
          congr 1
          rw [Real.rpow_neg hdiv_pos.le, Real.div_rpow h1a.le h1b.le, inv_div,
            show 2 * (α + 2) / p = (α + 2) / p + (α + 2) / p by ring,
            Real.rpow_add h1b, Real.rpow_add h1a]
          field_simp [(Real.rpow_pos_of_pos h1a _).ne', (Real.rpow_pos_of_pos h1b _).ne']
        rw [hcpow_lhs, ← mul_assoc, hsc_c, mul_assoc]
    obtain ⟨kb, hkb_int, hkb_eval⟩ := testKernelPos_exists (p := p) (α := α) hp0 hb_mem
    have hC_R : C = R_plus ^ (-((α + 2) / p)) := by
      dsimp only [C, R_plus]; rw [Real.rpow_neg_eq_inv_rpow, inv_div]
    have h1 : ∫ z, ‖k ((ρ : ℂ) * z + (c : ℂ))‖ ^ p ∂weightedDiskAreaMeasure α =
        C ^ p * ∫ z, ‖kb z‖ ^ p ∂weightedDiskAreaMeasure α := by
      rw [← integral_const_mul]
      refine integral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ ?_)
      dsimp only; rw [hk_comp z hz, hkb_eval z hz, norm_mul,
        Complex.norm_of_nonneg (Real.rpow_nonneg hR_pos.le _),
        Real.mul_rpow (Real.rpow_nonneg hR_pos.le _) (norm_nonneg _), ← hC_R]
    rw [hkb_int, mul_one] at h1
    have hC_eq : C = (∫ z, ‖k ((ρ : ℂ) * z + (c : ℂ))‖ ^ p ∂weightedDiskAreaMeasure α) ^
        (1 / p) := by rw [h1, ← Real.rpow_mul hC_nn, mul_one_div_cancel hp0.ne', Real.rpow_one]
    exact (le_csSup hS0_bd ⟨k, hk_int.le, hC_eq⟩)
  · have hC_lim : C = ρ ^ (-((α + 2) / p)) := by
      have hP : 1 + ρ ^ 2 - c ^ 2 = 2 * ρ := by rw [show c = 1 - ρ by linarith]; ring
      have hden : 2 / (1 + ρ ^ 2 - c ^ 2 + Real.sqrt ((1 + ρ ^ 2 - c ^ 2) ^ 2 - 4 * ρ ^ 2)) =
          ρ⁻¹ := by
        rw [show (1 + ρ ^ 2 - c ^ 2) ^ 2 - 4 * ρ ^ 2 = 0 by rw [hP]; ring, Real.sqrt_zero,
          add_zero, hP]; field_simp [hρ.ne']
      dsimp only [C]; rw [hden, Real.rpow_neg_eq_inv_rpow]
    obtain ⟨ht_pos, ht_lt, ht_lim⟩ := one_sub_inv_nat_props
    let t : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2); let s : ℕ → ℝ := fun n ↦ 1 - ρ * (1 - t n)
    have hbound_n : ∀ n : ℕ, ((1 + t n) / (ρ * (1 + s n))) ^ ((α + 2) / p) ≤ sSup S₀ := by
      intro n
      have hs0 : 0 < s n := by dsimp only [s]; nlinarith only [hρ, hc, heq, ht_pos n]
      have hs1 : s n < 1 := by dsimp only [s]; linarith [mul_pos hρ (sub_pos.mpr (ht_lt n))]
      have htn_mem : (t n : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_of_nonneg (ht_pos n).le]; exact ht_lt n
      have hsn_mem : (s n : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_of_nonneg hs0.le]; exact hs1
      obtain ⟨k, hk_int, hk_eval⟩ := testKernelPos_exists (p := p) (α := α) hp0 hsn_mem
      have hmap_aff := mapsTo_ball_affine hsum_c (Complex.ofReal_ne_zero.mpr hρ.ne')
      have hmem_c := (memLp_and_integral_comp_affine_le hp0 hsum_c
        (Complex.ofReal_ne_zero.mpr hρ.ne') k).1
      let gk := mkOfDifferentiableOn p α (fun z ↦ k ((ρ : ℂ) * z + (c : ℂ)))
        (k.differentiableOn.comp (differentiableOn_affine _ _) hmap_aff) hmem_c
      have hev := norm_eval_rpow_le_integral_of_pos hp0 gk htn_mem
      have hgk_int : ∫ z, ‖gk z‖ ^ p ∂weightedDiskAreaMeasure α =
          ∫ z, ‖k ((ρ : ℂ) * z + (c : ℂ))‖ ^ p ∂weightedDiskAreaMeasure α :=
        integral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ by
          dsimp only [gk]; rw [mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz])
      have hφt : (ρ : ℂ) * (t n : ℂ) + (c : ℂ) = (s n : ℂ) := by
        dsimp only [s]; norm_cast; linarith [heq]
      have h1s : 0 < 1 - s n ^ 2 := by nlinarith only [hs0, hs1]
      have h1t : 0 < 1 - t n ^ 2 := by nlinarith only [ht_pos n, ht_lt n]
      have hgk_pt : ‖gk (t n : ℂ)‖ ^ p = (α + 1) * (1 - s n ^ 2) ^ (-(α + 2)) := by
        dsimp only [gk]; rw [mkOfDifferentiableOn_apply_of_mem p α _ _ _ htn_mem, hφt,
          hk_eval _ hsn_mem, Complex.conj_ofReal, Complex.norm_of_nonneg hs0.le,
          show 1 - ((s n : ℂ) * (s n : ℂ)) = ((1 - s n ^ 2 : ℝ) : ℂ) by push_cast; ring,
          norm_mul, Complex.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hα1.le _)
            (Real.rpow_nonneg h1s.le _)), Complex.norm_cpow_eq_rpow_re_of_pos h1s,
          Complex.ofReal_re, mul_assoc, ← Real.rpow_add h1s,
          show (α + 2) / p + -(2 * (α + 2) / p) = -((α + 2) / p) by ring,
          Real.mul_rpow (Real.rpow_nonneg hα1.le _) (Real.rpow_nonneg h1s.le _),
          ← Real.rpow_mul hα1.le, one_div_mul_cancel hp0.ne', Real.rpow_one,
          ← Real.rpow_mul h1s.le, neg_mul, div_mul_cancel₀ (α + 2) hp0.ne']
      rw [hgk_pt, Complex.norm_of_nonneg (ht_pos n).le, hgk_int] at hev
      have hratio : (1 - t n ^ 2) / (1 - s n ^ 2) = (1 + t n) / (ρ * (1 + s n)) := by
        have hs_sub : 1 - s n = ρ * (1 - t n) := by dsimp only [s]; ring
        have h1t_ne : 1 - t n ≠ 0 := (sub_pos.mpr (ht_lt n)).ne'
        rw [show 1 - t n ^ 2 = (1 - t n) * (1 + t n) by ring,
          show 1 - s n ^ 2 = ρ * (1 - t n) * (1 + s n) by rw [← hs_sub]; ring]
        field_simp [h1t_ne, hρ.ne']
      have hpow_le : ((1 + t n) / (ρ * (1 + s n))) ^ (α + 2) ≤
          ∫ z, ‖k ((ρ : ℂ) * z + (c : ℂ))‖ ^ p ∂weightedDiskAreaMeasure α := by
        rw [← hratio, Real.div_rpow h1t.le h1s.le, div_le_iff₀ (Real.rpow_pos_of_pos h1s _)]
        have h1 : (1 - t n ^ 2) ^ (α + 2) * (1 - s n ^ 2) ^ (-(α + 2)) ≤
            ∫ z, ‖k ((ρ : ℂ) * z + (c : ℂ))‖ ^ p ∂weightedDiskAreaMeasure α :=
          le_of_mul_le_mul_left (by nlinarith [hev]) hα1
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg h1s.le (α + 2))
        rwa [mul_assoc, ← Real.rpow_add h1s, neg_add_cancel, Real.rpow_zero, mul_one] at h2
      have hbase_nn : 0 ≤ (1 + t n) / (ρ * (1 + s n)) :=
        div_nonneg (add_nonneg zero_le_one (ht_pos n).le)
          (mul_nonneg hρ.le (add_nonneg zero_le_one hs0.le))
      have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hpow_le (one_div_pos.mpr hp0).le
      rw [← Real.rpow_mul hbase_nn, mul_one_div] at hroot
      exact hroot.trans (le_csSup hS0_bd ⟨k, hk_int.le, rfl⟩)
    let F : ℝ → ℝ := fun x ↦ ((1 + x) / (ρ * (1 + (1 - ρ * (1 - x))))) ^ ((α + 2) / p)
    have hF_at1 : F 1 = ρ ^ (-((α + 2) / p)) := by
      dsimp only [F]; rw [sub_self, mul_zero, sub_zero,
        show (1 + 1 : ℝ) / (ρ * (1 + 1)) = ρ⁻¹ by field_simp [hρ.ne'], Real.rpow_neg_eq_inv_rpow]
    have hF_cont : ContinuousAt F 1 := by
      have hden_cont : Continuous (fun x : ℝ ↦ ρ * (1 + (1 - ρ * (1 - x)))) := by fun_prop
      have hden_ne : ρ * (1 + (1 - ρ * (1 - 1))) ≠ 0 := by
        rw [sub_self, mul_zero, sub_zero]; norm_num [hρ.ne']
      exact (ContinuousAt.div (by fun_prop) hden_cont.continuousAt hden_ne).rpow_const
        (Or.inl (div_ne_zero (by norm_num) hden_ne))
    have hle_lim : ρ ^ (-((α + 2) / p)) ≤ sSup S₀ :=
      le_of_tendsto (hF_at1 ▸ hF_cont.tendsto.comp ht_lim) (Eventually.of_forall hbound_n)
    exact (le_of_eq hC_lim).trans hle_lim

/-- Exact closed-form operator (quasi-)norm of an affine composition operator $C_{\rho z + c}$
on `DiskWeightedBergmanSpace p α` across the full range `0 < p < ∞`, `-1 < α`, `ρ ≠ 0`, and
`‖ρ‖ + ‖c‖ ≤ 1`:
$$\sup\left\{\left(\int_{\mathbb{D}} |f(\rho z + c)|^p\,\mathrm{d}A_\alpha(z)\right)^{1/p} :
  \int_{\mathbb{D}} |f(z)|^p\,\mathrm{d}A_\alpha(z) \le 1\right\}
  = \left(\frac{2}{1 + |\rho|^2 - |c|^2 + \sqrt{(1 + |\rho|^2 - |c|^2)^2 - 4|\rho|^2}}
    \right)^{(\alpha + 2)/p}.$$ -/
theorem sSup_comp_affine_rpow_root_eq (p α : ℝ) (hp0 : 0 < p) [Fact (-1 < α)]
    {ρ c : ℂ} (hsum : ‖ρ‖ + ‖c‖ ≤ 1) (hρ : ρ ≠ 0) :
    sSup {r : ℝ | ∃ f : DiskWeightedBergmanSpace p α,
      ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α ≤ 1 ∧
      r = (∫ z, ‖f (ρ * z + c)‖ ^ p ∂weightedDiskAreaMeasure α) ^ (1 / p)} =
      (2 / (1 + ‖ρ‖ ^ 2 - ‖c‖ ^ 2 +
        Real.sqrt ((1 + ‖ρ‖ ^ 2 - ‖c‖ ^ 2) ^ 2 - 4 * ‖ρ‖ ^ 2))) ^ ((α + 2) / p) := by
  have hα1 : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  let S : Set ℝ := {r : ℝ | ∃ f : DiskWeightedBergmanSpace p α,
    ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α ≤ 1 ∧
    r = (∫ z, ‖f (ρ * z + c)‖ ^ p ∂weightedDiskAreaMeasure α) ^ (1 / p)}
  obtain ⟨hbound, h0_mem⟩ := affine_root_ub_of_int (p := p) (α := α) hp0 hsum hρ
  have hS_bd : BddAbove S := ⟨_, fun _ ⟨f, hf1, hr⟩ ↦ hr ▸ hbound f hf1⟩
  refine le_antisymm (csSup_le ⟨0, h0_mem⟩ fun _ ⟨f, hf1, hr⟩ ↦ hr ▸ hbound f hf1) ?_
  by_cases hc : c = 0
  · subst hc
    rw [affine_denom_zero_eq (by simpa using hsum), Real.one_rpow]
    let m0n := ((α + 1) ^ (1 / p) : ℝ) • monomial p α 0
    have hm0_int : ∫ z, ‖m0n z‖ ^ p ∂weightedDiskAreaMeasure α = 1 := by
      have hc_eq : ((α + 1) ^ (1 / p)) ^ p = α + 1 := by
        rw [← Real.rpow_mul hα1.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
      have hcongr : ∫ z, ‖m0n z‖ ^ p ∂weightedDiskAreaMeasure α =
          (α + 1) * ∫ z, ‖monomial p α 0 z‖ ^ p ∂weightedDiskAreaMeasure α := by
        rw [← integral_const_mul, ← hc_eq]
        refine integral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z _ ↦ ?_)
        dsimp only [m0n]; rw [real_smul_apply, norm_mul,
          Complex.norm_of_nonneg (Real.rpow_nonneg hα1.le _),
          Real.mul_rpow (Real.rpow_nonneg hα1.le _) (norm_nonneg _)]
      rw [hcongr, integral_monomial_zero_of_pos p α, mul_inv_cancel₀ hα1.ne']
    have hcomp_eq : ∫ z, ‖m0n (ρ * z + 0)‖ ^ p ∂weightedDiskAreaMeasure α = 1 := by
      have h1 : ∫ z, ‖m0n (ρ * z + 0)‖ ^ p ∂weightedDiskAreaMeasure α =
          ∫ z, ‖m0n z‖ ^ p ∂weightedDiskAreaMeasure α :=
        integral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ by
          have hρz : ρ * z ∈ ball (0 : ℂ) 1 := by simpa using mapsTo_ball_affine hsum hρ hz
          dsimp only [m0n]; rw [add_zero, real_smul_apply, real_smul_apply,
            monomial_apply_of_mem p α 0 hρz, monomial_apply_of_mem p α 0 hz, pow_zero, pow_zero])
      exact h1.trans hm0_int
    exact (by rw [hcomp_eq, Real.one_rpow] : (1 : ℝ) = (∫ z, ‖m0n (ρ * z + 0)‖ ^ p
      ∂weightedDiskAreaMeasure α) ^ (1 / p)).trans_le (le_csSup hS_bd ⟨m0n, hm0_int.le, rfl⟩)
  · have hρ_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ; have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    let v₁ : ℂ := c / (‖c‖ : ℂ); let v₂ : ℂ := star v₁ * (ρ / (‖ρ‖ : ℂ))
    obtain ⟨hv₁, hv₂, hid⟩ := affine_rot_decomp hρ hc
    have hv₁' : ‖star v₁‖ = 1 := by rw [norm_star, hv₁]
    refine (sSup_comp_affine_real_lb (p := p) (α := α) hp0 hρ_pos hc_pos hsum).trans
      (csSup_le ?_ fun r ⟨g, hg1, hrg⟩ ↦ ?_)
    · exact ⟨0, (affine_root_ub_of_int (p := p) (α := α) hp0 (ρ := (‖ρ‖ : ℂ)) (c := (‖c‖ : ℂ))
        (by simpa [Complex.norm_of_nonneg hρ_pos.le, Complex.norm_of_nonneg hc_pos.le] using hsum)
        (Complex.ofReal_ne_zero.mpr hρ_pos.ne')).2⟩
    · rw [hrg]
      let f := rotBergmanFun (star v₁) hv₁' g
      have hf_int : ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α ≤ 1 :=
        (integral_rotBergmanFun hv₁' g).trans_le hg1
      have hf_comp : ∫ z, ‖f (ρ * z + c)‖ ^ p ∂weightedDiskAreaMeasure α =
          ∫ z, ‖g ((‖ρ‖ : ℂ) * z + (‖c‖ : ℂ))‖ ^ p ∂weightedDiskAreaMeasure α := by
        have hid' : ∀ z : ℂ, star v₁ * (ρ * z + c) = (‖ρ‖ : ℂ) * (v₂ * z) + (‖c‖ : ℂ) := fun z ↦ by
          rw [← hid z, ← mul_assoc, (by rw [Complex.star_def, Complex.conj_mul', hv₁]; simp :
            star v₁ * v₁ = 1), one_mul]
        have h1 : ∫ z, ‖f (ρ * z + c)‖ ^ p ∂weightedDiskAreaMeasure α =
            ∫ z, ‖g ((‖ρ‖ : ℂ) * (v₂ * z) + (‖c‖ : ℂ))‖ ^ p ∂weightedDiskAreaMeasure α :=
          integral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ by
            dsimp only; rw [rotBergmanFun_apply hv₁' g (mapsTo_ball_affine hsum hρ hz), hid' z])
        rw [h1]
        exact (measurePreserving_mul_weightedDiskAreaMeasure α hv₂).integral_comp
          (rotComplexLIE hv₂).toHomeomorph.measurableEmbedding
          (fun w ↦ ‖g ((‖ρ‖ : ℂ) * w + (‖c‖ : ℂ))‖ ^ p)
      exact hf_comp ▸ le_csSup hS_bd ⟨f, hf_int, rfl⟩
end AffineNormPos

/-! ### 3. Operator Norm of Affine Composition `ContinuousLinearMap`s ($1 \le p < \infty$) -/
section AffineCLM
/-- Exact closed-form operator norm of an affine composition operator $C_{\rho z + c}$ on
`DiskWeightedBergmanSpace p α` ($1 \le p < \infty$, $\alpha > -1$) for all `ρ ≠ 0` and
`‖ρ‖ + ‖c‖ ≤ 1`:
$$\|C_{\rho z + c}\|_{A_\alpha^p \to A_\alpha^p}
  = \left(\frac{2}{1 + |\rho|^2 - |c|^2 + \sqrt{(1 + |\rho|^2 - |c|^2)^2 - 4|\rho|^2}}
    \right)^{(\alpha + 2)/p}.$$ -/
theorem norm_compOp_affine (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]
    {ρ c : ℂ} (hsum : ‖ρ‖ + ‖c‖ ≤ 1) (hρ : ρ ≠ 0)
    (hφ : DifferentiableOn ℂ (fun z ↦ ρ * z + c) (ball (0 : ℂ) 1))
    (hmaps : MapsTo (fun z ↦ ρ * z + c) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    ‖compOp p α hφ hmaps‖ = (2 / (1 + ‖ρ‖ ^ 2 - ‖c‖ ^ 2 +
      Real.sqrt ((1 + ‖ρ‖ ^ 2 - ‖c‖ ^ 2) ^ 2 - 4 * ‖ρ‖ ^ 2))) ^ ((α + 2) / p) := by
  have hp0 : 0 < p := p_pos_affine (p := p)
  let C : ℝ := (2 / (1 + ‖ρ‖ ^ 2 - ‖c‖ ^ 2 +
    Real.sqrt ((1 + ‖ρ‖ ^ 2 - ‖c‖ ^ 2) ^ 2 - 4 * ‖ρ‖ ^ 2))) ^ ((α + 2) / p)
  have hbase_nn : 0 ≤ 2 / (1 + ‖ρ‖ ^ 2 - ‖c‖ ^ 2 +
      Real.sqrt ((1 + ‖ρ‖ ^ 2 - ‖c‖ ^ 2) ^ 2 - 4 * ‖ρ‖ ^ 2)) :=
    div_nonneg zero_le_two (add_nonneg (affine_denom_nonneg hsum hρ).2.le (Real.sqrt_nonneg _))
  have hC_nn : 0 ≤ C := Real.rpow_nonneg hbase_nn _
  have hC_pow : C ^ p = (2 / (1 + ‖ρ‖ ^ 2 - ‖c‖ ^ 2 +
      Real.sqrt ((1 + ‖ρ‖ ^ 2 - ‖c‖ ^ 2) ^ 2 - 4 * ‖ρ‖ ^ 2))) ^ (α + 2) := by
    dsimp only [C]; rw [← Real.rpow_mul hbase_nn, div_mul_cancel₀ (α + 2) hp0.ne']
  obtain ⟨_, h0_mem⟩ := affine_root_ub_of_int (p := p) (α := α) hp0 hsum hρ
  have hcomp_int : ∀ f : DiskWeightedBergmanSpace p α,
      ∫ z, ‖compOp p α hφ hmaps f z‖ ^ p ∂weightedDiskAreaMeasure α =
        ∫ z, ‖f (ρ * z + c)‖ ^ p ∂weightedDiskAreaMeasure α := fun f ↦
    integral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ by
      dsimp only; rw [compOp_apply_of_mem p α hφ hmaps f hz])
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ hC_nn fun f ↦ ?_) ?_
  · have hpow : ‖compOp p α hφ hmaps f‖ ^ p ≤ (C * ‖f‖) ^ p := by
      rw [norm_rpow_eq_integral, hcomp_int f, Real.mul_rpow hC_nn (norm_nonneg f), hC_pow,
        norm_rpow_eq_integral]
      exact integral_comp_affine_rpow_le hp0 hsum hρ f
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg hC_nn (norm_nonneg f)) hp0).mp hpow
  · rw [← sSup_comp_affine_rpow_root_eq p α hp0 hsum hρ]
    refine csSup_le ⟨0, h0_mem⟩ fun r ⟨f, hf1, hrf⟩ ↦ hrf ▸ ?_
    have hf_le1 : ‖f‖ ≤ 1 := (Real.rpow_le_rpow_iff (norm_nonneg f) zero_le_one hp0).mp (by
      rwa [Real.one_rpow, norm_rpow_eq_integral])
    rw [← hcomp_int f, ← norm_rpow_eq_integral, ← Real.rpow_mul (norm_nonneg _),
      mul_one_div_cancel hp0.ne', Real.rpow_one]
    exact ((compOp p α hφ hmaps).le_opNorm f).trans (mul_le_of_le_one_right (norm_nonneg _) hf_le1)
/-- Exact operator norm of a boundary affine composition operator $C_{\rho z + c}$ on
`DiskWeightedBergmanSpace p α` when `‖ρ‖ + ‖c‖ = 1` and `ρ ≠ 0`:
`‖compOp p α hφ hmaps‖ = ‖ρ‖ ^ (-((α + 2) / p))`. -/
theorem norm_compOp_affine_of_add_eq_one (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]
    {ρ c : ℂ} (hsum : ‖ρ‖ + ‖c‖ = 1) (hρ : ρ ≠ 0)
    (hφ : DifferentiableOn ℂ (fun z ↦ ρ * z + c) (ball (0 : ℂ) 1))
    (hmaps : MapsTo (fun z ↦ ρ * z + c) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    ‖compOp p α hφ hmaps‖ = ‖ρ‖ ^ (-((α + 2) / p)) := by
  have hρ_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  rw [norm_compOp_affine p α hsum.le hρ hφ hmaps, affine_denom_bdry_eq hsum hρ_pos,
    Real.rpow_neg_eq_inv_rpow]
/-- Concrete witness (`c = 0`): for `‖ρ‖ ≤ 1` and `ρ ≠ 0`, the affine composition operator with
symbol `z ↦ ρ * z + 0` has operator norm `1`. -/
theorem norm_compOp_affine_zero (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]
    {ρ : ℂ} (hρ_le : ‖ρ‖ ≤ 1) (hρ : ρ ≠ 0)
    (hφ : DifferentiableOn ℂ (fun z ↦ ρ * z + 0) (ball (0 : ℂ) 1))
    (hmaps : MapsTo (fun z ↦ ρ * z + 0) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    ‖compOp p α hφ hmaps‖ = 1 := by
  rw [norm_compOp_affine p α (by simpa using hρ_le) hρ hφ hmaps, affine_denom_zero_eq hρ_le,
    Real.one_rpow]
/-- Concrete boundary witness (`ρ = 1/2, c = 1/2`): the composition operator for
`z ↦ (1 / 2) * z + 1 / 2` on `DiskWeightedBergmanSpace p α` has exact operator norm
`2 ^ ((α + 2) / p)`. -/
theorem norm_compOp_affine_half (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hφ : DifferentiableOn ℂ (fun z : ℂ ↦ (1 / 2 : ℂ) * z + (1 / 2 : ℂ)) (ball (0 : ℂ) 1))
    (hmaps : MapsTo (fun z : ℂ ↦ (1 / 2 : ℂ) * z + (1 / 2 : ℂ)) (ball (0 : ℂ) 1)
      (ball (0 : ℂ) 1)) :
    ‖compOp p α hφ hmaps‖ = (2 : ℝ) ^ ((α + 2) / p) := by
  rw [norm_compOp_affine_of_add_eq_one p α (by norm_num) (by norm_num) hφ hmaps]
  norm_num [Real.rpow_neg_eq_inv_rpow]
end AffineCLM
end DiskWeightedBergmanSpace
end Complex
