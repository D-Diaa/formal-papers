/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.BiInvariant
public import PaperLib.Geometry.MetricLieGroup.SolvableSemidirect
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.MeasureTheory.Group.ModularCharacter

import PaperLib.Geometry.Riemannian.WeightedBishopGromov.SmoothCutoff
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Geometry.Lie.Adjoint.Infinitesimal
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
import TauCeti.MeasureTheory.Group.OpenSubgroup.Basic

/-!
# Gaffney Stokes Theorem, Left-Invariant Haar Volume, and Modular Divergence

Gaffney's special Stokes theorem on complete boundaryless Riemannian manifolds, Haar properties of
left-invariant Riemannian volume, the modular-character determinant and logarithmic-derivative
divergence identity on Lie groups, and an affine non-unimodular witness.

## Main declarations

* `TauCeti.Manifold.integral_mul_divergence_add_mvfderiv_eq_zero`,
  `TauCeti.Manifold.integral_divergence_eq_zero_of_integrable`,
  `TauCeti.Manifold.integral_mul_divergence_add_mvfderiv_eq_zero_of_locallyLipschitz`:
  Gaffney's special Stokes theorem for $C^1$ and locally Lipschitz weights.
* `MeasureTheory.isMulLeftInvariant_riemannianVolume`,
  `MeasureTheory.isHaarMeasure_riemannianVolume`,
  `MeasureTheory.regular_riemannianVolume`,
  `MeasureTheory.riemannianVolume_eq_smul_haarMeasure`,
  `MeasureTheory.riemannianVolume_eq_smul_of_isHaarMeasure`:
  Haar properties of left-invariant volume.
* `MeasureTheory.rightModularFactor`, `MeasureTheory.modularCharacter_eq_abs_det_tangentAd`,
  `MeasureTheory.contMDiff_rightModularFactor`,
  `MeasureTheory.mvfderiv_log_rightModularFactor_mulInvariantVectorField`,
  `TauCeti.Manifold.mvfderiv_log_rightModularFactor_eq_divergence_mulInvariantVectorField`,
  `MeasureTheory.rightModularFactor_eq_one_of_isUnimodular`,
  `MeasureTheory.isUnimodular_iff_forall_rightModularFactor_eq_one`,
  `MeasureTheory.rightModularFactor_eq_one_of_compactSpace`:
  modular character determinant, smoothness, logarithmic-derivative divergence identity,
  and unimodular/compact rigidity.
* `TauCeti.SemidirectProdR.modularCharacter_affine`,
  `TauCeti.SemidirectProdR.rightModularFactor_affine`,
  `TauCeti.SemidirectProdR.mvfderiv_log_rightModularFactor_affine_reeb`,
  `TauCeti.SemidirectProdR.divergence_affine_reeb`,
  `TauCeti.SemidirectProdR.mvfderiv_rightModularFactor_affine_reeb`,
  `TauCeti.SemidirectProdR.exists_nonunimodular_affine_witness`: affine Lie group witness.
-/

public section
noncomputable section
open Bundle Filter Function Manifold MeasureTheory Metric Riemannian.Tensor Set TauCeti
  TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

/-! ### 1. Gaffney's Special Stokes Theorem -/
namespace TauCeti.Manifold

section GaffneyExhaustion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

local instance instContRiem_gaffney :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)

private lemma integral_mul_divergence_add_mvfderiv_eq_zero_of_exhaustion
    {p : M → ℝ} (hp : Continuous p) {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (T% X))
    (hpX : Integrable (fun x ↦ |p x| * ‖X x‖) (riemannianVolume I M))
    (hsum : Integrable (fun x ↦ p x * divergence I X x + mvfderiv I p x (X x))
      (riemannianVolume I M))
    (hcut : ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      ∫ x, (p x * divergence I (fun y ↦ φ y • X y) x +
        mvfderiv I p x (φ x • X x)) ∂riemannianVolume I M = 0) :
    ∫ x, (p x * divergence I X x + mvfderiv I p x (X x)) ∂riemannianVolume I M = 0 := by
  by_cases hM : Nonempty M
  swap
  · let _ : IsEmpty M := not_nonempty_iff.mp hM; exact integral_of_isEmpty
  obtain ⟨z⟩ := hM; let _ : ProperSpace M := properSpace_of_completeSpace I
  let μ := riemannianVolume I M
  choose φ hφ_cmd hφ_cs _ hφ_bd hφ_one hφ_grad using fun n : ℕ ↦
    exists_smooth_cutoff_ball (I := I) z (show (n : ℝ) + 1 < (n : ℝ) + 2 by linarith)
  have h1_int (n : ℕ) :
      Integrable (fun x ↦ φ n x * (p x * divergence I X x + mvfderiv I p x (X x))) μ := by
    refine hsum.mono ((hφ_cmd n).continuous.aestronglyMeasurable.mul hsum.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    simp_rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_bd n x).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hφ_bd n x).2
  have h2_int (n : ℕ) : Integrable (fun x ↦ p x * mvfderiv I (φ n) x (X x)) μ := by
    let _ : IsManifold I (((0 : ℕ∞) : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
    have hm : ContMDiffOn I 𝓘(ℝ) ((0 : ℕ∞) : ℕ∞ω) (fun x ↦ mvfderiv I (φ n) x (X x)) univ :=
      ((hφ_cmd n).of_le (by simp)).contMDiffOn.contMDiffOn_mvfderiv_apply
        isOpen_univ (hX.of_le zero_le_one).contMDiffOn le_rfl
    have h0 := (hφ_cs n).inner_mgradient X
    rw [show (fun x ↦ inner ℝ (mgradient I (φ n) x) (X x)) =
        fun x ↦ mvfderiv I (φ n) x (X x) from funext fun _ ↦ inner_mgradient _] at h0
    exact (hp.mul (continuousOn_univ.mp hm.continuousOn)).integrable_of_hasCompactSupport
      h0.mul_left
  have hid (n : ℕ) : ∫ x, φ n x * (p x * divergence I X x + mvfderiv I p x (X x)) ∂μ =
      -∫ x, p x * mvfderiv I (φ n) x (X x) ∂μ := by
    have hloc := hcut (φ n) (hφ_cmd n) (hφ_cs n)
    have hpt (x : M) : p x * divergence I (fun y ↦ φ n y • X y) x +
        mvfderiv I p x (φ n x • X x) =
        φ n x * (p x * divergence I X x + mvfderiv I p x (X x)) +
          p x * mvfderiv I (φ n) x (X x) := by
      rw [show (fun y ↦ φ n y • X y) = φ n • X from rfl, divergence_smul_function I (φ n) X x
        ((hφ_cmd n x).mdifferentiableAt (by simp)) ((hX x).mdifferentiableAt one_ne_zero),
        map_smul, smul_eq_mul]; ring
    rw [integral_congr_ae (Eventually.of_forall hpt), integral_add (h1_int n) (h2_int n)] at hloc
    linarith
  have ht1 : Tendsto (fun n : ℕ ↦ ∫ x, φ n x * (p x * divergence I X x + mvfderiv I p x (X x)) ∂μ)
      atTop (𝓝 (∫ x, (p x * divergence I X x + mvfderiv I p x (X x)) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖p x * divergence I X x + mvfderiv I p x (X x)‖)
      (fun n ↦ (h1_int n).aestronglyMeasurable) hsum.norm (fun n ↦ Eventually.of_forall fun x ↦ by
        simp_rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_bd n x).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hφ_bd n x).2) (Eventually.of_forall fun x ↦ by
        obtain ⟨N, hN⟩ := exists_nat_gt (dist z x)
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
        have hmem : x ∈ Metric.ball z ((n : ℝ) + 1) := Metric.mem_ball.mpr
          (by rw [dist_comm]; exact hN.trans_le (by exact_mod_cast hn.trans (Nat.le_succ n)))
        rw [hφ_one n x hmem, one_mul])
  have ht2' : Tendsto (fun n : ℕ ↦ -∫ x, p x * mvfderiv I (φ n) x (X x) ∂μ) atTop
      (𝓝 (-∫ _ : M, (0 : ℝ) ∂μ)) :=
    Tendsto.neg (tendsto_integral_of_dominated_convergence (fun x ↦ 5 * (|p x| * ‖X x‖))
      (fun n ↦ (h2_int n).aestronglyMeasurable) (hpX.const_mul 5)
      (fun n ↦ Eventually.of_forall fun x ↦ by
        have hg5 : ‖mgradient I (φ n) x‖ ≤ 5 := by
          simpa only [add_sub_add_left_eq_sub, show (2 : ℝ) - 1 = 1 by norm_num, div_one] using
            hφ_grad n x
        rw [Real.norm_eq_abs, abs_mul, ← inner_mgradient]
        calc |p x| * |inner ℝ (mgradient I (φ n) x) (X x)|
            ≤ |p x| * (‖mgradient I (φ n) x‖ * ‖X x‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
          _ ≤ |p x| * (5 * ‖X x‖) := by gcongr
          _ = 5 * (|p x| * ‖X x‖) := by ring)
      (Eventually.of_forall fun x ↦ by
        obtain ⟨N, hN⟩ := exists_nat_gt (dist z x)
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
        have hmem : x ∈ Metric.ball z ((n : ℝ) + 1) := Metric.mem_ball.mpr
          (by rw [dist_comm]; exact hN.trans_le (by exact_mod_cast hn.trans (Nat.le_succ n)))
        have hev : φ n =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
          eventually_of_mem (Metric.isOpen_ball.mem_nhds hmem) fun y hy ↦ hφ_one n y hy
        rw [hev.mvfderiv_eq, mvfderiv_const, zero_apply, mul_zero]))
  have ht2 : Tendsto (fun n : ℕ ↦ -∫ x, p x * mvfderiv I (φ n) x (X x) ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero, neg_zero] using ht2'
  simp only [hid] at ht1; exact tendsto_nhds_unique ht1 ht2

/-- **Gaffney's special Stokes theorem for $C^1$ weights**: on a complete boundaryless smooth
Riemannian manifold $(M, g)$, if $p \in C^1(M)$ and $X$ is a $C^1$ vector field such that
$|p| \|X\|$ and $p\,\mathrm{div}(X) + dp(X)$ are integrable with respect to the Riemannian volume,
then $\int_M (p\,\mathrm{div}(X) + dp(X))\,dV = 0$. -/
theorem integral_mul_divergence_add_mvfderiv_eq_zero {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) 1 p)
    {X : (x : M) → TangentSpace I x} (hX : ContMDiff I I.tangent 1 (T% X))
    (hpX : Integrable (fun x ↦ |p x| * ‖X x‖) (riemannianVolume I M))
    (hsum : Integrable (fun x ↦ p x * divergence I X x + mvfderiv I p x (X x))
      (riemannianVolume I M)) :
    ∫ x, (p x * divergence I X x + mvfderiv I p x (X x)) ∂riemannianVolume I M = 0 := by
  by_cases hM : Nonempty M
  swap
  · let _ : IsEmpty M := not_nonempty_iff.mp hM; exact integral_of_isEmpty
  let _ : ProperSpace M := properSpace_of_completeSpace I
  refine integral_mul_divergence_add_mvfderiv_eq_zero_of_exhaustion hp.continuous hX hpX hsum
    fun φ hφ hφc ↦ ?_
  let Y : (x : M) → TangentSpace I x := fun x ↦ (p x * φ x) • X x
  have hY : ContMDiff I I.tangent 1 (T% Y) := (hp.mul (hφ.of_le (by simp))).smul_section hX
  have heq : (fun x ↦ p x * divergence I (fun y ↦ φ y • X y) x + mvfderiv I p x (φ x • X x)) =
      divergence I Y := funext fun x ↦ by
    have hdiv := divergence_smul_function I p (fun y ↦ φ y • X y) x
      ((hp x).mdifferentiableAt one_ne_zero)
      (((hφ.of_le (by simp)).smul_section hX x).mdifferentiableAt one_ne_zero)
    rw [show (p • fun y ↦ φ y • X y) = Y from funext fun y ↦ smul_smul (p y) (φ y) (X y)] at hdiv
    exact hdiv.symm
  rw [heq]; exact integral_divergence_eq_zero hY
    (hφc.mul_left.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left _ _))

/-- **Gaffney's special Stokes theorem for integrable $C^1$ vector fields**: on a complete
boundaryless smooth Riemannian manifold $(M, g)$, any $C^1$ vector field $X$ with both
$\|X\|$ and $\mathrm{div}(X)$ integrable against the Riemannian volume satisfies
$\int_M \mathrm{div}(X)\,dV = 0$. -/
theorem integral_divergence_eq_zero_of_integrable
    {X : (x : M) → TangentSpace I x} (hX : ContMDiff I I.tangent 1 (T% X))
    (hX_int : Integrable (fun x ↦ ‖X x‖) (riemannianVolume I M))
    (hdiv_int : Integrable (divergence I X) (riemannianVolume I M)) :
    ∫ x, divergence I X x ∂riemannianVolume I M = 0 := by
  simpa only [one_mul, mvfderiv_const, zero_apply, add_zero] using
    integral_mul_divergence_add_mvfderiv_eq_zero (I := I) (M := M) (p := fun _ ↦ (1 : ℝ))
      contMDiff_const hX (by simpa only [abs_one, one_mul] using hX_int)
      (by simpa only [one_mul, mvfderiv_const, zero_apply, add_zero] using hdiv_int)

end GaffneyExhaustion

section GaffneyLocallyLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]

local instance instContRiem_gaffneyLip :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1) (F := E)

private def chartFluxLoc (α : M) (Z : (x : M) → TangentSpace I x)
    (k : Fin (Module.finrank ℝ E)) : E → ℝ :=
  (extChartAt I α).target.indicator fun z ↦
    chartVolumeDensity (I := I) α ((extChartAt I α).symm z) *
      (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k
        ((extChartAt I α).symm z) (Z ((extChartAt I α).symm z))

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [LindelofSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma chartFluxLoc_eq_zero (α : M) (Z : (x : M) → TangentSpace I x)
    (k : Fin (Module.finrank ℝ E)) {z : E}
    (hz : z ∉ extChartAt I α '' tsupport (α := E) Z) : chartFluxLoc (I := I) α Z k z = 0 := by
  by_cases ht : z ∈ (extChartAt I α).target
  · have hZ : Z ((extChartAt I α).symm z) = 0 :=
      image_eq_zero_of_notMem_tsupport (α := E) fun h ↦ hz ⟨_, h, (extChartAt I α).right_inv ht⟩
    simp only [chartFluxLoc, indicator_of_mem ht, hZ, map_zero, mul_zero]
  · exact indicator_of_notMem ht _
omit [I.Boundaryless] [IsRiemannianManifold I M] [LindelofSpace M]
  [MeasurableSpace M] [BorelSpace M] in
private lemma contMDiffOn_chartFlux_inner (α : M) {Z : (x : M) → TangentSpace I x}
    (hZ : ContMDiff I I.tangent 1 (T% Z)) (k : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) 1 (fun y ↦ chartVolumeDensity (I := I) α y *
      (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k y (Z y))
      (chartAt H α).source := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have hs : (trivializationAt E (TangentSpace I) α).baseSet = (chartAt H α).source := by simp
  have h1 := contMDiffOn_chartVolumeDensity (I := I) (n := 1) α
  have h2 := contMDiffOn_baseSet_localFrameCoeff (I := I)
    (e := trivializationAt E (TangentSpace I) α) (Module.finBasis ℝ E) (k := 1) hZ.contMDiffOn k
  rw [hs] at h1 h2; exact h1.mul h2
omit [IsRiemannianManifold I M] [LindelofSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma contDiff_chartFluxLoc (α : M) {Z : (x : M) → TangentSpace I x}
    (hZ : ContMDiff I I.tangent 1 (T% Z))
    (hKc : IsCompact (extChartAt I α '' tsupport (α := E) Z))
    (himage : extChartAt I α '' tsupport (α := E) Z ⊆ (extChartAt I α).target)
    (k : Fin (Module.finrank ℝ E)) : ContDiff ℝ 1 (chartFluxLoc (I := I) α Z k) := by
  have hon : ContDiffOn ℝ 1 (chartFluxLoc (I := I) α Z k) (extChartAt I α).target :=
    (contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_chartFlux_inner α hZ k).comp
      (contMDiffOn_extChartAt_symm (n := 1) α) fun z hz ↦ by
        rw [mem_preimage, ← extChartAt_source (I := I)]
        exact (extChartAt I α).map_target hz)).congr fun z hz ↦ indicator_of_mem hz _
  refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
  by_cases hz : z ∈ (extChartAt I α).target
  · exact hon.contDiffAt ((isOpen_extChartAt_target α).mem_nhds hz)
  · exact contDiffAt_const.congr_of_eventuallyEq (eventually_of_mem
      (hKc.isClosed.isOpen_compl.mem_nhds fun h ↦ hz (himage h)) fun _ h ↦
        chartFluxLoc_eq_zero α Z k h)
omit [IsRiemannianManifold I M] [LindelofSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma sum_fderiv_chartFluxLoc (α : M) {Z : (x : M) → TangentSpace I x}
    (hZ : ContMDiff I I.tangent 1 (T% Z)) {z : E} (hz : z ∈ (extChartAt I α).target) :
    ∑ k, fderiv ℝ (chartFluxLoc (I := I) α Z k) z (Module.finBasis ℝ E k) =
      chartVolumeDensity (I := I) α ((extChartAt I α).symm z) *
        divergence I Z ((extChartAt I α).symm z) := by
  have hy : (extChartAt I α).symm z ∈ (chartAt H α).source := by
    rw [← extChartAt_source (I := I)]; exact (extChartAt I α).map_target hz
  rw [chartVolumeDensity_mul_divergence α (by simpa using hy)
    ((hZ _).mdifferentiableAt one_ne_zero)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mvfderiv_chartLocalFrame α hy ((contMDiffOn_chartFlux_inner α hZ k).contMDiffAt
    ((chartAt H α).open_source.mem_nhds hy) |>.mdifferentiableAt one_ne_zero),
    (extChartAt I α).right_inv hz]
  have h : chartFluxLoc (I := I) α Z k =ᶠ[𝓝 z] _ :=
    eventually_of_mem ((isOpen_extChartAt_target α).mem_nhds hz) fun _ h' ↦ indicator_of_mem h' _
  rw [h.fderiv_eq, Function.comp_def]
omit [FiniteDimensional ℝ E] [LindelofSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma locallyLipschitzOn_comp_extChartAt_symm {p : M → ℝ} (hp : LocallyLipschitz p)
    (α : M) : LocallyLipschitzOn (extChartAt I α).target (p ∘ (extChartAt I α).symm) := by
  intro z hz
  have hcmd : ContMDiffAt 𝓘(ℝ, E) I 1 (extChartAt I α).symm z :=
    (contMDiffOn_extChartAt_symm (n := 1) α).contMDiffAt ((isOpen_extChartAt_target α).mem_nhds hz)
  obtain ⟨r, hr, C₁, hC₁⟩ := IsRiemannianManifold.exists_lipschitzOnWith_of_contMDiffAt hcmd
  obtain ⟨C₂, t, ht, hC₂⟩ := hp ((extChartAt I α).symm z)
  have hC₁' : LipschitzOnWith C₁ (extChartAt I α).symm (Metric.ball z r) :=
    fun _ ha _ hb ↦ hC₁ ha hb
  exact ⟨C₂ * C₁, Metric.ball z r ∩ (extChartAt I α).symm ⁻¹' t, nhdsWithin_le_nhds
    (inter_mem (Metric.ball_mem_nhds z hr) (hcmd.continuousAt.preimage_mem_nhds ht)),
    hC₂.comp (hC₁'.mono inter_subset_left) fun _ hy ↦ hy.2⟩

private lemma integrable_and_integral_mul_divergence_add_mvfderiv_of_tsupport_subset
    {p : M → ℝ} (hp : LocallyLipschitz p) {α : M} {Z : (x : M) → TangentSpace I x}
    (hZ : ContMDiff I I.tangent 1 (T% Z)) (hZc : HasCompactSupport (β := E) Z)
    (hKs : tsupport (α := E) Z ⊆ (chartAt H α).source) :
    Integrable (fun x ↦ mvfderiv I p x (Z x)) (riemannianVolume I M) ∧
      ∫ x, (p x * divergence I Z x + mvfderiv I p x (Z x)) ∂riemannianVolume I M = 0 := by
  classical
  let _ : MeasurableSpace E := borel E; have _ : BorelSpace E := ⟨rfl⟩
  let μ := riemannianVolume I M; let b := Module.finBasis ℝ E; let ν : Measure E := b.addHaar
  let q : E → ℝ := p ∘ (extChartAt I α).symm
  let Ω : Opens E := ⟨(extChartAt I α).target, isOpen_extChartAt_target α⟩
  have hKs' : tsupport (α := E) Z ⊆ (extChartAt I α).source := by rwa [extChartAt_source]
  have hKc : IsCompact (extChartAt I α '' tsupport (α := E) Z) :=
    hZc.isCompact.image_of_continuousOn ((continuousOn_extChartAt α).mono hKs')
  have himage : extChartAt I α '' tsupport (α := E) Z ⊆ (extChartAt I α).target :=
    ((extChartAt I α).mapsTo.mono_left hKs').image_subset
  have hq_loc : LocallyLipschitzOn (Ω : Set E) q := locallyLipschitzOn_comp_extChartAt_symm hp α
  have hq_ae : ∀ᵐ z ∂ν, z ∈ (extChartAt I α).target → DifferentiableAt ℝ q z :=
    hq_loc.ae_differentiableAt_of_mem Ω.isOpen
  let F : Fin (Module.finrank ℝ E) → E → ℝ := fun k ↦ chartFluxLoc (I := I) α Z k
  have hF_cd (k) : ContDiff ℝ 1 (F k) := contDiff_chartFluxLoc α hZ hKc himage k
  have hF_cs (k) : HasCompactSupport (F k) :=
    HasCompactSupport.intro hKc fun _ hz ↦ chartFluxLoc_eq_zero α Z k hz
  have hk_int (k) : Integrable (fun z ↦ fderiv ℝ q z (b k) * F k z) ν := by
    have hint_on := ((hq_loc.hasWeakFDerivOn_fderiv (μ := ν)).hasWeakLineDerivOn (b k)
      ).locallyIntegrableOn_deriv.integrableOn_compact_subset himage hKc
    obtain ⟨C, hC⟩ := (hF_cd k).continuous.bounded_above_of_compact_support (hF_cs k)
    rw [show (fun z ↦ fderiv ℝ q z (b k) * F k z) =
        (extChartAt I α '' tsupport (α := E) Z).indicator fun z ↦ F k z * fderiv ℝ q z (b k) from
      funext fun z ↦ by
        by_cases hz : z ∈ extChartAt I α '' tsupport (α := E) Z
        · rw [indicator_of_mem hz, mul_comm]
        · rw [indicator_of_notMem hz]; simp only [F, chartFluxLoc_eq_zero α Z k hz, mul_zero]]
    exact (integrable_indicator_iff hKc.measurableSet).2 (hint_on.bdd_mul
      ((hF_cd k).continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      (Eventually.of_forall hC))
  let h : E → ℝ := fun z ↦ ∑ k, fderiv ℝ q z (b k) * F k z
  have hh_int : Integrable h ν := integrable_finsetSum _ fun k _ ↦ hk_int k
  obtain ⟨δ, hδ, hδΩ⟩ := hKc.exists_cthickening_subset_open Ω.isOpen himage
  obtain ⟨Cq, hCq⟩ := (hq_loc.mono hδΩ).exists_lipschitzOnWith_of_compact hKc.cthickening
  obtain ⟨Q, hQ, hqQ⟩ := hCq.extend_real
  have hQ_nhds : ∀ z ∈ extChartAt I α '' tsupport (α := E) Z, Q =ᶠ[𝓝 z] q := fun z hz ↦
    eventually_of_mem (mem_of_superset (isOpen_thickening.mem_nhds
      (self_subset_thickening hδ _ hz)) (thickening_subset_cthickening _ _))
      fun _ hy ↦ (hqQ hy).symm
  have hh_val : ∫ z, h z ∂ν = -∫ x, p x * divergence I Z x ∂μ := by
    have hterm (k) :
        ∫ z, fderiv ℝ q z (b k) * F k z ∂ν = -∫ z, fderiv ℝ (F k) z (b k) * Q z ∂ν := by
      obtain ⟨Dk, hDk⟩ := (hF_cd k).lipschitzWith_of_hasCompactSupport (hF_cs k) (by simp)
      have hae1 : (fun z ↦ fderiv ℝ q z (b k) * F k z) =ᵐ[ν]
          fun z ↦ lineDeriv ℝ Q z (b k) * F k z := by
        filter_upwards [hq_ae] with z hz
        by_cases hzK : z ∈ extChartAt I α '' tsupport (α := E) Z
        · rw [(((hz (himage hzK)).hasFDerivAt.congr_of_eventuallyEq
            (hQ_nhds z hzK)).hasLineDerivAt (b k)).lineDeriv]
        · simp [F, chartFluxLoc_eq_zero α Z k hzK]
      rw [integral_congr_ae hae1, hQ.integral_lineDeriv_mul_eq hDk (hF_cs k) (b k),
        show (fun z ↦ lineDeriv ℝ (F k) z (-b k) * Q z) = fun z ↦ -(fderiv ℝ (F k) z (b k) * Q z)
          from funext fun z ↦ by
            rw [((hF_cd k).differentiable one_ne_zero z).lineDeriv_eq_fderiv, map_neg, neg_mul],
        integral_neg]
    rw [integral_finsetSum _ fun k _ ↦ hk_int k]; simp_rw [hterm, Finset.sum_neg_distrib]
    rw [← integral_finsetSum (f := fun k z ↦ fderiv ℝ (F k) z (b k) * Q z) Finset.univ fun k _ ↦
      ((((hF_cd k).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        hQ.continuous).integrable_of_hasCompactSupport ((hF_cs k).fderiv_apply ℝ _).mul_right]
    congr 1
    rw [show (fun z ↦ ∑ k, fderiv ℝ (F k) z (b k) * Q z) =
        fun z ↦ (∑ k, fderiv ℝ (F k) z (b k)) * Q z from funext fun _ ↦ by rw [Finset.sum_mul],
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (extChartAt I α).target) fun z hz ↦ by
        rw [Finset.sum_eq_zero fun k _ ↦ by
          have hf0 : F k =ᶠ[𝓝 z] 0 := eventually_of_mem
            (hKc.isClosed.isOpen_compl.mem_nhds fun h' ↦ hz (himage h')) fun _ h' ↦
              chartFluxLoc_eq_zero α Z k h'
          rw [hf0.fderiv_eq]; simp, zero_mul]]
    have hcongr : EqOn (fun z ↦ (∑ k, fderiv ℝ (F k) z (b k)) * Q z)
        (fun z ↦ chartVolumeDensity (I := I) α ((extChartAt I α).symm z) •
          (fun x ↦ p x * divergence I Z x) ((extChartAt I α).symm z))
        (extChartAt I α).target := fun z hz ↦ by
      dsimp only; rw [sum_fderiv_chartFluxLoc α hZ hz, smul_eq_mul]
      by_cases hzK : z ∈ extChartAt I α '' tsupport (α := E) Z
      · rw [(hqQ (self_subset_cthickening _ hzK)).symm]; dsimp only [q, Function.comp_apply]; ring
      · have hy : (extChartAt I α).symm z ∉ tsupport (α := E) Z :=
          fun h' ↦ hzK ⟨_, h', (extChartAt I α).right_inv hz⟩
        rw [divergence_eq_zero_of_notMem_tsupport I hy, mul_zero, mul_zero, zero_mul, mul_zero]
    rw [setIntegral_congr_fun (isOpen_extChartAt_target α).measurableSet hcongr,
      ← (extChartAt I α).image_source_eq_target, extChartAt_source]
    dsimp only [ν, b]
    change ∫ x in extChartAt I α '' (chartAt H α).source,
        chartVolumeDensity (I := I) α ((extChartAt I α).symm x) •
          (fun y ↦ p y * divergence I Z y) ((extChartAt I α).symm x)
        ∂(Module.finBasis ℝ E).addHaar = _
    rw [← setIntegral_riemannianVolume_of_subset (φ := fun x ↦ p x * divergence I Z x) subset_rfl
      (chartAt H α).open_source.measurableSet]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [divergence_eq_zero_of_notMem_tsupport I fun h' ↦ hx (hKs h'), mul_zero]
  let ρ : M → ℝ := chartVolumeDensity (I := I) α; let gM : M → ℝ := fun x ↦ mvfderiv I p x (Z x)
  have hgM_off : ∀ x ∉ (extChartAt I α).source, gM x = 0 := fun x hx ↦ by
    simp only [gM, image_eq_zero_of_notMem_tsupport (α := E) fun h' ↦ hx (hKs' h')]
    exact map_zero _
  have hgM_pt : ∀ z ∈ (extChartAt I α).target, DifferentiableAt ℝ q z →
      ρ ((extChartAt I α).symm z) * gM ((extChartAt I α).symm z) = h z := fun z hzt hz ↦ by
    have hy_src : (extChartAt I α).symm z ∈ (chartAt H α).source := by
      rw [← extChartAt_source (I := I)]; exact (extChartAt I α).map_target hzt
    have hy_base : (extChartAt I α).symm z ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
      simpa using hy_src
    have hp_ev : p =ᶠ[𝓝 ((extChartAt I α).symm z)] q ∘ extChartAt I α :=
      eventually_of_mem ((chartAt H α).open_source.mem_nhds hy_src) fun y hy' ↦ by
        simp only [Function.comp_apply, q, (extChartAt I α).left_inv (by rwa [extChartAt_source])]
    have hz' : DifferentiableAt ℝ q (extChartAt I α ((extChartAt I α).symm z)) := by
      rwa [(extChartAt I α).right_inv hzt]
    have hp_md : MDifferentiableAt I 𝓘(ℝ) p ((extChartAt I α).symm z) :=
      (hz'.mdifferentiableAt.comp _
        (mdifferentiableAt_extChartAt hy_src)).congr_of_eventuallyEq hp_ev
    have hZ_exp : Z ((extChartAt I α).symm z) = ∑ k,
        (trivializationAt E (TangentSpace I) α).localFrameCoeff I b k ((extChartAt I α).symm z)
          (Z ((extChartAt I α).symm z)) •
          chartLocalFrame (I := I) α k ((extChartAt I α).symm z) := by
      conv_lhs => rw [(Module.finBasis ℝ E).eq_sum_repr_continuousLinearMapAt_smul_localFrame
        (𝕜 := ℝ) hy_base (Z ((extChartAt I α).symm z))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [(trivializationAt E (TangentSpace I) α).localFrameCoeff_apply_of_mem_baseSet _ hy_base,
        Trivialization.basisAt, Module.Basis.map_repr, LinearEquiv.trans_apply,
        LinearEquiv.symm_symm, Trivialization.linearEquivAt_apply,
        Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hy_base, chartLocalFrame_def]
    simp only [gM]; rw [hZ_exp, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, mvfderiv_chartLocalFrame α hy_src hp_md k,
      (extChartAt I α).right_inv hzt]
    simp only [F, chartFluxLoc, q]; rw [indicator_of_mem hzt]; dsimp only [b]; ring
  have hgM_ae_eq : ∀ᵐ z ∂ν, z ∈ (extChartAt I α).target →
      ρ ((extChartAt I α).symm z) * gM ((extChartAt I α).symm z) = h z :=
    hq_ae.mono fun z hz hzt ↦ hgM_pt z hzt (hz hzt)
  have hBorel := hh_int.aestronglyMeasurable
  let hB : E → ℝ := hBorel.mk h
  let g0 : M → ℝ := fun x ↦ (extChartAt I α).source.piecewise (fun y ↦ (ρ y)⁻¹) 0 x *
    hB ((extChartAt I α).source.piecewise (extChartAt I α) 0 x)
  have hg0_meas : Measurable g0 := by
    have : IsManifold I ((0 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
    have hc : ContinuousOn ρ (extChartAt I α).source := by
      simpa only [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)] using
        (contMDiffOn_chartVolumeDensity (I := I) (n := 0) α).continuousOn
    exact ((hc.inv₀ fun x hx ↦ (chartVolumeDensity_pos α (by
      simpa only [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)] using
        hx)).ne').measurable_piecewise continuousOn_const
      (isOpen_extChartAt_source α).measurableSet).mul (hBorel.stronglyMeasurable_mk.measurable.comp
      ((continuousOn_extChartAt α).measurable_piecewise continuousOn_const
        (isOpen_extChartAt_source α).measurableSet))
  have hgM_ae : gM =ᵐ[μ] g0 := by
    have hq_null : ν {z ∈ (extChartAt I α).target | ¬ DifferentiableAt ℝ q z} = 0 :=
      measure_mono_null (fun z hz ↦ not_imp.2 ⟨hz.1, hz.2⟩) (ae_iff.1 hq_ae)
    have hbadE : ν {z ∈ (extChartAt I α).target | ¬ DifferentiableAt ℝ q z ∨ h z ≠ hB z} = 0 :=
      measure_mono_null (fun z hz ↦ hz.2.elim (fun h1 ↦ Or.inl ⟨hz.1, h1⟩) Or.inr)
        (measure_union_null hq_null (ae_iff.1 hBorel.ae_eq_mk))
    have hbadM : μ {x ∈ (extChartAt I α).source |
        ¬ DifferentiableAt ℝ q (extChartAt I α x) ∨
          h (extChartAt I α x) ≠ hB (extChartAt I α x)} = 0 :=
      (riemannianVolume_eq_zero_iff_image_of_subset (by rintro _ ⟨hx1, _⟩; exact hx1) ν).2
        (measure_mono_null (by
          rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩; exact ⟨(extChartAt I α).map_source hx1, hx2⟩) hbadE)
    rw [EventuallyEq, ae_iff]; refine measure_mono_null (fun x hx ↦ ?_) hbadM
    by_cases hxs : x ∈ (extChartAt I α).source
    · refine ⟨hxs, ?_⟩
      by_contra hok; push Not at hok
      have heq_h := hgM_pt (extChartAt I α x) ((extChartAt I α).map_source hxs) hok.1
      rw [(extChartAt I α).left_inv hxs] at heq_h
      have hρ_pos : ρ x ≠ 0 := (chartVolumeDensity_pos α (by
        simpa only [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)] using
          hxs)).ne'
      apply hx; dsimp only [g0]; rw [piecewise_eq_of_mem _ _ _ hxs,
        piecewise_eq_of_mem _ _ _ hxs, ← hok.2, ← heq_h, inv_mul_cancel_left₀ hρ_pos]
    · exact False.elim (hx (by dsimp only [g0]; rw [piecewise_eq_of_notMem _ _ _ hxs,
        hgM_off x hxs, Pi.zero_apply, zero_mul]))
  have hgM_int : Integrable gM μ := by
    refine ⟨hg0_meas.aestronglyMeasurable.congr hgM_ae.symm, ?_⟩
    rw [hasFiniteIntegral_def]
    have hsupp : Function.support (fun x ↦ ‖gM x‖ₑ) ⊆ (chartAt H α).source := fun x hx ↦ by
      by_contra hxs; exact hx (by simp only [hgM_off x (by rwa [extChartAt_source]), eNorm_zero])
    rw [← setLIntegral_eq_of_support_subset hsupp, setLIntegral_riemannianVolume_of_subset
      subset_rfl (chartAt H α).open_source.measurableSet, ← extChartAt_source (I := I),
      (extChartAt I α).image_source_eq_target, lintegral_congr_ae (by
        filter_upwards [(ae_restrict_iff' (isOpen_extChartAt_target α).measurableSet).2 hgM_ae_eq]
          with z hz
        dsimp only [ρ] at hz
        rw [← Real.eNorm_eq_ofReal (chartVolumeDensity_nonneg _ _), ← eNorm_mul, hz])]
    exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hh_int.hasFiniteIntegral
  have hgM_val : ∫ x, gM x ∂μ = -∫ x, p x * divergence I Z x ∂μ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (chartAt H α).source) fun x hx ↦
        hgM_off x (by rwa [extChartAt_source]), setIntegral_riemannianVolume_of_subset subset_rfl
        (chartAt H α).open_source.measurableSet, ← extChartAt_source (I := I),
      (extChartAt I α).image_source_eq_target]
    simp_rw [smul_eq_mul]
    rw [setIntegral_congr_ae (isOpen_extChartAt_target α).measurableSet hgM_ae_eq,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ Finset.sum_eq_zero fun k _ ↦ by
        simp only [F, chartFluxLoc, indicator_of_notMem hz, mul_zero]]
    exact hh_val
  refine ⟨hgM_int, ?_⟩
  have hpdiv_int : Integrable (fun x ↦ p x * divergence I Z x) μ :=
    (hp.continuous.mul (contMDiff_divergence (n := 0) (m := 2) (k := 1) (by norm_num) (by norm_num)
      (by simpa using hZ)).continuous).integrable_of_hasCompactSupport (hZc.divergence I).mul_left
  rw [integral_add hpdiv_int hgM_int, hgM_val, add_neg_cancel]

private lemma integral_mul_divergence_add_mvfderiv_eq_zero_of_hasCompactSupport_of_locallyLipschitz
    [T2Space M] [SigmaCompactSpace M] {p : M → ℝ} (hp : LocallyLipschitz p)
    {Y : (x : M) → TangentSpace I x} (hY : ContMDiff I I.tangent 1 (T% Y))
    (hc : HasCompactSupport (β := E) Y) :
    ∫ x, (p x * divergence I Y x + mvfderiv I p x (Y x)) ∂riemannianVolume I M = 0 := by
  classical
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source I M
  have hfin := ρ.toPartitionOfUnity.locallyFinite_tsupport.finite_nonempty_inter_compact hc
  set s := hfin.toFinset
  have hsum (x : M) : Y x = ∑ i ∈ s, ρ i x • Y x := by
    by_cases hx : Y x = 0
    · simp [hx]
    · have hs : ρ.finsupport x ⊆ s := fun i hi ↦ hfin.mem_toFinset.mpr ⟨x, subset_tsupport (ρ i)
        (by simpa [SmoothPartitionOfUnity.mem_finsupport] using hi), subset_tsupport (α := E) Y hx⟩
      rw [← Finset.sum_smul, ρ.sum_finsupport' x (mem_univ x) hs, one_smul]
  have hZi (i : M) : ContMDiff I I.tangent 1 (T% (fun x ↦ ρ i x • Y x)) :=
    ((ρ i).contMDiff.of_le (by simp)).smul_section hY
  have hKi (i : M) : HasCompactSupport (β := E) (fun x ↦ ρ i x • Y x) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_right _ _)
  have hsub (i : M) := integrable_and_integral_mul_divergence_add_mvfderiv_of_tsupport_subset hp
    (hZi i) (hKi i) ((tsupport_smul_subset_left _ _).trans (hρ i))
  have hsum_pt (x : M) : p x * divergence I Y x + mvfderiv I p x (Y x) =
      ∑ i ∈ s, (p x * divergence I (fun y ↦ ρ i y • Y y) x + mvfderiv I p x (ρ i x • Y x)) := by
    have hd : divergence I Y x = ∑ i ∈ s, divergence I (fun y ↦ ρ i y • Y y) x := by
      rw [← divergence_finsetSum I s _ x fun i _ ↦ (hZi i x).mdifferentiableAt one_ne_zero]
      exact congrArg (divergence I · x) (funext hsum)
    have hm : mvfderiv I p x (Y x) = ∑ i ∈ s, mvfderiv I p x (ρ i x • Y x) := by
      conv_lhs => rw [hsum x, map_sum]
    rw [hd, hm, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hi_int (i : M) : Integrable (fun x ↦ p x * divergence I (fun y ↦ ρ i y • Y y) x +
      mvfderiv I p x (ρ i x • Y x)) (riemannianVolume I M) := ((hp.continuous.mul
    (contMDiff_divergence (n := 0) (m := 2) (k := 1) (by norm_num) (by norm_num)
      (by simpa using hZi i)).continuous).integrable_of_hasCompactSupport
    ((hKi i).divergence I).mul_left).add (hsub i).1
  rw [integral_congr_ae (Eventually.of_forall hsum_pt), integral_finsetSum _ fun i _ ↦ hi_int i]
  exact Finset.sum_eq_zero fun i _ ↦ (hsub i).2
end GaffneyLocallyLipschitz

section GaffneyLocallyLipschitzTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
local instance instContRiem_gaffneyLipThm :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
/-- **Gaffney's special Stokes theorem for locally Lipschitz weights**: on a complete
boundaryless smooth Riemannian manifold $(M, g)$, if $p : M \to \mathbb{R}$ is locally Lipschitz
on $(M, \mathrm{dist})$ and $X$ is a $C^1$ vector field such that $|p| \|X\|$ and
$p\,\mathrm{div}(X) + dp(X)$ are integrable against the Riemannian volume, then
$\int_M (p\,\mathrm{div}(X) + dp(X))\,dV = 0$. -/
theorem integral_mul_divergence_add_mvfderiv_eq_zero_of_locallyLipschitz
    {p : M → ℝ} (hp : LocallyLipschitz p) {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (T% X))
    (hpX : Integrable (fun x ↦ |p x| * ‖X x‖) (riemannianVolume I M))
    (hsum : Integrable (fun x ↦ p x * divergence I X x + mvfderiv I p x (X x))
      (riemannianVolume I M)) :
    ∫ x, (p x * divergence I X x + mvfderiv I p x (X x)) ∂riemannianVolume I M = 0 := by
  by_cases hM : Nonempty M
  swap
  · let _ : IsEmpty M := not_nonempty_iff.mp hM; exact integral_of_isEmpty
  let _ : ProperSpace M := properSpace_of_completeSpace I
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (WithTop.coe_le_coe.mpr le_top)
  exact integral_mul_divergence_add_mvfderiv_eq_zero_of_exhaustion hp.continuous hX hpX hsum
    fun φ hφ hφc ↦
      integral_mul_divergence_add_mvfderiv_eq_zero_of_hasCompactSupport_of_locallyLipschitz hp
        ((hφ.of_le (by simp)).smul_section hX)
        (hφc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left _ _))
end GaffneyLocallyLipschitzTheorem
end TauCeti.Manifold

/-! ### 2. Left-Invariant Riemannian Volume as Haar Measure -/

namespace MeasureTheory
section LeftInvariantHaar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [MeasurableSpace G] [BorelSpace G] [LindelofSpace G]
  [RiemannianBundle (fun g : G ↦ TangentSpace I g)]
  [IsContinuousRiemannianBundle E (fun g : G ↦ TangentSpace I g)]
include I in
omit [Group G] [LieGroup I ∞ G] [MeasurableSpace G] [BorelSpace G]
  [RiemannianBundle (fun g : G ↦ TangentSpace I g)]
  [IsContinuousRiemannianBundle E (fun g : G ↦ TangentSpace I g)] in
private lemma secondCountableTopology_of_lindelof : SecondCountableTopology G := by
  let _ : SecondCountableTopology H := I.secondCountableTopology
  obtain ⟨t, ht, hcov⟩ := LindelofSpace.elim_nhds_subcover
    (fun x : G ↦ (chartAt H x).source) fun x ↦ chart_source_mem_nhds H x
  exact ChartedSpace.secondCountable_of_countable_cover H hcov ht
/-- On a finite-dimensional Lindelöf smooth Lie group equipped with a continuous left-invariant
Riemannian metric, the Riemannian volume measure is left multiplication invariant. -/
theorem isMulLeftInvariant_riemannianVolume
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a g) (mulInvariantVectorField b g) = inner ℝ a b) :
    (riemannianVolume I G).IsMulLeftInvariant := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exact ⟨fun g ↦ ((Homeomorph.mulLeft g).measurePreserving_riemannianVolume (I := I) (I' := I)
    fun x v w ↦ inner_mfderiv_mul_left_of_inner_mulInvariantVectorField hL g x v w).map_eq⟩
/-- On a finite-dimensional Lindelöf smooth Lie group equipped with a continuous left-invariant
Riemannian metric, the Riemannian volume measure is a left Haar measure. -/
theorem isHaarMeasure_riemannianVolume
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a g) (mulInvariantVectorField b g) = inner ℝ a b) :
    (riemannianVolume I G).IsHaarMeasure := by
  let _ : (riemannianVolume I G).IsMulLeftInvariant := isMulLeftInvariant_riemannianVolume hL
  exact {}

/-- On a finite-dimensional Lindelöf smooth Lie group, any continuous Riemannian volume measure is
regular. -/
theorem regular_riemannianVolume : (riemannianVolume I G).Regular := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  let _ : SecondCountableTopology G := secondCountableTopology_of_lindelof (I := I)
  let _ : SigmaCompactSpace G := sigmaCompactSpace_of_locallyCompact_secondCountable
  let _ : MetrizableSpace G := Manifold.metrizableSpace I G
  exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _

/-- **Haar proportionality for left-invariant Riemannian volume**: for any compact neighborhood
`K₀ : PositiveCompacts G`, `riemannianVolume I G` is `(riemannianVolume I G K₀) • haarMeasure K₀`.
-/
theorem riemannianVolume_eq_smul_haarMeasure
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a g) (mulInvariantVectorField b g) = inner ℝ a b)
    (K₀ : TopologicalSpace.PositiveCompacts G) :
    let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    let _ : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
    riemannianVolume I G = riemannianVolume I G K₀ • Measure.haarMeasure K₀ := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  let _ : SecondCountableTopology G := secondCountableTopology_of_lindelof (I := I)
  let _ : SigmaCompactSpace G := sigmaCompactSpace_of_locallyCompact_secondCountable
  let _ : (riemannianVolume I G).IsMulLeftInvariant := isMulLeftInvariant_riemannianVolume hL
  exact Measure.haarMeasure_unique (riemannianVolume I G) K₀

/-- **Haar proportionality against any Haar measure**: `riemannianVolume I G` equals
`haarScalarFactor (riemannianVolume I G) μ • μ` for every Haar measure `μ` on `G`. -/
theorem riemannianVolume_eq_smul_of_isHaarMeasure
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a g) (mulInvariantVectorField b g) = inner ℝ a b)
    (μ : Measure G) [μ.IsHaarMeasure] :
    let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    let _ : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
    let _ : (riemannianVolume I G).IsMulLeftInvariant := isMulLeftInvariant_riemannianVolume hL
    riemannianVolume I G = Measure.haarScalarFactor (riemannianVolume I G) μ • μ := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  let _ : SecondCountableTopology G := secondCountableTopology_of_lindelof (I := I)
  let _ : (riemannianVolume I G).IsMulLeftInvariant := isMulLeftInvariant_riemannianVolume hL
  exact Measure.isMulLeftInvariant_eq_smul (riemannianVolume I G) μ

end LeftInvariantHaar
end MeasureTheory

/-! ### 3. Modular Character Determinant and Logarithmic-Derivative Divergence Identity -/

namespace MeasureTheory

section RightModularFactor

variable {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- The **right modular factor** $\Delta_g := \mathrm{modularCharacter}(g)^{-1} \in (0, \infty)$
on a locally compact topological group, characterized by $R_g^* \Omega = \Delta_g \Omega$ for any
regular left Haar measure $\Omega$. -/
def rightModularFactor (g : G) : ℝ := ((Measure.modularCharacter g : ℝ≥0) : ℝ)⁻¹
/-- Definitional unfolding of `MeasureTheory.rightModularFactor`. -/
theorem rightModularFactor_def (g : G) :
    rightModularFactor g = ((Measure.modularCharacter g : ℝ≥0) : ℝ)⁻¹ := by rw [rightModularFactor]
@[simp, grind =]
theorem rightModularFactor_one : rightModularFactor (1 : G) = 1 := by simp [rightModularFactor_def]
@[simp, grind =]
theorem rightModularFactor_mul (g h : G) :
    rightModularFactor (g * h) = rightModularFactor g * rightModularFactor h := by
  simp only [rightModularFactor_def, map_mul, NNReal.coe_mul, mul_inv]
@[simp, grind =]
theorem rightModularFactor_inv (g : G) :
    rightModularFactor g⁻¹ = (rightModularFactor g)⁻¹ := by
  simp only [rightModularFactor_def, map_inv, NNReal.coe_inv, inv_inv]
theorem rightModularFactor_pos (g : G) : 0 < rightModularFactor g :=
  inv_pos.mpr (NNReal.coe_pos.mpr (Measure.modularCharacterFun_pos g))
theorem rightModularFactor_ne_zero (g : G) : rightModularFactor g ≠ 0 :=
  (rightModularFactor_pos g).ne'
@[fun_prop]
theorem continuous_rightModularFactor : Continuous (rightModularFactor : G → ℝ) :=
  (NNReal.continuous_coe.comp continuous_modularCharacter).inv₀ fun g ↦
    NNReal.coe_ne_zero.mpr (Measure.modularCharacterFun_pos g).ne'
end RightModularFactor

section ModularCharacterDet

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

private lemma eq_of_continuousOn_setLIntegral_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure E} [ν.IsAddHaarMeasure] {U : Set E} (hU : IsOpen U) {y₀ : E} (hy₀ : y₀ ∈ U)
    {f₁ f₂ : E → ℝ} (hf₁ : ContinuousOn f₁ U) (hf₂ : ContinuousOn f₂ U)
    (hf₁_nn : ∀ y ∈ U, 0 ≤ f₁ y) (hf₂_nn : ∀ y ∈ U, 0 ≤ f₂ y)
    (hint : ∀ W : Set E, IsOpen W → W ⊆ U →
      ∫⁻ y in W, ENNReal.ofReal (f₁ y) ∂ν = ∫⁻ y in W, ENNReal.ofReal (f₂ y) ∂ν) :
    f₁ y₀ = f₂ y₀ := by
  have hlt_absurd : ∀ {g₁ g₂ : E → ℝ}, ContinuousOn g₁ U → ContinuousOn g₂ U →
      (∀ y ∈ U, 0 ≤ g₁ y) → (∀ y ∈ U, 0 ≤ g₂ y) →
      (∀ W : Set E, IsOpen W → W ⊆ U →
        ∫⁻ y in W, ENNReal.ofReal (g₁ y) ∂ν = ∫⁻ y in W, ENNReal.ofReal (g₂ y) ∂ν) →
      g₁ y₀ < g₂ y₀ → False := by
    intro g₁ g₂ hg₁ hg₂ hg₁_nn hg₂_nn h_eq hlt
    let m₁ := (2 * g₁ y₀ + g₂ y₀) / 3; let m₂ := (g₁ y₀ + 2 * g₂ y₀) / 3
    have hm1 : m₁ = (2 * g₁ y₀ + g₂ y₀) / 3 := rfl; have hm2 : m₂ = (g₁ y₀ + 2 * g₂ y₀) / 3 := rfl
    have hm12 : m₁ < m₂ := by linarith [hm1, hm2]
    have hm1_nn : 0 ≤ m₁ := by linarith [hg₁_nn y₀ hy₀, hg₂_nn y₀ hy₀, hm1]
    have h1 : ∀ᶠ y in 𝓝 y₀, g₁ y < m₁ := (hg₁.continuousAt (hU.mem_nhds hy₀)).eventually_lt
      continuousAt_const (by linarith [hm1])
    have h2 : ∀ᶠ y in 𝓝 y₀, m₂ < g₂ y := continuousAt_const.eventually_lt
      (hg₂.continuousAt (hU.mem_nhds hy₀)) (by linarith [hm2])
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (hU.mem_nhds hy₀) (inter_mem h1 h2))
    have hB_pos : 0 < ν (Metric.ball y₀ r) :=
      Metric.isOpen_ball.measure_pos ν ⟨y₀, Metric.mem_ball_self hr⟩
    have hB_lt : ν (Metric.ball y₀ r) < ⊤ := (measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall y₀ r).measure_lt_top
    have hle1 : ∫⁻ y in Metric.ball y₀ r, ENNReal.ofReal (g₁ y) ∂ν ≤
        ENNReal.ofReal m₁ * ν (Metric.ball y₀ r) := by
      rw [← setLIntegral_const]
      exact setLIntegral_mono' Metric.isOpen_ball.measurableSet fun y hy ↦
        ENNReal.ofReal_le_ofReal (hball hy).2.1.le
    have hle2 : ENNReal.ofReal m₂ * ν (Metric.ball y₀ r) ≤
        ∫⁻ y in Metric.ball y₀ r, ENNReal.ofReal (g₂ y) ∂ν := by
      rw [← setLIntegral_const]
      exact setLIntegral_mono' Metric.isOpen_ball.measurableSet fun y hy ↦
        ENNReal.ofReal_le_ofReal (hball hy).2.2.le
    rw [h_eq (Metric.ball y₀ r) Metric.isOpen_ball fun y hy ↦ (hball hy).1] at hle1
    exact absurd (hle1.trans' hle2) (ENNReal.mul_lt_mul_left hB_pos.ne' hB_lt.ne
      ((ENNReal.ofReal_lt_ofReal_iff (hm1_nn.trans_lt hm12)).2 hm12)).not_ge
  rcases lt_trichotomy (f₁ y₀) (f₂ y₀) with hlt | heq | hgt
  · exact False.elim (hlt_absurd hf₁ hf₂ hf₁_nn hf₂_nn hint hlt)
  · exact heq
  · exact False.elim (hlt_absurd hf₂ hf₁ hf₂_nn hf₁_nn (fun W hW hWU ↦ (hint W hW hWU).symm) hgt)

private lemma modularCharacter_eq_abs_det_tangentAd_of_lindelof
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [LindelofSpace G] (g : G) :
    (Measure.modularCharacter g : ℝ) =
      |LinearMap.det (Lie.tangentAd (I := I) g).toLinearMap| := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : MeasurableSpace G := borel G; let _ : BorelSpace G := ⟨rfl⟩
  let _ : MeasurableSpace E := borel E; let _ : BorelSpace E := ⟨rfl⟩
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm
  let b₀ : TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ :=
    ((innerSL ℝ).bilinearComp L.toContinuousLinearMap L.toContinuousLinearMap : E →L[ℝ] E →L[ℝ] ℝ)
  have hb₀_symm : ∀ v w : TangentSpace I (1 : G), b₀ v w = b₀ w v := fun v w ↦ by
    change inner ℝ (L v) (L w) = inner ℝ (L w) (L v); exact (real_inner_comm (L v) (L w)).symm
  have hb₀_pos : ∀ v : TangentSpace I (1 : G), v ≠ 0 → 0 < b₀ v v := fun v hv ↦ by
    have hLv : L v ≠ 0 := fun h ↦ hv (L.injective (h.trans (map_zero L).symm))
    change 0 < inner ℝ (L v) (L v); exact real_inner_self_pos.mpr hLv
  let m₀ := leftInvariantMetric (I := I) (G := G) (m := ∞) (n := ∞) (by simp) b₀ hb₀_symm hb₀_pos
  let _ : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨m₀.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle m₀
  let _ : IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle m₀.toContinuousRiemannianMetric
  have hL : ∀ (x : G) (a c : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a x) (mulInvariantVectorField c x) = inner ℝ a c :=
    inner_mulInvariantVectorField_leftInvariantMetric (by simp) b₀ hb₀_symm hb₀_pos
  let μ := riemannianVolume I G
  have _ : μ.IsHaarMeasure := isHaarMeasure_riemannianVolume hL
  have _ : μ.Regular := regular_riemannianVolume
  let Cg := Lie.conjDiffeomorph (I := I) (n := ∞) g
  have hCg_inj : ∀ x : G, Function.Injective (mfderiv I I Cg x) := fun x v₁ v₂ hv ↦ by
    have h1 := mfderiv_comp_of_eq (Cg.symm.contMDiff.mdifferentiable (by simp) (Cg x))
      (Cg.contMDiff.mdifferentiable (by simp) x) rfl
    rw [show Cg.symm ∘ Cg = id from funext fun _ ↦ Cg.symm_apply_apply _, mfderiv_id] at h1
    simpa [ContinuousLinearMap.comp_apply] using (congrArg (fun T : _ →L[ℝ] _ ↦ T v₁) h1).trans
      ((congrArg (mfderiv I I Cg.symm (Cg x)) hv).trans
        (congrArg (fun T : _ →L[ℝ] _ ↦ T v₂) h1).symm)
  let mPull := m₀.pullback Cg Cg.contMDiff hCg_inj
  let Φ : WithMetric mPull ≃ₜ G := (WithMetric.homeomorph mPull).trans Cg.toHomeomorph
  have hΦ_eq : (Φ : WithMetric mPull → G) = Cg ∘ WithMetric.ofWithMetric :=
    funext fun x ↦ by simp [Φ, WithMetric.coe_homeomorph]
  have hΦ_inner : ∀ (x : WithMetric mPull) (v w : TangentSpace I x),
      inner ℝ (mfderiv I I Φ x v) (mfderiv I I Φ x w) = inner ℝ v w := fun x v w ↦ by
    rw [hΦ_eq, mfderiv_comp x (Cg.contMDiff.mdifferentiable (by simp) x.ofWithMetric)
      (WithMetric.hasMFDerivAt_ofWithMetric x).mdifferentiableAt]
    exact (ContMDiffRiemannianMetric.pullback_inner m₀ Cg Cg.contMDiff hCg_inj x.ofWithMetric
      _ _).symm.trans (WithMetric.inner_def x v w).symm
  have hmap_ofWithMetric : Measure.map WithMetric.ofWithMetric
      (riemannianVolume I (WithMetric mPull)) = Measure.modularCharacter g • μ := by
    have hmp := (Φ.measurePreserving_riemannianVolume hΦ_inner).map_eq
    have h1 : Measure.map Cg.symm μ =
        Measure.map WithMetric.ofWithMetric (riemannianVolume I (WithMetric mPull)) := by
      dsimp only [μ]
      rw [← hmp, Measure.map_map Cg.symm.continuous.measurable Φ.continuous.measurable,
        show Cg.symm ∘ Φ = WithMetric.ofWithMetric from funext fun x ↦ by
          simp [Φ, WithMetric.coe_homeomorph]]
    rw [← h1, show (Cg.symm : G → G) = (· * g) ∘ (g⁻¹ * ·) from funext fun _ ↦ by
      simp [Cg, mul_assoc], ← Measure.map_map (continuous_mul_const g).measurable
      (continuous_const_mul g⁻¹).measurable, map_mul_left_eq_self,
      Measure.map_right_mul_eq_modularCharacter_smul_of_regular]
  let w1 : WithMetric mPull := WithMetric.toWithMetric mPull 1
  let ρ₁ : ℝ := chartVolumeDensity (I := I) w1 w1
  let ρ₀ : ℝ := chartVolumeDensity (I := I) (1 : G) (1 : G)
  have hρ₀_pos : 0 < ρ₀ :=
    chartVolumeDensity_pos (1 : G) (FiberBundle.mem_baseSet_trivializationAt' (1 : G))
  have hint1 : I.IsInteriorPoint (1 : G) :=
    ContMDiffMul.isInteriorPoint (n := 1) one_ne_zero (1 : G)
  have hrng : Set.range I ∈ 𝓝 (extChartAt I (1 : G) 1) := range_mem_nhds_isInteriorPoint hint1
  have hw1_ext : extChartAt I w1 w1 = extChartAt I (1 : G) (1 : G) :=
    WithMetric.extChartAt_apply w1 w1
  have hw1_tgt : (extChartAt I w1).target = (extChartAt I (1 : G)).target := by
    simp only [extChartAt, OpenPartialHomeomorph.extend_target, WithMetric.chartAt_eq,
      Homeomorph.transOpenPartialHomeomorph_target]; rfl
  have hdens_det : ρ₁ = |LinearMap.det (Lie.tangentAd (I := I) g).toLinearMap| * ρ₀ := by
    have hcv := chartVolumeDensity_eq_abs_det_mul_of_inner_mfderiv (Φ := Φ) (α := w1) (x := w1)
      (β := (1 : G)) (mem_chart_source H w1)
      (by simp [Φ, Cg, w1, WithMetric.coe_homeomorph]) (hΦ_inner w1)
    have hΦw1 : Φ w1 = 1 := by simp [Φ, Cg, w1, WithMetric.coe_homeomorph]
    have hdet_eq :
        (mfderiv I 𝓘(ℝ, E) (extChartAt I (1 : G)) (Φ w1) ∘L mfderiv I I Φ w1 ∘L
          mfderivWithin 𝓘(ℝ, E) I (extChartAt I w1).symm (Set.range I)
            (extChartAt I w1 w1) : E →L[ℝ] E).det =
          LinearMap.det (Lie.tangentAd (I := I) g).toLinearMap := by
      let A : TangentSpace I (1 : G) →L[ℝ] E := mfderiv I 𝓘(ℝ, E) (extChartAt I (1 : G)) 1
      let B : E →L[ℝ] TangentSpace I (1 : G) :=
        mfderiv 𝓘(ℝ, E) I (extChartAt I (1 : G)).symm (extChartAt I (1 : G) 1)
      have hd2 : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I (1 : G)).symm (extChartAt I (1 : G) 1) :=
        (mdifferentiableWithinAt_extChartAt_symm (I := I)
          (mem_extChartAt_target (1 : G))).mdifferentiableAt hrng
      have hAB : A.toLinearMap.comp B.toLinearMap = LinearMap.id := by
        ext v
        have hcomp : extChartAt I (1 : G) ∘ (extChartAt I (1 : G)).symm =ᶠ[
            𝓝 (extChartAt I (1 : G) 1)] id := eventually_of_mem (mem_interior_iff_mem_nhds.mp
          ((ModelWithCorners.isInteriorPoint_iff (I := I)).1 hint1)) fun y hy ↦
            (extChartAt I (1 : G)).right_inv hy
        have hlinv : (extChartAt I (1 : G)).symm (extChartAt I (1 : G) 1) = 1 :=
          (extChartAt I (1 : G)).left_inv (mem_extChartAt_source (I := I) (1 : G))
        have hid : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt I (1 : G) ∘ (extChartAt I (1 : G)).symm)
            (extChartAt I (1 : G) 1) = ContinuousLinearMap.id ℝ E := by
          rw [hcomp.mfderiv_eq, mfderiv_id (I := 𝓘(ℝ, E))]; rfl
        rw [mfderiv_comp_of_eq (mdifferentiableAt_extChartAt (I := I)
          (mem_chart_source H (1 : G))) hd2 hlinv] at hid
        have h0 : mfderiv I 𝓘(ℝ, E) (extChartAt I (1 : G))
            ((extChartAt I (1 : G)).symm (extChartAt I (1 : G) 1)) (B v) = v :=
          congrArg (fun T : E →L[ℝ] E ↦ T v) hid
        have h1 : ∀ z : TangentSpace I ((extChartAt I (1 : G)).symm (extChartAt I (1 : G) 1)),
            mfderiv I 𝓘(ℝ, E) (extChartAt I (1 : G))
              ((extChartAt I (1 : G)).symm (extChartAt I (1 : G) 1)) z = A (z : E) := by
          intro z; revert z; rw [hlinv]; intro z; rfl
        change A (B v) = v; rw [← h1 (B v)]; exact h0
      have hmid_val (v : E) :
          (mfderiv I 𝓘(ℝ, E) (extChartAt I (1 : G)) (Φ w1) ∘L mfderiv I I Φ w1 ∘L
            mfderivWithin 𝓘(ℝ, E) I (extChartAt I w1).symm (Set.range I)
              (extChartAt I w1 w1)) v = A (Lie.tangentAd (I := I) g (B v)) := by
        let u : TangentSpace I w1 := mfderivWithin 𝓘(ℝ, E) I (extChartAt I w1).symm (Set.range I)
          (extChartAt I w1 w1) v
        have hBu : (u : TangentSpace I (1 : G)) = B v := by
          change (mfderivWithin 𝓘(ℝ, E) I (extChartAt I w1).symm (Set.range I)
            (extChartAt I w1 w1) v : E) = B v
          rw [hw1_ext, mfderivWithin_of_mem_nhds hrng, show (extChartAt I w1).symm =
            WithMetric.toWithMetric mPull ∘ (extChartAt I (1 : G)).symm from
              funext (WithMetric.extChartAt_symm_apply w1)]
          have hc0 := DFunLike.congr_fun (mfderiv_comp (I := 𝓘(ℝ, E)) (I' := I) (I'' := I)
            (extChartAt I (1 : G) 1)
            (WithMetric.hasMFDerivAt_toWithMetric (g := mPull) _).mdifferentiableAt hd2) v
          change _ = mfderiv I I (WithMetric.toWithMetric mPull)
            ((extChartAt I (1 : G)).symm (extChartAt I (1 : G) 1)) (B v) at hc0
          exact hc0.trans (WithMetric.mfderiv_toWithMetric_apply
            ((extChartAt I (1 : G)).symm (extChartAt I (1 : G) 1)) (B v))
        have hΦ_u : (mfderiv I I Φ w1 u : E) = mfderiv I I Cg 1 (u : TangentSpace I (1 : G)) := by
          have hc := DFunLike.congr_fun (mfderiv_comp (I := I) (I' := I) (I'' := I) w1
            (Cg.contMDiff.mdifferentiable (by simp) w1.ofWithMetric)
            (WithMetric.hasMFDerivAt_ofWithMetric w1).mdifferentiableAt) u
          rw [hΦ_eq, hc, ContinuousLinearMap.comp_apply, WithMetric.mfderiv_ofWithMetric_apply]
        have hA_y (a b : E) (hab : a = b) :
            mfderiv I 𝓘(ℝ, E) (extChartAt I (1 : G)) (Φ w1) a = A b := by
          rw [hΦw1]; exact congrArg A hab
        have hCg_u : (mfderiv I I Cg 1 (u : TangentSpace I (1 : G)) : E) =
            Lie.tangentAd (I := I) g (B v) := by
          have hCg_coe : (Cg : G → G) = ⇑(Lie.conjDiffeomorph (I := I) (n := 1) g) :=
            funext fun x ↦ by simp [Cg]
          rw [hBu, hCg_coe]
          exact (Lie.adjointContinuousLinearMap_apply g (B v)).symm.trans
            (Lie.tangentAd_apply (I := I) g (B v)).symm
        exact hA_y _ _ (hΦ_u.trans hCg_u)
      have hmid_lin : (mfderiv I 𝓘(ℝ, E) (extChartAt I (1 : G)) (Φ w1) ∘L mfderiv I I Φ w1 ∘L
          mfderivWithin 𝓘(ℝ, E) I (extChartAt I w1).symm (Set.range I)
            (extChartAt I w1 w1)).toLinearMap =
          A.toLinearMap.comp ((Lie.tangentAd (I := I) g).toLinearMap.comp B.toLinearMap) :=
        LinearMap.ext hmid_val
      let A' : E →ₗ[ℝ] E := A.toLinearMap; let B' : E →ₗ[ℝ] E := B.toLinearMap
      let T' : E →ₗ[ℝ] E := (Lie.tangentAd (I := I) g).toLinearMap
      have hAB' : A'.comp B' = LinearMap.id := hAB
      rw [ContinuousLinearMap.det]; refine (congrArg LinearMap.det hmid_lin).trans ?_
      change LinearMap.det (A'.comp (T'.comp B')) = LinearMap.det T'
      have hBA : A'.det * B'.det = 1 := by rw [← LinearMap.det_comp, hAB', LinearMap.det_id]
      rw [LinearMap.det_comp, LinearMap.det_comp]; linear_combination T'.det * hBA
    simpa only [ρ₁, ρ₀, hΦw1, hdet_eq] using hcv
  have hdens_mod : ρ₁ = (Measure.modularCharacter g : ℝ) * ρ₀ := by
    let e1 := extChartAt I (1 : G)
    let f1 : E → ℝ := fun y ↦
      chartVolumeDensity (I := I) w1 (WithMetric.toWithMetric mPull (e1.symm y))
    let f2 : E → ℝ := fun y ↦
      (Measure.modularCharacter g : ℝ) * chartVolumeDensity (I := I) (1 : G) (e1.symm y)
    have : IsManifold I ((0 : ℕ∞ω) + 1) (WithMetric mPull) := IsManifold.of_le (n := ∞) (by simp)
    have : IsManifold I ((0 : ℕ∞ω) + 1) G := IsManifold.of_le (n := ∞) (by simp)
    have hf1_cont : ContinuousOn f1 (interior e1.target) :=
      (contMDiffOn_chartVolumeDensity (I := I) (n := 0) w1).continuousOn.comp
        (WithMetric.continuous_toWithMetric.continuousOn.comp
          ((continuousOn_extChartAt_symm (1 : G)).mono interior_subset) (mapsTo_univ _ _))
        fun y hy ↦ by
          rw [← WithMetric.extChartAt_symm_apply w1]
          simpa only [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)] using
            (extChartAt I w1).map_target (hw1_tgt ▸ interior_subset hy)
    have hf2_cont : ContinuousOn f2 (interior e1.target) := continuousOn_const.mul
      ((contMDiffOn_chartVolumeDensity (I := I) (n := 0) (1 : G)).continuousOn.comp
        ((continuousOn_extChartAt_symm (1 : G)).mono interior_subset) fun y hy ↦ by
          simpa only [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)] using
            e1.map_target (interior_subset hy))
    have hint_eq : ∀ W : Set E, IsOpen W → W ⊆ interior e1.target →
        ∫⁻ y in W, ENNReal.ofReal (f1 y) ∂(Module.finBasis ℝ E).addHaar =
          ∫⁻ y in W, ENNReal.ofReal (f2 y) ∂(Module.finBasis ℝ E).addHaar := fun W hW hWU ↦ by
      have hWt := hWU.trans interior_subset; let V : Set G := e1.source ∩ e1 ⁻¹' W
      have hV_eq : WithMetric.ofWithMetric ⁻¹' V =
          (extChartAt I w1).source ∩ (extChartAt I w1) ⁻¹' W := by
        ext x; simp only [V, e1, Set.mem_preimage, Set.mem_inter_iff, extChartAt_source,
          WithMetric.mem_chartAt_source_iff, WithMetric.extChartAt_apply]; rfl
      have hLHS : riemannianVolume I (WithMetric mPull) (WithMetric.ofWithMetric ⁻¹' V) =
          ∫⁻ y in W, ENNReal.ofReal (f1 y) ∂(Module.finBasis ℝ E).addHaar := by
        rw [hV_eq]
        have hvol := setLIntegral_riemannianVolume_inter_preimage (I := I) (M := WithMetric mPull)
          w1 hW (hw1_tgt ▸ hWt) (fun _ ↦ 1)
        rw [setLIntegral_one] at hvol
        simpa only [WithMetric.extChartAt_symm_apply, mul_one] using hvol
      have hRHS : (Measure.modularCharacter g • μ) V =
          ∫⁻ y in W, ENNReal.ofReal (f2 y) ∂(Module.finBasis ℝ E).addHaar := by
        dsimp only [μ, V, e1]
        have hvol := setLIntegral_riemannianVolume_inter_preimage (I := I) (M := G) (1 : G) hW hWt
          (fun _ ↦ 1)
        rw [setLIntegral_one] at hvol; rw [smul_apply, Measure.nnreal_smul_coe_apply, hvol]
        simp only [mul_one, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
        refine setLIntegral_congr_fun hW.measurableSet fun y _ ↦ ?_
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
      have hmeas_V := congrArg (· V) hmap_ofWithMetric
      rwa [Measure.map_apply WithMetric.continuous_ofWithMetric.measurable
        (isOpen_extChartAt_preimage' (1 : G) hW).measurableSet, hLHS, hRHS] at hmeas_V
    simpa only [f1, f2, ρ₁, ρ₀, w1, e1, (extChartAt I (1 : G)).left_inv (mem_extChartAt_source _)]
      using eq_of_continuousOn_setLIntegral_eq isOpen_interior
        ((ModelWithCorners.isInteriorPoint_iff (I := I)).1 hint1) hf1_cont hf2_cont
        (fun _ _ ↦ chartVolumeDensity_nonneg _ _)
        (fun _ _ ↦ mul_nonneg (NNReal.coe_nonneg _) (chartVolumeDensity_nonneg _ _)) hint_eq
  rw [hdens_mod] at hdens_det; exact mul_right_cancel₀ hρ₀_pos.ne' hdens_det

/-- **Modular character equals the absolute adjoint determinant**: for every element $g$ of a
finite-dimensional smooth real Lie group $G$,
$\mathrm{modularCharacter}(g) = |\det(\mathrm{Ad}_g)|$. -/
theorem modularCharacter_eq_abs_det_tangentAd
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (g : G) :
    (Measure.modularCharacter g : ℝ) = |LinearMap.det (Lie.tangentAd (I := I) g).toLinearMap| := by
  classical
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨K₀, hK₀_comp, _⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨K, hKg, hK_sigma⟩ :=
    (hK₀_comp.union isCompact_singleton).isSigmaCompact.exists_openSubgroup
  have hgK : g ∈ K := hKg (Or.inr (mem_singleton g))
  let U : Opens G := ⟨K, K.isOpen⟩; let _ : Group ↥U := inferInstanceAs (Group K)
  let _ : IsTopologicalGroup ↥U := OpenSubgroup.instIsTopologicalGroup K
  let _ : LocallyCompactSpace ↥U := OpenSubgroup.instLocallyCompactSpace K
  let _ : SigmaCompactSpace ↥U := isSigmaCompact_iff_sigmaCompactSpace.1 hK_sigma
  let _ : ContMDiffMul I ∞ ↥U := ⟨(ContMDiff.subtypeVal_comp_iff U _).mp
    ((contMDiff_subtype_val.comp contMDiff_fst).mul (contMDiff_subtype_val.comp contMDiff_snd))⟩
  let _ : LieGroup I ∞ ↥U := ⟨(ContMDiff.subtypeVal_comp_iff U _).mp contMDiff_subtype_val.inv⟩
  let gK : ↥U := ⟨g, hgK⟩
  rw [← OpenSubgroup.modularCharacter_eq K gK,
    modularCharacter_eq_abs_det_tangentAd_of_lindelof (I := I) (G := ↥U) gK]
  congr 1
  let ι : ↥U →* G := K.toSubgroup.subtype
  let r : G → ↥U := fun y ↦ if hy : y ∈ K then ⟨y, hy⟩ else 1
  have hr_comp : Subtype.val ∘ r =ᶠ[𝓝 (1 : G)] id :=
    eventually_of_mem (K.isOpen.mem_nhds K.one_mem) fun y hy ↦ by
      simp only [Function.comp_apply, r, id_eq]
      split_ifs with h
      · rfl
      · exact absurd hy h
  have hι_md : MDifferentiableAt I I ι 1 :=
    (contMDiff_subtype_val (U := U) (n := 1)).mdifferentiable one_ne_zero 1
  have hr_md : MDifferentiableAt I I r 1 := ((ContMDiffAt.subtypeVal_comp_iff U r 1).mp
    ((contMDiffAt_id (I := I) (x := (1 : G))).congr_of_eventuallyEq hr_comp)).mdifferentiableAt
    (by simp)
  let dι : GroupLieAlgebra I ↥U →L[ℝ] GroupLieAlgebra I G := ι.groupLieAlgebraMap I I
  let dr : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I ↥U := mfderiv I I r 1
  have hleft (ξ : GroupLieAlgebra I ↥U) : dr (dι ξ) = ξ := by
    have hcomp_id : r ∘ ι = id := funext fun x ↦ Subtype.ext (by
      simp only [Function.comp_apply, r, ι]
      split_ifs with h
      · rfl
      · exact absurd x.2 h)
    have hmf := mfderiv_comp_apply_of_eq 1 hr_md hι_md rfl ξ
    rw [hcomp_id, mfderiv_id, ContinuousLinearMap.id_apply] at hmf
    change dr (ι.groupLieAlgebraMap I I ξ) = ξ; rw [MonoidHom.groupLieAlgebraMap_apply]
    exact hmf.symm
  have hinj : Function.Injective (dι.toLinearMap : E →ₗ[ℝ] E) := fun ξ₁ ξ₂ h ↦
    (hleft ξ₁).symm.trans ((congrArg dr h).trans (hleft ξ₂))
  let e : GroupLieAlgebra I ↥U ≃ₗ[ℝ] GroupLieAlgebra I G :=
    LinearEquiv.ofBijective dι.toLinearMap ⟨hinj, LinearMap.surjective_of_injective hinj⟩
  have hconj : (Lie.tangentAd (I := I) (G := ↥U) gK).toLinearMap =
      e.symm.conj (Lie.tangentAd (I := I) (G := G) g).toLinearMap := by
    ext ξ; apply e.injective
    have hnat := ι.groupLieAlgebraMap_adjointContinuousLinearMap (I := I) (J := I) gK ξ
    change dι (Lie.tangentAd (I := I) (G := ↥U) gK ξ) =
      e (e.symm.conj (Lie.tangentAd (I := I) (G := G) g).toLinearMap ξ)
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_symm]; rw [e.apply_symm_apply]
    change dι (Lie.tangentAd (I := I) (G := ↥U) gK ξ) = Lie.tangentAd (I := I) (G := G) g (e ξ)
    rw [Lie.tangentAd_apply, Lie.tangentAd_apply]; exact hnat
  rw [hconj]; exact LinearMap.det_conj _ e.symm

/-- The right modular factor $\Delta_g$ equals $|\det(\mathrm{Ad}_g)|^{-1}$. -/
theorem rightModularFactor_eq_abs_det_tangentAd_inv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (g : G) :
    rightModularFactor g = |LinearMap.det (Lie.tangentAd (I := I) g).toLinearMap|⁻¹ := by
  rw [rightModularFactor_def, modularCharacter_eq_abs_det_tangentAd (I := I) g]

/-- Smoothness of the right modular factor $\Delta : G \to \mathbb{R}$ on any finite-dimensional
smooth Lie group. -/
theorem contMDiff_rightModularFactor
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] :
    ContMDiff I 𝓘(ℝ) ∞ (rightModularFactor : G → ℝ) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let D : G → ℝ := fun g ↦ LinearMap.det (Lie.tangentAd (I := I) g).toLinearMap
  have hD_sm : ContMDiff I 𝓘(ℝ) ∞ D := by
    have hfun : D = (fun L : E →L[ℝ] E ↦ LinearMap.det (L : E →ₗ[ℝ] E)) ∘
        (fun g : G ↦ show E →L[ℝ] E from Lie.adjointContinuousLinearMap (I := I) g) := by
      funext g; change LinearMap.det (Lie.tangentAd (I := I) g).toLinearMap = _
      congr 1; ext v; exact Lie.tangentAd_apply (I := I) g v
    rw [hfun]; exact (ContinuousLinearMap.contDiff_det (𝕜 := ℝ) (E := E) (r := ∞)).contMDiff.comp
      (Lie.contMDiff_adjointContinuousLinearMap (I := I) (G := G))
  have hD_ne (g : G) : D g ≠ 0 := ((Lie.tangentAd (I := I) g).toLinearEquiv.isUnit_det').ne_zero
  rw [show (rightModularFactor : G → ℝ) = fun g ↦ |D g|⁻¹ from
    funext fun g ↦ rightModularFactor_eq_abs_det_tangentAd_inv (I := I) g]
  intro g₀; rcases (hD_ne g₀).lt_or_gt with hneg | hpos
  · exact ((hD_sm g₀).neg.inv₀ (neg_ne_zero.mpr (hD_ne g₀))).congr_of_eventuallyEq
      (eventually_of_mem (hD_sm.continuous.continuousAt.eventually_lt continuousAt_const hneg)
        fun g hg ↦ by dsimp only; rw [abs_of_neg hg])
  · exact ((hD_sm g₀).inv₀ (hD_ne g₀)).congr_of_eventuallyEq
      (eventually_of_mem (continuousAt_const.eventually_lt hD_sm.continuous.continuousAt hpos)
        fun g hg ↦ by dsimp only; rw [abs_of_pos hg])

private lemma hasDerivAt_finsetProd {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) (t₀ : ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t₀) :
    HasDerivAt (fun t ↦ ∏ i ∈ s, f i t) (∑ k ∈ s, f' k * ∏ j ∈ s.erase k, f j t₀) t₀ := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t₀ (1 : ℝ)
  | insert a s ha ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hf
    have hp := hf.1.mul (ih hf.2)
    rw [show (fun t ↦ ∏ i ∈ insert a s, f i t) = fun t ↦ f a t * ∏ i ∈ s, f i t from
      funext fun t ↦ Finset.prod_insert ha]
    refine hp.congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hka : k ≠ a := fun h ↦ ha (h ▸ hk)
    rw [Finset.erase_insert_of_ne hka.symm, Finset.prod_insert
      (fun h ↦ ha (Finset.mem_of_mem_erase h))]; ring

/-- **Logarithmic derivative of the right modular factor**: for every left-invariant vector field
$X_a$ ($a \in T_1 G$) and every $g \in G$,
$X_a(\log \Delta)(g) = -\mathrm{tr}(\mathrm{ad}_a)$. -/
theorem mvfderiv_log_rightModularFactor_mulInvariantVectorField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (g : G) (a : TangentSpace I (1 : G)) :
    mvfderiv I (fun x ↦ Real.log (rightModularFactor x)) g (mulInvariantVectorField a g) =
      -LieAlgebra.traceAd ℝ (TangentSpace I (1 : G)) a := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let f : G → ℝ := fun x ↦ Real.log (rightModularFactor x)
  have hf_sm : ContMDiff I 𝓘(ℝ) ∞ f := fun x ↦
    ((Real.contDiffOn_log.contDiffAt (isOpen_compl_singleton.mem_nhds
      (rightModularFactor_ne_zero x))).contMDiffAt).comp x (contMDiff_rightModularFactor (I := I) x)
  have hf_one : mvfderiv I f 1 a = -LieAlgebra.traceAd ℝ (TangentSpace I (1 : G)) a := by
    let γ : ℝ → G := fun t ↦ mulInvariantExp (I := I) (G := G) (t • a)
    have hγ_chain : HasDerivAt (fun t : ℝ ↦ f (γ t)) (mvfderiv I f 1 a) 0 := by
      have hmf := (hf_sm.mdifferentiable (by simp) 1).hasMFDerivAt
      convert hmf.hasDerivAt_comp_mulInvariantExp_smul_zero a using 1
      exact (mvfderiv_apply_eq_mfderiv_apply f 1 a).symm
    let b0 := Module.finBasis ℝ E
    let b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (GroupLieAlgebra I G) :=
      b0.map (tangentSpaceCastModel I (1 : G)).symm.toLinearEquiv
    let M : ℝ → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ := fun t ↦
      Matrix.of fun i j ↦ b0.repr (tangentSpaceCastModel I (1 : G)
        (Lie.tangentAd (I := I) (γ t) (b j))) i
    have hM_entry (i j : Fin (Module.finrank ℝ E)) :
        HasDerivAt (fun t ↦ M t i j) (b0.repr (tangentSpaceCastModel I (1 : G)
          (LieAlgebra.ad ℝ (GroupLieAlgebra I G) a (b j))) i) 0 :=
      (LinearMap.toContinuousLinearMap (b0.coord i)).hasFDerivAt.comp_hasDerivAt 0
        (Lie.hasDerivAt_tangentAd_mulInvariantExp_smul_apply_zero (I := I) (G := G) a (b j))
    have hM0 (i j : Fin (Module.finrank ℝ E)) : M 0 i j = if i = j then 1 else 0 := by
      simp only [M, Matrix.of_apply, γ, zero_smul, mulInvariantExp_zero, Lie.tangentAd_one,
        LieEquiv.refl_apply, b, Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
        ContinuousLinearEquiv.apply_symm_apply, b0.repr_self, Finsupp.single_apply, eq_comm]
    have hprod_deriv (σ : Equiv.Perm (Fin (Module.finrank ℝ E))) :
        HasDerivAt (fun t ↦ ∏ i, M t (σ i) i) (if σ = 1 then
          ∑ k, b.repr (LieAlgebra.ad ℝ (GroupLieAlgebra I G) a (b k)) k else 0) 0 := by
      have hp := hasDerivAt_finsetProd Finset.univ (fun i t ↦ M t (σ i) i)
        (fun i ↦ b.repr (LieAlgebra.ad ℝ (GroupLieAlgebra I G) a (b i)) (σ i)) 0
        fun i _ ↦ hM_entry (σ i) i
      refine hp.congr_deriv ?_; split_ifs with hσ
      · subst hσ; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.prod_eq_one fun j _ ↦ by simp [hM0], mul_one]; rfl
      · refine Finset.sum_eq_zero fun k _ ↦ ?_
        obtain ⟨j, hj⟩ : ∃ j, σ j ≠ j := by
          by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
        by_cases hkj : k = j
        · subst hkj; rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)
            (by rw [hM0, ite_eq_right_iff]; intro h; exact (hj (σ.injective h)).elim), mul_zero]
        · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hkj, Finset.mem_univ _⟩)
            (by simp [hM0, hj]), mul_zero]
    have hdet_deriv : HasDerivAt (fun t ↦ (M t).det)
        (LieAlgebra.traceAd ℝ (TangentSpace I (1 : G)) a) 0 := by
      rw [show (fun t ↦ (M t).det) = fun t ↦ ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
          (Equiv.Perm.sign σ : ℝ) * ∏ i, M t (σ i) i from funext fun t ↦ by
            rw [Matrix.det_apply]; simp [Units.smul_def]]
      refine (HasDerivAt.fun_sum fun σ (_ : σ ∈ Finset.univ) ↦
        (hprod_deriv σ).const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)).congr_deriv ?_
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, LieAlgebra.traceAd_apply,
        LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, Matrix.diag_apply,
        LinearMap.toMatrix_apply, LieAlgebra.ad_apply]
    have hdet_eq (t : ℝ) :
        (M t).det = LinearMap.det (Lie.tangentAd (I := I) (γ t)).toLinearMap := by
      have hmat : M t = LinearMap.toMatrix b b (Lie.tangentAd (I := I) (γ t)).toLinearMap := by
        ext i j; rw [LinearMap.toMatrix_apply]; rfl
      rw [hmat, LinearMap.det_toMatrix]
    have hM0_det : (M 0).det = 1 := by rw [show M 0 = 1 from Matrix.ext hM0, Matrix.det_one]
    have hf_ev : (fun t ↦ f (γ t)) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ -Real.log (M t).det := by
      filter_upwards [continuousAt_const.eventually_lt hdet_deriv.continuousAt
        (by rw [hM0_det]; exact one_pos)] with t ht
      simp only [f, rightModularFactor_eq_abs_det_tangentAd_inv (I := I) (γ t), ← hdet_eq t,
        abs_of_pos ht, Real.log_inv]
    have hlog_deriv : HasDerivAt (fun t ↦ -Real.log (M t).det)
        (-LieAlgebra.traceAd ℝ (TangentSpace I (1 : G)) a) 0 := by
      convert (hdet_deriv.log (by rw [hM0_det]; exact one_ne_zero)).neg using 1; simp [hM0_det]
    exact hγ_chain.unique (hlog_deriv.congr_of_eventuallyEq hf_ev)
  have hcomp_fun : (f ∘ fun x : G ↦ g * x) = (fun _ ↦ f g) + f := funext fun x ↦ by
    simp only [Function.comp_apply, Pi.add_apply, f, rightModularFactor_mul,
      Real.log_mul (rightModularFactor_ne_zero g) (rightModularFactor_ne_zero x)]
  have hchain := mvfderiv_comp_apply_of_eq (f := (g * ·)) (g := f) 1
    (by simpa using hf_sm.mdifferentiable (by simp) g) mdifferentiableAt_mul_left (mul_one g) a
  rw [GroupLieAlgebra.mulInvariantVectorField_apply, ← hchain, hcomp_fun,
    mvfderiv_add mdifferentiableAt_const (hf_sm.mdifferentiable (by simp) 1)]
  simp only [mvfderiv_const, zero_add]; exact hf_one
section Unimodular
/-- On a connected (or preconnected) smooth finite-dimensional Lie group whose Lie algebra is
unimodular, the right modular factor is identically $1$. -/
theorem rightModularFactor_eq_one_of_isUnimodular
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [PreconnectedSpace G]
    [LieAlgebra.IsUnimodular ℝ (TangentSpace I (1 : G))] (g : G) : rightModularFactor g = 1 := by
  let f : G → ℝ := fun x ↦ Real.log (rightModularFactor x)
  have hf_sm : ContMDiff I 𝓘(ℝ) ∞ f := fun x ↦
    ((Real.contDiffOn_log.contDiffAt (isOpen_compl_singleton.mem_nhds
      (rightModularFactor_ne_zero x))).contMDiffAt).comp x (contMDiff_rightModularFactor (I := I) x)
  have hzero (x : G) : mfderiv I 𝓘(ℝ) f x = 0 := by
    ext v; obtain ⟨a, rfl⟩ := exists_mulInvariantVectorField_eq v
    have hval := mvfderiv_log_rightModularFactor_mulInvariantVectorField (I := I) x a
    rw [LieAlgebra.traceAd_eq_zero_of_isUnimodular, LinearMap.zero_apply, neg_zero] at hval
    rwa [← mvfderiv_apply_eq_mfderiv_apply]
  have heq := (hf_sm.mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero hzero g 1
  simp only [f, rightModularFactor_one, Real.log_one] at heq
  simpa only [Real.exp_log (rightModularFactor_pos g), Real.exp_zero] using congrArg Real.exp heq
/-- On a connected (or preconnected) smooth finite-dimensional Lie group, algebraic unimodularity of
the tangent Lie algebra is equivalent to $\Delta \equiv 1$. -/
theorem isUnimodular_iff_forall_rightModularFactor_eq_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [PreconnectedSpace G] :
    LieAlgebra.IsUnimodular ℝ (TangentSpace I (1 : G)) ↔ ∀ g : G, rightModularFactor g = 1 := by
  refine ⟨fun _ g ↦ rightModularFactor_eq_one_of_isUnimodular I g, fun h ↦ ?_⟩
  rw [LieAlgebra.isUnimodular_iff_traceAd_eq_zero]; ext a
  have hconst : (fun x : G ↦ Real.log (rightModularFactor x)) = 0 := funext fun x ↦ by simp [h x]
  have hval := mvfderiv_log_rightModularFactor_mulInvariantVectorField (I := I) (1 : G) a
  rw [hconst, mvfderiv_zero, zero_apply] at hval; exact neg_eq_zero.mp hval.symm
/-- On any compact smooth finite-dimensional Lie group (even disconnected), $\Delta \equiv 1$. -/
theorem rightModularFactor_eq_one_of_compactSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [CompactSpace G] (g : G) :
    rightModularFactor g = 1 := by
  have hsq : (Measure.modularCharacter g : ℝ) ^ 2 = 1 := by
    rw [modularCharacter_eq_abs_det_tangentAd (I := I) g, sq_abs]
    exact sq_det_tangentAd_eq_one (I := I) g
  have h1 : (Measure.modularCharacter g : ℝ) = 1 := by
    nlinarith [NNReal.coe_nonneg (Measure.modularCharacter g)]
  rw [rightModularFactor_def, h1, inv_one]
end Unimodular
end ModularCharacterDet
end MeasureTheory

namespace TauCeti.Manifold

/-- **Modular-factor divergence identity**: on a finite-dimensional smooth real Lie group equipped
with any $C^1$ left-invariant Riemannian metric, for every $a \in T_1 G$ and $g \in G$,
$X_a(\log \Delta)(g) = -\mathrm{tr}(\mathrm{ad}_a) = \mathrm{div}(X_a)(g)$. -/
theorem mvfderiv_log_rightModularFactor_eq_divergence_mulInvariantVectorField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    [RiemannianBundle (fun g : G ↦ TangentSpace I g)]
    [IsContMDiffRiemannianBundle I 1 E (fun g : G ↦ TangentSpace I g)]
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a g) (mulInvariantVectorField b g) = inner ℝ a b)
    (g : G) (a : TangentSpace I (1 : G)) :
    mvfderiv I (fun x ↦ Real.log (rightModularFactor x)) g (mulInvariantVectorField a g) =
      divergence I (mulInvariantVectorField a) g := by
  rw [mvfderiv_log_rightModularFactor_mulInvariantVectorField (I := I) g a,
    divergence_mulInvariantVectorField hL a g]
end TauCeti.Manifold

/-! ### 4. Non-Unimodular Affine Lie Group Witness -/

namespace TauCeti.SemidirectProdR
section AffineWitness

attribute [local instance] TauCeti.normedAlgebraRatOfReal
local instance instIsTopologicalGroup_affine :
    IsTopologicalGroup (SemidirectProdR (1 : ℝ →L[ℝ] ℝ)) :=
  topologicalGroup_of_lieGroup 𝓘(ℝ, ℝ × ℝ) ω
local instance instLocallyCompactSpace_affine :
    LocallyCompactSpace (SemidirectProdR (1 : ℝ →L[ℝ] ℝ)) :=
  Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, ℝ × ℝ)
private def affineLieBasis : Module.Basis (Unit ⊕ Unit) ℝ
    (GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) (SemidirectProdR (1 : ℝ →L[ℝ] ℝ))) :=
  ((Module.Basis.singleton Unit ℝ).prod (Module.Basis.singleton Unit ℝ)).map
    (ofProd (1 : ℝ →L[ℝ] ℝ)).toLinearEquiv
private lemma affineLieBasis_inl : affineLieBasis (Sum.inl ()) = horizLie (1 : ℝ →L[ℝ] ℝ) 1 := by
  simp [affineLieBasis, horizLie_def]
private lemma affineLieBasis_inr : affineLieBasis (Sum.inr ()) = reebLie (1 : ℝ →L[ℝ] ℝ) := by
  simp [affineLieBasis, reebLie_def]

/-- Evaluating the exponential one-parameter group of `1 : ℝ →L[ℝ] ℝ` at time `t` scales by
`Real.exp t`. -/
theorem expOp_one_apply (t w : ℝ) : expOp (1 : ℝ →L[ℝ] ℝ) t w = Real.exp t * w := by
  let φ : ℝ → ℝ := fun s ↦ Real.exp (-s) * expOp (1 : ℝ →L[ℝ] ℝ) s w
  have hφ (s : ℝ) : HasDerivAt φ 0 s :=
    (((by convert (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s) using 1 <;>
        [funext u; ring]; rfl : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-s)) s)).mul
      (by simpa using hasDerivAt_expOp_apply (1 : ℝ →L[ℝ] ℝ) w s :
        HasDerivAt (fun u : ℝ ↦ expOp (1 : ℝ →L[ℝ] ℝ) u w) (expOp (1 : ℝ →L[ℝ] ℝ) s w) s)
      ).congr_deriv (by ring)
  have hc := is_const_of_deriv_eq_zero (fun s ↦ (hφ s).differentiableAt) (fun s ↦ (hφ s).deriv) t 0
  simp only [φ, neg_zero, Real.exp_zero, one_mul, expOp_zero, one_apply_eq_self] at hc
  rw [← one_mul (expOp (1 : ℝ →L[ℝ] ℝ) t w), ← Real.exp_zero, ← add_neg_cancel t, Real.exp_add,
    mul_assoc, hc]

/-- Explicit action of `Lie.tangentAd` on `SemidirectProdR (1 : ℝ →L[ℝ] ℝ)` in `ofProd`
coordinates: $\mathrm{Ad}_{(v, t)}(u, \tau) = (e^t u - v \tau, \tau)$. -/
theorem tangentAd_affine_apply (v t u τ : ℝ) :
    (ofProd (1 : ℝ →L[ℝ] ℝ)).symm
        (Lie.tangentAd (I := 𝓘(ℝ, ℝ × ℝ)) (mk v t) (ofProd (1 : ℝ →L[ℝ] ℝ) (u, τ))) =
      (Real.exp t * u - v * τ, τ) := by
  let I := 𝓘(ℝ, ℝ × ℝ); let A : ℝ →L[ℝ] ℝ := 1; let g : SemidirectProdR A := mk v t
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (Real.exp t • ContinuousLinearMap.fst ℝ ℝ ℝ +
    v • (-ContinuousLinearMap.toSpanSingleton ℝ 1 ∘SL ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hconj_comp : ⇑(Lie.conjDiffeomorph (I := I) (n := 1) g) = (toProdDiffeomorph A).symm ∘
      (fun p : ℝ × ℝ ↦ (Real.exp t * p.1 + v * (1 - Real.exp p.2), p.2)) ∘
      (toProdDiffeomorph A) := funext fun p ↦ by
    rw [Function.comp_apply, Function.comp_apply, coe_toProdDiffeomorph,
      coe_toProdDiffeomorph_symm, ← mk_horiz_vert p]
    simp only [Lie.conjDiffeomorph_apply, g, A, mk_mul_mk, inv_mk, toProd_mk, expOp_one_apply]
    refine ext ?_ (by simp)
    have hexp : Real.exp (t + p.vert) * -(Real.exp (-t) * v) = -(Real.exp p.vert * v) := by
      rw [mul_neg, ← mul_assoc, ← Real.exp_add, add_neg_cancel_comm]
    simp only [horiz_mk, toProd_symm_apply]; rw [hexp]; ring
  have hf_deriv : HasFDerivAt (fun p : ℝ × ℝ ↦ (Real.exp t * p.1 + v * (1 - Real.exp p.2), p.2))
      L (0, 0) :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0)).const_mul (Real.exp t)).add
      (((by simpa using Real.hasDerivAt_exp 0 : HasDerivAt Real.exp 1 0).hasFDerivAt.comp
        (0 : ℝ × ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).const_sub 1 |>.const_mul
        v)).prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have h0 : toProdDiffeomorph A (1 : SemidirectProdR A) = (0, 0) := by
    rw [coe_toProdDiffeomorph, toProd_one]; rfl
  have hfp : MDifferentiableAt I I (fun p : ℝ × ℝ ↦
      (Real.exp t * p.1 + v * (1 - Real.exp p.2), p.2)) (toProdDiffeomorph A 1) := by
    rw [h0]; exact hf_deriv.hasMFDerivAt.mdifferentiableAt
  have h1 : MDifferentiableAt I I (toProdDiffeomorph A).symm ((fun p : ℝ × ℝ ↦
      (Real.exp t * p.1 + v * (1 - Real.exp p.2), p.2)) (toProdDiffeomorph A 1)) :=
    (toProdDiffeomorph A).symm.contMDiff.mdifferentiable (by simp) _
  have hcomp : mfderiv I I (Lie.conjDiffeomorph (I := I) (n := 1) g) 1 (ofProd A (u, τ)) =
      mfderiv I I (toProdDiffeomorph A).symm ((fun p : ℝ × ℝ ↦
        (Real.exp t * p.1 + v * (1 - Real.exp p.2), p.2)) (toProdDiffeomorph A 1))
        (mfderiv I I (fun p : ℝ × ℝ ↦ (Real.exp t * p.1 + v * (1 - Real.exp p.2), p.2))
          (toProdDiffeomorph A 1) (mfderiv I I (toProdDiffeomorph A) 1 (ofProd A (u, τ)))) := by
    rw [hconj_comp, mfderiv_comp 1 h1 (hfp.comp 1 ((toProdDiffeomorph A).contMDiff.mdifferentiable
      (by simp) 1)), ContinuousLinearMap.comp_apply, mfderiv_comp 1 hfp
      ((toProdDiffeomorph A).contMDiff.mdifferentiable (by simp) 1), ContinuousLinearMap.comp_apply]
    rfl
  have hmid : mfderiv I I (fun p : ℝ × ℝ ↦ (Real.exp t * p.1 + v * (1 - Real.exp p.2), p.2))
      (toProdDiffeomorph A 1) (tangentSpaceCastModel I 1 (ofProd A (u, τ))) = L (u, τ) := by
    have heq := hf_deriv.hasMFDerivAt.mfderiv; rw [← h0] at heq; rw [tangentSpaceCastModel_ofProd]
    change (mfderiv I I (fun p : ℝ × ℝ ↦ (Real.exp t * p.1 + v * (1 - Real.exp p.2), p.2))
      (toProdDiffeomorph A 1)) (u, τ) = L (u, τ); rw [heq]; rfl
  rw [Lie.tangentAd_apply, Lie.adjointContinuousLinearMap_apply, hcomp, mfderiv_toProdDiffeomorph,
    hmid, show (fun p : ℝ × ℝ ↦ (Real.exp t * p.1 + v * (1 - Real.exp p.2), p.2))
      (toProdDiffeomorph A 1) = (0, 0) by simp [h0]]
  rw [show L (u, τ) = (Real.exp t * u - v * τ, τ) by simp [L, sub_eq_add_neg], ofProd_def,
    ContinuousLinearEquiv.symm_symm]
  conv_lhs => rw [show (1 : SemidirectProdR A) = (toProdDiffeomorph A).symm (0, 0) from by
    rw [← h0, (toProdDiffeomorph A).symm_apply_apply]]
  exact tangentSpaceCastModel_mfderiv_toProdDiffeomorph_symm (0, 0) (Real.exp t * u - v * τ, τ)

/-- The determinant of `Lie.tangentAd (mk v t)` on `SemidirectProdR (1 : ℝ →L[ℝ] ℝ)` is `e^t`. -/
theorem det_tangentAd_affine (v t : ℝ) :
    LinearMap.det (Lie.tangentAd (I := 𝓘(ℝ, ℝ × ℝ)) (mk (A := (1 : ℝ →L[ℝ] ℝ)) v t)).toLinearMap =
      Real.exp t := by
  let A : ℝ →L[ℝ] ℝ := 1; rw [← LinearMap.det_toMatrix affineLieBasis]
  let M : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ := Matrix.fromBlocks
    (Matrix.of fun _ _ ↦ Real.exp t) (Matrix.of fun _ _ ↦ -v) 0 (Matrix.of fun _ _ ↦ (1 : ℝ))
  have hmat : LinearMap.toMatrix affineLieBasis affineLieBasis
      (Lie.tangentAd (I := 𝓘(ℝ, ℝ × ℝ)) (mk v t)).toLinearMap = M := by
    ext i j; rcases j with ⟨⟩ | ⟨⟩
    · have h0 := congrArg (ofProd A) (tangentAd_affine_apply v t 1 0)
      rw [ContinuousLinearEquiv.apply_symm_apply, ← horizLie_def] at h0
      rw [LinearMap.toMatrix_apply]
      change affineLieBasis.repr (Lie.tangentAd (mk v t) (affineLieBasis (Sum.inl ()))) i = _
      rw [affineLieBasis_inl, h0, mul_one, mul_zero, sub_zero, show ofProd A (Real.exp t, 0) =
          Real.exp t • affineLieBasis (Sum.inl ()) from by
            rw [affineLieBasis_inl, horizLie_def, ← map_smul]; congr 1; ext <;> simp,
        map_smul, affineLieBasis.repr_self]; rcases i with ⟨⟩ | ⟨⟩ <;> simp [M]
    · have h1 := congrArg (ofProd A) (tangentAd_affine_apply v t 0 1)
      rw [ContinuousLinearEquiv.apply_symm_apply, ← reebLie_def] at h1
      rw [LinearMap.toMatrix_apply]
      change affineLieBasis.repr (Lie.tangentAd (mk v t) (affineLieBasis (Sum.inr ()))) i = _
      rw [affineLieBasis_inr, h1, mul_zero, mul_one, zero_sub, show ofProd A (-v, 1) =
          (-v) • affineLieBasis (Sum.inl ()) + (1 : ℝ) • affineLieBasis (Sum.inr ()) from by
            rw [affineLieBasis_inl, affineLieBasis_inr, horizLie_def, reebLie_def,
              ← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp,
        map_add, map_smul, map_smul, affineLieBasis.repr_self, affineLieBasis.repr_self]
      rcases i with ⟨⟩ | ⟨⟩ <;> simp [M]
  rw [hmat]; simp [M, Matrix.det_fromBlocks_zero₂₁]

/-- On `SemidirectProdR (1 : ℝ →L[ℝ] ℝ)`, the modular character of `mk v t` is `Real.exp t`. -/
theorem modularCharacter_affine (v t : ℝ) :
    (Measure.modularCharacter (mk (A := (1 : ℝ →L[ℝ] ℝ)) v t) : ℝ) = Real.exp t := by
  rw [modularCharacter_eq_abs_det_tangentAd (I := 𝓘(ℝ, ℝ × ℝ)), det_tangentAd_affine,
    abs_of_pos (Real.exp_pos t)]

/-- On `SemidirectProdR (1 : ℝ →L[ℝ] ℝ)`, the right modular factor of `mk v t` is
`Real.exp (-t)`. -/
theorem rightModularFactor_affine (v t : ℝ) :
    rightModularFactor (mk (A := (1 : ℝ →L[ℝ] ℝ)) v t) = Real.exp (-t) := by
  rw [rightModularFactor_def, modularCharacter_affine, Real.exp_neg]

/-- On `SemidirectProdR (1 : ℝ →L[ℝ] ℝ)`, the Reeb left-invariant field satisfies
$X_{\mathrm{reeb}}(\log \Delta)(p) = -1$ everywhere. -/
theorem mvfderiv_log_rightModularFactor_affine_reeb (p : SemidirectProdR (1 : ℝ →L[ℝ] ℝ)) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun x ↦ Real.log (rightModularFactor x)) p
        (mulInvariantVectorField (reebLie (1 : ℝ →L[ℝ] ℝ)) p) = -1 := by
  rw [mvfderiv_log_rightModularFactor_mulInvariantVectorField (I := 𝓘(ℝ, ℝ × ℝ)),
    LieAlgebra.traceAd_apply, LinearMap.trace_eq_matrix_trace ℝ affineLieBasis, Matrix.trace,
    Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique, Matrix.diag_apply,
    Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, affineLieBasis_inl,
    affineLieBasis_inr, LieAlgebra.ad_apply, LieAlgebra.ad_apply, bracket_reebLie_horizLie,
    bracket_reebLie_reebLie, map_zero, one_apply_eq_self, ← affineLieBasis_inl,
    affineLieBasis.repr_self]; simp

/-- On `SemidirectProdR (1 : ℝ →L[ℝ] ℝ)` equipped with any $C^1$ left-invariant Riemannian metric,
the Reeb left-invariant field has constant divergence $-1$. -/
theorem divergence_affine_reeb
    (instR : RiemannianBundle (fun g : SemidirectProdR (1 : ℝ →L[ℝ] ℝ) ↦
      TangentSpace 𝓘(ℝ, ℝ × ℝ) g))
    (instC : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ × ℝ) 1 (ℝ × ℝ)
      (fun g : SemidirectProdR (1 : ℝ →L[ℝ] ℝ) ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) g))
    (hL : ∀ (g : SemidirectProdR (1 : ℝ →L[ℝ] ℝ))
        (a b : TangentSpace 𝓘(ℝ, ℝ × ℝ) (1 : SemidirectProdR (1 : ℝ →L[ℝ] ℝ))),
      inner ℝ (mulInvariantVectorField a g) (mulInvariantVectorField b g) = inner ℝ a b)
    (p : SemidirectProdR (1 : ℝ →L[ℝ] ℝ)) :
    TauCeti.Manifold.divergence 𝓘(ℝ, ℝ × ℝ)
        (mulInvariantVectorField (reebLie (1 : ℝ →L[ℝ] ℝ))) p = -1 := by
  let _ := instR; let _ := instC
  rw [← TauCeti.Manifold.mvfderiv_log_rightModularFactor_eq_divergence_mulInvariantVectorField hL p,
    mvfderiv_log_rightModularFactor_affine_reeb p]

/-- On `SemidirectProdR (1 : ℝ →L[ℝ] ℝ)`, the Reeb derivative of the un-logged right modular
factor is $X_{\mathrm{reeb}}(\Delta)(p) = -e^{-p.\mathrm{vert}}$. -/
theorem mvfderiv_rightModularFactor_affine_reeb (p : SemidirectProdR (1 : ℝ →L[ℝ] ℝ)) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ) rightModularFactor p
        (mulInvariantVectorField (reebLie (1 : ℝ →L[ℝ] ℝ)) p) = -Real.exp (-p.vert) := by
  have hcomp := mvfderiv_scalar_comp (I := 𝓘(ℝ, ℝ × ℝ))
    ((contMDiff_rightModularFactor (I := 𝓘(ℝ, ℝ × ℝ)) p).mdifferentiableAt (by simp))
    (Real.differentiableAt_log (rightModularFactor_ne_zero p))
  have hval := mvfderiv_log_rightModularFactor_affine_reeb p
  rw [show (fun x : SemidirectProdR (1 : ℝ →L[ℝ] ℝ) ↦ Real.log (rightModularFactor x)) =
      Real.log ∘ rightModularFactor from rfl, hcomp, Real.deriv_log, smul_apply, smul_eq_mul,
    show rightModularFactor p = Real.exp (-p.vert) from by
      conv_lhs => rw [← mk_horiz_vert p, rightModularFactor_affine]] at hval
  have he := mul_inv_cancel₀ (Real.exp_ne_zero (-p.vert))
  have hm := congrArg (Real.exp (-p.vert) * ·) hval
  rwa [← mul_assoc, he, one_mul, mul_neg_one] at hm

/-- **Non-unimodular affine Lie group witness**: on `SemidirectProdR (1 : ℝ →L[ℝ] ℝ)`, equipped
with the standard Euclidean left-invariant Riemannian metric,
$\mathrm{modularCharacter}(v, t) = e^t$, $\Delta(v, t) = e^{-t}$,
$X_{\mathrm{reeb}}(\log \Delta) = -1 = \mathrm{div}(X_{\mathrm{reeb}})$, whereas at $(0, 1)$ one
has $X_{\mathrm{reeb}}(\Delta)(0, 1) = -e^{-1} \neq -1$. -/
theorem exists_nonunimodular_affine_witness :
    let G := SemidirectProdR (1 : ℝ →L[ℝ] ℝ); let I := 𝓘(ℝ, ℝ × ℝ)
    let b : TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ :=
      blockBilin (ContinuousLinearMap.mul ℝ ℝ) 1
    let m := TauCeti.leftInvariantMetric (I := I) (G := G) (m := ∞) (n := ∞) (by simp) b
      (fun u v ↦ by
        let u' : ℝ × ℝ := u; let v' : ℝ × ℝ := v
        change blockBilin (ContinuousLinearMap.mul ℝ ℝ) 1 u' v' =
          blockBilin (ContinuousLinearMap.mul ℝ ℝ) 1 v' u'
        rw [blockBilin_apply, blockBilin_apply]; simp only [ContinuousLinearMap.mul_apply']; ring)
      (fun u hu ↦ by
        let u' : ℝ × ℝ := u; change 0 < blockBilin (ContinuousLinearMap.mul ℝ ℝ) 1 u' u'
        rw [blockBilin_apply]; simp only [ContinuousLinearMap.mul_apply']
        rcases (by by_contra h; push Not at h; exact hu (Prod.ext h.1 h.2) :
            u'.1 ≠ 0 ∨ u'.2 ≠ 0) with h1 | h2
        · nlinarith [mul_self_pos.mpr h1, mul_self_nonneg u'.2]
        · nlinarith [mul_self_nonneg u'.1, mul_self_pos.mpr h2])
    let _ : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨m.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ (ℝ × ℝ) (fun x : G ↦ TangentSpace I x) :=
      Bundle.instIsContMDiffRiemannianBundle m
    (∀ v t : ℝ, (Measure.modularCharacter (mk (A := (1 : ℝ →L[ℝ] ℝ)) v t) : ℝ) = Real.exp t) ∧
      (∀ v t : ℝ, rightModularFactor (mk (A := (1 : ℝ →L[ℝ] ℝ)) v t) = Real.exp (-t)) ∧
      (∀ p : G, mvfderiv I (fun x ↦ Real.log (rightModularFactor x)) p
          (mulInvariantVectorField (reebLie (1 : ℝ →L[ℝ] ℝ)) p) = -1 ∧
        TauCeti.Manifold.divergence I (mulInvariantVectorField (reebLie (1 : ℝ →L[ℝ] ℝ))) p = -1) ∧
      mvfderiv I rightModularFactor (mk (A := (1 : ℝ →L[ℝ] ℝ)) 0 1)
          (mulInvariantVectorField (reebLie (1 : ℝ →L[ℝ] ℝ)) (mk 0 1)) = -Real.exp (-1) ∧
      mvfderiv I rightModularFactor (mk (A := (1 : ℝ →L[ℝ] ℝ)) 0 1)
          (mulInvariantVectorField (reebLie (1 : ℝ →L[ℝ] ℝ)) (mk 0 1)) ≠ -1 := by
  intro G I b m instR instC
  have hL := inner_mulInvariantVectorField_leftInvariantMetric (I := I) (G := G) (m := ∞) (n := ∞)
    (by simp) b (fun u v ↦ by
      let u' : ℝ × ℝ := u; let v' : ℝ × ℝ := v
      change blockBilin (ContinuousLinearMap.mul ℝ ℝ) 1 u' v' =
        blockBilin (ContinuousLinearMap.mul ℝ ℝ) 1 v' u'
      rw [blockBilin_apply, blockBilin_apply]; simp only [ContinuousLinearMap.mul_apply']; ring)
    (fun u hu ↦ by
      let u' : ℝ × ℝ := u; change 0 < blockBilin (ContinuousLinearMap.mul ℝ ℝ) 1 u' u'
      rw [blockBilin_apply]; simp only [ContinuousLinearMap.mul_apply']
      rcases (by by_contra h; push Not at h; exact hu (Prod.ext h.1 h.2) :
          u'.1 ≠ 0 ∨ u'.2 ≠ 0) with h1 | h2
      · nlinarith [mul_self_pos.mpr h1, mul_self_nonneg u'.2]
      · nlinarith [mul_self_nonneg u'.1, mul_self_pos.mpr h2])
  refine ⟨modularCharacter_affine, rightModularFactor_affine, fun p ↦
    ⟨mvfderiv_log_rightModularFactor_affine_reeb p, divergence_affine_reeb instR
      (IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (WithTop.coe_le_coe.mpr le_top)) hL p⟩,
    by simpa using mvfderiv_rightModularFactor_affine_reeb (mk 0 1), ?_⟩
  rw [mvfderiv_rightModularFactor_affine_reeb]; simp [vert_mk, Real.exp_eq_one_iff]
end AffineWitness
end TauCeti.SemidirectProdR
