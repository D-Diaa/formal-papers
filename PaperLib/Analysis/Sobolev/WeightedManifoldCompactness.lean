/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.WeightedManifoldH1
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.ChartCutoff
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Precomposition

/-!
# Rellich–Kondrachov Localization and Coercive Compactness for `H¹_V(M)`

Establishes under standard Lean axioms local Rellich–Kondrachov compactness on precompact sets,
coercive-potential global `L²` compactness, and subcritical `L^q` (`2 ≤ q < 2*`) interpolation
compactness for the weighted Sobolev space `WeightedSobolevH1 I M V` on possibly non-compact
Lindelöf Riemannian manifolds.

## Main results

- `PaperLib.RiemannianSobolev.exists_continuousLinearMap_w1p_extChartAt_weighted`: chart
  localization `H¹_V(M) →L[ℝ] W^{1,2}(Ω)` without assuming compactness of `M`.
- `PaperLib.RiemannianSobolev.isCompactOperator_indicator_precompact_toL2`,
  `PaperLib.RiemannianSobolev.isCompactOperator_indicator_ball_toL2`: compactness of multiplication
  by `1_A` for measurable precompact subsets `A ⊆ M` and metric balls.
- `PaperLib.RiemannianSobolev.norm_toL2_sub_indicator_ball_le_of_coercive`,
  `PaperLib.RiemannianSobolev.isCompactOperator_toL2_of_coercive`: coercive tail estimate and
  global `L²` compactness of `toL2`.
- `PaperLib.RiemannianSobolev.hasCompactWeightedSobolevEmbedding_of_critical_and_compactL2`:
  subcritical `L^q` (`2 ≤ q < 2*`) compactness by interpolation.

## References

* F. Faraci and C. Farkas, *A characterization related to Schrödinger equations on Riemannian
  manifolds*, Commun. Contemp. Math. **21** (2019), no. 8, 1850060, 24 pp., MR4020749.
* E. Hebey, *Nonlinear Analysis on Manifolds: Sobolev Spaces and Inequalities*, Courant Lecture
  Notes in Mathematics, vol. 5, American Mathematical Society, Providence, RI, 2000.
-/

public section

open Bundle Filter Function MeasureTheory Metric Module RiemannianSobolev Set TauCeti
  TauCeti.Manifold TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold NNReal Topology

noncomputable section

namespace PaperLib.RiemannianSobolev

section ChartLocalization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private def coordBall (L : E ≃L[ℝ] F) (p : M) (r : ℝ) : Opens F :=
  ⟨L.symm ⁻¹' ball (extChartAt I p p) r, isOpen_ball.preimage L.symm.continuous⟩

private theorem mem_coordBall {L : E ≃L[ℝ] F} {p : M} {r : ℝ} {y : F} :
    y ∈ coordBall (I := I) L p r ↔ L.symm y ∈ ball (extChartAt I p p) r :=
  Iff.rfl

private def ballChartInv (p : M) (r : ℝ) : E → M :=
  @Set.piecewise _ _ (ball (extChartAt I p p) r) (extChartAt I p).symm (fun _ ↦ p)
    (Classical.decPred _)

private theorem ballChartInv_of_mem {p : M} {r : ℝ} {z : E} (hz : z ∈ ball (extChartAt I p p) r) :
    ballChartInv (I := I) p r z = (extChartAt I p).symm z := by
  classical
  exact piecewise_eq_of_mem _ _ _ hz

section CoordinateMeasure

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

variable [MeasurableSpace M] [BorelSpace M]

private theorem measurable_ballChartInv {p : M} {r : ℝ}
    (hr : ball (extChartAt I p p) r ⊆ (extChartAt I p).target) :
    Measurable (ballChartInv (I := I) p r) := by
  classical
  exact ContinuousOn.measurable_piecewise ((continuousOn_extChartAt_symm p).mono hr)
    continuousOn_const measurableSet_ball

variable [FiniteDimensional ℝ E] [IsManifold I 1 M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private theorem map_restrict_ballChartInv_le {p : M} {r m : ℝ}
    (hr : ball (extChartAt I p p) r ⊆ (extChartAt I p).target) (hm : 0 < m)
    (hρ : ∀ y ∈ ball (extChartAt I p p) r,
      m ≤ chartVolumeDensity (I := I) p ((extChartAt I p).symm y)) :
    ((Module.finBasis ℝ E).addHaar.restrict (ball (extChartAt I p p) r)).map
        (ballChartInv (I := I) p r) ≤ ENNReal.ofReal m⁻¹ • riemannianVolume I M := by
  refine Measure.le_iff.2 fun s hs ↦ ?_
  have hf := measurable_ballChartInv hr
  rw [Measure.map_apply hf hs, smul_apply, smul_eq_mul, ← lintegral_indicator_one hs,
    ← lintegral_indicator_one (hf hs)]
  calc ∫⁻ z, (ballChartInv (I := I) p r ⁻¹' s).indicator 1 z
        ∂(Module.finBasis ℝ E).addHaar.restrict (ball (extChartAt I p p) r)
      = ∫⁻ z in ball (extChartAt I p p) r, s.indicator 1 ((extChartAt I p).symm z)
          ∂(Module.finBasis ℝ E).addHaar := by
        refine setLIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
        rw [← ballChartInv_of_mem hz, ← indicator_comp_right, Pi.one_comp]
    _ ≤ ENNReal.ofReal m⁻¹ * ∫⁻ x, s.indicator 1 x ∂riemannianVolume I M :=
        setLIntegral_comp_extChartAt_symm_le_mul_lintegral p isOpen_ball hr hm hρ _

end CoordinateMeasure

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private theorem norm_gradient_comp_le {p : M} {r C₁ : ℝ} (L : E ≃L[ℝ] F)
    (hcmp : ∀ y ∈ ball (extChartAt I p p) r, ∀ f : M → ℝ,
      ‖fderiv ℝ (f ∘ (extChartAt I p).symm) y‖ ≤ C₁ * ‖mgradient I f ((extChartAt I p).symm y)‖)
    (u : M → ℝ) {y : F} (hy : L.symm y ∈ ball (extChartAt I p p) r) :
    ‖∇ (fun y ↦ u ((extChartAt I p).symm (L.symm y))) y‖ ≤
      ‖(L.symm : F →L[ℝ] E)‖ * C₁ * ‖mgradient I u ((extChartAt I p).symm (L.symm y))‖ := by
  have h : (fun y ↦ u ((extChartAt I p).symm (L.symm y))) =
      (u ∘ (extChartAt I p).symm) ∘ L.symm := rfl
  have hnorm_le : ‖∇ (fun y ↦ u ((extChartAt I p).symm (L.symm y))) y‖ ≤
      ‖fderiv ℝ (fun y ↦ u ((extChartAt I p).symm (L.symm y))) y‖ := by
    by_cases hz : ∇ (fun y ↦ u ((extChartAt I p).symm (L.symm y))) y = 0
    · rw [hz, norm_zero]; exact norm_nonneg _
    · have hpos : 0 < ‖∇ (fun y ↦ u ((extChartAt I p).symm (L.symm y))) y‖ := norm_pos_iff.2 hz
      have hsq : ‖∇ (fun y ↦ u ((extChartAt I p).symm (L.symm y))) y‖ ^ 2 ≤
          ‖fderiv ℝ (fun y ↦ u ((extChartAt I p).symm (L.symm y))) y‖ *
            ‖∇ (fun y ↦ u ((extChartAt I p).symm (L.symm y))) y‖ := by
        rw [← real_inner_self_eq_norm_sq, inner_gradient_left]
        exact (Real.le_norm_self _).trans
          ((fderiv ℝ (fun y ↦ u ((extChartAt I p).symm (L.symm y))) y).le_opNorm _)
      exact le_of_mul_le_mul_right (by simpa only [sq] using hsq) hpos
  calc ‖∇ (fun y ↦ u ((extChartAt I p).symm (L.symm y))) y‖
      ≤ ‖fderiv ℝ (fun y ↦ u ((extChartAt I p).symm (L.symm y))) y‖ := hnorm_le
    _ = ‖(fderiv ℝ (u ∘ (extChartAt I p).symm) (L.symm y)).comp (L.symm : F →L[ℝ] E)‖ := by
        rw [h, L.symm.comp_right_fderiv]
    _ ≤ ‖fderiv ℝ (u ∘ (extChartAt I p).symm) (L.symm y)‖ * ‖(L.symm : F →L[ℝ] E)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ C₁ * ‖mgradient I u ((extChartAt I p).symm (L.symm y))‖ * ‖(L.symm : F →L[ℝ] E)‖ := by
        gcongr
        exact hcmp _ hy u
    _ = _ := by ring

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private theorem memLp_norm_mgradient_sc (u : SmoothCompactFun I M) :
    MemLp (fun x ↦ ‖mgradient I (u : M → ℝ) x‖) 2 (riemannianVolume I M) := by
  have hcont : Continuous (fun x ↦ ‖mgradient I (u : M → ℝ) x‖) :=
    continuous_norm_mgradient (u.contMDiff.of_le (by simp))
  have hsupp : HasCompactSupport (fun x ↦ ‖mgradient I (u : M → ℝ) x‖) :=
    u.hasCompactSupport.mono' fun x hx ↦ by_contra fun h ↦ hx <| by
      dsimp only
      have hmv : mvfderiv I (u : M → ℝ) x = 0 :=
        (notMem_tsupport_iff_eventuallyEq.1 h).mvfderiv_eq.trans mvfderiv_zero
      rw [mgradient_eq_zero_iff.2 hmv, norm_zero]
  exact hcont.memLp_of_hasCompactSupport hsupp

private theorem norm_toLp_norm_mgradient_le_weighted {V : M → ℝ} [IsAdmissiblePotential I M V]
    (u : SmoothCompactFun I M) :
    ‖(memLp_norm_mgradient_sc (I := I) u).toLp (fun x ↦ ‖mgradient I (u : M → ℝ) x‖)‖ ≤
      ‖ofSmoothCompact (V := V) u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), MemLp.norm_toLp_sq, norm_ofSmoothCompact_sq]
  simp only [Real.norm_eq_abs, sq_abs]
  refine le_add_of_nonneg_right (integral_nonneg_of_ae ?_)
  exact (IsAdmissiblePotential.ae_nonneg (I := I) (M := M) (V := V)).mono
    fun _ hVx ↦ mul_nonneg hVx (sq_nonneg _)

variable [MeasureSpace F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure]

private theorem norm_le_mul_norm_ofSmoothCompact {V : M → ℝ} [hV : IsAdmissiblePotential I M V]
    {p : M} {r C₁ v₀ : ℝ} (hv₀ : 0 < v₀) (hlb : ∀ᵐ x ∂riemannianVolume I M, v₀ ≤ V x)
    (L : E ≃L[ℝ] F) {Ω : Opens F} (hΩ : ∀ y ∈ Ω, L.symm y ∈ ball (extChartAt I p p) r)
    (hC₁ : 0 ≤ C₁)
    (hcmp : ∀ y ∈ ball (extChartAt I p p) r, ∀ f : M → ℝ,
      ‖fderiv ℝ (f ∘ (extChartAt I p).symm) y‖ ≤ C₁ * ‖mgradient I f ((extChartAt I p).symm y)‖)
    (P : Lp ℝ 2 (riemannianVolume I M) →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set F)))
    (hP : ∀ {g : Lp ℝ 2 (riemannianVolume I M)} {G : M → ℝ}, g =ᵐ[riemannianVolume I M] G →
      P g =ᵐ[volume.restrict (Ω : Set F)] fun y ↦ G ((extChartAt I p).symm (L.symm y)))
    (u : SmoothCompactFun I M) (U : W1p volume Ω 2)
    (hv : W1p.value U =ᵐ[volume.restrict (Ω : Set F)]
      fun y ↦ u ((extChartAt I p).symm (L.symm y)))
    (hg : W1p.gradient U =ᵐ[volume.restrict (Ω : Set F)]
      ∇ fun y ↦ u ((extChartAt I p).symm (L.symm y))) :
    ‖U‖ ≤ ‖P‖ * (Real.sqrt v₀⁻¹ + ‖(L.symm : F →L[ℝ] E)‖ * C₁) *
      ‖ofSmoothCompact (V := V) u‖ := by
  set c := ‖(L.symm : F →L[ℝ] E)‖ * C₁
  have hc : 0 ≤ c := by positivity
  set hm := memLp_norm_mgradient_sc (I := I) u
  set N := hm.toLp (fun x ↦ ‖mgradient I (u : M → ℝ) x‖)
  have hN : ⇑N =ᵐ[riemannianVolume I M] fun x ↦ ‖mgradient I (u : M → ℝ) x‖ := hm.coeFn_toLp
  have hcN : ⇑(c • N) =ᵐ[riemannianVolume I M] fun x ↦ c * ‖mgradient I (u : M → ℝ) x‖ := by
    filter_upwards [Lp.coeFn_smul c N, hN] with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  have hval : W1p.value U = P (toL2 (V := V) (ofSmoothCompact u)) :=
    Lp.ext (hv.trans (hP (toL2_ofSmoothCompact_ae u)).symm)
  have hgrad : ‖W1p.gradient U‖ ≤ ‖P (c • N)‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hg, hP hcN, ae_restrict_mem Ω.isOpen.measurableSet] with y h1 h2 hy
    rw [h1, h2, Real.norm_of_nonneg (by positivity)]
    exact norm_gradient_comp_le L hcmp (u : M → ℝ) (hΩ y hy)
  calc ‖U‖ ≤ ‖W1p.value U‖ + ‖W1p.gradient U‖ := W1p.norm_le_norm_value_add_norm_gradient _
    _ ≤ ‖P‖ * ‖toL2 (V := V) (ofSmoothCompact u)‖ + ‖P‖ * (c * ‖N‖) := by
        rw [hval]
        refine add_le_add (P.le_opNorm _) (hgrad.trans ((P.le_opNorm _).trans_eq ?_))
        rw [norm_smul, Real.norm_of_nonneg hc]
    _ ≤ ‖P‖ * (Real.sqrt v₀⁻¹ * ‖ofSmoothCompact (V := V) u‖) +
          ‖P‖ * (c * ‖ofSmoothCompact (V := V) u‖) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (RiemannianSobolev.norm_toL2_le hv₀ hlb _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (norm_toLp_norm_mgradient_le_weighted (V := V) u) hc)
            (norm_nonneg _))
    _ = ‖P‖ * (Real.sqrt v₀⁻¹ + c) * ‖ofSmoothCompact (V := V) u‖ := by ring

omit [FiniteDimensional ℝ F] in
private theorem exists_compL_extChartAt_symm {p : M} {r m : ℝ} (L : E ≃L[ℝ] F)
    (hr : ball (extChartAt I p p) r ⊆ (extChartAt I p).target) (hm : 0 < m)
    (hρ : ∀ y ∈ ball (extChartAt I p p) r,
      m ≤ chartVolumeDensity (I := I) p ((extChartAt I p).symm y)) :
    ∃ P : Lp ℝ 2 (riemannianVolume I M) →L[ℝ]
        Lp ℝ 2 (volume.restrict (coordBall (I := I) L p r : Set F)),
      ∀ {g : Lp ℝ 2 (riemannianVolume I M)} {G : M → ℝ}, g =ᵐ[riemannianVolume I M] G →
        P g =ᵐ[volume.restrict (coordBall (I := I) L p r : Set F)]
          fun y ↦ G ((extChartAt I p).symm (L.symm y)) := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have : ((volume : Measure F).map L.symm).IsAddHaarMeasure := L.symm.isAddHaarMeasure_map volume
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (volume : Measure F).map L.symm = c • (Module.finBasis ℝ E).addHaar :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  have hres : ((volume : Measure F).restrict (coordBall (I := I) L p r : Set F)).map L.symm =
      ((volume : Measure F).map L.symm).restrict (ball (extChartAt I p p) r) :=
    (L.symm.toHomeomorph.toMeasurableEquiv.restrict_map volume _).symm
  have hf : Measurable (ballChartInv (I := I) p r ∘ L.symm) :=
    (measurable_ballChartInv hr).comp L.symm.continuous.measurable
  have hmap : ((volume : Measure F).restrict (coordBall (I := I) L p r : Set F)).map
      (ballChartInv (I := I) p r ∘ L.symm) ≤ ((c : ℝ≥0∞) * ENNReal.ofReal m⁻¹) •
        riemannianVolume I M := by
    rw [← Measure.map_map (measurable_ballChartInv hr) L.symm.continuous.measurable, hres, hc,
      Measure.restrict_smul, Measure.map_smul, ENNReal.smul_def, mul_smul]
    exacts [smul_le_smul_left _ (map_restrict_ballChartInv_le hr hm hρ),
      (measurable_ballChartInv hr).aemeasurable]
  have hK : (c : ℝ≥0∞) * ENNReal.ofReal m⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  refine ⟨Lp.compOfMapLeSmul ℝ hf hK hmap, fun {g G} hg ↦ ?_⟩
  filter_upwards [Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) hf hK hmap g,
    (QuasiMeasurePreserving.of_map_le_smul hf hmap).ae_eq_comp hg,
    ae_restrict_mem (coordBall (I := I) L p r).isOpen.measurableSet] with y h1 h2 hy
  simp only [Function.comp_apply] at h1 h2
  rw [h1, h2, ballChartInv_of_mem (mem_coordBall.1 hy)]

variable [I.Boundaryless]

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem exists_w1p_comp_extChartAt_symm {p : M} {r : ℝ} (L : E ≃L[ℝ] F) (hr : 0 < r)
    (hrt : ball (extChartAt I p p) r ⊆ (extChartAt I p).target) (u : SmoothCompactFun I M) :
    ∃ U : W1p volume (coordBall (I := I) L p (r / 2)) 2,
      W1p.value U =ᵐ[volume.restrict (coordBall (I := I) L p (r / 2) : Set F)]
          (fun y ↦ u ((extChartAt I p).symm (L.symm y))) ∧
        W1p.gradient U =ᵐ[volume.restrict (coordBall (I := I) L p (r / 2) : Set F)]
          ∇ fun y ↦ u ((extChartAt I p).symm (L.symm y)) := by
  have hu : ContDiffOn ℝ 1 (fun y ↦ u ((extChartAt I p).symm (L.symm y)))
      (L.symm ⁻¹' (extChartAt I p).target) :=
    (((u.contMDiff.of_le (by simp)).comp_contMDiffOn
      (contMDiffOn_extChartAt_symm p)).contDiffOn).comp L.symm.contDiff.contDiffOn
      (mapsTo_preimage _ _)
  refine W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    ((isOpen_extChartAt_target p).preimage L.symm.continuous) hu
    ((isCompact_closedBall (extChartAt I p p) (r / 2)).image L.continuous) ?_ ?_
  · intro y hy
    exact ⟨L.symm y, ball_subset_closedBall (mem_coordBall.1 hy), L.apply_symm_apply y⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_preimage, L.symm_apply_apply]
    exact hrt (closedBall_subset_ball (by linarith) hz)

/-- **Elements of `H¹_V(M)` in a chart without compactness of `M`.** Let `(M, g)` be a Lindelöf
boundaryless `C¹` Riemannian manifold with admissible potential `V`, `p ∈ M`, and `L` a continuous
linear equivalence from the model space to a finite-dimensional inner product space `F` with a Haar
measure. There is an open neighbourhood `Ω` of `(L ∘ extChartAt I p) p` and a continuous linear map
`T : H¹_V(M) →L[ℝ] W^{1,2}(Ω)` reading elements of `H¹_V(M)` in the chart. -/
theorem exists_continuousLinearMap_w1p_extChartAt_weighted
    {V : M → ℝ} [hV : IsAdmissiblePotential I M V] (p : M) (L : E ≃L[ℝ] F) :
    ∃ Ω : Opens F, L (extChartAt I p p) ∈ Ω ∧ MapsTo L.symm Ω (extChartAt I p).target ∧
      ∃ T : WeightedSobolevH1 I M V →L[ℝ] W1p volume Ω 2,
        (∀ u : SmoothCompactFun I M,
          W1p.value (T (ofSmoothCompact u)) =ᵐ[volume.restrict (Ω : Set F)]
              (fun y ↦ u ((extChartAt I p).symm (L.symm y))) ∧
            W1p.gradient (T (ofSmoothCompact u)) =ᵐ[volume.restrict (Ω : Set F)]
              ∇ fun y ↦ u ((extChartAt I p).symm (L.symm y))) ∧
        ∀ w : WeightedSobolevH1 I M V, W1p.value (T w) =ᵐ[volume.restrict (Ω : Set F)]
          fun y ↦ toL2 w ((extChartAt I p).symm (L.symm y)) := by
  obtain ⟨v₀, hv₀, hlb⟩ := hV.exists_lower_bound
  obtain ⟨C₁, hC₁, r, hr, hrt, hball⟩ :=
    exists_ball_norm_fderiv_le_and_chartVolumeDensity_mem_Ioo (I := I) (M := M) p
  set Ω := coordBall (I := I) L p (r / 2)
  have hsr : ball (extChartAt I p p) (r / 2) ⊆ ball (extChartAt I p p) r :=
    ball_subset_ball (by linarith)
  obtain ⟨P, hP⟩ := exists_compL_extChartAt_symm L (hsr.trans hrt)
    (half_pos (chartVolumeDensity_pos p (FiberBundle.mem_baseSet_trivializationAt' p)))
    fun y hy ↦ (hball y (hsr hy)).2.1.le
  choose T₀ hT₀v hT₀g using exists_w1p_comp_extChartAt_symm L hr hrt (M := M)
  have hval (u : SmoothCompactFun I M) : W1p.value (T₀ u) = P (toL2 (V := V) (ofSmoothCompact u)) :=
    Lp.ext ((hT₀v u).trans (hP (toL2_ofSmoothCompact_ae u)).symm)
  set A := ‖P‖ * (Real.sqrt v₀⁻¹ + ‖(L.symm : F →L[ℝ] E)‖ * C₁)
  have hbound (u : SmoothCompactFun I M) : ‖T₀ u‖ ≤ A * ‖ofSmoothCompact (V := V) u‖ :=
    norm_le_mul_norm_ofSmoothCompact hv₀ hlb L (fun y hy ↦ hsr (mem_coordBall.1 hy)) hC₁.le
      (fun y hy ↦ (hball y hy).1) P hP u _ (hT₀v u) (hT₀g u)
  let T₁ : PreWeightedSobolevH1 I M V →ₗ[ℝ] W1p volume Ω 2 :=
    { toFun v := T₀ (PreWeightedSobolevH1.ofPre v)
      map_add' v w := W1p.ext_value <| by
        simp only [← W1p.valueL_apply, map_add]
        simp only [W1p.valueL_apply, hval, map_add]
      map_smul' a v := W1p.ext_value <| by
        simp only [← W1p.valueL_apply, map_smul]
        simp only [W1p.valueL_apply, hval, map_smul, RingHom.id_apply] }
  have hT₁u (u : SmoothCompactFun I M) : T₁ (PreWeightedSobolevH1.toPre u) = T₀ u := by
    simp only [T₁, LinearMap.coe_mk, AddHom.coe_mk, PreWeightedSobolevH1.ofPre_toPre]
  have hT₁ (v : PreWeightedSobolevH1 I M V) : ‖T₁ v‖ ≤ A * ‖v‖ := by
    obtain ⟨u, rfl⟩ := PreWeightedSobolevH1.toPre.surjective v
    have := hbound u
    rwa [ofSmoothCompact_apply, UniformSpace.Completion.norm_coe, ← hT₁u] at this
  set T := (T₁.mkContinuous A hT₁).fromCompletion
  have hTu (u : SmoothCompactFun I M) : T (ofSmoothCompact u) = T₀ u := by
    rw [ofSmoothCompact_apply, ContinuousLinearMap.fromCompletion_apply_coe,
      LinearMap.mkContinuous_apply, hT₁u]
  have hTP : W1p.valueL.comp T = P.comp (toL2 (I := I) (M := M) (V := V)) := by
    ext1 w
    induction w using induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | h u =>
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, W1p.valueL_apply,
        hTu, hval]
  refine ⟨Ω, ?_, fun y hy ↦ hrt (hsr hy), T, fun u ↦ ?_, fun w ↦ ?_⟩
  · refine mem_coordBall.2 ?_
    rw [L.symm_apply_apply]
    exact mem_ball_self (half_pos hr)
  · rw [hTu]
    exact ⟨hT₀v u, hT₀g u⟩
  · have h := congr($hTP w)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, W1p.valueL_apply] at h
    rw [h]
    exact hP (Filter.EventuallyEq.refl _ _)

end ChartLocalization

section PrecompactIndicator

private def modelEquivEuclidean (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  ((Module.finBasis ℝ E).equivFun.trans
    (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ E) → ℝ)).symm).toContinuousLinearEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private structure ChartCompactPiece {V : M → ℝ} [IsAdmissiblePotential I M V] (p : M) where
  L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  center : M
  Ω : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
  V₀ : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
  hV_cl : closure (V₀ : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) ⊆
    (Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
  hV_cpt : IsCompact (closure (V₀ : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))))
  r : ℝ
  hr : 0 < r
  hrt : ball (extChartAt I center center) r ⊆ (extChartAt I center).target
  hV_ball : ∀ y ∈ (V₀ : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))),
    L.symm y ∈ ball (extChartAt I center center) r
  densityBound : ℝ
  hdensity_pos : 0 < densityBound
  hdensity_le : ∀ y ∈ ball (extChartAt I center center) r,
    chartVolumeDensity (I := I) center ((extChartAt I center).symm y) ≤ densityBound
  T : WeightedSobolevH1 I M V →L[ℝ] W1p volume Ω 2
  hT_val : ∀ w : WeightedSobolevH1 I M V, W1p.value (T w) =ᵐ[volume.restrict (Ω : Set _)]
    fun y ↦ toL2 w ((extChartAt I center).symm (L.symm y))
  U : Set M
  hU_open : IsOpen U
  hp_mem : p ∈ U
  hU_eq : U = (extChartAt I center).source ∩
    extChartAt I center ⁻¹' (L ⁻¹' (V₀ : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))))

private lemma exists_chartCompactPiece [I.Boundaryless] {V : M → ℝ}
    [IsAdmissiblePotential I M V] (p : M) :
    Nonempty (ChartCompactPiece (I := I) (M := M) (V := V) p) := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let L : E ≃L[ℝ] F := modelEquivEuclidean E
  obtain ⟨Ω, hLmem, _, T, _, hTval⟩ :=
    exists_continuousLinearMap_w1p_extChartAt_weighted (I := I) (M := M) (V := V) p L
  obtain ⟨_, _, r, hr, hrt, hball⟩ :=
    exists_ball_norm_fderiv_le_and_chartVolumeDensity_mem_Ioo (I := I) (M := M) p
  have hmem_pre : L (extChartAt I p p) ∈ L.symm ⁻¹' ball (extChartAt I p p) r := by
    rw [mem_preimage, L.symm_apply_apply]; exact mem_ball_self hr
  have hopen_int : IsOpen ((Ω : Set F) ∩ L.symm ⁻¹' ball (extChartAt I p p) r) :=
    Ω.isOpen.inter (isOpen_ball.preimage L.symm.continuous)
  obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.mp hopen_int _ ⟨hLmem, hmem_pre⟩
  let V₀ : Opens F := ⟨ball (L (extChartAt I p p)) (δ / 2), isOpen_ball⟩
  have hV_cl_sub : closure (V₀ : Set F) ⊆ (Ω : Set F) :=
    closure_ball_subset_closedBall.trans ((closedBall_subset_ball (half_lt_self hδpos)).trans
      (hδsub.trans inter_subset_left))
  have hV_ball : ∀ y ∈ (V₀ : Set F), L.symm y ∈ ball (extChartAt I p p) r := fun y hy ↦
    (hδsub (ball_subset_ball (half_lt_self hδpos).le hy)).2
  have hV_cpt : IsCompact (closure (V₀ : Set F)) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hρp_pos : 0 < chartVolumeDensity (I := I) p p :=
    chartVolumeDensity_pos p (FiberBundle.mem_baseSet_trivializationAt' p)
  let U : Set M := (extChartAt I p).source ∩ extChartAt I p ⁻¹' (L ⁻¹' (V₀ : Set F))
  have hU_open : IsOpen U := isOpen_extChartAt_preimage' p (V₀.isOpen.preimage L.continuous)
  have hp_mem : p ∈ U := ⟨mem_extChartAt_source p, by
    change L (extChartAt I p p) ∈ ball (L (extChartAt I p p)) (δ / 2)
    exact mem_ball_self (half_pos hδpos)⟩
  exact ⟨{
    L := L
    center := p
    Ω := Ω
    V₀ := V₀
    hV_cl := hV_cl_sub
    hV_cpt := hV_cpt
    r := r
    hr := hr
    hrt := hrt
    hV_ball := hV_ball
    densityBound := 2 * chartVolumeDensity (I := I) p p
    hdensity_pos := by positivity
    hdensity_le := fun y hy ↦ (hball y hy).2.2.le
    T := T
    hT_val := hTval
    U := U
    hU_open := hU_open
    hp_mem := hp_mem
    hU_eq := rfl }⟩

private def pieceMap {V : M → ℝ} [IsAdmissiblePotential I M V] {p : M}
    (P : ChartCompactPiece (I := I) (M := M) (V := V) p) :
    M → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  @Set.piecewise _ _ (extChartAt I P.center).source (fun x ↦ P.L (extChartAt I P.center x))
    (fun _ ↦ 0) (Classical.decPred _)

private lemma measurable_pieceMap {V : M → ℝ} [IsAdmissiblePotential I M V] {p : M}
    (P : ChartCompactPiece (I := I) (M := M) (V := V) p) :
    Measurable (pieceMap P) := by
  classical
  have h1 : ContinuousOn (fun x ↦ P.L (extChartAt I P.center x)) (extChartAt I P.center).source :=
    P.L.continuous.comp_continuousOn (continuousOn_extChartAt _)
  exact ContinuousOn.measurable_piecewise h1 continuousOn_const
    (isOpen_extChartAt_source _).measurableSet

private lemma piece_map_le_smul {V : M → ℝ} [IsAdmissiblePotential I M V] {p : M}
    (P : ChartCompactPiece (I := I) (M := M) (V := V) p)
    {A : Set M} (hA_meas : MeasurableSet A) (hAU : A ⊆ P.U) :
    ∃ C_enn : ℝ≥0∞, C_enn ≠ ⊤ ∧
      ((riemannianVolume I M).restrict A).map (pieceMap P) ≤
        C_enn • (volume.restrict (P.V₀ : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))) := by
  classical
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hψ_meas : Measurable (pieceMap P) := measurable_pieceMap P
  have hψ_eq : ∀ x ∈ (extChartAt I P.center).source,
      pieceMap P x = P.L (extChartAt I P.center x) := fun x hx ↦ by
    dsimp only [pieceMap]
    exact Set.piecewise_eq_of_mem _ _ _ hx
  have hA_src : A ⊆ (extChartAt I P.center).source :=
    hAU.trans (P.hU_eq ▸ inter_subset_left)
  have : ((Module.finBasis ℝ E).addHaar.map P.L).IsAddHaarMeasure :=
    P.L.isAddHaarMeasure_map (Module.finBasis ℝ E).addHaar
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (Module.finBasis ℝ E).addHaar.map P.L = c • (volume : Measure F) :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  let C_enn : ℝ≥0∞ := ENNReal.ofReal P.densityBound * (c : ℝ≥0∞)
  have hC_ne_top : C_enn ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top
  refine ⟨C_enn, hC_ne_top, Measure.le_iff.2 fun S hS ↦ ?_⟩
  rw [Measure.map_apply hψ_meas hS, Measure.restrict_apply (hψ_meas hS), smul_apply, smul_eq_mul,
    Measure.restrict_apply hS, ← lintegral_indicator_one ((hψ_meas hS).inter hA_meas),
    lintegral_indicator ((hψ_meas hS).inter hA_meas)]
  have hsub_src : (pieceMap P ⁻¹' S) ∩ A ⊆ (chartAt H P.center).source := by
    rw [← extChartAt_source (I := I)]; exact inter_subset_right.trans hA_src
  rw [setLIntegral_riemannianVolume_of_subset (I := I) hsub_src ((hψ_meas hS).inter hA_meas)]
  have himg_sub : extChartAt I P.center '' ((pieceMap P ⁻¹' S) ∩ A) ⊆
      P.L ⁻¹' (S ∩ (P.V₀ : Set F)) := by
    rintro y ⟨x, ⟨hxS, hxA⟩, rfl⟩
    have hxU := hAU hxA
    rw [P.hU_eq] at hxU
    have hψx : pieceMap P x = P.L (extChartAt I P.center x) := hψ_eq x hxU.1
    rw [mem_preimage]
    refine ⟨?_, hxU.2⟩
    simpa only [mem_preimage, hψx] using hxS
  have hbound :
      ∫⁻ y in extChartAt I P.center '' ((pieceMap P ⁻¹' S) ∩ A),
          ENNReal.ofReal (chartVolumeDensity (I := I) P.center ((extChartAt I P.center).symm y)) *
            (1 : M → ℝ≥0∞) ((extChartAt I P.center).symm y) ∂(Module.finBasis ℝ E).addHaar ≤
        ENNReal.ofReal P.densityBound *
          (Module.finBasis ℝ E).addHaar (P.L ⁻¹' (S ∩ (P.V₀ : Set F))) := by
    calc ∫⁻ y in extChartAt I P.center '' ((pieceMap P ⁻¹' S) ∩ A),
            ENNReal.ofReal (chartVolumeDensity (I := I) P.center ((extChartAt I P.center).symm y)) *
              1 ∂(Module.finBasis ℝ E).addHaar
        ≤ ∫⁻ _y in extChartAt I P.center '' ((pieceMap P ⁻¹' S) ∩ A),
            ENNReal.ofReal P.densityBound ∂(Module.finBasis ℝ E).addHaar := by
          refine setLIntegral_mono_ae' ?_ (Filter.Eventually.of_forall fun y hy ↦ ?_)
          · exact ((hψ_meas hS).inter hA_meas).image_extChartAt P.center
              (inter_subset_right.trans hA_src)
          · rw [mul_one]
            obtain ⟨x, ⟨_, hxA⟩, rfl⟩ := hy
            have hxU := hAU hxA
            rw [P.hU_eq] at hxU
            have hy_ball : extChartAt I P.center x ∈ ball (extChartAt I P.center P.center) P.r := by
              have h := P.hV_ball _ hxU.2
              rwa [P.L.symm_apply_apply] at h
            exact ENNReal.ofReal_le_ofReal (P.hdensity_le _ hy_ball)
      _ = ENNReal.ofReal P.densityBound *
            (Module.finBasis ℝ E).addHaar (extChartAt I P.center '' ((pieceMap P ⁻¹' S) ∩ A)) := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal P.densityBound *
            (Module.finBasis ℝ E).addHaar (P.L ⁻¹' (S ∩ (P.V₀ : Set F))) :=
          mul_le_mul_of_nonneg_left (measure_mono himg_sub) bot_le
  refine hbound.trans_eq ?_
  have hL_meas : MeasurableSet (S ∩ (P.V₀ : Set F)) := hS.inter P.V₀.isOpen.measurableSet
  rw [← Measure.map_apply P.L.continuous.measurable hL_meas, hc, smul_apply, ENNReal.smul_def,
    smul_eq_mul, ← mul_assoc]

private def pieceRestrictOp {V : M → ℝ} [IsAdmissiblePotential I M V] {p : M}
    (P : ChartCompactPiece (I := I) (M := M) (V := V) p)
    {A : Set M} (hA_meas : MeasurableSet A) (hAU : A ⊆ P.U) :
    WeightedSobolevH1 I M V →L[ℝ] Lp ℝ 2 ((riemannianVolume I M).restrict A) :=
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hVO : P.V₀ ≤ P.Ω := SetLike.coe_subset_coe.mp (subset_closure.trans P.hV_cl)
  let R_val : W1p volume P.Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (P.V₀ : Set F)) :=
    (W1p.valueL (mu := volume) (Omega := P.V₀) (p := 2)).comp (W1p.restrictL hVO)
  have hspec := (piece_map_le_smul P hA_meas hAU).choose_spec
  let Q : Lp ℝ 2 (volume.restrict (P.V₀ : Set F)) →L[ℝ]
      Lp ℝ 2 ((riemannianVolume I M).restrict A) :=
    Lp.compOfMapLeSmul ℝ (measurable_pieceMap P) hspec.1 hspec.2
  Q.comp (R_val.comp P.T)

private def pieceCompactOp {V : M → ℝ} [IsAdmissiblePotential I M V] {p : M}
    (P : ChartCompactPiece (I := I) (M := M) (V := V) p)
    {A : Set M} (hA_meas : MeasurableSet A) (hAU : A ⊆ P.U) :
    WeightedSobolevH1 I M V →L[ℝ] Lp ℝ 2 (riemannianVolume I M) :=
  have hle_univ :
      riemannianVolume I M ≤ (1 : ENNReal) • (riemannianVolume I M).restrict Set.univ := by
    rw [Measure.restrict_univ, one_smul]
  let E_ext : Lp ℝ 2 ((riemannianVolume I M).restrict A) →L[ℝ]
      Lp ℝ 2 (riemannianVolume I M) :=
    (Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top hle_univ).comp
      (extendByZeroLpₗᵢ ℝ (riemannianVolume I M) hA_meas.nullMeasurableSet
        (subset_univ A)).toContinuousLinearMap
  E_ext.comp (pieceRestrictOp P hA_meas hAU)

private lemma isCompactOperator_pieceCompactOp {V : M → ℝ} [IsAdmissiblePotential I M V] {p : M}
    (P : ChartCompactPiece (I := I) (M := M) (V := V) p)
    {A : Set M} (hA_meas : MeasurableSet A) (hAU : A ⊆ P.U) :
    IsCompactOperator (pieceCompactOp P hA_meas hAU) := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hVO : P.V₀ ≤ P.Ω := SetLike.coe_subset_coe.mp (subset_closure.trans P.hV_cl)
  let R_val : W1p volume P.Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (P.V₀ : Set F)) :=
    (W1p.valueL (mu := volume) (Omega := P.V₀) (p := 2)).comp (W1p.restrictL hVO)
  have hspec := (piece_map_le_smul P hA_meas hAU).choose_spec
  let Q : Lp ℝ 2 (volume.restrict (P.V₀ : Set F)) →L[ℝ]
      Lp ℝ 2 ((riemannianVolume I M).restrict A) :=
    Lp.compOfMapLeSmul ℝ (measurable_pieceMap P) hspec.1 hspec.2
  have hle_univ :
      riemannianVolume I M ≤ (1 : ENNReal) • (riemannianVolume I M).restrict Set.univ := by
    rw [Measure.restrict_univ, one_smul]
  let E_ext : Lp ℝ 2 ((riemannianVolume I M).restrict A) →L[ℝ]
      Lp ℝ 2 (riemannianVolume I M) :=
    (Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top hle_univ).comp
      (extendByZeroLpₗᵢ ℝ (riemannianVolume I M) hA_meas.nullMeasurableSet
        (subset_univ A)).toContinuousLinearMap
  have hR : IsCompactOperator R_val := W1p.isCompactOperator_valueL_restrictL P.hV_cpt P.hV_cl
  exact ((hR.comp_clm P.T).clm_comp Q).clm_comp E_ext

private lemma pieceCompactOp_ae_eq_indicator {V : M → ℝ} [IsAdmissiblePotential I M V] {p : M}
    (P : ChartCompactPiece (I := I) (M := M) (V := V) p)
    {A : Set M} (hA_meas : MeasurableSet A) (hAU : A ⊆ P.U) (w : WeightedSobolevH1 I M V) :
    (pieceCompactOp P hA_meas hAU w : M → ℝ) =ᵐ[riemannianVolume I M]
      A.indicator (toL2 w) := by
  classical
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hVO : P.V₀ ≤ P.Ω := SetLike.coe_subset_coe.mp (subset_closure.trans P.hV_cl)
  let R_val : W1p volume P.Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (P.V₀ : Set F)) :=
    (W1p.valueL (mu := volume) (Omega := P.V₀) (p := 2)).comp (W1p.restrictL hVO)
  have hψ_meas : Measurable (pieceMap P) := measurable_pieceMap P
  have hψ_eq : ∀ x ∈ (extChartAt I P.center).source,
      pieceMap P x = P.L (extChartAt I P.center x) := fun x hx ↦ by
    dsimp only [pieceMap]
    exact Set.piecewise_eq_of_mem _ _ _ hx
  have hspec := (piece_map_le_smul P hA_meas hAU).choose_spec
  let Q : Lp ℝ 2 (volume.restrict (P.V₀ : Set F)) →L[ℝ]
      Lp ℝ 2 ((riemannianVolume I M).restrict A) :=
    Lp.compOfMapLeSmul ℝ hψ_meas hspec.1 hspec.2
  have hle_univ :
      riemannianVolume I M ≤ (1 : ENNReal) • (riemannianVolume I M).restrict Set.univ := by
    rw [Measure.restrict_univ, one_smul]
  let E_ext : Lp ℝ 2 ((riemannianVolume I M).restrict A) →L[ℝ]
      Lp ℝ 2 (riemannianVolume I M) :=
    (Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top hle_univ).comp
      (extendByZeroLpₗᵢ ℝ (riemannianVolume I M) hA_meas.nullMeasurableSet
        (subset_univ A)).toContinuousLinearMap
  have hR_ae : R_val (P.T w) =ᵐ[volume.restrict (P.V₀ : Set F)]
      fun y ↦ toL2 w ((extChartAt I P.center).symm (P.L.symm y)) := by
    have h1 := W1p.value_restrictL_ae (mu := volume) (p := 2) hVO (P.T w)
    have h2 := (P.hT_val w).filter_mono (ae_mono (Measure.restrict_mono_set volume hVO))
    filter_upwards [h1, h2] with y hy1 hy2
    simpa only [R_val, ContinuousLinearMap.comp_apply, W1p.valueL_apply] using hy1.trans hy2
  have hQ_ae : Q (R_val (P.T w)) =ᵐ[(riemannianVolume I M).restrict A] toL2 w := by
    have hqmp := QuasiMeasurePreserving.of_map_le_smul hψ_meas hspec.2
    filter_upwards [Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) hψ_meas hspec.1 hspec.2 (R_val (P.T w)),
      hqmp.ae_eq_comp hR_ae, ae_restrict_mem hA_meas] with x h1 h2 hxA
    have hxU := hAU hxA
    rw [P.hU_eq] at hxU
    have hψx : pieceMap P x = P.L (extChartAt I P.center x) := hψ_eq x hxU.1
    change (Q (R_val (P.T w)) : M → ℝ) x = (toL2 w : M → ℝ) x
    have hcomp : (R_val (P.T w) : F → ℝ) (pieceMap P x) =
        toL2 w ((extChartAt I P.center).symm (P.L.symm (pieceMap P x))) := h2
    rw [h1, Function.comp_apply, hcomp, hψx, P.L.symm_apply_apply,
      (extChartAt I P.center).left_inv hxU.1]
  have hE_mem : ∀ᵐ x ∂riemannianVolume I M,
      x ∈ A → E_ext (Q (R_val (P.T w))) x = toL2 w x := by
    have h1 := Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top
      hle_univ
      (extendByZeroLpₗᵢ ℝ (riemannianVolume I M) hA_meas.nullMeasurableSet
        (subset_univ A) (Q (R_val (P.T w))))
    have h2 := (coeFn_extendByZeroLpₗᵢ ℝ hA_meas.nullMeasurableSet (subset_univ A)
      (Q (R_val (P.T w)))).filter_mono
      (ae_mono (Measure.restrict_univ (μ := riemannianVolume I M)).ge)
    have h3 := (ae_restrict_iff' hA_meas).mp hQ_ae
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3 hxA
    change ((Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top hle_univ)
      ((extendByZeroLpₗᵢ ℝ (riemannianVolume I M) hA_meas.nullMeasurableSet (subset_univ A))
        (Q (R_val (P.T w))))) x = (toL2 w) x
    rw [hx1, hx2, indicator_of_mem hxA, hx3 hxA]
  have hE_notMem : ∀ᵐ x ∂riemannianVolume I M,
      x ∉ A → E_ext (Q (R_val (P.T w))) x = 0 := by
    have h1 := Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top
      hle_univ
      (extendByZeroLpₗᵢ ℝ (riemannianVolume I M) hA_meas.nullMeasurableSet
        (subset_univ A) (Q (R_val (P.T w))))
    have h2 := (ae_extendByZeroLpₗᵢ_eq_zero_of_notMem ℝ hA_meas.nullMeasurableSet (subset_univ A)
      (Q (R_val (P.T w)))).filter_mono
      (ae_mono (Measure.restrict_univ (μ := riemannianVolume I M)).ge)
    filter_upwards [h1, h2] with x hx1 hx2 hxA
    change ((Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top hle_univ)
      ((extendByZeroLpₗᵢ ℝ (riemannianVolume I M) hA_meas.nullMeasurableSet (subset_univ A))
        (Q (R_val (P.T w))))) x = 0
    rw [hx1, hx2 hxA]
  have hE_univ : (E_ext (Q (R_val (P.T w))) : M → ℝ) =ᵐ[riemannianVolume I M]
      A.indicator (toL2 w) := by
    filter_upwards [hE_mem, hE_notMem] with x hmem hnot
    by_cases hxA : x ∈ A
    · rw [hmem hxA, indicator_of_mem hxA]
    · rw [hnot hxA, indicator_of_notMem hxA]
  dsimp only [pieceCompactOp, pieceRestrictOp]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  exact hE_univ

/-- **Local Rellich–Kondrachov compactness on precompact measurable sets** without compactness of
`M`: for any measurable `A ⊆ M` with compact closure, multiplication by `1_A` defines a compact
operator `WeightedSobolevH1 I M V →L[ℝ] L²(M, dV)`. -/
theorem isCompactOperator_indicator_precompact_toL2 [I.Boundaryless] {V : M → ℝ}
    [IsAdmissiblePotential I M V] {A : Set M} (hA_meas : MeasurableSet A)
    (hA_cpt : IsCompact (closure A)) :
    ∃ K : WeightedSobolevH1 I M V →L[ℝ] Lp ℝ 2 (riemannianVolume I M),
      IsCompactOperator K ∧
      ∀ w, (K w : M → ℝ) =ᵐ[riemannianVolume I M] A.indicator (toL2 w) := by
  classical
  let P : (p : M) → ChartCompactPiece (I := I) (M := M) (V := V) p :=
    fun p ↦ Classical.choice (exists_chartCompactPiece p)
  obtain ⟨s, hs⟩ := hA_cpt.elim_finite_subcover (fun p : M ↦ (P p).U)
    (fun p ↦ (P p).hU_open) fun x _ ↦ Set.mem_iUnion.mpr ⟨x, (P x).hp_mem⟩
  let e : Fin s.card ≃ s := s.equivFin.symm
  let U : Fin s.card → Set M := fun i ↦ (P (e i).1).U
  let A_piece : Fin s.card → Set M := fun i ↦ (A ∩ U i) \ ⋃ j ∈ Finset.Iio i, U j
  have hA_piece_meas : ∀ i, MeasurableSet (A_piece i) := fun i ↦
    (hA_meas.inter (P (e i).1).hU_open.measurableSet).diff
      (MeasurableSet.biUnion (Finset.countable_toSet _) fun j _ ↦ (P (e j).1).hU_open.measurableSet)
  have hA_piece_U : ∀ i, A_piece i ⊆ U i := fun _ ↦ sdiff_subset.trans inter_subset_right
  have hA_piece_A : ∀ i, A_piece i ⊆ A := fun _ ↦ sdiff_subset.trans inter_subset_left
  have hA_disj : Pairwise fun i j ↦ Disjoint (A_piece i) (A_piece j) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · rw [Set.disjoint_left]
      intro x hxi hxj
      exact hxj.2 (Set.mem_biUnion (Finset.mem_Iio.mpr hlt) (hA_piece_U i hxi))
    · rw [Set.disjoint_right]
      intro x hxj hxi
      exact hxi.2 (Set.mem_biUnion (Finset.mem_Iio.mpr hlt) (hA_piece_U j hxj))
  have hA_union : ⋃ i, A_piece i = A := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hxA ↦ ?_⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact hA_piece_A i hi
    · have hxU : ∃ i : Fin s.card, x ∈ U i := by
        have hx_cov : x ∈ ⋃ p ∈ s, (P p).U := hs (subset_closure hxA)
        simp only [Set.mem_iUnion, exists_prop] at hx_cov
        obtain ⟨p, hp, hxp⟩ := hx_cov
        refine ⟨e.symm ⟨p, hp⟩, ?_⟩
        change x ∈ (P (e (e.symm ⟨p, hp⟩)).1).U
        rw [e.apply_symm_apply]
        exact hxp
      let i₀ := Fin.find (fun i ↦ x ∈ U i) hxU
      refine Set.mem_iUnion.mpr ⟨i₀, ⟨hxA, Fin.find_spec hxU⟩, ?_⟩
      simp only [Set.mem_iUnion, Finset.mem_Iio, exists_prop, not_exists, not_and]
      intro j hj hxj
      exact Fin.find_min hxU hj hxj
  let K_piece : Fin s.card → (WeightedSobolevH1 I M V →L[ℝ] Lp ℝ 2 (riemannianVolume I M)) :=
    fun i ↦ pieceCompactOp (P (e i).1) (hA_piece_meas i) (hA_piece_U i)
  have hK_compact : ∀ i, IsCompactOperator (K_piece i) := fun i ↦
    isCompactOperator_pieceCompactOp (P (e i).1) (hA_piece_meas i) (hA_piece_U i)
  let K : WeightedSobolevH1 I M V →L[ℝ] Lp ℝ 2 (riemannianVolume I M) := ∑ i : Fin s.card, K_piece i
  refine ⟨K, ?_, fun w ↦ ?_⟩
  · have hrec : ∀ t : Finset (Fin s.card),
        IsCompactOperator (∑ i ∈ t, K_piece i : WeightedSobolevH1 I M V →L[ℝ] _) := fun t ↦ by
      induction t using Finset.induction_on with
      | empty =>
        simpa using isCompactOperator_zero (M₁ := WeightedSobolevH1 I M V)
          (M₂ := Lp ℝ 2 (riemannianVolume I M))
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha]
        simpa only [FunLike.coe_add] using (hK_compact a).add ih
    exact hrec Finset.univ
  · have hae_K : ∀ i : Fin s.card, (K_piece i w : M → ℝ) =ᵐ[riemannianVolume I M]
        (A_piece i).indicator (toL2 w) :=
      fun i ↦ pieceCompactOp_ae_eq_indicator (P (e i).1) (hA_piece_meas i) (hA_piece_U i) w
    have hae_all : ∀ᵐ x ∂riemannianVolume I M,
        ∀ i : Fin s.card, (K_piece i w : M → ℝ) x = (A_piece i).indicator (toL2 w) x :=
      ae_all_iff.mpr hae_K
    have hsum_coe : (↑(K w) : M → ℝ) =ᵐ[riemannianVolume I M]
        ∑ i : Fin s.card, (K_piece i w : M → ℝ) := by
      change (↑((∑ i : Fin s.card, K_piece i) w) : M → ℝ) =ᵐ[riemannianVolume I M] _
      rw [sum_apply]
      have hrec : ∀ t : Finset (Fin s.card),
          (↑(∑ i ∈ t, K_piece i w) : M → ℝ) =ᵐ[riemannianVolume I M]
            ∑ i ∈ t, (K_piece i w : M → ℝ) := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => simpa using Lp.coeFn_zero ℝ 2 (riemannianVolume I M)
        | @insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add (K_piece a w) (∑ i ∈ t, K_piece i w), ih] with x hx1 hx2
          rw [hx1, Pi.add_apply, hx2]; rfl
      exact hrec Finset.univ
    filter_upwards [hsum_coe, hae_all] with x hx1 hx2
    rw [hx1, Finset.sum_apply]
    have hsum_ind : ∑ i : Fin s.card, (A_piece i).indicator (toL2 w) x =
        A.indicator (toL2 w) x := by
      by_cases hxA : x ∈ A
      · have hx_mem : x ∈ ⋃ i, A_piece i := hA_union.symm ▸ hxA
        obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hx_mem
        rw [indicator_of_mem hxA, Finset.sum_eq_single i₀]
        · exact indicator_of_mem hi₀ _
        · intro j _ hji
          exact indicator_of_notMem (Set.disjoint_left.mp (hA_disj hji.symm) hi₀) _
        · intro hi; exact absurd (Finset.mem_univ i₀) hi
      · rw [indicator_of_notMem hxA]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        exact indicator_of_notMem (fun hi ↦ hxA (hA_piece_A i hi)) (toL2 (V := V) w)
    calc ∑ i : Fin s.card, (K_piece i w : M → ℝ) x
        = ∑ i : Fin s.card, (A_piece i).indicator (toL2 w) x :=
          Finset.sum_congr rfl fun i _ ↦ hx2 i
      _ = A.indicator (toL2 w) x := hsum_ind

end PrecompactIndicator

/-- Specialization of `isCompactOperator_indicator_precompact_toL2` to a metric ball `B(σ₀, R)` in
a proper Riemannian manifold. -/
theorem isCompactOperator_indicator_ball_toL2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {M : Type*} [PseudoMetricSpace M] [ProperSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {V : M → ℝ} [IsAdmissiblePotential I M V] (σ₀ : M) (R : ℝ) :
    ∃ K : WeightedSobolevH1 I M V →L[ℝ] Lp ℝ 2 (riemannianVolume I M),
      IsCompactOperator K ∧
      ∀ w, (K w : M → ℝ) =ᵐ[riemannianVolume I M] (Metric.ball σ₀ R).indicator (toL2 w) :=
  isCompactOperator_indicator_precompact_toL2 Metric.isOpen_ball.measurableSet
    ((isCompact_closedBall σ₀ R).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall)

section CoerciveCompactness

/-- **Coercive tail estimate:** if `V(x) → +∞` as `dist σ₀ x → +∞`, then for every `C > 0`
there exists `R > 0` such that `V ≥ C` outside `B(σ₀, R)` and any operator representing
`1_{B(σ₀, R)} · toL2` approximates `toL2` within `C^{-1/2}` in operator norm. -/
theorem norm_toL2_sub_indicator_ball_le_of_coercive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {V : M → ℝ} [hV : IsAdmissiblePotential I M V]
    {C : ℝ} (hC : 0 < C) {σ₀ : M}
    (hcoerc : Tendsto V (Filter.comap (dist σ₀) atTop) atTop) :
    ∃ R > 0, (∀ x, R ≤ dist σ₀ x → C ≤ V x) ∧
      ∀ (K_R : WeightedSobolevH1 I M V →L[ℝ] Lp ℝ 2 (riemannianVolume I M)),
        (∀ w, (K_R w : M → ℝ) =ᵐ[riemannianVolume I M]
          (Metric.ball σ₀ R).indicator (toL2 w)) →
        ∀ w, ‖toL2 w - K_R w‖ ≤ Real.sqrt C⁻¹ * ‖w‖ := by
  have hev : ∀ᶠ x in Filter.comap (dist σ₀) atTop, C ≤ V x :=
    hcoerc.eventually (Filter.eventually_ge_atTop C)
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_comap.mp hev)
  let R := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hR_bound : ∀ x, R ≤ dist σ₀ x → C ≤ V x := fun x hx ↦
    hR₀ (dist σ₀ x) ((le_max_left R₀ 1).trans hx) x rfl
  refine ⟨R, hR_pos, hR_bound, fun K_R hKR w ↦ ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    mul_pow, Real.sq_sqrt (inv_nonneg.2 hC.le), inv_mul_eq_div, le_div_iff₀ hC, mul_comm]
  have hsub_ae : (⇑(toL2 w - K_R w) : M → ℝ) =ᵐ[riemannianVolume I M]
      (Metric.ball σ₀ R)ᶜ.indicator (toL2 w) := by
    filter_upwards [Lp.coeFn_sub (toL2 w) (K_R w), hKR w] with x h1 h2
    rw [h1, Pi.sub_apply, h2]
    by_cases hx : x ∈ Metric.ball σ₀ R
    · rw [indicator_of_mem hx, sub_self, indicator_of_notMem (Set.notMem_compl_iff.2 hx)]
    · rw [indicator_of_notMem hx, sub_zero, indicator_of_mem hx]
  have hsq_eq : ‖toL2 w - K_R w‖ ^ 2 =
      ∫ x, ‖(toL2 w - K_R w) x‖ ^ 2 ∂riemannianVolume I M :=
    (Lp.integral_norm_sq_eq_norm_sq (toL2 w - K_R w)).symm
  have hint_lhs : Integrable (fun x ↦ C * ‖(toL2 w - K_R w) x‖ ^ 2) (riemannianVolume I M) :=
    ((Lp.memLp (toL2 w - K_R w)).integrable_norm_pow two_ne_zero).const_mul C
  have hae_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (V x)) (riemannianVolume I M) :=
    (IsAdmissiblePotential.aestronglyMeasurable
      (I := I) (M := M) (V := V)).aemeasurable.ennreal_ofReal
  have hint_rhs : Integrable (fun x ↦ V x * (toL2 w x * toL2 w x)) (riemannianVolume I M) := by
    have hwd : Integrable (fun x ↦ (ENNReal.ofReal (V x)).toReal •
          (toWeightedL2 w x * toWeightedL2 w x)) (riemannianVolume I M) := by
      have h1 : Integrable (fun x ↦ toWeightedL2 w x * toWeightedL2 w x) (weightedMeasure I M V) :=
        (L2.integrable_inner (𝕜 := ℝ) (toWeightedL2 w) (toWeightedL2 w)).congr
          (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [RCLike.inner_apply, conj_trivial])
      have h1' : Integrable (fun x ↦ toWeightedL2 w x * toWeightedL2 w x)
          ((riemannianVolume I M).withDensity (fun x ↦ ENNReal.ofReal (V x))) :=
        (congrArg (fun m ↦ Integrable (fun x ↦ toWeightedL2 w x * toWeightedL2 w x) m)
          (weightedMeasure_def I M V)).mp h1
      exact (integrable_withDensity_iff_integrable_smul₀' hae_meas
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp h1'
    refine hwd.congr ?_
    filter_upwards [IsAdmissiblePotential.ae_nonneg (I := I) (M := M) (V := V),
      toWeightedL2_ae_eq_toL2 w] with _ hVx hw
    rw [ENNReal.toReal_ofReal hVx, smul_eq_mul, hw]
  have hmono : ∫ x, C * ‖(toL2 w - K_R w) x‖ ^ 2 ∂riemannianVolume I M ≤
      ∫ x, V x * (toL2 w x * toL2 w x) ∂riemannianVolume I M := by
    refine integral_mono_ae hint_lhs hint_rhs ?_
    filter_upwards [hsub_ae, IsAdmissiblePotential.ae_nonneg (I := I) (M := M) (V := V)]
      with x hx hVx
    have hsub_pt : (toL2 w - K_R w) x = (Metric.ball σ₀ R)ᶜ.indicator (toL2 w) x := hx
    rw [hsub_pt, Real.norm_eq_abs, sq_abs]
    by_cases hxB : x ∈ Metric.ball σ₀ R
    · have hind0 : (Metric.ball σ₀ R)ᶜ.indicator (toL2 w) x = 0 :=
        Set.indicator_of_notMem (Set.notMem_compl_iff.2 hxB) (toL2 w)
      rw [hind0, zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg hVx (mul_self_nonneg (toL2 w x))
    · have hR_le : R ≤ dist σ₀ x := by
        rw [Metric.mem_ball, dist_comm] at hxB
        exact le_of_not_gt hxB
      have hind1 : (Metric.ball σ₀ R)ᶜ.indicator (toL2 w) x = toL2 w x :=
        Set.indicator_of_mem (Set.mem_compl hxB) (toL2 w)
      have hC_le : C ≤ V x := hR_bound x hR_le
      rw [hind1, ← sq (toL2 w x)]
      exact mul_le_mul_of_nonneg_right hC_le (sq_nonneg (toL2 w x))
  have hpot_le : potentialForm w w ≤ ‖w‖ ^ 2 := by
    have hnorm := inner_eq_dirichletForm_add_potentialForm w w
    have hdir : 0 ≤ dirichletForm w w :=
      induction_on w (isClosed_le continuous_const (by fun_prop)) fun _ ↦ by
        rw [dirichletForm_ofSmoothCompact]
        exact integral_nonneg fun _ ↦ real_inner_self_nonneg
    rw [real_inner_self_eq_norm_sq] at hnorm
    linarith
  calc C * ‖toL2 w - K_R w‖ ^ 2
      = ∫ x, C * ‖(toL2 w - K_R w) x‖ ^ 2 ∂riemannianVolume I M := by
        rw [hsq_eq, integral_const_mul]
    _ ≤ ∫ x, V x * (toL2 w x * toL2 w x) ∂riemannianVolume I M := hmono
    _ = potentialForm w w := (potentialForm_eq_integral w w).symm
    _ ≤ ‖w‖ ^ 2 := hpot_le

/-- **Global Rellich–Kondrachov compactness under coercive potential:** on a proper boundaryless
Riemannian manifold `(M, g)`, if `V(x) → +∞` as `dist σ₀ x → +∞`, then
`toL2 : H¹_V(M) →L[ℝ] L²(M, dV)` is a compact operator. -/
theorem isCompactOperator_toL2_of_coercive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [PseudoMetricSpace M] [ProperSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {V : M → ℝ} [IsAdmissiblePotential I M V] {σ₀ : M}
    (hcoerc : Tendsto V (Filter.comap (dist σ₀) atTop) atTop) :
    IsCompactOperator (toL2 (I := I) (M := M) (V := V)) := by
  have hex (n : ℕ) : ∃ K : WeightedSobolevH1 I M V →L[ℝ] Lp ℝ 2 (riemannianVolume I M),
      IsCompactOperator K ∧ ∀ w, ‖toL2 w - K w‖ ≤ Real.sqrt ((n : ℝ) + 1)⁻¹ * ‖w‖ := by
    obtain ⟨R, _, _, htail⟩ := norm_toL2_sub_indicator_ball_le_of_coercive (I := I) (M := M)
      (V := V) (C := (n : ℝ) + 1) (by positivity) hcoerc
    obtain ⟨K, hK_comp, hK_ind⟩ :=
      isCompactOperator_indicator_ball_toL2 (I := I) (M := M) (V := V) σ₀ R
    exact ⟨K, hK_comp, htail K hK_ind⟩
  choose K hK_comp hK_bound using hex
  have hnorm_lim : Tendsto (fun n : ℕ ↦ ‖K n - toL2 (I := I) (M := M) (V := V)‖) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) + 1)⁻¹) atTop (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).comp h0
      rwa [Real.sqrt_zero] at h1
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun w ↦ ?_
    rw [sub_apply, norm_sub_rev]
    exact hK_bound n w
  have hlim_op : Tendsto K atTop (𝓝 (toL2 (I := I) (M := M) (V := V))) :=
    tendsto_iff_norm_sub_tendsto_zero.2 hnorm_lim
  exact isCompactOperator_of_tendsto hlim_op (Filter.Eventually.of_forall hK_comp)

end CoerciveCompactness

section SubcriticalInterpolation

/-- **Subcritical compact weighted Sobolev embedding from critical `L^{2*}` boundedness and
compact `L²` embedding:** if `d > 2`, `toL2` is compact, and a continuous linear operator
`T_crit : H¹_V(M) →L[ℝ] L^{2*}(M, dV)` agrees almost everywhere with `toL2`, then
`HasCompactWeightedSobolevEmbedding I M d V` holds. -/
theorem hasCompactWeightedSobolevEmbedding_of_critical_and_compactL2
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {d : ℕ} (hd : 2 < d) {V : M → ℝ} [IsAdmissiblePotential I M V]
    [Fact (1 ≤ ENNReal.ofReal (sobolevCriticalExp d))]
    (T_crit : WeightedSobolevH1 I M V →L[ℝ]
      Lp ℝ (ENNReal.ofReal (sobolevCriticalExp d)) (riemannianVolume I M))
    (hT_crit : ∀ w, (T_crit w : M → ℝ) =ᵐ[riemannianVolume I M] toL2 w)
    (hL2_comp : IsCompactOperator (toL2 (I := I) (M := M) (V := V))) :
    HasCompactWeightedSobolevEmbedding I M d V := by
  let μ := riemannianVolume I M
  let J : WeightedSobolevH1 I M V →L[ℝ] Lp ℝ 2 μ := toL2 (I := I) (M := M) (V := V)
  let pStar : ℝ := sobolevCriticalExp d
  have hpStar_gt : 2 < pStar := two_lt_sobolevCriticalExp hd
  have h2_eq : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  have hmem_q : ∀ (q : ℝ), q ∈ Set.Icc 2 pStar → ∀ w : WeightedSobolevH1 I M V,
      MemLp (J w : M → ℝ) (ENNReal.ofReal q) μ := fun q hq w ↦ by
    have h2 : MemLp (J w : M → ℝ) 2 μ := Lp.memLp (J w)
    have hp : MemLp (J w : M → ℝ) (ENNReal.ofReal pStar) μ :=
      (Lp.memLp (T_crit w)).ae_eq (hT_crit w)
    have hle1 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := h2_eq ▸ ENNReal.ofReal_le_ofReal hq.1
    have hle2 : ENNReal.ofReal q ≤ ENNReal.ofReal pStar := ENNReal.ofReal_le_ofReal hq.2
    exact h2.of_le_of_le hp two_ne_zero hle1 hle2
  let embedLin : ∀ (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)], q ∈ Set.Icc 2 pStar →
      WeightedSobolevH1 I M V →ₗ[ℝ] Lp ℝ (ENNReal.ofReal q) μ := fun q _ hq ↦
    { toFun w := (hmem_q q hq w).toLp (J w)
      map_add' w₁ w₂ := Lp.ext (by
        filter_upwards [(hmem_q q hq (w₁ + w₂)).coeFn_toLp,
          Lp.coeFn_add ((hmem_q q hq w₁).toLp (J w₁)) ((hmem_q q hq w₂).toLp (J w₂)),
          (hmem_q q hq w₁).coeFn_toLp, (hmem_q q hq w₂).coeFn_toLp,
          Lp.coeFn_add (J w₁) (J w₂)] with _ h1 h2 h3 h4 h5
        rw [h1, map_add, h5, Pi.add_apply, h2, Pi.add_apply, h3, h4])
      map_smul' c w := Lp.ext (by
        filter_upwards [(hmem_q q hq (c • w)).coeFn_toLp,
          Lp.coeFn_smul c ((hmem_q q hq w).toLp (J w)),
          (hmem_q q hq w).coeFn_toLp, Lp.coeFn_smul c (J w)] with _ h1 h2 h3 h4
        rw [RingHom.id_apply, h1, map_smul, h4, Pi.smul_apply, h2, Pi.smul_apply, h3]) }
  let embed : ∀ (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)], q ∈ Set.Icc 2 pStar →
      WeightedSobolevH1 I M V →L[ℝ] Lp ℝ (ENNReal.ofReal q) μ := fun q _ hq ↦
    (embedLin q hq).mkContinuous (max ‖J‖ ‖T_crit‖) fun w ↦ by
      have hle1 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := h2_eq ▸ ENNReal.ofReal_le_ofReal hq.1
      have hle2 : ENNReal.ofReal q ≤ ENNReal.ofReal pStar := ENNReal.ofReal_le_ofReal hq.2
      have heLp : eLpNorm (J w : M → ℝ) (ENNReal.ofReal q) μ ≤
          max (eLpNorm (J w : M → ℝ) 2 μ)
            (eLpNorm (J w : M → ℝ) (ENNReal.ofReal pStar) μ) :=
        eLpNorm_le_max_of_le_of_le two_ne_zero hle1 hle2
      have hcrit_eq : eLpNorm (J w : M → ℝ) (ENNReal.ofReal pStar) μ =
          eLpNorm (T_crit w : M → ℝ) (ENNReal.ofReal pStar) μ :=
        eLpNorm_congr_ae (hT_crit w).symm
      rw [hcrit_eq] at heLp
      have hne_top : max (eLpNorm (J w : M → ℝ) 2 μ)
          (eLpNorm (T_crit w : M → ℝ) (ENNReal.ofReal pStar) μ) ≠ ⊤ :=
        max_ne_top (Lp.eLpNorm_ne_top (J w)) (Lp.eLpNorm_ne_top (T_crit w))
      change ‖(hmem_q q hq w).toLp (J w)‖ ≤ max ‖J‖ ‖T_crit‖ * ‖w‖
      rw [Lp.norm_toLp]
      refine (ENNReal.toReal_mono hne_top heLp).trans ?_
      have htoReal_max :
          (max (eLpNorm (J w : M → ℝ) 2 μ)
            (eLpNorm (T_crit w : M → ℝ) (ENNReal.ofReal pStar) μ)).toReal =
            max ‖J w‖ ‖T_crit w‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        rcases le_total (eLpNorm (J w : M → ℝ) 2 μ)
            (eLpNorm (T_crit w : M → ℝ) (ENNReal.ofReal pStar) μ) with h | h
        · rw [max_eq_right h, max_eq_right (ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) h)]
        · rw [max_eq_left h, max_eq_left (ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) h)]
      rw [htoReal_max, max_mul_of_nonneg _ _ (norm_nonneg w)]
      exact max_le_max (J.le_opNorm w) (T_crit.le_opNorm w)
  have h_ae : ∀ (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] (hq : q ∈ Set.Icc 2 pStar)
      (w : WeightedSobolevH1 I M V), (embed q hq w : M → ℝ) =ᵐ[μ] (J w : M → ℝ) :=
    fun q _ hq w ↦ (hmem_q q hq w).coeFn_toLp
  rw [hasCompactWeightedSobolevEmbedding_iff]
  refine ⟨embed, h_ae, fun q _ hq hq_lt ↦ ?_⟩
  let θ : ℝ := (1 / 2 - 1 / q) / (1 / 2 - 1 / pStar)
  have hq_pos : 0 < q := lt_of_lt_of_le two_pos hq.1
  have hpStar_pos : 0 < pStar := lt_trans two_pos hpStar_gt
  have hden_pos : 0 < 1 / 2 - 1 / pStar :=
    sub_pos.2 (one_div_lt_one_div_of_lt two_pos hpStar_gt)
  have hnum_nonneg : 0 ≤ 1 / 2 - 1 / q :=
    sub_nonneg.2 (one_div_le_one_div_of_le two_pos hq.1)
  have hnum_lt : 1 / 2 - 1 / q < 1 / 2 - 1 / pStar := by
    have : 1 / pStar < 1 / q := one_div_lt_one_div_of_lt hq_pos hq_lt
    linarith
  have hθ_nonneg : 0 ≤ θ := div_nonneg hnum_nonneg hden_pos.le
  have hθ_lt : θ < 1 := (div_lt_one hden_pos).2 hnum_lt
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ_nonneg, hθ_lt.le⟩
  have h1mθ_pos : 0 < 1 - θ := sub_pos.2 hθ_lt
  have hexp : (ENNReal.ofReal q)⁻¹ =
      ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (ENNReal.ofReal pStar)⁻¹ := by
    rw [← h2_eq, ← ENNReal.ofReal_inv_of_pos hq_pos, ← ENNReal.ofReal_inv_of_pos two_pos,
      ← ENNReal.ofReal_inv_of_pos hpStar_pos, ← ENNReal.ofReal_mul h1mθ_pos.le,
      ← ENNReal.ofReal_mul hθ_nonneg,
      ← ENNReal.ofReal_add (mul_nonneg h1mθ_pos.le (by positivity))
        (mul_nonneg hθ_nonneg (by positivity))]
    congr 1
    dsimp only [θ]
    field_simp
    ring
  have hinterp (u v : WeightedSobolevH1 I M V) :
      ‖embed q hq u - embed q hq v‖ ≤
        ‖J u - J v‖ ^ (1 - θ) * ‖T_crit u - T_crit v‖ ^ θ := by
    rw [← map_sub (embed q hq), ← map_sub J, ← map_sub T_crit]
    exact Lp.norm_le_norm_rpow_mul_norm_rpow_of_ae_eq hθ_mem hexp
      (h_ae q hq (u - v)) ((h_ae q hq (u - v)).trans (hT_crit (u - v)).symm)
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    (embed q hq).toLinearMap zero_lt_one).2 ?_
  rw [isCompact_iff_totallyBounded_isComplete]
  refine ⟨TotallyBounded.closure ?_, isClosed_closure.isComplete⟩
  rw [Metric.totallyBounded_iff]
  intro ε hε
  let M₁ : ℝ := (2 * ‖T_crit‖ + 1) ^ θ
  have hM₁_pos : 0 < M₁ := Real.rpow_pos_of_pos (by positivity) θ
  let δ : ℝ := (ε / (2 * M₁)) ^ (1 - θ)⁻¹
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  have hδ_mul : δ ^ (1 - θ) * M₁ = ε / 2 := by
    dsimp only [δ]
    rw [Real.rpow_inv_rpow (by positivity) h1mθ_pos.ne']
    field_simp
  have hL2_tb : TotallyBounded (J '' Metric.closedBall (0 : WeightedSobolevH1 I M V) 1) :=
    (hL2_comp.isCompact_closure_image_closedBall 1).totallyBounded.subset subset_closure
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := Metric.finite_approx_of_totallyBounded hL2_tb δ hδ_pos
  classical
  let g : Lp ℝ 2 μ → Lp ℝ (ENNReal.ofReal q) μ := fun y ↦
    if h : y ∈ J '' Metric.closedBall (0 : WeightedSobolevH1 I M V) 1
    then embed q hq h.choose else 0
  refine ⟨g '' t, ht_fin.image g, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hu_img : J u ∈ J '' Metric.closedBall (0 : WeightedSobolevH1 I M V) 1 := ⟨u, hu, rfl⟩
  obtain ⟨y, hy_t, hy_ball⟩ := Set.mem_iUnion₂.mp (ht_cov hu_img)
  have hy_mem : y ∈ J '' Metric.closedBall (0 : WeightedSobolevH1 I M V) 1 := ht_sub hy_t
  let v : WeightedSobolevH1 I M V := hy_mem.choose
  have hv_mem : v ∈ Metric.closedBall (0 : WeightedSobolevH1 I M V) 1 := hy_mem.choose_spec.1
  have hv_eq : J v = y := hy_mem.choose_spec.2
  have hgy : g y = embed q hq v := by dsimp only [g, v]; split_ifs; rfl
  refine Set.mem_iUnion₂.mpr ⟨g y, ⟨y, hy_t, rfl⟩, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, hgy]
  have hu_norm : ‖u‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hu
  have hv_norm : ‖v‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hv_mem
  have hT_bd : ‖T_crit u - T_crit v‖ ≤ 2 * ‖T_crit‖ + 1 := by
    have h1 : ‖T_crit (u - v)‖ ≤ ‖T_crit‖ * ‖u - v‖ := T_crit.le_opNorm (u - v)
    have h2 : ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
    have h3 : ‖T_crit‖ * ‖u - v‖ ≤ ‖T_crit‖ * (1 + 1) :=
      mul_le_mul_of_nonneg_left (h2.trans (add_le_add hu_norm hv_norm)) (norm_nonneg T_crit)
    rw [← map_sub T_crit]
    linarith [h1.trans h3]
  have hL2_dist : ‖J u - J v‖ < δ := by
    rw [← dist_eq_norm, hv_eq]
    exact Metric.mem_ball.1 hy_ball
  have h1 : ‖J u - J v‖ ^ (1 - θ) ≤ δ ^ (1 - θ) :=
    Real.rpow_le_rpow (norm_nonneg _) hL2_dist.le h1mθ_pos.le
  have h2 : ‖T_crit u - T_crit v‖ ^ θ ≤ M₁ :=
    Real.rpow_le_rpow (norm_nonneg _) hT_bd hθ_nonneg
  calc ‖(embed q hq) u - (embed q hq) v‖
      ≤ ‖J u - J v‖ ^ (1 - θ) * ‖T_crit u - T_crit v‖ ^ θ := hinterp u v
    _ ≤ δ ^ (1 - θ) * M₁ := by gcongr
    _ = ε / 2 := hδ_mul
    _ < ε := half_lt_self hε

end SubcriticalInterpolation

section EuclideanWitness

/-- **Non-vacuity witness on `ℝ³`** under standard Lean axioms: on `EuclideanSpace ℝ (Fin 3)` with
its flat Riemannian metric, the indicator restriction to `Metric.ball 0 1` for `V ≡ 1` is compact
from `H¹_1(ℝ³)` to `L²(ℝ³)`, and `toL2` is globally compact for the coercive harmonic potential
`V(x) = ‖x‖² + 1`. -/
theorem hasCompactWeightedSobolevEmbedding_witness_euclidean_three :
    let E₃ := EuclideanSpace ℝ (Fin 3)
    let _ : IsContinuousRiemannianBundle E₃ (fun x : E₃ ↦ TangentSpace 𝓘(ℝ, E₃) x) :=
      ⟨⟨_, (riemannianMetricVectorSpace E₃).contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
    let _ : IsAdmissiblePotential 𝓘(ℝ, E₃) E₃ (fun _ ↦ (1 : ℝ)) :=
      IsAdmissiblePotential.of_continuous continuous_const ⟨1, zero_lt_one, fun _ ↦ le_rfl⟩
    let V : E₃ → ℝ := fun x ↦ ‖x‖ ^ 2 + 1
    let _ : IsAdmissiblePotential 𝓘(ℝ, E₃) E₃ V :=
      IsAdmissiblePotential.of_continuous ((continuous_norm.pow 2).add continuous_const)
        ⟨1, zero_lt_one, fun _ ↦ le_add_of_nonneg_left (sq_nonneg _)⟩
    (∃ K : WeightedSobolevH1 𝓘(ℝ, E₃) E₃ (fun _ ↦ (1 : ℝ)) →L[ℝ]
        Lp ℝ 2 (riemannianVolume 𝓘(ℝ, E₃) E₃),
      IsCompactOperator K ∧
      ∀ w, (K w : E₃ → ℝ) =ᵐ[riemannianVolume 𝓘(ℝ, E₃) E₃]
        (Metric.ball (0 : E₃) 1).indicator (toL2 w)) ∧
    IsCompactOperator (toL2 (I := 𝓘(ℝ, E₃)) (M := E₃) (V := V)) := by
  intro E₃ _ _ V _
  refine ⟨isCompactOperator_indicator_ball_toL2 (0 : E₃) 1,
    isCompactOperator_toL2_of_coercive (σ₀ := (0 : E₃)) ?_⟩
  change Tendsto (fun x : E₃ ↦ ‖x‖ ^ 2 + 1) (Filter.comap (dist 0) atTop) atTop
  simp_rw [← dist_zero_left]
  exact ((tendsto_pow_atTop two_ne_zero).comp tendsto_comap).atTop_add tendsto_const_nhds

end EuclideanWitness

end PaperLib.RiemannianSobolev

end
