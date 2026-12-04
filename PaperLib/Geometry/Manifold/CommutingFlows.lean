module

public import Mathlib.GroupTheory.NoncommPiCoprod
public import TauCeti.Geometry.Diffeomorphism.Action
public import TauCeti.Geometry.Manifold.Flow.Diffeomorph
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.LieAlgebroid.Tangent

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Topology.Order.Interval

/-!
# Commuting Flows, Multi-Time Flow Actions, and Compact-Fiber Completeness

On a finite-dimensional Hausdorff boundaryless smooth manifold `M`, this module develops the
infinitesimal and global theory of commuting vector-field flows and completeness along compact
invariant fibers:

1. **Flow derivative of vector fields and pushforward invariance**: differentiating the pullback
   `(dφ_{-s})_{φ_s(x)}(Y(φ_s(x)))` of a smooth vector field `Y` along the maximal flow `φ` of `X`
   recovers `(dφ_{-t})_{φ_t(x)}([X, Y](φ_t(x)))`, so `[X, Y] = 0` forces `(dφ_s)_x(Y x) = Y(φ_s x)`
   on `TauCeti.flowDomain X`.
2. **Commuting maximal and global flows**: when `[X, Y] = 0`, the maximal flows of `X` and `Y`
   commute wherever their composites are defined along a time segment, and complete smooth vector
   fields have commuting global diffeomorphism flows.
3. **Smooth `(ι → ℝ)`-action of pairwise-commuting complete vector fields**: a finite family of
   pairwise Lie-commuting complete smooth vector fields generates a jointly smooth additive action
   `Manifold.commutingFlowAction` of `ι → ℝ` by diffeomorphisms, preserving invariant maps and
   carrying commuting vector fields to themselves.
4. **Completeness on compact fibers**: any `C¹` vector field tangent to the fibers of a `C¹` map
   with compact fibers is complete
   (`Manifold.isCompleteVectorField_of_mfderiv_eq_zero_of_isCompact_preimage`).
5. **Non-vacuity and sharpness witnesses**: commuting coordinate translations versus the shear pair
   `∂_x` and `x ∂_y` on `ℝ × ℝ`, whose nonvanishing Lie bracket `∂_y` obstructs flow commutativity.

## Main declarations

- `Manifold.hasDerivAt_mfderiv_flowOf_neg_zero`, `Manifold.hasDerivAt_mfderiv_flowOf_neg`.
- `Manifold.mfderiv_flowOf_neg_apply_of_mlieBracket_eq_zero`,
  `Manifold.mfderiv_flowOf_apply_of_mlieBracket_eq_zero`,
  `Manifold.mfderiv_flowOf_apply_of_bracket_eq_zero`,
  `Manifold.mfderiv_globalFlowDiffeomorph_apply_of_mlieBracket_eq_zero`.
- `Manifold.flowOf_comm_of_mlieBracket_eq_zero`, `Manifold.flowOf_comm_of_bracket_eq_zero`,
  `Manifold.commute_globalFlowDiffeomorph_of_mlieBracket_eq_zero`,
  `Manifold.commute_globalFlowDiffeomorph_of_bracket_eq_zero`.
- `Manifold.commutingFlowAction`, `Manifold.commutingFlowAddAction`,
  `Manifold.contMDiff_commutingFlowAction_uncurry`, `Manifold.mfderiv_commutingFlowAction_apply`,
  `Manifold.mfderiv_commutingFlowAction_comp`,
  `Manifold.apply_commutingFlowAction_of_mfderiv_eq_zero`,
  `Manifold.mfderiv_commutingFlowAction_apply_of_bracket_eq_zero`,
  `Manifold.commutingFlowStabilizer`.
- `Manifold.apply_maximalIntegralCurve_of_mfderiv_eq_zero`,
  `Manifold.apply_flowOf_of_mfderiv_eq_zero`,
  `Manifold.isCompleteVectorField_of_mfderiv_eq_zero_of_isCompact_preimage`.
- `Manifold.planeCoordFieldX`, `Manifold.planeCoordFieldY`, `Manifold.planeShearField`,
  `Manifold.contMDiff_planeCoordFieldX`, `Manifold.contMDiff_planeCoordFieldY`,
  `Manifold.isComplete_planeCoordFieldX`, `Manifold.isComplete_planeCoordFieldY`,
  `Manifold.commute_globalFlowDiffeomorph_planeTranslation`,
  `Manifold.not_commute_flowOf_planeShear`.

## Source correspondence

- John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorems 9.16, 9.42, and 9.44.
-/

public section

noncomputable section

open Bundle Filter Function Set TauCeti VectorField
open scoped ContDiff Manifold Topology

namespace Manifold

section LieCommutingFlows

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

/-- At `s = 0`, the pullback `(dφ_{-s})_{φ_s(x)}(Y(φ_s(x)))` of a smooth vector field `Y` along the
maximal flow `φ` of a smooth vector field `X` has time derivative `mlieBracket I X Y x`. -/
theorem hasDerivAt_mfderiv_flowOf_neg_zero {X Y : (x : M) → TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    HasDerivAt (fun s ↦ mfderiv I I (flowOf X (-s)) (flowOf X s x) (Y (flowOf X s x)))
      (mlieBracket I X Y x) 0 := by
  have hX1 : CMDiff 1 (T% X) := hX.of_le (by simp)
  have hX2 : CMDiff 2 (T% X) := hX.of_le (by simp)
  have hY1 : CMDiff 1 (T% Y) := hY.of_le (by simp)
  set φ := extChartAt I x
  set z₀ : E := φ x
  set ψ : ℝ → M → M := fun u y ↦ flowOf X (-u) y
  set G : ℝ × E → E := fun p ↦ φ (ψ p.1 (φ.symm p.2))
  set V : E → E := mpullbackWithin 𝓘(ℝ, E) I φ.symm X (range I)
  set W : E → E := mpullbackWithin 𝓘(ℝ, E) I φ.symm Y (range I)
  set γ : ℝ → E := fun s ↦ φ (flowOf X s x)
  have hDopen := isOpen_flowDomain hX1
  have h0x : ((0 : ℝ), x) ∈ flowDomain X := mem_flowDomain_zero hX1 x
  have hψ_smooth : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I 2 (uncurry ψ) (0, x) :=
    contMDiffAt_flowOf_comp (n := 2) one_le_two hX2 contMDiffAt_fst.neg contMDiffAt_snd
      (by simpa using h0x)
  have hψ0 (y : M) : ψ 0 y = y := by simp [ψ]
  have hGsmooth : ContDiffAt ℝ 2 G (0, z₀) :=
    TauCeti.Manifold.contDiffAt_extChartAt_family (hψ0 x) hψ_smooth
  have hG0 : (fun z ↦ G (0, z)) =ᶠ[𝓝 z₀] id :=
    TauCeti.Manifold.eventuallyEq_extChartAt_family_of_eq_id (Eventually.of_forall hψ0)
  have hvel_ψ : ∀ᶠ y in 𝓝 x,
      HasMFDerivAt 𝓘(ℝ, ℝ) I (fun u ↦ ψ u y) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight ((-X) (ψ 0 y))) := by
    refine Eventually.of_forall fun y ↦ ?_
    have hopen : {s | (s, y) ∈ flowDomain X} ∈ 𝓝 (0 : ℝ) :=
      (hDopen.preimage (continuous_id.prodMk continuous_const)).mem_nhds (mem_flowDomain_zero hX1 y)
    have hc : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun t ↦ flowOf X t y) (-(0 : ℝ))
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X (flowOf X 0 y))) := by
      rw [neg_zero]
      exact ((isMIntegralCurveOn_flowOf hX1 y).isMIntegralCurveAt hopen).hasMFDerivAt
    have hneg : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ ↦ -u) (0 : ℝ)
        ((1 : ℝ →L[ℝ] ℝ).smulRight (-1 : ℝ)) :=
      (hasDerivAt_id (0 : ℝ)).neg.hasFDerivAt.hasMFDerivAt
    refine (hc.comp (0 : ℝ) hneg).congr_mfderiv (ContinuousLinearMap.ext fun r ↦ ?_)
    let r' : ℝ := r
    change (r' • (-1 : ℝ)) • X (flowOf X 0 y) = r' • -(X (flowOf X (-(0 : ℝ)) y))
    simp only [smul_eq_mul, mul_neg, mul_one, neg_smul, smul_neg]
    congr 3
    rw [neg_zero]
  have hvelG : ∀ᶠ z in 𝓝 z₀, HasDerivAt (fun u ↦ G (u, z))
      (mpullbackWithin 𝓘(ℝ, E) I φ.symm (-X) (range I) z) 0 :=
    eventually_hasDerivAt_extChartAt_family (Eventually.of_forall hψ0) hvel_ψ
  have hV_neg : mpullbackWithin 𝓘(ℝ, E) I φ.symm (-X) (range I) = -V := mpullbackWithin_neg
  rw [hV_neg] at hvelG
  have hVz₀ : V z₀ = X x := mpullbackWithin_extChartAt_symm_self X x
  have hWz₀ : W z₀ = Y x := mpullbackWithin_extChartAt_symm_self Y x
  have hWdiff : DifferentiableAt ℝ W z₀ := by
    have hd : DifferentiableWithinAt ℝ W (φ.symm ⁻¹' univ ∩ range I) z₀ :=
      (hY1.mdifferentiable one_ne_zero x).mdifferentiableWithinAt (s := univ)
        |>.differentiableWithinAt_mpullbackWithin_extChartAt_symm
    rwa [preimage_univ, univ_inter, I.range_eq_univ, differentiableWithinAt_univ] at hd
  have hVdiff : DifferentiableAt ℝ V z₀ := by
    have hd : DifferentiableWithinAt ℝ V (φ.symm ⁻¹' univ ∩ range I) z₀ :=
      (hX1.mdifferentiable one_ne_zero x).mdifferentiableWithinAt (s := univ)
        |>.differentiableWithinAt_mpullbackWithin_extChartAt_symm
    rwa [preimage_univ, univ_inter, I.range_eq_univ, differentiableWithinAt_univ] at hd
  have hγ0 : γ 0 = z₀ := by simp [γ, z₀]
  have hγ_deriv : HasDerivAt γ (V z₀) 0 := by
    have hφ_at : MDifferentiableAt I 𝓘(ℝ, E) φ (flowOf X 0 x) :=
      (flowOf_zero X x).symm ▸ mdifferentiableAt_extChartAt (mem_chart_source H x)
    have hd := hasDerivAt_comp_flowOf hX1 h0x hφ_at
    have hval : ∀ y (hy : y = x), mvfderiv I φ y (X y) = V z₀ := by
      rintro _ rfl
      rw [mvfderiv_apply_eq_mfderiv_apply, TauCeti.mfderiv_extChartAt_eq_id]
      exact hVz₀.symm
    rw [hval (flowOf X 0 x) (flowOf_zero X x)] at hd
    exact hd
  set D : ℝ × E → E →L[ℝ] E := fun p ↦ spatialFDeriv G p.2 p.1
  have hD_diff : DifferentiableAt ℝ D (0, z₀) := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ G) (0, z₀) :=
      (hGsmooth.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have hD_eq : D = ⇑((ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip
        (ContinuousLinearMap.inr ℝ ℝ E)) ∘ fderiv ℝ G := by
      ext p v; simp [D]
    rw [hD_eq]
    exact ((ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip
      (ContinuousLinearMap.inr ℝ ℝ E)).differentiableAt.comp (0, z₀) h1
  have hG_diff_nhds : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), DifferentiableAt ℝ G p :=
    ((hGsmooth.of_le one_le_two).eventually (by simp)).mono fun _ hp ↦
      hp.differentiableAt one_ne_zero
  have hD_time : timeFDeriv D 0 z₀ = -fderiv ℝ V z₀ := by
    have hslice : HasDerivAt (fun u ↦ fderiv ℝ (fun z ↦ G (u, z)) z₀) (fderiv ℝ (-V) z₀) 0 :=
      ContDiffAt.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt
        (by simpa only [minSmoothness_of_isRCLikeNormedField] using hGsmooth) hvelG
    have hev : (fun u ↦ D (u, z₀)) =ᶠ[𝓝 0] fun u ↦ fderiv ℝ (fun z ↦ G (u, z)) z₀ := by
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually hG_diff_nhds]
        with u hu
      exact (fderiv_timeSlice hu).symm
    rw [← (hasDerivAt_parameterCurve hD_diff).deriv, hev.deriv_eq, hslice.deriv, fderiv_neg]
  have hD_space : spatialFDeriv (𝕜 := ℝ) D z₀ (0 : ℝ) = 0 := by
    rw [← fderiv_timeSlice hD_diff]
    have hev : (fun z ↦ D (0, z)) =ᶠ[𝓝 z₀] Function.const E (ContinuousLinearMap.id ℝ E) := by
      obtain ⟨U, hU, hUo, hz₀U⟩ := eventually_nhds_iff.1
        (hG0.and ((continuous_const.prodMk continuous_id).continuousAt.eventually hG_diff_nhds))
      filter_upwards [hUo.mem_nhds hz₀U] with z hz
      have hGz : (fun w ↦ G (0, w)) =ᶠ[𝓝 z] id :=
        eventually_of_mem (hUo.mem_nhds hz) fun w hw ↦ (hU w hw).1
      have hGd0 : DifferentiableAt ℝ G (0, z) := (hU z hz).2
      rw [show D (0, z) = spatialFDeriv G z 0 from rfl, ← fderiv_timeSlice hGd0,
        hGz.fderiv_eq, fderiv_id]
      rfl
    rw [hev.fderiv_eq, fderiv_const]
    rfl
  have hDγ : HasDerivAt (fun s ↦ D (s, γ s)) (-fderiv ℝ V z₀) 0 := by
    have hc := TauCeti.hasDerivAt_comp_prodMk (t := (0 : ℝ)) (hγ0.symm ▸ hD_diff) hγ_deriv
    simpa only [hγ0, hD_time, hD_space, zero_apply, add_zero] using hc
  have hWγ : HasDerivAt (fun s ↦ W (γ s)) (fderiv ℝ W z₀ (V z₀)) 0 := by
    have hWdiff' : DifferentiableAt ℝ W (γ 0) := hγ0.symm ▸ hWdiff
    simpa only [Function.comp_def, hγ0] using hWdiff'.hasFDerivAt.comp_hasDerivAt 0 hγ_deriv
  have hDW := hDγ.clm_apply hWγ
  have hD0 : D (0, γ 0) = ContinuousLinearMap.id ℝ E := by
    rw [hγ0, show D (0, z₀) = spatialFDeriv G z₀ 0 from rfl,
      ← fderiv_timeSlice hG_diff_nhds.self_of_nhds, hG0.fderiv_eq, fderiv_id]
  rw [hD0, hγ0, ContinuousLinearMap.id_apply, neg_apply] at hDW
  have hbr : -fderiv ℝ V z₀ (W z₀) + fderiv ℝ W z₀ (V z₀) = mlieBracket I X Y x := by
    have hlb := lieBracketWithin_mpullbackWithin_extChartAt_symm X Y univ x
    rw [preimage_univ, univ_inter, mlieBracketWithin_univ] at hlb
    change lieBracketWithin ℝ V W (range I) z₀ = mlieBracket I X Y x at hlb
    have hVW : lieBracket ℝ V W z₀ = mlieBracket I X Y x := by
      rwa [I.range_eq_univ, lieBracketWithin_univ] at hlb
    rw [← hVW, VectorField.lieBracket, sub_eq_neg_add]
  rw [hbr] at hDW
  refine hDW.congr_of_eventuallyEq ?_
  have hcont_flow : ContinuousAt (fun s ↦ flowOf X s x) 0 :=
    (mdifferentiableAt_flowOf hX1 h0x).continuousAt
  have hs_dom : ∀ᶠ s in 𝓝 (0 : ℝ), (s, x) ∈ flowDomain X :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hDopen.mem_nhds h0x)
  have hs_src : ∀ᶠ s in 𝓝 (0 : ℝ), flowOf X s x ∈ φ.source :=
    hcont_flow.preimage_mem_nhds
      ((isOpen_extChartAt_source x).mem_nhds (by simp))
  have hs_Gdiff : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ G (s, γ s) := by
    have hG_at : ∀ᶠ p in 𝓝 ((id (0 : ℝ), γ 0) : ℝ × E), DifferentiableAt ℝ G p := by
      simpa only [id_eq, hγ0] using hG_diff_nhds
    exact (continuousAt_id.prodMk hγ_deriv.continuousAt).eventually hG_at
  filter_upwards [hs_dom, hs_src, hs_Gdiff] with s hs hsrc hGd
  set y := flowOf X s x
  have hns : (-s, y) ∈ flowDomain X := neg_mem_flowDomain_flowOf hX1 hs
  have hret : ψ s y = x := flowOf_neg_flowOf hX1 hs
  have hytgt : φ y ∈ φ.target := φ.map_source hsrc
  have hsymm_diff : MDifferentiableAt 𝓘(ℝ, E) I φ.symm (φ y) := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := I) hytgt
    rwa [I.range_eq_univ, mdifferentiableWithinAt_univ] at h
  have hψ_diff : MDifferentiableAt I I (ψ s) y :=
    (contMDiffAt_flowOf_comp le_rfl hX1 contMDiffAt_const contMDiffAt_id hns).mdifferentiableAt
      one_ne_zero
  have hφ_diff : MDifferentiableAt I 𝓘(ℝ, E) φ x :=
    mdifferentiableAt_extChartAt (mem_chart_source H x)
  have hWY : mfderiv 𝓘(ℝ, E) I φ.symm (φ y) (W (φ y)) = Y y := by
    have hinv := isInvertible_mfderivWithin_extChartAt_symm (I := I) hytgt
    rw [I.range_eq_univ, mfderivWithin_univ] at hinv
    have h1 : W (φ y) = (mfderiv 𝓘(ℝ, E) I φ.symm (φ y)).inverse (Y (φ.symm (φ y))) := by
      change (mfderivWithin 𝓘(ℝ, E) I φ.symm (range I) (φ y)).inverse (Y (φ.symm (φ y))) = _
      rw [I.range_eq_univ, mfderivWithin_univ]
    rw [h1, φ.left_inv hsrc]
    exact (hinv.inverse_apply_eq.mp rfl).symm
  have hchain : fderiv ℝ (fun z ↦ G (s, z)) (φ y) (W (φ y)) = (mfderiv I I (ψ s) y (Y y) : E) := by
    have hcomp_eq : (ψ s ∘ φ.symm) (φ y) = x := by
      simpa only [Function.comp_apply, φ.left_inv hsrc] using hret
    have hcomp_diff : MDifferentiableAt 𝓘(ℝ, E) I (ψ s ∘ φ.symm) (φ y) :=
      hψ_diff.comp_of_eq (φ y) hsymm_diff (φ.left_inv hsrc)
    have hc1 := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, E)) (I' := I) (I'' := 𝓘(ℝ, E))
      (φ y) hφ_diff hcomp_diff hcomp_eq (W (φ y))
    have hc2 := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, E)) (I' := I) (I'' := I)
      (φ y) hψ_diff hsymm_diff (φ.left_inv hsrc) (W (φ y))
    have hf : fderiv ℝ (fun z ↦ G (s, z)) (φ y) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ ∘ ψ s ∘ φ.symm) (φ y) :=
      (mfderiv_eq_fderiv (f := φ ∘ ψ s ∘ φ.symm) (x := φ y)).symm
    have hf_apply : fderiv ℝ (fun z ↦ G (s, z)) (φ y) (W (φ y)) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ ∘ ψ s ∘ φ.symm) (φ y) (W (φ y)) :=
      congrArg (fun L : E →L[ℝ] E ↦ L (W (φ y))) hf
    rw [hf_apply, hc1, hc2, hWY, TauCeti.mfderiv_extChartAt_eq_id]
    rfl
  change (mfderiv I I (ψ s) y (Y y) : E) = D (s, φ y) (W (φ y))
  rw [show D (s, φ y) = spatialFDeriv G (φ y) s from rfl, ← fderiv_timeSlice hGd, hchain]

/-- Along the maximal flow `φ` of `X`, the pullback `(dφ_{-s})_{φ_s(x)}(Y(φ_s(x)))` of a smooth
vector field `Y` has time derivative `(dφ_{-t})_{φ_t(x)}(mlieBracket I X Y (φ_t(x)))` at every
`(t, x) ∈ flowDomain X`. -/
theorem hasDerivAt_mfderiv_flowOf_neg {X Y : (x : M) → TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) {t : ℝ} {x : M} (ht : (t, x) ∈ flowDomain X) :
    HasDerivAt (fun s ↦ mfderiv I I (flowOf X (-s)) (flowOf X s x) (Y (flowOf X s x)))
      (mfderiv I I (flowOf X (-t)) (flowOf X t x) (mlieBracket I X Y (flowOf X t x))) t := by
  have hX1 : CMDiff 1 (T% X) := hX.of_le (by simp)
  have hDopen := isOpen_flowDomain hX1
  set z := flowOf X t x
  have hnt : (-t, z) ∈ flowDomain X := neg_mem_flowDomain_flowOf hX1 ht
  let L : E →L[ℝ] E := mfderiv I I (flowOf X (-t)) z
  have h0 := L.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_mfderiv_flowOf_neg_zero hX hY z)
  have hshift : HasDerivAt (fun s ↦ L (mfderiv I I (flowOf X (-(s - t))) (flowOf X (s - t) z)
      (Y (flowOf X (s - t) z)))) (L (mlieBracket I X Y z)) t := by
    have h0' : HasDerivAt (fun s ↦ L (mfderiv I I (flowOf X (-s)) (flowOf X s z)
        (Y (flowOf X s z)))) (L (mlieBracket I X Y z)) (t - t) := by
      rw [sub_self]; exact h0
    exact HasDerivAt.comp_sub_const t t h0'
  refine hshift.congr_of_eventuallyEq ?_
  have hsub : Tendsto (fun s ↦ s - t) (𝓝 t) (𝓝 0) := by
    simpa using (continuous_sub_right t).tendsto t
  have hev_pair : ∀ᶠ p : ℝ × M in 𝓝 ((0 : ℝ), z),
      (-p.1, p.2) ∈ flowDomain X ∧ (-t, flowOf X (-p.1) p.2) ∈ flowDomain X := by
    have h1 : ∀ᶠ p : ℝ × M in 𝓝 ((0 : ℝ), z), (-p.1, p.2) ∈ flowDomain X :=
      (continuous_fst.neg.prodMk continuous_snd).continuousAt.preimage_mem_nhds
        (hDopen.mem_nhds (by simpa using mem_flowDomain_zero hX1 z))
    have h2 : ContinuousAt (fun p : ℝ × M ↦ (-t, flowOf X (-p.1) p.2)) (0, z) :=
      continuousAt_const.prodMk <|
        (contMDiffAt_flowOf_comp le_rfl hX1 contMDiffAt_fst.neg contMDiffAt_snd
          (by simpa using mem_flowDomain_zero hX1 z)).continuousAt
    exact h1.and (h2.preimage_mem_nhds (hDopen.mem_nhds (by simpa [flowOf_zero] using hnt)))
  rw [nhds_prod_eq] at hev_pair
  have huz : ∀ᶠ u in 𝓝 (0 : ℝ), (u, z) ∈ flowDomain X :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (hDopen.mem_nhds (mem_flowDomain_zero hX1 z))
  have hcont_uz : ContinuousAt (fun u ↦ flowOf X u z) 0 :=
    (mdifferentiableAt_flowOf hX1 (mem_flowDomain_zero hX1 z)).continuousAt
  have hev_u : ∀ᶠ u in 𝓝 (0 : ℝ), (u, z) ∈ flowDomain X ∧
      ∀ᶠ y in 𝓝 (flowOf X u z), (-u, y) ∈ flowDomain X ∧ (-t, flowOf X (-u) y) ∈ flowDomain X := by
    obtain ⟨U, hU_mem, V, hV_mem, hUV⟩ := mem_prod_iff.1 hev_pair
    have huV : ∀ᶠ u in 𝓝 (0 : ℝ), flowOf X u z ∈ interior V :=
      hcont_uz.preimage_mem_nhds (mem_interior_iff_mem_nhds.1
        (mem_interior_iff_mem_nhds.2 (by simpa [flowOf_zero] using hV_mem)))
    filter_upwards [huz, hU_mem, huV] with u hu1 huU huV'
    refine ⟨hu1, eventually_of_mem (isOpen_interior.mem_nhds huV') fun y hy ↦ ?_⟩
    exact hUV (mk_mem_prod huU (interior_subset hy))
  filter_upwards [hsub.eventually hev_u] with s ⟨hsz, hy_ev⟩
  have hflow_eq : flowOf X s x = flowOf X (s - t) z := by
    have h := (flowOf_add hX1 ht hsz).2
    rw [add_sub_cancel] at h
    exact h.symm
  have hret_z : flowOf X (-(s - t)) (flowOf X (s - t) z) = z := flowOf_neg_flowOf hX1 hsz
  have hcomp_nhds : flowOf X (-s) =ᶠ[𝓝 (flowOf X (s - t) z)]
      flowOf X (-t) ∘ flowOf X (-(s - t)) := by
    filter_upwards [hy_ev] with y ⟨hy1, hy2⟩
    have h := (flowOf_add hX1 hy1 hy2).2
    have hneg_eq : -(s - t) + -t = -s := by ring
    rw [hneg_eq] at h
    exact h.symm
  have hd_inner : MDifferentiableAt I I (flowOf X (-(s - t))) (flowOf X (s - t) z) :=
    (contMDiffAt_flowOf_comp le_rfl hX1 contMDiffAt_const contMDiffAt_id
      hy_ev.self_of_nhds.1).mdifferentiableAt one_ne_zero
  have hd_outer : MDifferentiableAt I I (flowOf X (-t)) z :=
    (contMDiffAt_flowOf_comp le_rfl hX1 contMDiffAt_const contMDiffAt_id hnt).mdifferentiableAt
      one_ne_zero
  have hm := mfderiv_comp_apply_of_eq (flowOf X (s - t) z) hd_outer hd_inner hret_z
    (Y (flowOf X (s - t) z))
  change mfderiv I I (flowOf X (-s)) (flowOf X s x) (Y (flowOf X s x)) = _
  have hbase : @Eq E (mfderiv I I (flowOf X (-s)) (flowOf X s x) (Y (flowOf X s x)))
      (mfderiv I I (flowOf X (-s)) (flowOf X (s - t) z) (Y (flowOf X (s - t) z))) := by
    rw [hflow_eq]
  rw [hbase, hcomp_nhds.mfderiv_eq]
  exact hm

/-- If `mlieBracket I X Y = 0`, pulling `Y` back along the maximal flow of `X` leaves `Y`
unchanged at the initial point. -/
theorem mfderiv_flowOf_neg_apply_of_mlieBracket_eq_zero {X Y : (x : M) → TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hcomm : mlieBracket I X Y = 0)
    {s : ℝ} {x : M} (hs : (s, x) ∈ flowDomain X) :
    mfderiv I I (flowOf X (-s)) (flowOf X s x) (Y (flowOf X s x)) = Y x := by
  have hX1 : CMDiff 1 (T% X) := hX.of_le (by simp)
  set J : Set ℝ := maximalIntegralCurveInterval X x
  have hJopen : IsOpen J := isOpen_maximalIntegralCurveInterval
  have hJconn : IsPreconnected J := isPreconnected_maximalIntegralCurveInterval
  have h0J : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval hX1.contMDiffAt
  have hsJ : s ∈ J := mem_flowDomain.1 hs
  set f : ℝ → E := fun t ↦ mfderiv I I (flowOf X (-t)) (flowOf X t x) (Y (flowOf X t x))
  have hderiv (t : ℝ) (ht : t ∈ J) : HasDerivAt f 0 t := by
    have hd := hasDerivAt_mfderiv_flowOf_neg hX hY (mem_flowDomain.2 ht)
    rwa [hcomm, Pi.zero_apply, map_zero] at hd
  have hconst := hJopen.is_const_of_deriv_eq_zero hJconn
    (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hderiv t ht).deriv) hsJ h0J
  have hf0 : f 0 = Y x := by
    have hflow0 : flowOf X (-0 : ℝ) = id := by
      rw [neg_zero]; exact funext (flowOf_zero X)
    change mfderiv I I (flowOf X (-0 : ℝ)) (flowOf X 0 x) (Y (flowOf X 0 x)) = Y x
    rw [hflow0]
    have h1 : ∀ y : M, @Eq E (mfderiv I I (id : M → M) y (Y y)) (Y y) := fun y ↦ by
      rw [mfderiv_id]; rfl
    exact (h1 (flowOf X 0 x)).trans (congrArg (fun y ↦ (Y y : E)) (flowOf_zero X x))
  exact hconst.trans hf0

/-- **Pushforward invariance under Lie-commuting maximal flows.** For smooth vector fields `X` and
`Y` satisfying `mlieBracket I X Y = 0`, the differential of the time-`s` map of the maximal flow of
`X` carries `Y x` to `Y (flowOf X s x)` wherever `(s, x) ∈ flowDomain X`. -/
theorem mfderiv_flowOf_apply_of_mlieBracket_eq_zero {X Y : (x : M) → TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hcomm : mlieBracket I X Y = 0)
    {s : ℝ} {x : M} (hs : (s, x) ∈ flowDomain X) :
    mfderiv I I (flowOf X s) x (Y x) = Y (flowOf X s x) := by
  have hX1 : CMDiff 1 (T% X) := hX.of_le (by simp)
  have hDopen := isOpen_flowDomain hX1
  have hns : (-s, flowOf X s x) ∈ flowDomain X := neg_mem_flowDomain_flowOf hX1 hs
  have hret : flowOf X (-s) (flowOf X s x) = x := flowOf_neg_flowOf hX1 hs
  have hid : flowOf X s ∘ flowOf X (-s) =ᶠ[𝓝 (flowOf X s x)] id := by
    have h1 : ∀ᶠ z in 𝓝 (flowOf X s x), (-s, z) ∈ flowDomain X :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hDopen.mem_nhds hns)
    have hcont : ContinuousAt (flowOf X (-s)) (flowOf X s x) :=
      (contMDiffAt_flowOf_comp le_rfl hX1 contMDiffAt_const contMDiffAt_id hns).continuousAt
    have h2 : ∀ᶠ z in 𝓝 (flowOf X s x), (s, flowOf X (-s) z) ∈ flowDomain X :=
      (continuousAt_const.prodMk hcont).preimage_mem_nhds
        (hDopen.mem_nhds (by simpa only [hret] using hs))
    filter_upwards [h1, h2] with z hz1 hz2
    rw [Function.comp_apply, (flowOf_add hX1 hz1 hz2).2, neg_add_cancel, flowOf_zero, id_eq]
  have hd_pos : MDifferentiableAt I I (flowOf X s) x :=
    (contMDiffAt_flowOf_comp le_rfl hX1 contMDiffAt_const contMDiffAt_id hs).mdifferentiableAt
      one_ne_zero
  have hd_neg : MDifferentiableAt I I (flowOf X (-s)) (flowOf X s x) :=
    (contMDiffAt_flowOf_comp le_rfl hX1 contMDiffAt_const contMDiffAt_id hns).mdifferentiableAt
      one_ne_zero
  have hpull := mfderiv_flowOf_neg_apply_of_mlieBracket_eq_zero hX hY hcomm hs
  rw [← hpull]
  have hm := mfderiv_comp_apply_of_eq (flowOf X s x) hd_pos hd_neg hret (Y (flowOf X s x))
  have hid' : @Eq E (mfderiv I I (flowOf X s ∘ flowOf X (-s)) (flowOf X s x) (Y (flowOf X s x)))
      (Y (flowOf X s x)) := by
    rw [hid.mfderiv_eq, mfderiv_id]; rfl
  exact hm.symm.trans hid'

/-- Bundled `ContMDiffSection` form of `mfderiv_flowOf_apply_of_mlieBracket_eq_zero`: if two smooth
vector fields satisfy `(LieAlgebroid.tangent I M).bracket X Y = 0`, the maximal flow of `X` pushes
`Y` forward to `Y` wherever defined. -/
theorem mfderiv_flowOf_apply_of_bracket_eq_zero
    {X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hcomm : (LieAlgebroid.tangent I M).bracket X Y = 0) {s : ℝ} {x : M}
    (hs : (s, x) ∈ flowDomain X) :
    mfderiv I I (flowOf X s) x (Y x) = Y (flowOf X s x) :=
  mfderiv_flowOf_apply_of_mlieBracket_eq_zero X.contMDiff Y.contMDiff
    (funext fun z ↦ by simpa using congrArg (fun S ↦ S z) hcomm) hs

/-- For a complete smooth vector field `X` commuting with `Y`, every `globalFlowDiffeomorph` of `X`
carries `Y` to `Y`. -/
theorem mfderiv_globalFlowDiffeomorph_apply_of_mlieBracket_eq_zero
    {X Y : (x : M) → TangentSpace I x} (hcX : IsCompleteVectorField X)
    (hX : ContMDiff I I.tangent (⊤ : ℕ∞) (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hY : CMDiff ∞ (T% Y)) (hcomm : mlieBracket I X Y = 0) (s : ℝ) (x : M) :
    mfderiv I I (globalFlowDiffeomorph hcX le_top hX s) x (Y x) =
      Y (globalFlowDiffeomorph hcX le_top hX s x) := by
  have hX1 : CMDiff 1 (T% X) := hX.of_le (by simp)
  have heq : ⇑(globalFlowDiffeomorph hcX le_top hX s) = flowOf X s := by
    rw [coe_globalFlowDiffeomorph, ← flowOf_eq_globalFlow hX1 hcX]
  change @Eq E (mfderiv I I (globalFlowDiffeomorph hcX le_top hX s) x (Y x))
    (Y (globalFlowDiffeomorph hcX le_top hX s x))
  rw [heq]
  exact mfderiv_flowOf_apply_of_mlieBracket_eq_zero hX hY hcomm (hcX.mem_flowDomain s x)

/-- **Lie-commuting maximal flows commute.** Let `X` and `Y` be smooth vector fields with
`mlieBracket I X Y = 0`. If for every `u ∈ Set.uIcc 0 t` the maximal flow of `Y` through `x` is
defined at time `u` and the maximal flow of `X` through `flowOf Y u x` is defined at time `s`, then
`(t, flowOf X s x) ∈ flowDomain Y` and `flowOf Y t (flowOf X s x) = flowOf X s (flowOf Y t x)`. -/
theorem flowOf_comm_of_mlieBracket_eq_zero {X Y : (x : M) → TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hcomm : mlieBracket I X Y = 0)
    {s t : ℝ} {x : M}
    (h : ∀ u ∈ Set.uIcc 0 t, (u, x) ∈ flowDomain Y ∧ (s, flowOf Y u x) ∈ flowDomain X) :
    (t, flowOf X s x) ∈ flowDomain Y ∧
      flowOf Y t (flowOf X s x) = flowOf X s (flowOf Y t x) := by
  have hX1 : CMDiff 1 (T% X) := hX.of_le (by simp)
  have hY1 : CMDiff 1 (T% Y) := hY.of_le (by simp)
  set J : Set ℝ := {u | (u, x) ∈ flowDomain Y ∧ (s, flowOf Y u x) ∈ flowDomain X}
  have hJ : IsOpen J := by
    have hA : IsOpen {u : ℝ | (u, x) ∈ flowDomain Y} :=
      (isOpen_flowDomain hY1).preimage (continuous_id.prodMk continuous_const)
    exact (continuousOn_const.prodMk
      (isMIntegralCurveOn_flowOf hY1 x).continuousOn).isOpen_inter_preimage hA
      (isOpen_flowDomain hX1)
  obtain ⟨a, b, hsub, hab⟩ := hJ.exists_Ioo_subset_of_uIcc_subset h
  have h0 : (0 : ℝ) ∈ Set.Ioo a b := hsub Set.left_mem_uIcc
  have ht : t ∈ Set.Ioo a b := hsub Set.right_mem_uIcc
  have hγ : IsMIntegralCurveOn (flowOf X s ∘ fun u ↦ flowOf Y u x) Y (Set.Ioo a b) :=
    ((isMIntegralCurveOn_flowOf hY1 x).mono fun u hu ↦ (hab hu).1).map_of_mfderiv_eq
      (fun u hu ↦ (contMDiffAt_flowOf_comp (n := 1) le_rfl hX1 contMDiffAt_const contMDiffAt_id
        (hab hu).2).mdifferentiableAt one_ne_zero)
      fun u hu ↦ mfderiv_flowOf_apply_of_mlieBracket_eq_zero hX hY hcomm (hab hu).2
  have hγ0 : (flowOf X s ∘ fun u ↦ flowOf Y u x) 0 = flowOf X s x := by
    rw [Function.comp_apply, flowOf_zero]
  refine ⟨mem_flowDomain.2 (hγ.subset_maximalIntegralCurveInterval h0 hγ0 ht), ?_⟩
  rw [flowOf_apply]
  exact hγ.eqOn_maximalIntegralCurve hY1 h0 hγ0 ht

/-- Bundled `ContMDiffSection` form of `flowOf_comm_of_mlieBracket_eq_zero`. -/
theorem flowOf_comm_of_bracket_eq_zero {X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hcomm : (LieAlgebroid.tangent I M).bracket X Y = 0) {s t : ℝ} {x : M}
    (h : ∀ u ∈ Set.uIcc 0 t, (u, x) ∈ flowDomain Y ∧ (s, flowOf Y u x) ∈ flowDomain X) :
    (t, flowOf X s x) ∈ flowDomain Y ∧
      flowOf Y t (flowOf X s x) = flowOf X s (flowOf Y t x) :=
  flowOf_comm_of_mlieBracket_eq_zero X.contMDiff Y.contMDiff
    (funext fun z ↦ by simpa using congrArg (fun S ↦ S z) hcomm) h

/-- **Complete Lie-commuting vector fields have commuting global diffeomorphism flows.** -/
theorem commute_globalFlowDiffeomorph_of_mlieBracket_eq_zero {X Y : (x : M) → TangentSpace I x}
    (hcX : IsCompleteVectorField X) (hcY : IsCompleteVectorField Y)
    (hX : ContMDiff I I.tangent (⊤ : ℕ∞) (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hY : ContMDiff I I.tangent (⊤ : ℕ∞) (fun y ↦ (⟨y, Y y⟩ : TangentBundle I M)))
    (hcomm : mlieBracket I X Y = 0) (s t : ℝ) :
    Commute (globalFlowDiffeomorph hcX le_top hX s) (globalFlowDiffeomorph hcY le_top hY t) := by
  refine Diffeomorph.ext fun x ↦ ?_
  simp only [Diffeomorph.mul_apply, globalFlowDiffeomorph_apply]
  rw [← flowOf_eq_globalFlow _ hcX, ← flowOf_eq_globalFlow _ hcY]
  exact (flowOf_comm_of_mlieBracket_eq_zero hX hY hcomm
    fun u _ ↦ ⟨hcY.mem_flowDomain u x, hcX.mem_flowDomain s _⟩).2.symm

/-- Bundled `ContMDiffSection` form of `commute_globalFlowDiffeomorph_of_mlieBracket_eq_zero`. -/
theorem commute_globalFlowDiffeomorph_of_bracket_eq_zero
    {X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hcX : IsCompleteVectorField X) (hcY : IsCompleteVectorField Y)
    (hcomm : (LieAlgebroid.tangent I M).bracket X Y = 0) (s t : ℝ) :
    Commute (globalFlowDiffeomorph hcX le_top X.contMDiff s)
      (globalFlowDiffeomorph hcY le_top Y.contMDiff t) :=
  commute_globalFlowDiffeomorph_of_mlieBracket_eq_zero hcX hcY X.contMDiff Y.contMDiff
    (funext fun z ↦ by simpa using congrArg (fun S ↦ S z) hcomm) s t

end LieCommutingFlows

/-! ### Smooth `(ι → ℝ)`-action of pairwise-commuting complete vector fields -/

section CommutingFlowAction

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι]
  {Y : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
  (hcomm : ∀ i j, (LieAlgebroid.tangent I M).bracket (Y i) (Y j) = 0)
  (hc : ∀ i, IsCompleteVectorField (Y i))

include hcomm hc

/-- **Smooth `(ι → ℝ)`-action generated by pairwise-commuting complete vector fields.** Each vector
`v : ι → ℝ` acts on `M` by the composite of the time-`v i` diffeomorphisms of the global flows of
`Y i`, independent of order because the flows commute. -/
def commutingFlowAction : (ι → ℝ) →+ Additive (M ≃ₘ^∞⟮I, I⟯ M) :=
  AddMonoidHom.noncommPiCoprod
    (fun i ↦ globalFlowDiffeomorphHom (hc i) le_top (Y i).contMDiff)
    fun i j _ s t ↦ (addCommute_iff_eq _ _).2 <| Additive.toMul.injective <| by
      simpa only [toMul_add, toMul_globalFlowDiffeomorphHom] using
        (commute_globalFlowDiffeomorph_of_bracket_eq_zero (hc i) (hc j) (hcomm i j) s t).eq

/-- On the `i`-th coordinate axis, `commutingFlowAction` restricts to the global flow of `Y i`. -/
theorem commutingFlowAction_single [DecidableEq ι] (i : ι) (t : ℝ) :
    commutingFlowAction hcomm hc (Pi.single i t) =
      globalFlowDiffeomorphHom (hc i) le_top (Y i).contMDiff t :=
  AddMonoidHom.noncommPiCoprod_single (N := fun _ ↦ ℝ) _ i t

/-- Pointwise evaluation of `commutingFlowAction` on `Pi.single i t`. -/
theorem commutingFlowAction_single_apply [DecidableEq ι] (i : ι) (t : ℝ) (x : M) :
    (commutingFlowAction hcomm hc (Pi.single i t)).toMul x =
      globalFlow (Y i) ((Y i).contMDiff.of_le (by simp)) (hc i) t x := by
  rw [commutingFlowAction_single hcomm hc i t, toMul_globalFlowDiffeomorphHom,
    globalFlowDiffeomorph_apply]

/-- Uniqueness of `commutingFlowAction`: any additive homomorphism `(ι → ℝ) →+ Additive (Diff(M))`
agreeing with the global flow of `Y i` along each axis equals `commutingFlowAction`. -/
theorem eq_commutingFlowAction [DecidableEq ι] (Φ : (ι → ℝ) →+ Additive (M ≃ₘ^∞⟮I, I⟯ M))
    (hΦ : ∀ i t, Φ (Pi.single i t) = globalFlowDiffeomorphHom (hc i) le_top (Y i).contMDiff t) :
    Φ = commutingFlowAction hcomm hc :=
  AddMonoidHom.pi_ext fun i t ↦ by rw [hΦ, commutingFlowAction_single hcomm hc i t]

/-- Induction principle for properties of self-diffeomorphisms in the range of
`commutingFlowAction`. -/
private theorem commutingFlowAction_mem (P : (M ≃ₘ^∞⟮I, I⟯ M) → Prop) (hP₁ : P 1)
    (hPmul : ∀ a b, P a → P b → P (a * b))
    (hPflow : ∀ i t, P (globalFlowDiffeomorph (hc i) le_top (Y i).contMDiff t)) (v : ι → ℝ) :
    P (commutingFlowAction hcomm hc v).toMul := by
  let S : AddSubmonoid (Additive (M ≃ₘ^∞⟮I, I⟯ M)) :=
    { carrier := {a | P a.toMul}
      add_mem' := fun ha hb ↦ hPmul _ _ ha hb
      zero_mem' := hP₁ }
  have hle : AddMonoidHom.mrange (commutingFlowAction hcomm hc) ≤ S :=
    (AddMonoidHom.noncommPiCoprod_mrange (N := fun _ ↦ ℝ) _).trans_le <| iSup_le fun i ↦ by
      rintro _ ⟨t, rfl⟩
      exact toMul_globalFlowDiffeomorphHom (hc i) le_top (Y i).contMDiff t ▸ hPflow i t
  exact hle ⟨v, rfl⟩

/-- `commutingFlowAction` packaged as an `AddAction (ι → ℝ) M` for orbit and stabilizer APIs. -/
abbrev commutingFlowAddAction : AddAction (ι → ℝ) M :=
  AddAction.compHom M (commutingFlowAction hcomm hc)

/-- The zero time vector acts as the identity on `M` under `commutingFlowAction`. -/
theorem commutingFlowAction_zero_apply (x : M) :
    (commutingFlowAction hcomm hc 0).toMul x = x :=
  let := commutingFlowAddAction hcomm hc
  zero_vadd (ι → ℝ) x

/-- Addition of time vectors corresponds to composition of diffeomorphisms in
`commutingFlowAction`. -/
theorem commutingFlowAction_add_apply (v w : ι → ℝ) (x : M) :
    (commutingFlowAction hcomm hc (v + w)).toMul x =
      (commutingFlowAction hcomm hc v).toMul ((commutingFlowAction hcomm hc w).toMul x) :=
  let := commutingFlowAddAction hcomm hc
  add_vadd v w x

/-- Acting by `-v` cancels acting by `v` under `commutingFlowAction`. -/
theorem commutingFlowAction_neg_apply_apply (v : ι → ℝ) (x : M) :
    (commutingFlowAction hcomm hc (-v)).toMul ((commutingFlowAction hcomm hc v).toMul x) = x :=
  let := commutingFlowAddAction hcomm hc
  neg_vadd_vadd v x

/-- Acting by `v` cancels acting by `-v` under `commutingFlowAction`. -/
theorem commutingFlowAction_apply_neg_apply (v : ι → ℝ) (x : M) :
    (commutingFlowAction hcomm hc v).toMul ((commutingFlowAction hcomm hc (-v)).toMul x) = x :=
  let := commutingFlowAddAction hcomm hc
  vadd_neg_vadd v x

/-- **Joint smoothness of the commuting flow action** `(v, x) ↦ v • x` on `(ι → ℝ) × M`. -/
theorem contMDiff_commutingFlowAction_uncurry :
    ContMDiff (𝓘(ℝ, ι → ℝ).prod I) I ∞
      fun p : (ι → ℝ) × M ↦ (commutingFlowAction hcomm hc p.1).toMul p.2 := by
  classical
  have key (s : Finset ι) : ContMDiff (𝓘(ℝ, ι → ℝ).prod I) I ∞ fun p : (ι → ℝ) × M ↦
      (commutingFlowAction hcomm hc (∑ i ∈ s, Pi.single i (p.1 i))).toMul p.2 := by
    induction s using Finset.induction_on with
    | empty => simpa using contMDiff_snd
    | insert j s hj ih =>
      have heq : (fun p : (ι → ℝ) × M ↦
          (commutingFlowAction hcomm hc (∑ i ∈ insert j s, Pi.single i (p.1 i))).toMul p.2) =
          fun p ↦ globalFlow (Y j) ((Y j).contMDiff.of_le (by simp)) (hc j) (p.1 j)
            ((commutingFlowAction hcomm hc (∑ i ∈ s, Pi.single i (p.1 i))).toMul p.2) := by
        funext p
        rw [Finset.sum_insert hj, commutingFlowAction_add_apply hcomm hc,
          commutingFlowAction_single_apply hcomm hc]
      rw [heq]
      exact (contMDiff_globalFlow_uncurry (hc j) le_top (Y j).contMDiff).comp
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).contMDiff.comp
          contMDiff_fst).prodMk ih)
  simpa only [Finset.univ_sum_single] using key Finset.univ

/-- Smoothness of the orbit map `v ↦ v • x` of `commutingFlowAction`. -/
theorem contMDiff_commutingFlowAction_apply (x : M) :
    ContMDiff 𝓘(ℝ, ι → ℝ) I ∞ fun v ↦ (commutingFlowAction hcomm hc v).toMul x := by
  have h := (contMDiff_commutingFlowAction_uncurry hcomm hc).comp
    (contMDiff_id.prodMk contMDiff_const :
      ContMDiff 𝓘(ℝ, ι → ℝ) (𝓘(ℝ, ι → ℝ).prod I) ∞ fun v : ι → ℝ ↦ (v, x))
  exact h

/-- Continuity of the orbit map `v ↦ v • x` of `commutingFlowAction`. -/
theorem continuous_commutingFlowAction_apply (x : M) :
    Continuous fun v ↦ (commutingFlowAction hcomm hc v).toMul x :=
  (contMDiff_commutingFlowAction_apply hcomm hc x).continuous

/-- **Derivative of the orbit map of `commutingFlowAction`.** At `v : ι → ℝ`, the differential of
`v ↦ v • x` sends `w : ι → ℝ` to `∑ i, w i • Y i (v • x)`. -/
theorem mfderiv_commutingFlowAction_apply (x : M) (v w : ι → ℝ) :
    mfderiv 𝓘(ℝ, ι → ℝ) I (fun v ↦ (commutingFlowAction hcomm hc v).toMul x) v w =
      ∑ i, w i • Y i ((commutingFlowAction hcomm hc v).toMul x) := by
  classical
  set o : (ι → ℝ) → M := fun v ↦ (commutingFlowAction hcomm hc v).toMul x with ho
  have hd (u : ι → ℝ) : MDifferentiableAt 𝓘(ℝ, ι → ℝ) I o u :=
    (contMDiff_commutingFlowAction_apply hcomm hc x).mdifferentiableAt (by simp)
  have hax (i : ι) : mfderiv 𝓘(ℝ, ι → ℝ) I o v (Pi.single i 1) = Y i (o v) := by
    have hcd : HasDerivAt (fun t : ℝ ↦ v + t • Pi.single i (1 : ℝ)) (Pi.single i 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add v
    have hflow : (o ∘ fun t : ℝ ↦ v + t • Pi.single i 1) = fun t ↦
        globalFlow (Y i) ((Y i).contMDiff.of_le (by simp)) (hc i) t (o v) := by
      funext t
      simp only [comp_apply, ho, add_comm v, commutingFlowAction_add_apply hcomm hc]
      rw [← Pi.single_smul', smul_eq_mul, mul_one, commutingFlowAction_single_apply hcomm hc]
    have hvel := Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt
      (isMIntegralCurve_globalFlow ((Y i).contMDiff.of_le (by simp)) (hc i) (o v)
        0).hasMFDerivWithinAt uniqueDiffWithinAt_univ
    rw [Manifold.curveVelocityWithin_univ] at hvel
    have h1 := MDifferentiableAt.curveVelocity_comp_mfderiv (hd _) hcd
    have h0 : v + (0 : ℝ) • Pi.single i (1 : ℝ) = v := by simp
    rw [hflow, hvel, h0] at h1
    rw [← h1]
    exact congrArg (fun y ↦ (Y i y : E)) ((globalFlow _ _ (hc i)).map_zero' (o v))
  let L : (ι → ℝ) →L[ℝ] E := mfderiv 𝓘(ℝ, ι → ℝ) I o v
  change L w = ∑ i, w i • (Y i (o v) : E)
  conv_lhs => rw [← Finset.univ_sum_single w]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show Pi.single i (w i) = w i • Pi.single i (1 : ℝ) by
    rw [← Pi.single_smul', smul_eq_mul, mul_one], map_smul]
  exact congrArg (w i • ·) (hax i)

/-- **Derivative of a map moved by `commutingFlowAction`.** For maps `h : N → (ι → ℝ)` and
`g : N → M` differentiable at `z`, the map `z ↦ h z • g z` has derivative
`ξ ↦ ∑ i, (dh ξ)ᵢ • Y i (h z • g z) + d(h z • ·)_{g z}(dg ξ)`. -/
theorem mfderiv_commutingFlowAction_comp {E' H' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace N] [ChartedSpace H' N] {h : N → ι → ℝ} {g : N → M} {z : N}
    (hh : MDifferentiableAt J 𝓘(ℝ, ι → ℝ) h z) (hg : MDifferentiableAt J I g z)
    (ξ : TangentSpace J z) :
    mfderiv J I (fun y ↦ (commutingFlowAction hcomm hc (h y)).toMul (g y)) z ξ =
      ∑ i, mfderiv J 𝓘(ℝ, ι → ℝ) h z ξ i •
          Y i ((commutingFlowAction hcomm hc (h z)).toMul (g z)) +
        mfderiv I I (commutingFlowAction hcomm hc (h z)).toMul (g z) (mfderiv J I g z ξ) := by
  set act : (ι → ℝ) × M → M := fun q ↦ (commutingFlowAction hcomm hc q.1).toMul q.2
  have hact : MDifferentiableAt (𝓘(ℝ, ι → ℝ).prod I) I act (h z, g z) :=
    (contMDiff_commutingFlowAction_uncurry hcomm hc).mdifferentiableAt (by simp)
  have hcomp : mfderiv J I (act ∘ fun y ↦ (h y, g y)) z ξ =
      mfderiv (𝓘(ℝ, ι → ℝ).prod I) I act (h z, g z)
        ((mfderiv J 𝓘(ℝ, ι → ℝ) h z ξ, mfderiv J I g z ξ) : (ι → ℝ) × E) :=
    congrArg (fun L ↦ L ξ)
      (hact.hasMFDerivAt.comp z (hh.hasMFDerivAt.prodMk hg.hasMFDerivAt)).mfderiv
  refine hcomp.trans ((mfderiv_prod_eq_add_apply hact).trans ?_)
  congr 1
  exact mfderiv_commutingFlowAction_apply hcomm hc (g z) (h z) _

/-- **Pushforward invariance of commuting vector fields under `commutingFlowAction`.** Any smooth
vector field `X` that Lie-commutes with every `Y i` is carried to itself by every diffeomorphism in
`commutingFlowAction`. -/
theorem mfderiv_commutingFlowAction_apply_of_bracket_eq_zero
    {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hXY : ∀ i, (LieAlgebroid.tangent I M).bracket (Y i) X = 0) (v : ι → ℝ) (x : M) :
    mfderiv I I (commutingFlowAction hcomm hc v).toMul x (X x) =
      X ((commutingFlowAction hcomm hc v).toMul x) := by
  refine commutingFlowAction_mem hcomm hc
    (fun φ ↦ ∀ y, mfderiv I I φ y (X y) = X (φ y))
    (fun y ↦ by
      change @Eq E (mfderiv I I (id : M → M) y (X y)) (X y)
      rw [mfderiv_id]; rfl)
    (fun a b ha hb y ↦ by
      have had : MDifferentiableAt I I a (b y) := a.contMDiff.mdifferentiableAt (by simp)
      have hbd : MDifferentiableAt I I b y := b.contMDiff.mdifferentiableAt (by simp)
      change mfderiv I I (⇑a ∘ ⇑b) y (X y) = X (a (b y))
      rw [mfderiv_comp_apply y had hbd, hb y, ha (b y)])
    (fun i t y ↦ mfderiv_globalFlowDiffeomorph_apply_of_mlieBracket_eq_zero (hc i)
      (Y i).contMDiff X.contMDiff
      (funext fun z ↦ by simpa using congrArg (fun S ↦ S z) (hXY i)) t y) v x

/-- Stabilizer subgroup `{v : ι → ℝ | v • x = x}` of a point `x` under `commutingFlowAction`. -/
def commutingFlowStabilizer (x : M) : AddSubgroup (ι → ℝ) :=
  let := commutingFlowAddAction hcomm hc
  AddAction.stabilizer (ι → ℝ) x

/-- Membership in `commutingFlowStabilizer` means fixing the point `x`. -/
@[simp]
theorem mem_commutingFlowStabilizer {x : M} {v : ι → ℝ} :
    v ∈ commutingFlowStabilizer hcomm hc x ↔
      (commutingFlowAction hcomm hc v).toMul x = x :=
  Iff.rfl

/-- Two vectors act identically on `x` under `commutingFlowAction` iff `-v + w` lies in the
stabilizer of `x`. -/
theorem commutingFlowAction_apply_eq_iff {x : M} {v w : ι → ℝ} :
    (commutingFlowAction hcomm hc v).toMul x = (commutingFlowAction hcomm hc w).toMul x ↔
      -v + w ∈ commutingFlowStabilizer hcomm hc x :=
  let := commutingFlowAddAction hcomm hc
  (AddAction.injective_ofQuotientStabilizer (ι → ℝ) x).eq_iff
    (a := (v : (ι → ℝ) ⧸ AddAction.stabilizer (ι → ℝ) x)) (b := w) |>.trans QuotientAddGroup.eq

end CommutingFlowAction

/-! ### Conservation along integral curves and completeness on compact fibers -/

section CompactFibers

variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M] [BoundarylessManifold I M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]

/-- Any differentiable map `F : M → N` annihilated by a `C¹` vector field `X` (`dF_x(X x) = 0`) is
constant along every maximal integral curve of `X`. -/
theorem apply_maximalIntegralCurve_of_mfderiv_eq_zero {X : (x : M) → TangentSpace I x}
    (hX : CMDiff 1 (T% X)) {F : M → N} (hF : MDifferentiable I J F)
    (hFX : ∀ x, mfderiv I J F x (X x) = 0) (x : M) {t : ℝ}
    (ht : t ∈ maximalIntegralCurveInterval X x) :
    F (maximalIntegralCurve X x t) = F x := by
  set U := maximalIntegralCurveInterval X x
  have hUopen : IsOpen U := isOpen_maximalIntegralCurveInterval
  have hUconn : IsPreconnected U := isPreconnected_maximalIntegralCurveInterval
  have h0U : (0 : ℝ) ∈ U := zero_mem_maximalIntegralCurveInterval_of_mem ht
  set γ : ℝ → M := maximalIntegralCurve X x
  have hγ : IsMIntegralCurveOn γ X U := isMIntegralCurveOn_maximalIntegralCurve hX
  have hloc : IsLocallyConstant (fun u : U ↦ F (γ u)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨s, hsU⟩
    set y₀ := F (γ s)
    set ψ := extChartAt J y₀
    have hcont_Fγ : ContinuousAt (F ∘ γ) s :=
      (hF (γ s)).continuousAt.comp
        ((hγ.isMIntegralCurveAt (hUopen.mem_nhds hsU)).hasMFDerivAt.mdifferentiableAt.continuousAt)
    have hV : U ∩ (F ∘ γ) ⁻¹' ψ.source ∈ 𝓝 s :=
      Filter.inter_mem (hUopen.mem_nhds hsU)
        (hcont_Fγ.preimage_mem_nhds (isOpen_extChartAt_source y₀ |>.mem_nhds
          (mem_extChartAt_source y₀)))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV
    have hderiv0 : ∀ r ∈ Metric.ball s ε, HasDerivAt (ψ ∘ F ∘ γ) 0 r := fun r hr ↦ by
      obtain ⟨hrU, hrψ⟩ := hball hr
      have hr_src : F (γ r) ∈ (chartAt H' y₀).source := by simpa [ψ, extChartAt_source] using hrψ
      have hψ_diff : MDifferentiableAt J 𝓘(ℝ, E') ψ (F (γ r)) :=
        mdifferentiableAt_extChartAt hr_src
      have hγ_ic := (hγ.isMIntegralCurveAt (hUopen.mem_nhds hrU)).hasMFDerivAt
      have hFγ : HasMFDerivAt 𝓘(ℝ, ℝ) J (F ∘ γ) r ((1 : ℝ →L[ℝ] ℝ).smulRight 0) := by
        refine ((hF (γ r)).hasMFDerivAt.comp r hγ_ic).congr_mfderiv
          (ContinuousLinearMap.ext fun a ↦ ?_)
        let a' : ℝ := a
        change mfderiv I J F (γ r) (a' • X (γ r)) = a' • (0 : TangentSpace J (F (γ r)))
        rw [map_smul, hFX (γ r), smul_zero]
      have hd := TauCeti.Manifold.hasDerivAt_comp_curve hψ_diff hFγ
      rwa [map_zero] at hd
    have hconst_ball : ∀ r ∈ Metric.ball s ε, F (γ r) = F (γ s) := fun r hr ↦ by
      have hψ_eq := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s ε).isPreconnected
        (fun w hw ↦ (hderiv0 w hw).differentiableAt.differentiableWithinAt)
        (fun w hw ↦ (hderiv0 w hw).deriv) hr (Metric.mem_ball_self hε)
      exact ψ.injOn (hball hr).2 (hball (Metric.mem_ball_self hε)).2 hψ_eq
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds s hε)] with ⟨r, _⟩ hr
    exact hconst_ball r hr
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.1 hUconn
  simpa only [γ, maximalIntegralCurve_zero] using
    hloc.apply_eq_of_preconnectedSpace (⟨t, ht⟩ : U) (⟨0, h0U⟩ : U)

/-- A differentiable map `F` with `dF_x(X x) = 0` is preserved along `flowOf X` wherever the flow
is defined. -/
theorem apply_flowOf_of_mfderiv_eq_zero {X : (x : M) → TangentSpace I x}
    (hX : CMDiff 1 (T% X)) {F : M → N} (hF : MDifferentiable I J F)
    (hFX : ∀ x, mfderiv I J F x (X x) = 0) {t : ℝ} {x : M} (ht : (t, x) ∈ flowDomain X) :
    F (flowOf X t x) = F x := by
  rw [flowOf_apply]
  exact apply_maximalIntegralCurve_of_mfderiv_eq_zero hX hF hFX x (mem_flowDomain.1 ht)

/-- **Conservation of invariant maps under `commutingFlowAction`.** If `F : M → N` is a `C¹` map
satisfying `dF_x(Y i x) = 0` for every `i` and `x`, then `commutingFlowAction` preserves `F`. -/
theorem apply_commutingFlowAction_of_mfderiv_eq_zero [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I ∞ M] {ι : Type*} [Fintype ι]
    {Y : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hcomm : ∀ i j, (LieAlgebroid.tangent I M).bracket (Y i) (Y j) = 0)
    (hc : ∀ i, IsCompleteVectorField (Y i))
    {F : M → N} (hF : ContMDiff I J 1 F) (hFY : ∀ i x, mfderiv I J F x (Y i x) = 0)
    (v : ι → ℝ) (x : M) :
    F ((commutingFlowAction hcomm hc v).toMul x) = F x := by
  refine congrFun (commutingFlowAction_mem hcomm hc (fun a ↦ F ∘ a = F) rfl
    (fun a b ha hb ↦ by rw [Diffeomorph.coe_mul, ← comp_assoc, ha, hb])
    (fun i t ↦ funext fun y ↦ ?_) v) x
  rw [comp_apply, globalFlowDiffeomorph_apply, globalFlow_apply]
  exact apply_maximalIntegralCurve_of_mfderiv_eq_zero ((Y i).contMDiff.of_le (by simp))
    (hF.mdifferentiable one_ne_zero) (hFY i) y ((hc i).mem_maximalIntegralCurveInterval y t)

/-- **Completeness of `C¹` vector fields tangent to compact fibers.** Let `M` be a boundaryless
Hausdorff `C¹` manifold modeled on a complete normed space `E`, and let `F : M → N` be a `C¹` map
into a `C¹` manifold `N` such that every fiber `F ⁻¹' {F x}` is compact. If `X` is a `C¹` vector
field on `M` with `mfderiv I J F x (X x) = 0` everywhere, then `X` is complete. -/
theorem isCompleteVectorField_of_mfderiv_eq_zero_of_isCompact_preimage [CompleteSpace E]
    {X : (x : M) → TangentSpace I x} (hX : CMDiff 1 (T% X))
    {F : M → N} (hF : ContMDiff I J 1 F) (hK : ∀ x, IsCompact (F ⁻¹' {F x}))
    (hFX : ∀ x, mfderiv I J F x (X x) = 0) :
    IsCompleteVectorField X := by
  rw [isCompleteVectorField_iff_maximalIntegralCurveInterval]
  exact fun x ↦ maximalIntegralCurveInterval_eq_univ_of_isCompact_of_mapsTo hX (hK x)
    fun t ht ↦ apply_maximalIntegralCurve_of_mfderiv_eq_zero hX (hF.mdifferentiable one_ne_zero)
      hFX x ht

end CompactFibers

/-! ### Non-vacuity and sharpness witnesses on `ℝ × ℝ` -/

section Witnesses

/-- First coordinate translation vector field `∂_x = (1, 0)` on `ℝ × ℝ`. -/
def planeCoordFieldX : (p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p := fun _ ↦ ((1 : ℝ), (0 : ℝ))

/-- Second coordinate translation vector field `∂_y = (0, 1)` on `ℝ × ℝ`. -/
def planeCoordFieldY : (p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p := fun _ ↦ ((0 : ℝ), (1 : ℝ))

/-- Shear vector field `x ∂_y = (0, x)` on `ℝ × ℝ`. -/
def planeShearField : (p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p := fun p ↦ ((0 : ℝ), p.1)

/-- Smoothness of `planeCoordFieldX` as a section of the tangent bundle of `ℝ × ℝ`. -/
theorem contMDiff_planeCoordFieldX :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦ (⟨p, planeCoordFieldX p⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :=
  contMDiff_vectorSpace_iff_contDiff.2 contDiff_const

/-- Smoothness of `planeCoordFieldY` as a section of the tangent bundle of `ℝ × ℝ`. -/
theorem contMDiff_planeCoordFieldY :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦ (⟨p, planeCoordFieldY p⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :=
  contMDiff_vectorSpace_iff_contDiff.2 contDiff_const

/-- Completeness of `planeCoordFieldX` on `ℝ × ℝ`. -/
theorem isComplete_planeCoordFieldX : IsCompleteVectorField planeCoordFieldX :=
  isCompleteVectorField_of_forall_exists_isMIntegralCurve fun p ↦
    ⟨fun t ↦ (p.1 + t, p.2), by simp, fun t ↦ by
      have hd : HasFDerivAt (fun s : ℝ ↦ (p.1 + s, p.2))
          ((1 : ℝ →L[ℝ] ℝ).smulRight ((1 : ℝ), (0 : ℝ))) t :=
        (((hasDerivAt_id t).const_add p.1).hasFDerivAt.prodMk
          (hasFDerivAt_const p.2 t)).congr_fderiv (ContinuousLinearMap.ext fun r ↦ by simp)
      exact hd.hasMFDerivAt⟩

/-- Completeness of `planeCoordFieldY` on `ℝ × ℝ`. -/
theorem isComplete_planeCoordFieldY : IsCompleteVectorField planeCoordFieldY :=
  isCompleteVectorField_of_forall_exists_isMIntegralCurve fun p ↦
    ⟨fun t ↦ (p.1, p.2 + t), by simp, fun t ↦ by
      have hd : HasFDerivAt (fun s : ℝ ↦ (p.1, p.2 + s))
          ((1 : ℝ →L[ℝ] ℝ).smulRight ((0 : ℝ), (1 : ℝ))) t :=
        ((hasFDerivAt_const p.1 t).prodMk
          ((hasDerivAt_id t).const_add p.2).hasFDerivAt).congr_fderiv
          (ContinuousLinearMap.ext fun r ↦ by simp)
      exact hd.hasMFDerivAt⟩

/-- **Positive witness:** the coordinate vector fields `∂_x` and `∂_y` on `ℝ × ℝ` are complete,
have vanishing Lie bracket, and generate commuting global diffeomorphisms. -/
theorem commute_globalFlowDiffeomorph_planeTranslation (s t : ℝ) :
    Commute
      (globalFlowDiffeomorph isComplete_planeCoordFieldX le_top contMDiff_planeCoordFieldX s)
      (globalFlowDiffeomorph isComplete_planeCoordFieldY le_top contMDiff_planeCoordFieldY t) :=
  commute_globalFlowDiffeomorph_of_mlieBracket_eq_zero
    isComplete_planeCoordFieldX isComplete_planeCoordFieldY
    contMDiff_planeCoordFieldX contMDiff_planeCoordFieldY
    (funext fun p ↦ mlieBracket_const_model_space (1, 0) (0, 1) p) s t

/-- **Sharpness counterexample:** on `ℝ × ℝ`, the smooth complete vector fields `∂_x = (1, 0)` and
`x ∂_y = (0, x)` have nonvanishing Lie bracket `[∂_x, x ∂_y] = ∂_y ≠ 0`, and their flows fail to
commute (`ψ_1(φ_1(0, 0)) = (1, 1) ≠ (1, 0) = φ_1(ψ_1(0, 0))`). -/
theorem not_commute_flowOf_planeShear :
    mlieBracket 𝓘(ℝ, ℝ × ℝ) planeCoordFieldX planeShearField (0, 0) ≠ 0 ∧
      flowOf planeShearField 1 (flowOf planeCoordFieldX 1 (0, 0)) ≠
        flowOf planeCoordFieldX 1 (flowOf planeShearField 1 (0, 0)) := by
  have hX1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent 1 (T% planeCoordFieldX) :=
    contMDiff_planeCoordFieldX.of_le (by simp)
  have hS : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (T% planeShearField) :=
    contMDiff_vectorSpace_iff_contDiff.2 (contDiff_const.prodMk contDiff_fst)
  have hS1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent 1 (T% planeShearField) :=
    hS.of_le (by simp)
  have hbr : @Eq (ℝ × ℝ) (mlieBracket 𝓘(ℝ, ℝ × ℝ) planeCoordFieldX planeShearField (0, 0))
      ((0 : ℝ), (1 : ℝ)) := by
    have h := mlieBracket_const_left_model_space ((1 : ℝ), (0 : ℝ)) planeShearField
      ((0 : ℝ), (0 : ℝ))
    have hfd : HasFDerivAt (fun p : ℝ × ℝ ↦ ((0 : ℝ), p.1))
        ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) ((0 : ℝ), (0 : ℝ)) :=
      (hasFDerivAt_const (0 : ℝ) ((0 : ℝ), (0 : ℝ))).prodMk hasFDerivAt_fst
    change @Eq (ℝ × ℝ)
      (mlieBracket 𝓘(ℝ, ℝ × ℝ) (fun _ : ℝ × ℝ ↦ ((1 : ℝ), (0 : ℝ))) planeShearField (0, 0)) _
    rw [h]
    change fderiv ℝ (fun p : ℝ × ℝ ↦ ((0 : ℝ), p.1)) (0, 0) (1, 0) = (0, 1)
    rw [hfd.fderiv]
    simp
  have hflowX (p : ℝ × ℝ) (t : ℝ) : flowOf planeCoordFieldX t p = (p.1 + t, p.2) := by
    have hγ : IsMIntegralCurve (fun s ↦ (p.1 + s, p.2)) planeCoordFieldX := fun s ↦ by
      have hd : HasFDerivAt (fun r : ℝ ↦ (p.1 + r, p.2))
          ((1 : ℝ →L[ℝ] ℝ).smulRight ((1 : ℝ), (0 : ℝ))) s :=
        (((hasDerivAt_id s).const_add p.1).hasFDerivAt.prodMk
          (hasFDerivAt_const p.2 s)).congr_fderiv (ContinuousLinearMap.ext fun r ↦ by simp)
      exact hd.hasMFDerivAt
    simpa using flowOf_eq_of_isMIntegralCurve hX1 hγ t
  have hflowS (p : ℝ × ℝ) (t : ℝ) : flowOf planeShearField t p = (p.1, p.2 + t * p.1) := by
    have hγ : IsMIntegralCurve (fun s ↦ (p.1, p.2 + s * p.1)) planeShearField := fun s ↦ by
      have hd : HasFDerivAt (fun r : ℝ ↦ (p.1, p.2 + r * p.1))
          ((1 : ℝ →L[ℝ] ℝ).smulRight ((0 : ℝ), p.1)) s :=
        ((hasFDerivAt_const p.1 s).prodMk
          (((hasDerivAt_id s).mul_const p.1).const_add p.2).hasFDerivAt).congr_fderiv
          (ContinuousLinearMap.ext fun r ↦ by simp [mul_comm])
      exact hd.hasMFDerivAt
    simpa using flowOf_eq_of_isMIntegralCurve hS1 hγ t
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hbr0 : ((0 : ℝ), (1 : ℝ)) = (0, 0) := hbr.symm.trans h0
    simp at hbr0
  · rw [hflowX, hflowS, hflowS, hflowX]
    simp

end Witnesses

end Manifold
