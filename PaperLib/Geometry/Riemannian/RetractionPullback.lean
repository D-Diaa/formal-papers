/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.Retraction
public import TauCeti.Geometry.Manifold.Riemannian.Submersion.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.InnerProductSpace.PartialIsometry
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Pullback of retractions, gradients, and critical points along submersions

This module formalizes the differential and Riemannian calculus of critical points, Riesz duals,
gradients, and retractions under smooth maps and submersions, using standard Lean axioms.

## Main declarations

* `RiemannianOptimization.IsPointedRetractionAt`: pointwise retraction predicate at a base point
  `x : M` for a map `r : TangentSpace I x → M`.
* `RiemannianOptimization.criticalPoint_comp_iff_of_isSubmersion` and
  `RiemannianOptimization.criticalPoint_comp_iff_of_isSubmersion_of_surjective`: smooth submersions
  preserve and reflect critical points (and gradients) of pulled-back functions.
* `RiemannianOptimization.contMDiff_isSubmersion_of_surjective_mfderiv_of_isInteriorPoint` and
  `RiemannianOptimization.isSubmersion_iff_forall_criticalPoint_comp_iff`: smooth maps with
  surjective differential at every interior point are submersions, and on a boundaryless
  finite-dimensional manifold, a smooth map into a Hausdorff finite-dimensional manifold is a
  submersion if and only if pullback along it preserves critical points for all smooth functions.
* `RiemannianOptimization.rieszDual_adjoint_eq_pullback_rieszDual`,
  `RiemannianOptimization.adjoint_eq_rieszDual_comp_toDual`, and
  `RiemannianOptimization.mgradient_comp_eq_adjoint_mgradient`: compatibility of the metric
  adjoint of `mfderiv` with the Riesz isomorphism and Riemannian gradients.
* `RiemannianOptimization.retractionStepMap`: the induced step map
  `v ↦ ψ (r_p ((mfderiv I J ψ p)† v))` on the target tangent space.
* `RiemannianOptimization.isPointedRetractionAt_retractionStepMap_iff`: `retractionStepMap` is a
  pointed retraction at `ψ p` for every `p : M` if and only if `ψ` is a Riemannian submersion.
-/

public section

open Bundle Filter Function Manifold Set Topology
open scoped Bundle ContDiff InnerProduct InnerProductSpace Manifold Topology

noncomputable section

namespace RiemannianOptimization

section PointedRetraction

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A map `r : TangentSpace I x → M` is a **pointed retraction** at `x : M` if it is smooth,
satisfies `r 0 = x`, and has differential `D r (0) = id_{T_x M}` at the origin. -/
def IsPointedRetractionAt (x : M) (r : TangentSpace I x → M) : Prop :=
  ContMDiff 𝓘(ℝ, E) I ∞ (fun v : E ↦ r v) ∧ r 0 = x ∧
    ∀ v : TangentSpace I x,
      mfderiv 𝓘(ℝ, E) I (fun w : E ↦ r w) 0 v = (v : TangentSpace I (r 0))

variable {I}

/-- Unfolding equality for `IsPointedRetractionAt`. -/
theorem isPointedRetractionAt_def {x : M} {r : TangentSpace I x → M} :
    IsPointedRetractionAt I x r =
      (ContMDiff 𝓘(ℝ, E) I ∞ (fun v : E ↦ r v) ∧ r 0 = x ∧
        ∀ v : TangentSpace I x,
          mfderiv 𝓘(ℝ, E) I (fun w : E ↦ r w) 0 v = (v : TangentSpace I (r 0))) :=
  (rfl)

/-- Equivalence characterizing `IsPointedRetractionAt`. -/
theorem isPointedRetractionAt_iff {x : M} {r : TangentSpace I x → M} :
    IsPointedRetractionAt I x r ↔
      ContMDiff 𝓘(ℝ, E) I ∞ (fun v : E ↦ r v) ∧ r 0 = x ∧
        ∀ v : TangentSpace I x,
          mfderiv 𝓘(ℝ, E) I (fun w : E ↦ r w) 0 v = (v : TangentSpace I (r 0)) :=
  Iff.rfl

/-- Smoothness of a pointed retraction at `x`. -/
theorem IsPointedRetractionAt.contMDiff {x : M} {r : TangentSpace I x → M}
    (hr : IsPointedRetractionAt I x r) : ContMDiff 𝓘(ℝ, E) I ∞ (fun v : E ↦ r v) :=
  hr.1

/-- Centring property `r 0 = x` of a pointed retraction at `x`. -/
theorem IsPointedRetractionAt.zero {x : M} {r : TangentSpace I x → M}
    (hr : IsPointedRetractionAt I x r) : r 0 = x :=
  hr.2.1

/-- Local rigidity `D r (0) = id` of a pointed retraction at `x`. -/
theorem IsPointedRetractionAt.mfderiv_zero {x : M} {r : TangentSpace I x → M}
    (hr : IsPointedRetractionAt I x r) (v : TangentSpace I x) :
    mfderiv 𝓘(ℝ, E) I (fun w : E ↦ r w) 0 v = (v : TangentSpace I (r 0)) :=
  hr.2.2 v

/-- A pointed retraction is differentiable everywhere on the tangent space. -/
theorem IsPointedRetractionAt.mdifferentiableAt {x : M} {r : TangentSpace I x → M}
    (hr : IsPointedRetractionAt I x r) (v : TangentSpace I x) :
    MDifferentiableAt 𝓘(ℝ, E) I (fun w : E ↦ r w) v :=
  hr.contMDiff.mdifferentiable (by simp) v

/-- Every global smooth retraction defines a pointed retraction at each base point `x : M`. -/
theorem Retraction.isPointedRetractionAt (R : Retraction I M) (x : M) :
    IsPointedRetractionAt I x (R.toFun x) :=
  ⟨R.contMDiff_apply x, R.zero_apply x, R.mfderiv_zero_apply x⟩

end PointedRetraction

section SubmersionNormalForm

private theorem exists_dual_apply_ne_zero {W : Type*} [AddCommGroup W] [Module ℝ W]
    {q : W} (hq : q ≠ 0) : ∃ ψ : Module.Dual ℝ W, ψ q ≠ 0 := by
  let b := Module.Basis.ofVectorSpace ℝ W
  by_contra h
  push Not at h
  apply hq
  apply b.repr.injective
  rw [map_zero]
  exact Finsupp.ext fun i ↦ h (b.coord i)

private theorem exists_mem_open_ne_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] {U : Set V} (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ u ∈ U, u ≠ 0 := by
  obtain ⟨u₀, hu₀⟩ := hUne
  by_cases h0 : u₀ = 0
  · subst h0
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.1 hU 0 hu₀
    obtain ⟨w, hw⟩ := exists_ne (0 : V)
    have hwnorm : 0 < ‖w‖ := norm_pos_iff.2 hw
    refine ⟨(r / (2 * ‖w‖)) • w, hball ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc
        r / (2 * ‖w‖) * ‖w‖ = r / 2 := by field_simp [hwnorm.ne']
        _ < r := half_lt_self hr_pos
    · exact smul_ne_zero (div_ne_zero hr_pos.ne' (mul_ne_zero two_ne_zero hwnorm.ne')) hw
  · exact ⟨u₀, hu₀, h0⟩

private theorem exists_continuousLinearEquiv_map_eq {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ A : V ≃L[ℝ] V, A u = v := by
  by_cases hdep : ∃ c : ℝ, v = c • u
  · obtain ⟨c, rfl⟩ := hdep
    have hc : c ≠ 0 := by
      rintro rfl
      exact hv (zero_smul ℝ u)
    let L : V ≃ₗ[ℝ] V := LinearEquiv.ofLinearMap (c • LinearMap.id) (c⁻¹ • LinearMap.id)
      (by ext; simp [smul_smul, mul_inv_cancel₀ hc])
      (by ext; simp [smul_smul, inv_mul_cancel₀ hc])
    exact ⟨L.toContinuousLinearEquiv, by simp [L]⟩
  · push Not at hdep
    set p : V := v - u
    let K : Submodule ℝ V := Submodule.span ℝ {p}
    have huK : u ∉ K := by
      rw [Submodule.mem_span_singleton]
      rintro ⟨c, hc⟩
      have hcu : (1 + c) • u = c • v := by
        calc
          (1 + c) • u = u + c • u := by rw [add_smul, one_smul]
          _ = c • p + c • u := by rw [← hc]
          _ = c • (v - u) + c • u := rfl
          _ = c • v := by module
      rcases eq_or_ne c 0 with rfl | hc0
      · simp only [zero_smul, add_zero, one_smul] at hcu
        exact hu hcu
      · refine hdep ((1 + c) / c) ?_
        calc
          v = c⁻¹ • (c • v) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
          _ = c⁻¹ • ((1 + c) • u) := by rw [hcu]
          _ = ((1 + c) / c) • u := by rw [smul_smul, div_eq_inv_mul]
    have hq : K.mkQ u ≠ 0 := by
      intro h0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
      exact huK h0
    obtain ⟨ψ, hψ⟩ := exists_dual_apply_ne_zero hq
    let α : V →ₗ[ℝ] ℝ := (ψ (K.mkQ u))⁻¹ • (ψ.comp K.mkQ)
    have hαu : α u = 1 := by
      simp only [α, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
      exact inv_mul_cancel₀ hψ
    have hαp : α p = 0 := by
      have hpK : K.mkQ p = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.subset_span (Set.mem_singleton p)
      simp [α, hpK]
    let A0 : V →ₗ[ℝ] V := LinearMap.id + α.smulRight p
    let B0 : V →ₗ[ℝ] V := LinearMap.id - α.smulRight p
    have hBA : ∀ z, B0 (A0 z) = z := by
      intro z
      simp only [A0, B0, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.smulRight_apply, map_add, map_smul, hαp]
      module
    have hAB : ∀ z, A0 (B0 z) = z := by
      intro z
      simp only [A0, B0, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.smulRight_apply, map_sub, map_smul, hαp]
      module
    let L : V ≃ₗ[ℝ] V := LinearEquiv.ofLinearMap A0 B0 (LinearMap.ext hAB) (LinearMap.ext hBA)
    refine ⟨L.toContinuousLinearEquiv, ?_⟩
    change A0 u = v
    simp only [A0, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smulRight_apply, hαu,
      one_smul, p]
    exact add_sub_cancel u v

private theorem mfderiv_implicitCoord_symm_eq_id_of_interior
    {E F G H M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace G N]
    {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N]
    {f : M → N} {x : M} (hf : ContMDiffAt I J n f x) (hn : 1 ≤ n)
    (D : E →L[ℝ] F) (hDf : mfderiv I J f x = D) (hD : D.range = ⊤)
    (hker : D.ker.ClosedComplemented) :
    mfderiv I 𝓘(ℝ, E) (fun y ↦ (D.implicitCoordEquiv hD hker).symm
      (extChartAt J (f x) (f y), Classical.choose hker (extChartAt I x y))) x =
        ContinuousLinearMap.id ℝ E := by
  have hn0 : n ≠ 0 := ne_of_gt (zero_lt_one.trans_le hn)
  have : IsManifold I 1 M := .of_le hn
  have : IsManifold J 1 N := .of_le hn
  let L := D.implicitCoordEquiv hD hker
  let P := Classical.choose hker
  let c := extChartAt J (f x)
  let e := extChartAt I x
  have hc : ContMDiffAt J 𝓘(ℝ, F) n c (f x) := contMDiffAt_extChartAt
  have he : ContMDiffAt I 𝓘(ℝ, E) n e x := contMDiffAt_extChartAt
  let q : M → F × D.ker := fun y ↦ (c (f y), P (e y))
  have hq := (hc.comp x hf).prodMk_space (P.contMDiff.contMDiffAt.comp x he)
  have hpair : mfderiv I 𝓘(ℝ, F × D.ker) q x = D.prod P := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    dsimp only [q]
    erw [mfderiv_prodMk ((hc.comp x hf).mdifferentiableAt hn0)
      ((P.contMDiff.contMDiffAt.comp x he).mdifferentiableAt hn0),
      mfderiv_comp x (hc.mdifferentiableAt hn0) (hf.mdifferentiableAt hn0),
      mfderiv_comp x P.mdifferentiableAt (he.mdifferentiableAt hn0)]
    simp only [c, e, mfderiv_extChartAt_self, mfderiv_eq_fderiv, P.fderiv]
    subst hDf
    rfl
  erw [mfderiv_comp x L.symm.mdifferentiableAt (hq.mdifferentiableAt hn0)]
  erw [hpair, mfderiv_eq_fderiv, L.symm.fderiv, ← D.coe_implicitCoordEquiv hD hker]
  ext v
  exact L.symm_apply_apply v

private theorem contMDiffOn_implicitCoord_symm_of_interior
    {E F G H M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace G N]
    {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N]
    {f : M → N} {x : M} {U W : Set M}
    (hfU : ContMDiffOn I J n f U)
    (D : E →L[ℝ] F) (hD : D.range = ⊤) (hker : D.ker.ClosedComplemented)
    (hWU : W ⊆ U) (hWf : W ⊆ f ⁻¹' (chartAt G (f x)).source) (hWe : W ⊆ (chartAt H x).source) :
    ContMDiffOn I 𝓘(ℝ, E) n (fun y ↦ (D.implicitCoordEquiv hD hker).symm
      (extChartAt J (f x) (f y), Classical.choose hker (extChartAt I x y))) W :=
  (D.implicitCoordEquiv hD hker).symm.contDiff.contMDiff.comp_contMDiffOn <|
    ((contMDiffOn_extChartAt (I := J)).comp (hfU.mono hWU) hWf).prodMk_space
      ((Classical.choose hker).contMDiff.comp_contMDiffOn
        (contMDiffOn_extChartAt.mono hWe))

private theorem isSubmersionAtOfComplement_of_surjective_mfderiv_of_isInteriorPoint
    {E F G H M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace G N]
    {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N]
    {f : M → N} {x : M} {U : Set M}
    (hfU : ContMDiffOn I J n f U) (hU : IsOpen U) (hxU : x ∈ U)
    (hIx : I.IsInteriorPoint x) (hn : 1 ≤ n)
    (hs : Surjective (mfderiv I J f x)) :
    IsSubmersionAtOfComplement (Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ)
      I J n f x := by
  have := FiniteDimensional.completeSpace ℝ E
  have := FiniteDimensional.completeSpace ℝ F
  have hn0 : n ≠ 0 := ne_of_gt (zero_lt_one.trans_le hn)
  have hf := hfU.contMDiffAt (hU.mem_nhds hxU)
  let D : E →L[ℝ] F := mfderiv I J f x
  have hD : D.range = ⊤ := LinearMap.range_eq_top.2 hs
  have hker : D.ker.ClosedComplemented := D.ker_closedComplemented_of_finiteDimensional_range
  let L := D.implicitCoordEquiv hD hker
  let P := Classical.choose hker
  let c := extChartAt J (f x)
  let e := extChartAt I x
  let K : D.ker ≃L[ℝ] (Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq <| by
      rw [D.toLinearMap.finrank_ker_eq_sub_of_surjective hs, Module.finrank_fin_fun]
  rcases subsingleton_or_nontrivial F with hFsub | hFnontriv
  · apply (IsSubmersionAtOfComplement.congr_F K).mp
    refine IsSubmersionAtOfComplement.mk_of_continuousAt hf.continuousAt L (chartAt H x)
      (chartAt G (f x)) (mem_chart_source _ _) (mem_chart_source _ _)
      (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _) ?_
    intro v _
    exact Subsingleton.elim _ _
  · have hJfx : J.IsInteriorPoint (f x) :=
      (hf.mdifferentiableAt hn0).isInteriorPoint_of_surjective_mfderiv hs hIx
    have hp₀ : e x ∈ interior e.target :=
      (ModelWithCorners.isInteriorPoint_iff (I := I)).mp hIx
    have hq₀ : c (f x) ∈ interior c.target :=
      (ModelWithCorners.isInteriorPoint_iff (I := J)).mp hJfx
    have hEnontriv : Nontrivial E := by
      obtain ⟨w₀, hw₀⟩ := exists_ne (0 : F)
      obtain ⟨v₀, hv₀⟩ := hs w₀
      refine ⟨⟨v₀, 0, ?_⟩⟩
      rintro rfl
      exact hw₀ (hv₀.symm.trans (map_zero _))
    obtain ⟨p₁, hp₁, hp₁_ne⟩ := exists_mem_open_ne_zero isOpen_interior ⟨e x, hp₀⟩
    obtain ⟨q₁, hq₁, hq₁_ne⟩ := exists_mem_open_ne_zero isOpen_interior ⟨c (f x), hq₀⟩
    let q₀ : F := c (f x)
    let shiftF : F := q₁ - q₀
    let Θ_F : OpenPartialHomeomorph F F :=
      { toFun := fun w ↦ w + shiftF
        invFun := fun w ↦ w - shiftF
        source := univ
        target := univ
        map_source' := fun _ _ ↦ mem_univ _
        map_target' := fun _ _ ↦ mem_univ _
        left_inv' := fun w _ ↦ add_sub_cancel_right w shiftF
        right_inv' := fun w _ ↦ sub_add_cancel w shiftF
        open_source := isOpen_univ
        open_target := isOpen_univ
        continuousOn_toFun := (continuous_id.add continuous_const).continuousOn
        continuousOn_invFun := (continuous_id.sub continuous_const).continuousOn }
    have hΘ : ContDiffOn ℝ n Θ_F Θ_F.source := (contDiff_id.add contDiff_const).contDiffOn
    have hΘsymm : ContDiffOn ℝ n Θ_F.symm Θ_F.target :=
      (contDiff_id.sub contDiff_const).contDiffOn
    let T_F : PartialDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) F F n :=
      TauCeti.PartialDiffeomorph.ofOpenPartialHomeomorph Θ_F hΘ hΘsymm
    let e_N := TauCeti.extChartPartialDiffeomorph J n (f x)
    let Ψ_N : PartialDiffeomorph J J N N n := (e_N.trans T_F).trans e_N.symm
    let codChart : OpenPartialHomeomorph N G :=
      Ψ_N.toOpenPartialHomeomorph.trans (chartAt G (f x))
    have hcodChart_mem : codChart ∈ IsManifold.maximalAtlas J n N :=
      Ψ_N.trans_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
    have hT_pe := TauCeti.PartialDiffeomorph.ofOpenPartialHomeomorph_toPartialEquiv
      Θ_F hΘ hΘsymm
    have hT_src : T_F.source = univ := congrArg PartialEquiv.source hT_pe
    have hT_apply : ∀ w : F, T_F w = w + shiftF := fun w ↦ by
      change T_F.toPartialEquiv w = Θ_F.toPartialEquiv w
      rw [hT_pe]
    have heN_symm_src : e_N.symm.source = interior c.target :=
      TauCeti.extChartPartialDiffeomorph_target J n (f x)
    have heN_apply : ∀ w : N, e_N w = c w := fun w ↦
      congrFun (TauCeti.coe_extChartPartialDiffeomorph J n (f x)) w
    have heN_symm : ∀ w : F, e_N.symm w = c.symm w :=
      TauCeti.extChartPartialDiffeomorph_symm_apply J n (f x)
    have hΨN_src : ∀ z : N,
        z ∈ Ψ_N.source ↔ z ∈ e_N.source ∧ c z + shiftF ∈ interior c.target := by
      intro z
      rw [PartialDiffeomorph.trans_source, PartialDiffeomorph.trans_source,
        mem_inter_iff, mem_inter_iff, mem_preimage, mem_preimage,
        PartialDiffeomorph.coe_trans, Function.comp_apply,
        hT_src, hT_apply, heN_symm_src, heN_apply]
      simp only [mem_univ, and_true]
    have hΨN_apply : ∀ z : N, Ψ_N z = c.symm (c z + shiftF) := by
      intro z
      rw [PartialDiffeomorph.coe_trans, Function.comp_apply,
        PartialDiffeomorph.coe_trans, Function.comp_apply,
        heN_apply, hT_apply, heN_symm]
    have hfx_ΨN : f x ∈ Ψ_N.source := by
      rw [hΨN_src]
      refine ⟨(TauCeti.mem_extChartPartialDiffeomorph_source J n (f x)).mpr hJfx, ?_⟩
      simpa [shiftF, q₀] using hq₁
    have hfx_cod : f x ∈ codChart.source := by
      rw [OpenPartialHomeomorph.trans_source, PartialDiffeomorph.toOpenPartialHomeomorph_source,
        PartialDiffeomorph.toFun'_toOpenPartialHomeomorph]
      refine ⟨hfx_ΨN, ?_⟩
      rw [mem_preimage, hΨN_apply]
      have hq1_eq : c (f x) + shiftF = q₁ := add_sub_cancel _ q₁
      rw [hq1_eq, ← extChartAt_source (I := J)]
      exact c.map_target (interior_subset hq₁)
    have hcod_ext : ∀ z ∈ codChart.source, codChart.extend J z = c z + shiftF := by
      intro z hz
      rw [OpenPartialHomeomorph.trans_source,
        PartialDiffeomorph.toOpenPartialHomeomorph_source] at hz
      have hTz_target : c z + shiftF ∈ interior c.target := ((hΨN_src z).mp hz.1).2
      rw [OpenPartialHomeomorph.extend_coe, Function.comp_apply,
        OpenPartialHomeomorph.coe_trans, Function.comp_apply,
        PartialDiffeomorph.toFun'_toOpenPartialHomeomorph, hΨN_apply]
      exact c.right_inv (interior_subset hTz_target)
    let g₀ : M → E := fun y ↦ L.symm (c (f y), P (e y))
    let g₁ : M → E := fun y ↦ L.symm (c (f y) + shiftF, P (e y))
    have hg₁_eq : g₁ = fun y ↦ g₀ y + L.symm (shiftF, 0) := by
      funext y
      simp only [g₁, g₀, ← map_add, Prod.mk_add_mk, add_zero]
    have hg₁_x_ne : g₁ x ≠ 0 := by
      intro h0
      have hL0 := congrArg (fun z ↦ (L z).1) h0
      simp only [g₁, ContinuousLinearEquiv.apply_symm_apply, map_zero, Prod.fst_zero] at hL0
      have hq1_eq : c (f x) + shiftF = q₁ := add_sub_cancel _ q₁
      exact hq₁_ne (hq1_eq.symm.trans hL0)
    obtain ⟨A, hA⟩ := exists_continuousLinearEquiv_map_eq hg₁_x_ne hp₁_ne
    let g₂ : M → E := fun y ↦ A (g₁ y)
    let W := (U ∩ f ⁻¹' (chartAt G (f x)).source) ∩ (chartAt H x).source
    have hW : IsOpen W := (hfU.continuousOn.isOpen_inter_preimage hU
      (chartAt G (f x)).open_source).inter (chartAt H x).open_source
    have hxW : x ∈ W := ⟨⟨hxU, mem_chart_source _ _⟩, mem_chart_source _ _⟩
    have hg₀W : ContMDiffOn I 𝓘(ℝ, E) n g₀ W :=
      contMDiffOn_implicitCoord_symm_of_interior hfU D hD hker (fun _ h ↦ h.1.1)
        (fun _ h ↦ h.1.2) (fun _ h ↦ h.2)
    have hg₂W : ContMDiffOn I 𝓘(ℝ, E) n g₂ W := by
      have hg₁W : ContMDiffOn I 𝓘(ℝ, E) n g₁ W := by
        rw [hg₁_eq]
        exact hg₀W.add contMDiffOn_const
      exact A.contDiff.contMDiff.comp_contMDiffOn hg₁W
    have hderiv₀ : mfderiv I 𝓘(ℝ, E) g₀ x = ContinuousLinearMap.id ℝ E :=
      mfderiv_implicitCoord_symm_eq_id_of_interior hf hn D rfl hD hker
    have hderiv₂ : mfderiv I 𝓘(ℝ, E) g₂ x = (A : E →L[ℝ] E) := by
      have hg₀_at : MDifferentiableAt I 𝓘(ℝ, E) g₀ x :=
        (hg₀W.contMDiffAt (hW.mem_nhds hxW)).mdifferentiableAt hn0
      let B : E → E := fun u ↦ A (u + L.symm (shiftF, 0))
      have hB : HasFDerivAt B (A : E →L[ℝ] E) (g₀ x) := by
        have hB0 := (A : E →L[ℝ] E).hasFDerivAt.comp (g₀ x)
          ((hasFDerivAt_id (g₀ x)).add_const (L.symm (shiftF, 0)))
        rwa [ContinuousLinearMap.comp_id] at hB0
      have hg₂_eq : g₂ = B ∘ g₀ := by
        funext y
        simp only [g₂, B, Function.comp_apply, hg₁_eq]
      have hcomp := (hB.hasMFDerivAt.comp x hg₀_at.hasMFDerivAt).mfderiv
      rw [← hg₂_eq] at hcomp
      rw [hcomp, hderiv₀]
      ext w
      rfl
    have hlocal : IsLocalDiffeomorphAt I 𝓘(ℝ, E) n g₂ x :=
      TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq hg₂W hW hxW hIx hn (e := A) hderiv₂.symm
    let Φ : PartialDiffeomorph I 𝓘(ℝ, E) M E n := hlocal.localInverse.symm
    let e_M := TauCeti.extChartPartialDiffeomorph I n x
    let Ψ_M : PartialDiffeomorph I I M M n := Φ.trans e_M.symm
    obtain ⟨V, hVsub, hV, hxV⟩ := mem_nhds_iff.1 <|
      hf.continuousAt.preimage_mem_nhds (codChart.open_source.mem_nhds hfx_cod)
    let domChart : OpenPartialHomeomorph M H :=
      (Ψ_M.restrOpen V hV).toOpenPartialHomeomorph.trans (chartAt H x)
    have hdomChart_mem : domChart ∈ IsManifold.maximalAtlas I n M :=
      (Ψ_M.restrOpen V hV).trans_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
    have hx_Φ : x ∈ Φ.source := hlocal.localInverse_mem_target
    have hΦx : Φ x = p₁ := by
      have hleft : hlocal.localInverse (g₂ x) = x :=
        hlocal.localInverse_left_inv hlocal.localInverse_mem_target
      have hinv := hlocal.localInverse.toPartialEquiv.left_inv hlocal.localInverse_mem_source
      rw [hleft] at hinv
      exact hinv.trans hA
    have hx_ΨM : x ∈ Ψ_M.source := by
      rw [PartialDiffeomorph.trans_source, mem_inter_iff, mem_preimage]
      refine ⟨hx_Φ, ?_⟩
      have heM_symm_src : e_M.symm.source = interior e.target :=
        TauCeti.extChartPartialDiffeomorph_target I n x
      rw [heM_symm_src, hΦx]
      exact hp₁
    have hx_dom : x ∈ domChart.source := by
      rw [OpenPartialHomeomorph.trans_source, PartialDiffeomorph.toOpenPartialHomeomorph_source,
        PartialDiffeomorph.restrOpen_source, PartialDiffeomorph.toFun'_toOpenPartialHomeomorph,
        PartialDiffeomorph.coe_restrOpen]
      refine ⟨⟨hx_ΨM, hxV⟩, ?_⟩
      have heM_symm : e_M.symm p₁ = e.symm p₁ :=
        TauCeti.extChartPartialDiffeomorph_symm_apply I n x p₁
      rw [mem_preimage, PartialDiffeomorph.coe_trans, Function.comp_apply, hΦx, heM_symm,
        ← extChartAt_source (I := I)]
      exact e.map_target (interior_subset hp₁)
    have hdom_sub : domChart.source ⊆ f ⁻¹' codChart.source := by
      intro y hy
      rw [OpenPartialHomeomorph.trans_source, PartialDiffeomorph.toOpenPartialHomeomorph_source,
        PartialDiffeomorph.restrOpen_source] at hy
      exact hVsub hy.1.2
    let equiv : E ≃L[ℝ] (F × D.ker) := A.symm.trans L
    apply (IsSubmersionAtOfComplement.congr_F K).mp
    refine IsSubmersionAtOfComplement.mk_of_charts equiv domChart codChart
      hx_dom hfx_cod hdomChart_mem hcodChart_mem hdom_sub ?_
    intro v hv
    have hv_tgt : I.symm v ∈ domChart.target := by
      rw [domChart.extend_target] at hv
      exact hv.1
    have hv_range : v ∈ range I := by
      rw [domChart.extend_target] at hv
      exact hv.2
    have hIv : I (I.symm v) = v := I.right_inv hv_range
    have hy_dom : (domChart.extend I).symm v ∈ domChart.source := by
      rw [← domChart.extend_source (I := I)]
      exact (domChart.extend I).map_target hv
    have hfy_cod : f ((domChart.extend I).symm v) ∈ codChart.source := hdom_sub hy_dom
    have hv_chart : I.symm v ∈ (chartAt H x).target := hv_tgt.1
    have hv_e_tgt : v ∈ e.target := by
      rw [extChartAt_target]
      exact ⟨hv_chart, hv_range⟩
    have hv_ΨM_tgt : e.symm v ∈ Ψ_M.target := by
      rw [OpenPartialHomeomorph.trans_target, PartialDiffeomorph.toOpenPartialHomeomorph_target,
        PartialDiffeomorph.restrOpen_target] at hv_tgt
      have hchart_symm : (chartAt H x).symm (I.symm v) = e.symm v :=
        (congrFun ((chartAt H x).extend_coe_symm (I := I)) v).symm
      have hmem := hv_tgt.2
      rw [mem_preimage, hchart_symm] at hmem
      exact hmem.1
    have hv_Φ_tgt : v ∈ Φ.target := by
      rw [PartialDiffeomorph.trans_target] at hv_ΨM_tgt
      have hv_eM : e_M.symm.symm (e.symm v) ∈ Φ.target := hv_ΨM_tgt.2
      have he_eq : e_M.symm.symm (e.symm v) = v := by
        change e_M (e.symm v) = v
        rw [TauCeti.coe_extChartPartialDiffeomorph]
        exact e.right_inv hv_e_tgt
      rwa [he_eq] at hv_eM
    have hdom_symm : (domChart.extend I).symm v = hlocal.localInverse v := by
      rw [OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply,
        OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply,
        PartialDiffeomorph.coe_toOpenPartialHomeomorph_symm]
      have hchart_symm : (chartAt H x).symm (I.symm v) = e.symm v :=
        (congrFun ((chartAt H x).extend_coe_symm (I := I)) v).symm
      rw [hchart_symm]
      have hrestr : (Ψ_M.restrOpen V hV).symm (e.symm v) = Ψ_M.symm (e.symm v) :=
        congrFun (PartialDiffeomorph.coe_restrOpen_symm Ψ_M hV) (e.symm v)
      rw [hrestr, PartialDiffeomorph.coe_trans_symm, Function.comp_apply]
      have he_eq : e_M.symm.symm (e.symm v) = v := by
        change e_M (e.symm v) = v
        rw [TauCeti.coe_extChartPartialDiffeomorph]
        exact e.right_inv hv_e_tgt
      rw [he_eq]
      rfl
    have hg₂_inv : g₂ (hlocal.localInverse v) = v :=
      hlocal.localInverse_right_inv hv_Φ_tgt
    have hg₁_inv : g₁ (hlocal.localInverse v) = A.symm v :=
      A.symm_apply_eq.mpr hg₂_inv.symm |>.symm
    have hc_inv : c (f (hlocal.localInverse v)) + shiftF = (L (A.symm v)).1 := by
      have := congrArg (fun z ↦ (L z).1) hg₁_inv
      simpa only [g₁, ContinuousLinearEquiv.apply_symm_apply] using this
    change codChart.extend J (f ((domChart.extend I).symm v)) = (equiv v).1
    rw [hcod_ext _ hfy_cod, hdom_symm, hc_inv]
    rfl

/-- A `C^n` map (`1 ≤ n`) between finite-dimensional manifolds whose differential is surjective at
every interior point of `M` is a `C^n` submersion. -/
theorem contMDiff_isSubmersion_of_surjective_mfderiv_of_isInteriorPoint
    {E F G H M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace G N]
    {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N]
    {f : M → N} (hf : ContMDiff I J n f) (hn : 1 ≤ n)
    (hInt : ∀ x : M, I.IsInteriorPoint x)
    (hs : ∀ x : M, Surjective (mfderiv I J f x)) :
    Manifold.IsSubmersion I J n f := by
  have hsub : Manifold.IsSubmersionOfComplement
      (Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ) I J n f :=
    Manifold.isSubmersionOfComplement_iff.mpr fun x ↦
      isSubmersionAtOfComplement_of_surjective_mfderiv_of_isInteriorPoint
        hf.contMDiffOn isOpen_univ (mem_univ x) (hInt x) hn (hs x)
  exact hsub.isSubmersion

end SubmersionNormalForm

section CriticalPoints

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- A smooth submersion preserves and reflects critical points of differentiable functions at
every point `p : M` (`mvfderiv` version). Surjectivity of `φ` is not required here. -/
theorem criticalPoint_comp_iff_of_isSubmersion
    {φ : M → N} (hφ : Manifold.IsSubmersion I J ∞ φ) {f : N → ℝ} {p : M}
    (hf : MDifferentiableAt J 𝓘(ℝ) f (φ p)) :
    mvfderiv I (f ∘ φ) p = 0 ↔ mvfderiv J f (φ p) = 0 := by
  have hφ_diff : MDifferentiableAt I J φ p := hφ.contMDiff.mdifferentiableAt (by simp)
  have hsurj : Surjective (mfderiv I J φ p) := hφ.surjective_mfderiv (by simp) p
  rw [mvfderiv_comp p hf hφ_diff]
  constructor
  · intro h
    ext w
    obtain ⟨v, rfl⟩ := hsurj w
    exact DFunLike.congr_fun h v
  · intro h
    rw [h, ContinuousLinearMap.zero_comp]

/-- A surjective smooth submersion `φ : M → N` preserves and reflects global critical-point-freeness
(vanishing sets of the differential) for every differentiable function `f : N → ℝ`. -/
theorem criticalPoint_comp_iff_of_isSubmersion_of_surjective
    {φ : M → N} (hφ : Manifold.IsSubmersion I J ∞ φ) (hsurj : Surjective φ)
    {f : N → ℝ} (hf : MDifferentiable J 𝓘(ℝ) f) :
    (∀ p : M, mvfderiv I (f ∘ φ) p = 0) ↔ (∀ q : N, mvfderiv J f q = 0) := by
  constructor
  · intro hp q
    obtain ⟨p, rfl⟩ := hsurj q
    exact (criticalPoint_comp_iff_of_isSubmersion hφ (hf (φ p))).mp (hp p)
  · intro hq p
    exact (criticalPoint_comp_iff_of_isSubmersion hφ (hf (φ p))).mpr (hq (φ p))

/-- A smooth submersion between Riemannian manifolds preserves and reflects vanishing of the
Riemannian gradient at every point `p : M`. -/
theorem mgradient_comp_eq_zero_iff_of_isSubmersion
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold I 1 M] [IsManifold J 1 N]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    {φ : M → N} (hφ : Manifold.IsSubmersion I J ∞ φ) {f : N → ℝ} {p : M}
    (hf : MDifferentiableAt J 𝓘(ℝ) f (φ p)) :
    TauCeti.Manifold.mgradient I (f ∘ φ) p = 0 ↔
      TauCeti.Manifold.mgradient J f (φ p) = 0 := by
  rw [TauCeti.Manifold.mgradient_eq_zero_iff, TauCeti.Manifold.mgradient_eq_zero_iff]
  exact criticalPoint_comp_iff_of_isSubmersion hφ hf

/-- A surjective smooth submersion between Riemannian manifolds identifies functions with
everywhere-vanishing gradient on `N` with those whose pullback has everywhere-vanishing gradient
on `M`. -/
theorem mgradient_comp_eq_zero_iff_of_isSubmersion_of_surjective
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold I 1 M] [IsManifold J 1 N]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    {φ : M → N} (hφ : Manifold.IsSubmersion I J ∞ φ) (hsurj : Surjective φ)
    {f : N → ℝ} (hf : MDifferentiable J 𝓘(ℝ) f) :
    (∀ p : M, TauCeti.Manifold.mgradient I (f ∘ φ) p = 0) ↔
      (∀ q : N, TauCeti.Manifold.mgradient J f q = 0) := by
  constructor
  · intro hp q
    obtain ⟨p, rfl⟩ := hsurj q
    exact (mgradient_comp_eq_zero_iff_of_isSubmersion hφ (hf (φ p))).mp (hp p)
  · intro hq p
    exact (mgradient_comp_eq_zero_iff_of_isSubmersion hφ (hf (φ p))).mpr (hq (φ p))

/-- Characterization of smooth submersions via critical points of pullbacks: for a smooth map
`φ : M → N` from a finite-dimensional boundaryless manifold into a finite-dimensional Hausdorff
manifold, `φ` is a smooth submersion if and only if for every smooth `f : N → ℝ` and every `p : M`,
`p` is critical for `f ∘ φ` exactly when `φ p` is critical for `f`. -/
theorem isSubmersion_iff_forall_criticalPoint_comp_iff
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold I ∞ M] [IsManifold J ∞ N]
    [BoundarylessManifold I M] [T2Space N]
    {φ : M → N} (hφ : ContMDiff I J ∞ φ) :
    Manifold.IsSubmersion I J ∞ φ ↔
      ∀ (f : N → ℝ), ContMDiff J 𝓘(ℝ) ∞ f →
        ∀ p : M, mvfderiv I (f ∘ φ) p = 0 ↔ mvfderiv J f (φ p) = 0 := by
  constructor
  · intro hsub f hf p
    exact criticalPoint_comp_iff_of_isSubmersion hsub (hf.mdifferentiable (by simp) (φ p))
  · intro hcrit
    refine contMDiff_isSubmersion_of_surjective_mfderiv_of_isInteriorPoint hφ (by simp)
      (fun _ ↦ BoundarylessManifold.isInteriorPoint) fun p ↦ ?_
    by_contra hnsurj
    set D : TangentSpace I p →ₗ[ℝ] TangentSpace J (φ p) := (mfderiv I J φ p).toLinearMap
    have hrange_ne : LinearMap.range D ≠ ⊤ := by
      intro htop
      exact hnsurj (LinearMap.range_eq_top.mp htop)
    obtain ⟨w, hw_not⟩ : ∃ w : TangentSpace J (φ p), w ∉ LinearMap.range D := by
      by_contra hall
      push Not at hall
      exact hrange_ne (Submodule.eq_top_iff'.mpr hall)
    have hqw : (LinearMap.range D).mkQ w ≠ 0 := by
      intro h0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
      exact hw_not h0
    obtain ⟨ψ, hψ_ne⟩ := exists_dual_apply_ne_zero hqw
    let η : TangentSpace J (φ p) →L[ℝ] ℝ := (ψ.comp (LinearMap.range D).mkQ).toContinuousLinearMap
    have hηw : η w ≠ 0 := hψ_ne
    have hη_comp : ∀ u : TangentSpace I p, η (mfderiv I J φ p u) = 0 := by
      intro u
      have hu : D u ∈ LinearMap.range D := ⟨u, rfl⟩
      change ψ (Submodule.Quotient.mk (D u)) = 0
      rw [(Submodule.Quotient.mk_eq_zero _).mpr hu, map_zero]
    let ηF : F →L[ℝ] ℝ := η.comp (tangentSpaceCastModel J (φ p)).symm.toContinuousLinearMap
    let c := extChartAt J (φ p)
    let g : N → ℝ := fun y ↦ ηF (c y - c (φ p))
    have hg_on : ContMDiffOn J 𝓘(ℝ) ∞ g (chartAt G (φ p)).source := by
      have hsub_cont : ContMDiffOn J 𝓘(ℝ, F) ∞ (fun y ↦ c y - c (φ p)) (chartAt G (φ p)).source :=
        (contMDiffOn_extChartAt (I := J) (x := φ p)).sub contMDiffOn_const
      exact ηF.contDiff.contMDiff.comp_contMDiffOn hsub_cont
    let ρ : SmoothBumpFunction J (φ p) := Classical.arbitrary (SmoothBumpFunction J (φ p))
    let f : N → ℝ := fun y ↦ ρ y • g y
    have hf_smooth : ContMDiff J 𝓘(ℝ) ∞ f := ρ.contMDiff_smul hg_on
    have hf_ev : f =ᶠ[𝓝 (φ p)] g := by
      filter_upwards [ρ.eventuallyEq_one] with y hy
      simp [f, hy]
    have hg_diff : DifferentiableAt ℝ (fun u : F ↦ ηF (u - c (φ p))) (c (φ p)) :=
      ηF.differentiableAt.comp _ (differentiableAt_id.sub_const _)
    have hmvf_f : mvfderiv J f (φ p) = η := by
      ext v
      rw [Filter.EventuallyEq.mvfderiv_eq hf_ev]
      have hg_comp : g = (fun u : F ↦ ηF (u - c (φ p))) ∘ c := rfl
      rw [hg_comp, TauCeti.mvfderiv_comp_apply_of_differentiableAt hg_diff
        (mdifferentiableAt_extChartAt (mem_chart_source G (φ p)))]
      have hfd : fderiv ℝ (fun u : F ↦ ηF (u - c (φ p))) (c (φ p)) = ηF := by
        simpa [Function.comp_def] using
          ((ηF.hasFDerivAt.comp (c (φ p)) ((hasFDerivAt_id (c (φ p))).sub_const (c (φ p)))).fderiv)
      rw [hfd, TauCeti.mvfderiv_apply_of_eventuallyEq_extChartAt EventuallyEq.rfl v]
      rfl
    have hmvf_comp : mvfderiv I (f ∘ φ) p = 0 := by
      ext u
      rw [mvfderiv_comp p (hf_smooth.mdifferentiable (by simp) (φ p))
        (hφ.mdifferentiable (by simp) p), ContinuousLinearMap.comp_apply, hmvf_f, hη_comp u,
        zero_apply]
    have hmvf_zero := (hcrit f hf_smooth p).mp hmvf_comp
    rw [hmvf_f] at hmvf_zero
    exact hηw (by rw [hmvf_zero, zero_apply])

end CriticalPoints

section RieszAndAdjoint

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- Under the Riesz duality `InnerProductSpace.toDual`, the metric adjoint `(mfderiv I J ψ p)†`
corresponds to pullback of covectors along `mfderiv I J ψ p`. -/
theorem rieszDual_adjoint_eq_pullback_rieszDual (ψ : M → N) (p : M)
    (v : TangentSpace J (ψ p)) :
    (InnerProductSpace.toDual ℝ (TangentSpace I p)) ((mfderiv I J ψ p).adjoint v) =
      ((InnerProductSpace.toDual ℝ (TangentSpace J (ψ p))) v).comp (mfderiv I J ψ p) := by
  ext w
  simp [ContinuousLinearMap.adjoint_inner_left]

/-- The metric adjoint `(mfderiv I J ψ p)† v` equals the fibrewise Riesz dual at `p` of the
pulled-back covector `(toDual v) ∘ mfderiv I J ψ p`. -/
theorem adjoint_eq_rieszDual_comp_toDual [IsManifold I 1 M] (ψ : M → N) (p : M)
    (v : TangentSpace J (ψ p)) :
    (mfderiv I J ψ p).adjoint v =
      Riemannian.Tensor.rieszDual p
        (((InnerProductSpace.toDual ℝ (TangentSpace J (ψ p))) v).comp (mfderiv I J ψ p)) := by
  apply (Riemannian.Tensor.eq_rieszDual_iff_inner_eq).mpr
  intro w
  simp [ContinuousLinearMap.adjoint_inner_left]

/-- The Riemannian gradient of a pullback `f ∘ ψ` at `p` equals the metric adjoint of
`mfderiv I J ψ p` applied to the Riemannian gradient of `f` at `ψ p`. -/
theorem mgradient_comp_eq_adjoint_mgradient [IsManifold I 1 M] [IsManifold J 1 N]
    {ψ : M → N} {f : N → ℝ} {p : M}
    (hf : MDifferentiableAt J 𝓘(ℝ) f (ψ p)) (hψ : MDifferentiableAt I J ψ p) :
    TauCeti.Manifold.mgradient I (f ∘ ψ) p =
      (mfderiv I J ψ p).adjoint (TauCeti.Manifold.mgradient J f (ψ p)) := by
  apply ext_inner_right ℝ
  intro v
  rw [TauCeti.Manifold.inner_mgradient_comp hf hψ, ContinuousLinearMap.adjoint_inner_left]

end RieszAndAdjoint

section RetractionStep

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] (J : ModelWithCorners ℝ F G)
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- Given a map `ψ : M → N` and a retraction `r` on `M`, the induced step map on
`T_{ψ p} N` lifts tangent vectors via `(mfderiv I J ψ p)†`, retracts on `M`, and pushes forward
by `ψ`. -/
def retractionStepMap (ψ : M → N) (r : Retraction I M) (p : M)
    (v : TangentSpace J (ψ p)) : N :=
  ψ (r.toFun p ((mfderiv I J ψ p).adjoint v))

variable {I J}

/-- Unfolding equality for `retractionStepMap`. -/
theorem retractionStepMap_def (ψ : M → N) (r : Retraction I M) (p : M) :
    retractionStepMap I J ψ r p = fun v ↦ ψ (r.toFun p ((mfderiv I J ψ p).adjoint v)) :=
  (rfl)

/-- Pointwise evaluation rule for `retractionStepMap`. -/
@[simp]
theorem retractionStepMap_apply (ψ : M → N) (r : Retraction I M) (p : M)
    (v : TangentSpace J (ψ p)) :
    retractionStepMap I J ψ r p v = ψ (r.toFun p ((mfderiv I J ψ p).adjoint v)) :=
  (rfl)

/-- At the zero tangent vector, `retractionStepMap` evaluates to `ψ p`. -/
theorem retractionStepMap_zero (ψ : M → N) (r : Retraction I M) (p : M) :
    retractionStepMap I J ψ r p 0 = ψ p := by
  simp [retractionStepMap_apply, r.zero_apply]

private theorem mfderiv_retractionStepMap_zero
    {ψ : M → N} {p : M} (hψ : MDifferentiableAt I J ψ p) (r : Retraction I M)
    (v : TangentSpace J (ψ p)) :
    mfderiv 𝓘(ℝ, F) J (fun w : F ↦ retractionStepMap I J ψ r p w) 0 v =
      (mfderiv I J ψ p ((mfderiv I J ψ p).adjoint v) :
        TangentSpace J (retractionStepMap I J ψ r p 0)) := by
  let A : F →L[ℝ] E :=
    (tangentSpaceCastModel I p).toContinuousLinearMap ∘L
      (mfderiv I J ψ p).adjoint ∘L
      (tangentSpaceCastModel J (ψ p)).symm.toContinuousLinearMap
  have hA : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, E) A 0 A := A.hasFDerivAt.hasMFDerivAt
  have hR0 : HasMFDerivAt 𝓘(ℝ, E) I (fun u : E ↦ r.toFun p u) (A 0)
      (mfderiv 𝓘(ℝ, E) I (fun u : E ↦ r.toFun p u) 0) := by
    rw [map_zero]
    exact (r.mdifferentiableAt_apply p 0).hasMFDerivAt
  have hrA : HasMFDerivAt 𝓘(ℝ, F) I ((fun u : E ↦ r.toFun p u) ∘ A) 0
      ((mfderiv 𝓘(ℝ, E) I (fun u : E ↦ r.toFun p u) 0).comp A) :=
    hR0.comp 0 hA
  have hψ0 : HasMFDerivAt I J ψ (((fun u : E ↦ r.toFun p u) ∘ A) 0) (mfderiv I J ψ p) := by
    have h0 : ((fun u : E ↦ r.toFun p u) ∘ A) 0 = p := by
      simp only [Function.comp_apply, map_zero]
      exact r.zero_apply p
    rw [h0]
    exact hψ.hasMFDerivAt
  have hcomp := hψ0.comp 0 hrA
  have hfun : (fun w : F ↦ retractionStepMap I J ψ r p w) =
      ψ ∘ (fun u : E ↦ r.toFun p u) ∘ A := rfl
  rw [hfun, hcomp.mfderiv]
  have harg : (mfderiv 𝓘(ℝ, E) I (fun u : E ↦ r.toFun p u) 0 (A v) : TangentSpace I p) =
      (mfderiv I J ψ p).adjoint v :=
    r.mfderiv_zero_apply p ((mfderiv I J ψ p).adjoint v)
  exact congrArg (mfderiv I J ψ p) harg

/-- For a smooth map `ψ : M → N` and a smooth retraction `r` on `M`, the induced step map
`retractionStepMap I J ψ r p` is a pointed retraction at `ψ p` for every `p : M` if and only if
`ψ` is a Riemannian submersion. -/
theorem isPointedRetractionAt_retractionStepMap_iff
    [IsManifold I ∞ M] [IsManifold J ∞ N]
    {ψ : M → N} (hψ : ContMDiff I J ∞ ψ) (r : Retraction I M) :
    (∀ p : M, IsPointedRetractionAt J (ψ p) (retractionStepMap I J ψ r p)) ↔
      TauCeti.IsRiemannianSubmersion I J ψ := by
  constructor
  · intro hret
    have hadj : ∀ (p : M) (v : TangentSpace J (ψ p)),
        mfderiv I J ψ p ((mfderiv I J ψ p).adjoint v) = v := by
      intro p v
      have h0 := (hret p).mfderiv_zero v
      rw [mfderiv_retractionStepMap_zero (hψ.mdifferentiable (by simp) p) r v] at h0
      exact h0
    have hsurj : ∀ p : M, Surjective (mfderiv I J ψ p) := by
      intro p v
      exact ⟨(mfderiv I J ψ p).adjoint v, hadj p v⟩
    have hInt : ∀ p : M, I.IsInteriorPoint p := by
      intro p
      have hIdiff : MDifferentiableAt 𝓘(ℝ, E) I (fun u : E ↦ r.toFun p u) 0 :=
        r.mdifferentiableAt_apply p 0
      have hIsurj : Surjective (mfderiv 𝓘(ℝ, E) I (fun u : E ↦ r.toFun p u) 0) := by
        intro v
        refine ⟨(v : E), ?_⟩
        exact r.mfderiv_zero_apply p v
      have h0 : I.IsInteriorPoint (r.toFun p 0) :=
        hIdiff.isInteriorPoint_of_surjective_mfderiv hIsurj BoundarylessManifold.isInteriorPoint
      rwa [r.zero_apply] at h0
    refine ⟨contMDiff_isSubmersion_of_surjective_mfderiv_of_isInteriorPoint hψ
      (by simp) hInt hsurj, fun p v hv ↦ ?_⟩
    have hpi : (mfderiv I J ψ p).IsPartialIsometry := by
      rw [ContinuousLinearMap.isPartialIsometry_iff]
      ext u
      exact hadj p (mfderiv I J ψ p u)
    exact hpi.norm_map hv
  · intro hsub p
    refine ⟨?_, retractionStepMap_zero ψ r p, fun v ↦ ?_⟩
    · let A : F →L[ℝ] E :=
        (tangentSpaceCastModel I p).toContinuousLinearMap ∘L
          (mfderiv I J ψ p).adjoint ∘L
          (tangentSpaceCastModel J (ψ p)).symm.toContinuousLinearMap
      change ContMDiff 𝓘(ℝ, F) J ∞ (ψ ∘ (fun u : E ↦ r.toFun p u) ∘ A)
      exact hψ.comp ((r.contMDiff_apply p).comp A.contDiff.contMDiff)
    · rw [mfderiv_retractionStepMap_zero (hψ.mdifferentiable (by simp) p) r v,
        hsub.mfderiv_adjoint_apply p v]

end RetractionStep

end RiemannianOptimization
