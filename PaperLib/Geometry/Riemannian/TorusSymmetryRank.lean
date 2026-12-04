/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.CommutingKilling
public import PaperLib.Geometry.Riemannian.IsometricEmbedding
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic

import Mathlib.LinearAlgebra.Projection
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Basic
import TauCeti.Geometry.Lie.Exponential.LocalInverse
import TauCeti.Geometry.Lie.FundamentalVectorField
import TauCeti.Geometry.Lie.Subgroup.Commutative
import TauCeti.Geometry.Lie.Subgroup.Embedded
import TauCeti.Geometry.Lie.Subgroup.Torus
import TauCeti.Geometry.Lie.Tangent.LeftInvariantDerivation
import TauCeti.Geometry.Manifold.GroupAction.Orbit
import TauCeti.Geometry.Manifold.GroupAction.TransverseSlice
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Ext
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Topology.Algebra.Group.Connected
import TauCeti.Topology.Algebra.ProperAction.Basic

/-!
# Principal Torus Orbits and Riemannian Symmetry Rank

Reusable Riemannian geometry foundations for effective isometric torus actions and symmetry rank:

1. **Principal-orbit openness and density**: for any smooth effective isometric action of
   `CircleTorus r` on a connected, boundaryless, Hausdorff, finite-dimensional smooth Riemannian
   manifold `M`, the free locus `{x : M | MulAction.stabilizer (CircleTorus r) x = ⊥}` is open
   and dense in `M`. At any free point `x`, the orbit map `t ↦ t • x` is a smooth embedding whose
   pullback metric makes it an isometric immersion with flat domain (`curvatureTensor = 0`).
2. **Symmetry rank API**: `HasEffectiveIsometricTorusAction`, `symmetryRank`, the dimensional bound
   `symmetryRank I M ≤ Module.finrank ℝ E` on connected boundaryless Hausdorff manifolds, and the
   exact computation `symmetryRank (𝓡 1) Circle = 1` for the round unit circle.

## Main declarations

* `RiemannianGeometry.isOpen_setOf_stabilizer_eq_bot_of_isometric_circleTorusAction`,
  `RiemannianGeometry.dense_setOf_stabilizer_eq_bot_of_isometric_circleTorusAction`,
  `RiemannianGeometry.isSmoothEmbedding_orbit_of_stabilizer_eq_bot`,
  `RiemannianGeometry.orbitPullbackMetric`, `RiemannianGeometry.orbitPullbackMetric_def`,
  `RiemannianGeometry.orbitPullbackMetric_inner`,
  `RiemannianGeometry.isIsometricImmersion_orbit_of_stabilizer_eq_bot`,
  `RiemannianGeometry.isKillingField_circleTorusCoordField_orbitPullbackMetric`,
  `RiemannianGeometry.curvatureTensor_orbitPullbackMetric_eq_zero`
* `RiemannianGeometry.HasEffectiveIsometricTorusAction`,
  `RiemannianGeometry.hasEffectiveIsometricTorusAction_iff`,
  `RiemannianGeometry.symmetryRank`, `RiemannianGeometry.symmetryRank_def`,
  `RiemannianGeometry.hasEffectiveIsometricTorusAction_zero`,
  `RiemannianGeometry.le_finrank_of_hasEffectiveIsometricTorusAction`,
  `RiemannianGeometry.bddAbove_setOf_hasEffectiveIsometricTorusAction`,
  `RiemannianGeometry.symmetryRank_le_of_forall`,
  `RiemannianGeometry.le_symmetryRank_of_hasEffectiveIsometricTorusAction`,
  `RiemannianGeometry.symmetryRank_le_finrank`,
  `RiemannianGeometry.hasEffectiveIsometricTorusAction_circle_one`,
  `RiemannianGeometry.symmetryRank_circle`

## References

* K. Grove and C. Searle, *Positively curved manifolds with maximal symmetry-rank*,
  J. Pure Appl. Algebra 91 (1994), 137–142.
* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press (1972), Ch. IV.
* S. Kobayashi, *Transformation Groups in Differential Geometry*, Springer (1972), Ch. I–II.
-/

public section

open Bundle CovariantDerivative Filter Function Manifold Metric Set Topology VectorField
open PaperLib.Geometry.Riemannian
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RiemannianGeometry

noncomputable section

namespace RiemannianGeometry

/-! ### 1. Principal-orbit openness, density, and orbit pullback flatness -/

section IsometricTorusAction

private def smulRiemannianIsometry
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (TangentSpace I (M := M))]
    {r : ℕ} [MulAction (CircleTorus r) M]
    [ContMDiffSMul (circleTorusModel r) I ∞ (CircleTorus r) M]
    (hisom : ∀ (t : CircleTorus r) (x : M) (v w : TangentSpace I x),
      inner ℝ (mfderiv I I (fun y ↦ t • y) x v) (mfderiv I I (fun y ↦ t • y) x w) = inner ℝ v w)
    (t : CircleTorus r) : RiemannianIsometry I I M M where
  toDiffeomorph := Diffeomorph.smul (circleTorusModel r) I ∞ t
  inner_mfderiv' := fun x v w ↦ hisom t x v w

private lemma mulInvariantExp_add_circleTorus {r : ℕ}
    (u v : GroupLieAlgebra (circleTorusModel r) (CircleTorus r)) :
    mulInvariantExp (I := circleTorusModel r) (G := CircleTorus r) (u + v) =
      mulInvariantExp (I := circleTorusModel r) (G := CircleTorus r) u *
        mulInvariantExp (I := circleTorusModel r) (G := CircleTorus r) v := by
  let eL := leftInvariantDerivationEquivGroupLieAlgebra
    (I := circleTorusModel r) (G := CircleTorus r) BoundarylessManifold.isInteriorPoint
  have h : lieExp (I := circleTorusModel r) (eL.symm u + eL.symm v) =
      lieExp (I := circleTorusModel r) (eL.symm u) *
        lieExp (I := circleTorusModel r) (eL.symm v) :=
    lieExp_add (eL.symm u) (eL.symm v)
  simpa only [lieExp_eq_mulInvariantExp, map_add, eL, LinearEquiv.apply_symm_apply] using h

private lemma adjointContinuousLinearMap_circleTorus_eq_id {r : ℕ} (t : CircleTorus r) :
    Lie.adjointContinuousLinearMap (I := circleTorusModel r) t =
      ContinuousLinearMap.id ℝ (GroupLieAlgebra (circleTorusModel r) (CircleTorus r)) := by
  ext ξ
  rw [Lie.adjointContinuousLinearMap_apply, ContinuousLinearMap.id_apply]
  change mfderiv (circleTorusModel r) (circleTorusModel r)
    (Lie.conjDiffeomorph (I := circleTorusModel r) (n := 1) t) 1 ξ = ξ
  have hid : (Lie.conjDiffeomorph (I := circleTorusModel r) (n := 1) t :
      CircleTorus r → CircleTorus r) = id := by
    funext g
    rw [Lie.conjDiffeomorph_apply, mul_inv_cancel_comm, id_eq]
  rw [hid, mfderiv_id, ContinuousLinearMap.id_apply]

private lemma eqRec_inner
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (TangentSpace I (M := M))]
    {x y : M} (h : y = x) (v w : TangentSpace I y) :
    inner ℝ (h ▸ v : TangentSpace I x) (h ▸ w : TangentSpace I x) = inner ℝ v w := by
  subst h
  rfl

private lemma eqRec_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (TangentSpace I (M := M))]
    {x y : M} (h : y = x) (v : TangentSpace I y) :
    ‖(h ▸ v : TangentSpace I x)‖ = ‖v‖ := by
  subst h
  rfl

private lemma eqRec_riemannianExp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (TangentSpace I (M := M))]
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I (M := M))]
    {x y : M} (h : y = x) (v : TangentSpace I y) :
    riemannianExp I M x (h ▸ v : TangentSpace I x) = riemannianExp I M y v := by
  subst h
  rfl

private lemma mem_ball_prod_zero {α β : Type*} [SeminormedAddCommGroup α] [SeminormedAddCommGroup β]
    {r : ℝ} {a : α} {b : β} (ha : ‖a‖ < r) (hb : ‖b‖ < r) :
    (a, b) ∈ Metric.ball ((0 : α), (0 : β)) r := by
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, dist_zero_right]
  exact ⟨ha, hb⟩

private lemma mfderiv_smul_mem_orbitTangent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {r : ℕ} [MulAction (CircleTorus r) M]
    [ContMDiffSMul (circleTorusModel r) I ∞ (CircleTorus r) M]
    {x : M} {t : CircleTorus r} (ht : t ∈ MulAction.stabilizer (CircleTorus r) x)
    {u : TangentSpace I x}
    (hu : u ∈ (InfinitesimalAction.fundamental
      (circleTorusModel r) (CircleTorus r) I M).orbitTangent x) :
    (MulAction.mem_stabilizer_iff.mp ht ▸ mfderiv I I (fun y : M ↦ t • y) x u :
      TangentSpace I x) = u := by
  have : ContMDiffSMul (circleTorusModel r) I 1 (CircleTorus r) M :=
    ContMDiffSMul.of_le (M := M) ENat.LEInfty.out
  rw [InfinitesimalAction.mem_orbitTangent_iff] at hu
  obtain ⟨ξ, rfl⟩ := hu
  rw [InfinitesimalAction.fundamental_apply]
  have hfv := mfderiv_smul_fundamentalVectorField (I := circleTorusModel r) (I' := I) t ξ x
  rw [adjointContinuousLinearMap_circleTorus_eq_id, ContinuousLinearMap.id_apply] at hfv
  have key : ∀ (y : M) (hy : y = x) (w : TangentSpace I y),
      w = fundamentalVectorField I ξ y →
      (hy ▸ w : TangentSpace I x) = fundamentalVectorField I ξ x := by
    rintro _ rfl _ h
    exact h
  exact key _ (MulAction.mem_stabilizer_iff.mp ht) _ hfv

private lemma mfderiv_smul_mem_orthogonal_orbitTangent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (TangentSpace I (M := M))]
    {r : ℕ} [MulAction (CircleTorus r) M]
    [ContMDiffSMul (circleTorusModel r) I ∞ (CircleTorus r) M]
    (hisom : ∀ (t : CircleTorus r) (x : M) (v w : TangentSpace I x),
      inner ℝ (mfderiv I I (fun y ↦ t • y) x v) (mfderiv I I (fun y ↦ t • y) x w) = inner ℝ v w)
    {x : M} {t : CircleTorus r} (ht : t ∈ MulAction.stabilizer (CircleTorus r) x)
    {v : TangentSpace I x}
    (hv : v ∈ ((InfinitesimalAction.fundamental
      (circleTorusModel r) (CircleTorus r) I M).orbitTangent x)ᗮ) :
    (MulAction.mem_stabilizer_iff.mp ht ▸ mfderiv I I (fun y ↦ t • y) x v :
      TangentSpace I x) ∈
      ((InfinitesimalAction.fundamental
        (circleTorusModel r) (CircleTorus r) I M).orbitTangent x)ᗮ := by
  rw [Submodule.mem_orthogonal] at hv ⊢
  intro u hu
  have htx : t • x = x := MulAction.mem_stabilizer_iff.mp ht
  have hu_eq := mfderiv_smul_mem_orbitTangent ht hu
  rw [← hu_eq, eqRec_inner htx, hisom t x u v]
  exact hv u hu

private lemma mfderiv_mulInvariantExp_modelSpace_zero_apply {r : ℕ}
    (η : Fin r → EuclideanSpace ℝ (Fin 1)) :
    mfderiv 𝓘(ℝ, Fin r → EuclideanSpace ℝ (Fin 1)) (circleTorusModel r)
      (fun ξ : Fin r → EuclideanSpace ℝ (Fin 1) ↦
        mulInvariantExp (I := circleTorusModel r) (G := CircleTorus r)
          (ξ : GroupLieAlgebra (circleTorusModel r) (CircleTorus r))) 0 η =
      (η : GroupLieAlgebra (circleTorusModel r) (CircleTorus r)) := by
  have hsmooth : ContMDiff 𝓘(ℝ, Fin r → EuclideanSpace ℝ (Fin 1)) (circleTorusModel r) ∞
      (fun ξ : Fin r → EuclideanSpace ℝ (Fin 1) ↦
        mulInvariantExp (I := circleTorusModel r) (G := CircleTorus r)
          (ξ : GroupLieAlgebra (circleTorusModel r) (CircleTorus r))) :=
    contMDiff_mulInvariantExp (I := circleTorusModel r) (G := CircleTorus r)
  have hline : mfderiv 𝓘(ℝ, ℝ) (circleTorusModel r)
      (fun t : ℝ ↦ mulInvariantExp (I := circleTorusModel r) (G := CircleTorus r)
        (t • (η : GroupLieAlgebra (circleTorusModel r) (CircleTorus r)))) 0 1 =
      (η : GroupLieAlgebra (circleTorusModel r) (CircleTorus r)) := by
    have h := DFunLike.congr_fun
      (hasMFDerivAt_mulInvariantExp_smul_zero (I := circleTorusModel r) (G := CircleTorus r)
        (η : GroupLieAlgebra (circleTorusModel r) (CircleTorus r))).mfderiv 1
    exact h.trans (by
      change (1 : ℝ) • (η : GroupLieAlgebra (circleTorusModel r) (CircleTorus r)) = _
      exact one_smul ℝ _)
  have hray : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin r → EuclideanSpace ℝ (Fin 1))
      (fun t : ℝ ↦ t • η) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight η) := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const η).hasFDerivAt
    rw [one_smul] at h
    exact hasMFDerivAt_iff_hasFDerivAt.2 h
  have hcomp := mfderiv_comp_apply (0 : ℝ)
    (hsmooth.mdifferentiableAt (by simp)) hray.mdifferentiableAt (1 : ℝ)
  rw [hray.mfderiv] at hcomp
  have harg : ((1 : ℝ →L[ℝ] ℝ).smulRight η) 1 = η := by
    change (1 : ℝ) • η = η
    exact one_smul ℝ η
  have hcomp2 := hcomp.trans
    (congrArg (mfderiv 𝓘(ℝ, Fin r → EuclideanSpace ℝ (Fin 1)) (circleTorusModel r)
      (fun ξ : Fin r → EuclideanSpace ℝ (Fin 1) ↦
        mulInvariantExp (I := circleTorusModel r) (G := CircleTorus r)
          (ξ : GroupLieAlgebra (circleTorusModel r) (CircleTorus r)))
      (((0 : ℝ) • η : Fin r → EuclideanSpace ℝ (Fin 1)))) harg)
  have hpt : ((0 : ℝ) • η : Fin r → EuclideanSpace ℝ (Fin 1)) = 0 := zero_smul ℝ η
  have hcongr := DFunLike.congr_fun
    (mfderiv_congr_point (I := 𝓘(ℝ, Fin r → EuclideanSpace ℝ (Fin 1))) (I' := circleTorusModel r)
      (f := fun ξ : Fin r → EuclideanSpace ℝ (Fin 1) ↦
        mulInvariantExp (I := circleTorusModel r) (G := CircleTorus r)
          (ξ : GroupLieAlgebra (circleTorusModel r) (CircleTorus r))) hpt) η
  exact hcongr.symm.trans (hcomp2.symm.trans hline)

private lemma sliceMap_smooth_and_hasMFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (TangentSpace I (M := M))]
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I (M := M))]
    {r : ℕ} [MulAction (CircleTorus r) M]
    [ContMDiffSMul (circleTorusModel r) I ∞ (CircleTorus r) M]
    (x : M) (W : Submodule ℝ (Fin r → EuclideanSpace ℝ (Fin 1)))
    (hW : IsCompl (((InfinitesimalAction.fundamental
      (circleTorusModel r) (CircleTorus r) I M).isotropy x).toSubmodule.comap
        (groupLieAlgebraEquivModelVectorSpace
          (I := circleTorusModel r) (G := CircleTorus r)).symm.toLinearMap) W) :
    let a := InfinitesimalAction.fundamental (circleTorusModel r) (CircleTorus r) I M
    let eG := groupLieAlgebraEquivModelVectorSpace (I := circleTorusModel r) (G := CircleTorus r)
    let N_x := (a.orbitTangent x)ᗮ
    let Ψ : W × N_x → M := fun p ↦
      mulInvariantExp (I := circleTorusModel r) (G := CircleTorus r)
        (eG.symm (p.1 : Fin r → EuclideanSpace ℝ (Fin 1))) •
        riemannianExp I M x (p.2 : TangentSpace I x)
    let Ω : Set (W × N_x) :=
      Set.univ ×ˢ ((Subtype.val : N_x → TangentSpace I x) ⁻¹' expDomain I M x)
    ContMDiffOn 𝓘(ℝ, W × N_x) I ∞ Ψ Ω ∧
    ∃ e : TangentSpace 𝓘(ℝ, W × N_x) (0 : W × N_x) ≃L[ℝ] TangentSpace I (Ψ (0, 0)),
      HasMFDerivAt 𝓘(ℝ, W × N_x) I Ψ (0, 0) e.toContinuousLinearMap := by
  intro a eG N_x Ψ Ω
  let E_T := Fin r → EuclideanSpace ℝ (Fin 1)
  let 𝔤_x : Submodule ℝ E_T := (a.isotropy x).toSubmodule.comap eG.symm.toLinearMap
  have hΩ_open : IsOpen Ω :=
    isOpen_univ.prod ((isOpen_expDomain (I := I) x).preimage continuous_subtype_val)
  have h0Ω : ((0 : W), (0 : N_x)) ∈ Ω := ⟨mem_univ _, by simp⟩
  let φ₁ : W → CircleTorus r := fun η ↦
    mulInvariantExp (I := circleTorusModel r) (G := CircleTorus r) (eG.symm (η : E_T))
  let φ₂ : N_x → M := fun v ↦ riemannianExp I M x (v : TangentSpace I x)
  have hφ₁_sm : ContMDiff 𝓘(ℝ, W) (circleTorusModel r) ∞ φ₁ :=
    (contMDiff_mulInvariantExp (I := circleTorusModel r) (G := CircleTorus r)).comp
      W.subtypeL.contDiff.contMDiff
  have hφ₂_sm : ContMDiffOn 𝓘(ℝ, N_x) I ∞ φ₂
      ((Subtype.val : N_x → TangentSpace I x) ⁻¹' expDomain I M x) :=
    (contMDiffOn_riemannianExp (I := I) x).comp N_x.subtypeL.contDiff.contMDiff.contMDiffOn
      fun _ hv ↦ hv
  have hΨ_smooth : ContMDiffOn 𝓘(ℝ, W × N_x) I ∞ Ψ Ω :=
    (ContMDiffSMul.contMDiff_smul (I := circleTorusModel r) (I' := I) (n := ∞)).comp_contMDiffOn
      ((hφ₁_sm.comp (ContinuousLinearMap.fst ℝ W N_x).contDiff.contMDiff).contMDiffOn.prodMk
        (hφ₂_sm.comp (ContinuousLinearMap.snd ℝ W N_x).contDiff.contMDiff.contMDiffOn
          fun p (hp : p ∈ Ω) ↦ hp.2))
  let L : W × N_x →L[ℝ] TangentSpace I x :=
    { toLinearMap :=
        { toFun := fun p ↦
            fundamentalVectorField I (eG.symm (p.1 : E_T)) x + (p.2 : TangentSpace I x)
          map_add' := fun p q ↦ by
            simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add,
              fundamentalVectorField_add, Pi.add_apply]
            rw [add_add_add_comm]
          map_smul' := fun c p ↦ by
            simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, map_smul,
              fundamentalVectorField_smul, Pi.smul_apply, smul_add, RingHom.id_apply] }
      cont := by
        have hcont1 : Continuous fun p : W × N_x ↦ a.eval x (eG.symm (p.1 : E_T)) :=
          ((a.eval x).comp eG.symm.toLinearMap).continuous_of_finiteDimensional.comp
            (continuous_subtype_val.comp continuous_fst)
        exact (hcont1.add (continuous_subtype_val.comp continuous_snd)).congr fun p ↦ by
          simp [a] }
  have hL_bij : Bijective L := by
    refine ⟨fun p q hpq ↦ ?_, fun w ↦ ?_⟩
    · rw [← sub_eq_zero, ← map_sub] at hpq
      rw [← sub_eq_zero]
      have hdiff : fundamentalVectorField I (eG.symm ((p - q).1 : E_T)) x =
          -((p - q).2 : TangentSpace I x) :=
        eq_neg_of_add_eq_zero_left hpq
      have hmem1 : fundamentalVectorField I (eG.symm ((p - q).1 : E_T)) x ∈ a.orbitTangent x :=
        (a.mem_orbitTangent_iff x).2 ⟨eG.symm ((p - q).1 : E_T), by simp [a]⟩
      have hmem2 : -((p - q).2 : TangentSpace I x) ∈ N_x := N_x.neg_mem (p - q).2.2
      rw [← hdiff] at hmem2
      have h0 : fundamentalVectorField I (eG.symm ((p - q).1 : E_T)) x = 0 :=
        Submodule.disjoint_def.mp (a.orbitTangent x).isCompl_orthogonal.disjoint _ hmem1 hmem2
      have hv0 : (p - q).2 = 0 := by
        apply Subtype.ext
        rw [h0] at hdiff
        exact neg_eq_zero.mp hdiff.symm
      have hker : ((p - q).1 : E_T) ∈ 𝔤_x := by
        refine (a.mem_isotropy_iff x).2 ?_
        change (InfinitesimalAction.fundamental (circleTorusModel r) (CircleTorus r) I M)
          (eG.symm ((p - q).1 : E_T)) x = 0
        rw [InfinitesimalAction.fundamental_apply]
        exact h0
      have hw0 : (p - q).1 = 0 :=
        Subtype.ext (Submodule.disjoint_def.mp hW.disjoint _ hker (p - q).1.2)
      exact Prod.ext hw0 hv0
    · have htop1 : a.orbitTangent x ⊔ N_x = ⊤ := (a.orbitTangent x).isCompl_orthogonal.sup_eq_top
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (htop1 ▸ Submodule.mem_top : w ∈ _)
      obtain ⟨ξ, hξ⟩ := (a.mem_orbitTangent_iff x).1 hu
      rw [InfinitesimalAction.fundamental_apply] at hξ
      subst hξ
      obtain ⟨ξ₁, hξ₁, η, hη, hξη⟩ :=
        Submodule.mem_sup.mp (hW.sup_eq_top ▸ Submodule.mem_top : eG ξ ∈ _)
      refine ⟨(⟨η, hη⟩, ⟨v, hv⟩), ?_⟩
      dsimp [L]
      have hξ₁_zero : fundamentalVectorField I (eG.symm ξ₁) x = 0 := by
        have h1 : (InfinitesimalAction.fundamental (circleTorusModel r) (CircleTorus r) I M)
            (eG.symm ξ₁) x = 0 := (a.mem_isotropy_iff x).1 hξ₁
        rwa [InfinitesimalAction.fundamental_apply] at h1
      have hξeq : ξ = eG.symm ξ₁ + eG.symm η := by
        have := congrArg eG.symm hξη
        rwa [eG.symm_apply_apply, map_add, eq_comm] at this
      rw [← huv, hξeq, fundamentalVectorField_add, Pi.add_apply, hξ₁_zero, zero_add]
  have hΨ0 : Ψ (0, 0) = x := by simp [Ψ, mulInvariantExp_zero, riemannianExp_zero]
  obtain ⟨e, he⟩ :
      ∃ e : TangentSpace 𝓘(ℝ, W × N_x) (0 : W × N_x) ≃L[ℝ] TangentSpace I (Ψ (0, 0)),
        ∀ (η : W) (v : N_x), e (η, v) =
          hΨ0.symm ▸ (fundamentalVectorField I (eG.symm (η : E_T)) x + (v : TangentSpace I x)) := by
    have hcle : ∀ (y : M) (hy : y = x),
        ∃ e : TangentSpace 𝓘(ℝ, W × N_x) (0 : W × N_x) ≃L[ℝ] TangentSpace I y,
          ∀ (η : W) (v : N_x), e (η, v) =
            hy.symm ▸
              (fundamentalVectorField I (eG.symm (η : E_T)) x + (v : TangentSpace I x)) := by
      rintro _ rfl
      refine ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hL_bij.1)
        (LinearMap.range_eq_top.mpr hL_bij.2), fun _ _ ↦ rfl⟩
    exact hcle (Ψ (0, 0)) hΨ0
  refine ⟨hΨ_smooth, e, ?_⟩
  have hΨ_diff : MDifferentiableAt 𝓘(ℝ, W × N_x) I Ψ (0, 0) :=
    (hΨ_smooth.contMDiffAt (hΩ_open.mem_nhds h0Ω)).mdifferentiableAt (n := ∞) (by simp)
  refine hΨ_diff.hasMFDerivAt.congr_mfderiv ?_
  ext ⟨η, v⟩
  have hslice_d : MDifferentiableAt 𝓘(ℝ, N_x) I φ₂ 0 :=
    ((contMDiffAt_riemannianExp (zero_mem_expDomain x)).comp (0 : N_x)
      N_x.subtypeL.contDiff.contMDiff.contMDiffAt).mdifferentiableAt (n := ∞) (by simp)
  have hφ₁_d : MDifferentiableAt 𝓘(ℝ, W × N_x) (circleTorusModel r)
      (fun p : W × N_x ↦ φ₁ p.1) ((0 : W), (0 : N_x)) :=
    (hφ₁_sm.comp (ContinuousLinearMap.fst ℝ W N_x).contDiff.contMDiff).mdifferentiableAt
      (n := ∞) (by simp)
  have hsnd_d : MDifferentiableAt 𝓘(ℝ, W × N_x) 𝓘(ℝ, N_x)
      (Prod.snd : W × N_x → N_x) ((0 : W), (0 : N_x)) :=
    (ContinuousLinearMap.snd ℝ W N_x).contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp)
  have hsmul_slice : MDifferentiableAt ((circleTorusModel r).prod 𝓘(ℝ, N_x)) I
      (fun q : CircleTorus r × N_x ↦ q.1 • φ₂ q.2) (1, 0) :=
    ((ContMDiffSMul.contMDiff_smul (I := circleTorusModel r) (I' := I)
      (n := ∞)).mdifferentiableAt (n := ∞) (by simp)).comp (1, 0)
      (mdifferentiableAt_fst.prodMk (hslice_d.comp (1, 0) mdifferentiableAt_snd))
  have hpair0 : (fun p : W × N_x ↦ (φ₁ p.1, Prod.snd p)) ((0 : W), (0 : N_x)) =
      ((1 : CircleTorus r), (0 : N_x)) :=
    Prod.ext (by simp [φ₁, mulInvariantExp_zero]) rfl
  have hcomp := mfderiv_comp_apply_of_eq ((0 : W), (0 : N_x)) hsmul_slice
    (hφ₁_d.prodMk hsnd_d) hpair0 (η, v)
  have hΨ_comp : Ψ = (fun q : CircleTorus r × N_x ↦ q.1 • φ₂ q.2) ∘
      (fun p : W × N_x ↦ (φ₁ p.1, Prod.snd p)) := rfl
  rw [← hΨ_comp] at hcomp
  have hφ₁_0 : mfderiv 𝓘(ℝ, W) (circleTorusModel r) φ₁ 0 η = eG.symm (η : E_T) := by
    have hcompW := mfderiv_comp_apply (I := 𝓘(ℝ, W)) (I' := 𝓘(ℝ, E_T))
      (I'' := circleTorusModel r) (0 : W)
      ((contMDiff_mulInvariantExp (I := circleTorusModel r)
        (G := CircleTorus r)).mdifferentiableAt (n := ∞) (by simp))
      (W.subtypeL.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp)) η
    refine hcompW.trans ?_
    rw [W.subtypeL.hasFDerivAt.hasMFDerivAt.mfderiv]
    exact mfderiv_mulInvariantExp_modelSpace_zero_apply (η : E_T)
  have hφ₁_m : mfderiv 𝓘(ℝ, W × N_x) (circleTorusModel r) (fun p : W × N_x ↦ φ₁ p.1)
      ((0 : W), (0 : N_x)) (η, v) = eG.symm (η : E_T) := by
    have hcomp₁ := mfderiv_comp_apply (I := 𝓘(ℝ, W × N_x)) (I' := 𝓘(ℝ, W))
      (I'' := circleTorusModel r) ((0 : W), (0 : N_x))
      (hφ₁_sm.mdifferentiableAt (n := ∞) (by simp))
      ((ContinuousLinearMap.fst ℝ W N_x).contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))
      (η, v)
    refine hcomp₁.trans ?_
    rw [(ContinuousLinearMap.fst ℝ W N_x).hasFDerivAt.hasMFDerivAt.mfderiv]
    exact hφ₁_0
  have hsnd_m : mfderiv 𝓘(ℝ, W × N_x) 𝓘(ℝ, N_x) (Prod.snd : W × N_x → N_x)
      ((0 : W), (0 : N_x)) (η, v) = v := by
    change mfderiv 𝓘(ℝ, W × N_x) 𝓘(ℝ, N_x) (ContinuousLinearMap.snd ℝ W N_x)
      ((0 : W), (0 : N_x)) (η, v) = v
    rw [(ContinuousLinearMap.snd ℝ W N_x).hasFDerivAt.hasMFDerivAt.mfderiv]
    rfl
  have hpair_m : mfderiv 𝓘(ℝ, W × N_x) ((circleTorusModel r).prod 𝓘(ℝ, N_x))
      (fun p : W × N_x ↦ (φ₁ p.1, Prod.snd p)) ((0 : W), (0 : N_x)) (η, v) =
      (eG.symm (η : E_T), v) := by
    have hm := DFunLike.congr_fun (mfderiv_prodMk hφ₁_d hsnd_d) (η, v)
    exact hm.trans (Prod.ext hφ₁_m hsnd_m)
  rw [hpair_m] at hcomp
  have hms := mfderiv_smul_slice_apply (I := circleTorusModel r) (I' := I)
    (J := 𝓘(ℝ, N_x)) hslice_d (eG.symm (η : E_T)) v
  have hφ₂_m : mfderiv 𝓘(ℝ, N_x) I φ₂ 0 v = (v : TangentSpace I x) := by
    have hcomp₂ : mfderiv 𝓘(ℝ, N_x) I φ₂ 0 v =
        mfderiv 𝓘(ℝ, TangentSpace I x) I (riemannianExp I M x) (N_x.subtypeL 0)
          (mfderiv 𝓘(ℝ, N_x) 𝓘(ℝ, TangentSpace I x) N_x.subtypeL 0 v) :=
      mfderiv_comp_apply (I := 𝓘(ℝ, N_x)) (I' := 𝓘(ℝ, TangentSpace I x)) (I'' := I) (0 : N_x)
        ((contMDiffAt_riemannianExp (zero_mem_expDomain x)).mdifferentiableAt (n := ∞) (by simp))
        (N_x.subtypeL.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp)) v
    have hsub : mfderiv 𝓘(ℝ, N_x) 𝓘(ℝ, TangentSpace I x) N_x.subtypeL 0 v =
        (v : TangentSpace I x) := by
      rw [N_x.subtypeL.mfderiv_eq]; rfl
    rw [hcomp₂, hsub]
    exact mfderiv_riemannianExp_apply_zero (I := I) x (v : TangentSpace I x)
  have hgoal :
      fundamentalVectorField I (eG.symm (η : E_T)) (φ₂ 0) + mfderiv 𝓘(ℝ, N_x) I φ₂ 0 v =
        e (η, v) := by
    rw [he η v, hφ₂_m]
    have hφ20 : φ₂ 0 = x := riemannianExp_zero x
    have key : ∀ (y₁ y₂ : M) (hy₁ : y₁ = x) (hy₂ : y₂ = x) (w : TangentSpace I y₁),
        HEq w (v : TangentSpace I x) →
        fundamentalVectorField I (eG.symm (η : E_T)) y₁ + w =
          (hy₂.symm ▸ (fundamentalVectorField I (eG.symm (η : E_T)) x +
            (v : TangentSpace I x)) : TangentSpace I y₂) := by
      rintro _ _ rfl rfl _ hw
      rcases heq_iff_eq.mp hw with rfl
      rfl
    exact key (φ₂ 0) (Ψ (0, 0)) hφ20 hΨ0 (v : TangentSpace I x) (by rw [hφ20])
  exact hcomp.trans (hms.trans hgoal)

private lemma exists_slice_ball_of_isometric_circleTorusAction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (TangentSpace I (M := M))]
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I (M := M))]
    {r : ℕ} [MulAction (CircleTorus r) M]
    [ContMDiffSMul (circleTorusModel r) I ∞ (CircleTorus r) M]
    (x : M) :
    ∃ (W : Submodule ℝ (Fin r → EuclideanSpace ℝ (Fin 1)))
      (_ : IsCompl (((InfinitesimalAction.fundamental
        (circleTorusModel r) (CircleTorus r) I M).isotropy x).toSubmodule.comap
          (groupLieAlgebraEquivModelVectorSpace
            (I := circleTorusModel r) (G := CircleTorus r)).symm.toLinearMap) W)
      (δ ε : ℝ), 0 < δ ∧ 0 < ε ∧
      Metric.ball (0 : TangentSpace I x) ε ⊆ expDomain I M x ∧
      IsNormalDomain I M x (Metric.ball (0 : TangentSpace I x) ε) ∧
      (∀ η₁ η₂ : W, ∀ v₁ v₂ : ((InfinitesimalAction.fundamental
        (circleTorusModel r) (CircleTorus r) I M).orbitTangent x)ᗮ,
        ‖η₁‖ < δ → ‖η₂‖ < δ → ‖v₁‖ < ε → ‖v₂‖ < ε →
        mulInvariantExp (I := circleTorusModel r) (G := CircleTorus r)
          ((groupLieAlgebraEquivModelVectorSpace
            (I := circleTorusModel r) (G := CircleTorus r)).symm (η₁ : _)) •
          riemannianExp I M x (v₁ : TangentSpace I x) =
        mulInvariantExp (I := circleTorusModel r) (G := CircleTorus r)
          ((groupLieAlgebraEquivModelVectorSpace
            (I := circleTorusModel r) (G := CircleTorus r)).symm (η₂ : _)) •
          riemannianExp I M x (v₂ : TangentSpace I x) →
        η₁ = η₂ ∧ v₁ = v₂) ∧
      ∀ ε', 0 < ε' → ε' ≤ ε →
        IsOpen ((fun p : W × ((InfinitesimalAction.fundamental
          (circleTorusModel r) (CircleTorus r) I M).orbitTangent x)ᗮ ↦
          mulInvariantExp (I := circleTorusModel r) (G := CircleTorus r)
            ((groupLieAlgebraEquivModelVectorSpace
              (I := circleTorusModel r) (G := CircleTorus r)).symm (p.1 : _)) •
            riemannianExp I M x (p.2 : TangentSpace I x)) ''
          (Metric.ball (0 : W) δ ×ˢ Metric.ball 0 ε')) := by
  let E_T := Fin r → EuclideanSpace ℝ (Fin 1)
  let a := InfinitesimalAction.fundamental (circleTorusModel r) (CircleTorus r) I M
  let eG := groupLieAlgebraEquivModelVectorSpace (I := circleTorusModel r) (G := CircleTorus r)
  let 𝔤_x : Submodule ℝ E_T := (a.isotropy x).toSubmodule.comap eG.symm.toLinearMap
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl 𝔤_x
  let N_x := (a.orbitTangent x)ᗮ
  let Ψ : W × N_x → M := fun p ↦
    mulInvariantExp (I := circleTorusModel r) (G := CircleTorus r) (eG.symm (p.1 : E_T)) •
      riemannianExp I M x (p.2 : TangentSpace I x)
  obtain ⟨R, hR, hRnorm⟩ := exists_isNormalDomain_ball (I := I) (M := M) x
  let Ω : Set (W × N_x) :=
    Set.univ ×ˢ ((Subtype.val : N_x → TangentSpace I x) ⁻¹' expDomain I M x)
  have hΩ_open : IsOpen Ω :=
    isOpen_univ.prod ((isOpen_expDomain (I := I) x).preimage continuous_subtype_val)
  have h0Ω : ((0 : W), (0 : N_x)) ∈ Ω :=
    ⟨mem_univ _, by simp⟩
  obtain ⟨hΨ_smooth, e, hΨ_deriv⟩ := sliceMap_smooth_and_hasMFDerivAt (I := I) (M := M) x W hW
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, W × N_x) I ∞ Ψ (0, 0) :=
    TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq hΨ_smooth hΩ_open h0Ω
      BoundarylessManifold.isInteriorPoint (by simp) hΨ_deriv.mfderiv.symm
  obtain ⟨s, hs_nhds, hinj_s⟩ := hloc.exists_mem_nhds_injOn
  obtain ⟨Uloc, hUloc_loc, hUloc_open, h0Uloc⟩ := _root_.eventually_nhds_iff.mp hloc.eventually
  have hnhds : s ∩ Uloc ∩ Ω ∈ 𝓝 ((0 : W), (0 : N_x)) :=
    Filter.inter_mem (Filter.inter_mem hs_nhds (hUloc_open.mem_nhds h0Uloc)) (hΩ_open.mem_nhds h0Ω)
  obtain ⟨r₀, hr₀, hr₀_ball⟩ := Metric.mem_nhds_iff.mp hnhds
  let ε := min r₀ R
  have hε : 0 < ε := lt_min hr₀ hR
  have hε_norm : IsNormalDomain I M x (Metric.ball 0 ε) :=
    hRnorm.ball (Metric.ball_subset_ball (min_le_right r₀ R)) hε
  refine ⟨W, hW, r₀, ε, hr₀, hε, hε_norm.subset_expDomain, hε_norm, ?_, ?_⟩
  · intro η₁ η₂ v₁ v₂ hη₁ hη₂ hv₁ hv₂ heq
    have hp₁ := mem_ball_prod_zero hη₁ (hv₁.trans_le (min_le_left _ _))
    have hp₂ := mem_ball_prod_zero hη₂ (hv₂.trans_le (min_le_left _ _))
    have hprod := hinj_s (hr₀_ball hp₁).1.1 (hr₀_ball hp₂).1.1 heq
    exact ⟨congrArg Prod.fst hprod, congrArg Prod.snd hprod⟩
  · intro ε' hε' hε'le
    let B : Set (W × N_x) := Metric.ball 0 r₀ ×ˢ Metric.ball 0 ε'
    have hB_sub : B ⊆ Uloc := by
      intro p hp
      have hp_ball := mem_ball_prod_zero
        (by simpa [Metric.mem_ball, dist_zero_right] using hp.1)
        ((by simpa [Metric.mem_ball, dist_zero_right] using hp.2 : ‖p.2‖ < ε').trans_le
          (hε'le.trans (min_le_left _ _)))
      exact (hr₀_ball hp_ball).1.2
    have hlocOn : IsLocalDiffeomorphOn 𝓘(ℝ, W × N_x) I ∞ Ψ B :=
      fun p ↦ hUloc_loc p.1 (hB_sub p.2)
    exact hlocOn.isLocalHomeomorphOn.isOpen_image (Metric.isOpen_ball.prod Metric.isOpen_ball)

private lemma stabilizer_riemannianExp_le_of_isNormal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (TangentSpace I (M := M))]
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I (M := M))]
    {r : ℕ} [MulAction (CircleTorus r) M]
    [ContMDiffSMul (circleTorusModel r) I ∞ (CircleTorus r) M]
    (hisom : ∀ (t : CircleTorus r) (x : M) (v w : TangentSpace I x),
      inner ℝ (mfderiv I I (fun y ↦ t • y) x v) (mfderiv I I (fun y ↦ t • y) x w) = inner ℝ v w)
    (x : M)
    (W : Submodule ℝ (Fin r → EuclideanSpace ℝ (Fin 1)))
    (hW : IsCompl (((InfinitesimalAction.fundamental
      (circleTorusModel r) (CircleTorus r) I M).isotropy x).toSubmodule.comap
        (groupLieAlgebraEquivModelVectorSpace
          (I := circleTorusModel r) (G := CircleTorus r)).symm.toLinearMap) W)
    {δ ε₀ : ℝ} (hδ : 0 < δ) (hε₀ : 0 < ε₀)
    (_hdom : Metric.ball (0 : TangentSpace I x) ε₀ ⊆ expDomain I M x)
    (hinj : ∀ η₁ η₂ : W, ∀ v₁ v₂ : ((InfinitesimalAction.fundamental
      (circleTorusModel r) (CircleTorus r) I M).orbitTangent x)ᗮ,
      ‖η₁‖ < δ → ‖η₂‖ < δ → ‖v₁‖ < ε₀ → ‖v₂‖ < ε₀ →
      mulInvariantExp (I := circleTorusModel r) (G := CircleTorus r)
        ((groupLieAlgebraEquivModelVectorSpace
          (I := circleTorusModel r) (G := CircleTorus r)).symm (η₁ : _)) •
        riemannianExp I M x (v₁ : TangentSpace I x) =
      mulInvariantExp (I := circleTorusModel r) (G := CircleTorus r)
        ((groupLieAlgebraEquivModelVectorSpace
          (I := circleTorusModel r) (G := CircleTorus r)).symm (η₂ : _)) •
        riemannianExp I M x (v₂ : TangentSpace I x) →
      η₁ = η₂ ∧ v₁ = v₂) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧
      ∀ v : ((InfinitesimalAction.fundamental
        (circleTorusModel r) (CircleTorus r) I M).orbitTangent x)ᗮ,
        ‖v‖ < ε →
        MulAction.stabilizer (CircleTorus r) (riemannianExp I M x (v : TangentSpace I x)) ≤
          MulAction.stabilizer (CircleTorus r) x := by
  by_contra hnot
  push Not at hnot
  have hseq : ∀ n : ℕ, ∃ (v : ((InfinitesimalAction.fundamental
      (circleTorusModel r) (CircleTorus r) I M).orbitTangent x)ᗮ) (g : CircleTorus r),
      ‖v‖ < min ε₀ (1 / ((n : ℝ) + 1)) ∧
      g ∈ MulAction.stabilizer (CircleTorus r) (riemannianExp I M x (v : TangentSpace I x)) ∧
      g ∉ MulAction.stabilizer (CircleTorus r) x := by
    intro n
    have hn : 0 < min ε₀ (1 / ((n : ℝ) + 1)) := lt_min hε₀ (by positivity)
    obtain ⟨v, hv, hst⟩ := hnot (min ε₀ (1 / ((n : ℝ) + 1))) hn (min_le_left _ _)
    have hnotle : ¬ ∀ g, g ∈ MulAction.stabilizer (CircleTorus r)
        (riemannianExp I M x (v : TangentSpace I x)) →
        g ∈ MulAction.stabilizer (CircleTorus r) x := hst
    obtain ⟨g, hg⟩ := not_forall.mp hnotle
    rw [not_imp] at hg
    exact ⟨v, g, hv, hg.1, hg.2⟩
  choose v g hv hg1 hg2 using hseq
  obtain ⟨g₀, φ, hφ_mono, hgφ⟩ := CompactSpace.tendsto_subseq g
  have hv_lim : Tendsto (fun k ↦ v (φ k)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (hv (φ k)).le.trans (min_le_right _ _)) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
  have hv_coe_lim : Tendsto (fun k ↦ (v (φ k) : TangentSpace I x)) atTop (𝓝 0) :=
    continuous_subtype_val.continuousAt.tendsto.comp hv_lim
  have hexp_lim : Tendsto (fun k ↦ riemannianExp I M x (v (φ k) : TangentSpace I x))
      atTop (𝓝 x) := by
    have hc := (continuousAt_riemannianExp (I := I) (M := M) (zero_mem_expDomain x)).tendsto
    rw [riemannianExp_zero] at hc
    exact hc.comp hv_coe_lim
  have : ContinuousSMul (CircleTorus r) M :=
    ContMDiffSMul.continuousSMul (I := circleTorusModel r) (I' := I) ∞
  have hg_smul_lim : Tendsto
      (fun k ↦ g (φ k) • riemannianExp I M x (v (φ k) : TangentSpace I x))
      atTop (𝓝 (g₀ • x)) :=
    hgφ.smul hexp_lim
  have hg_eq_lim : Tendsto
      (fun k ↦ g (φ k) • riemannianExp I M x (v (φ k) : TangentSpace I x))
      atTop (𝓝 x) := by
    refine hexp_lim.congr' (Eventually.of_forall fun k ↦ ?_)
    exact (MulAction.mem_stabilizer_iff.mp (hg1 (φ k))).symm
  have hg₀_mem : g₀ ∈ MulAction.stabilizer (CircleTorus r) x :=
    MulAction.mem_stabilizer_iff.mpr (tendsto_nhds_unique hg_smul_lim hg_eq_lim)
  let h : ℕ → CircleTorus r := fun k ↦ g₀⁻¹ * g (φ k)
  have hh_not_mem : ∀ k, h k ∉ MulAction.stabilizer (CircleTorus r) x := by
    intro k hk
    apply hg2 (φ k)
    have hmul := (MulAction.stabilizer (CircleTorus r) x).mul_mem hg₀_mem hk
    simpa [h] using hmul
  have hh_lim : Tendsto h atTop (𝓝 1) := by
    have hmul_lim : Tendsto (fun k ↦ g₀⁻¹ * g (φ k)) atTop (𝓝 (g₀⁻¹ * g₀)) :=
      ((continuous_const_mul g₀⁻¹).continuousAt.tendsto).comp hgφ
    simpa [h] using hmul_lim
  let E_T := Fin r → EuclideanSpace ℝ (Fin 1)
  let eG := groupLieAlgebraEquivModelVectorSpace (I := circleTorusModel r) (G := CircleTorus r)
  let 𝔤_x : Submodule ℝ E_T := ((InfinitesimalAction.fundamental
    (circleTorusModel r) (CircleTorus r) I M).isotropy x).toSubmodule.comap eG.symm.toLinearMap
  let eCompl := Submodule.prodEquivOfIsCompl 𝔤_x W hW
  let π₂ : E_T →ₗ[ℝ] W := LinearMap.snd ℝ 𝔤_x W ∘ₗ eCompl.symm.toLinearMap
  let ξ : ℕ → E_T := fun k ↦
    eG (mulInvariantLog (I := circleTorusModel r) (G := CircleTorus r) (h k))
  have hlog_lim : Tendsto (fun k ↦
      (mulInvariantLog (I := circleTorusModel r) (G := CircleTorus r) (h k) : E_T))
      atTop (𝓝 0) := by
    have hc := (contMDiffAt_mulInvariantLog_one (I := circleTorusModel r)
      (G := CircleTorus r)).continuousAt.tendsto
    have h1 : (mulInvariantLog (I := circleTorusModel r) (G := CircleTorus r) (1 : CircleTorus r) :
        E_T) = 0 := mulInvariantLog_one
    rw [h1] at hc
    exact hc.comp hh_lim
  have hη_lim : Tendsto (fun k ↦ π₂ (ξ k)) atTop (𝓝 0) := by
    have h0 : π₂ 0 = 0 := map_zero π₂
    rw [← h0]
    exact π₂.continuous_of_finiteDimensional.continuousAt.tendsto.comp hlog_lim
  have hev_exp : ∀ᶠ k in atTop,
      mulInvariantExp (I := circleTorusModel r) (G := CircleTorus r) (eG.symm (ξ k)) = h k :=
    hh_lim.eventually
      (eventually_mulInvariantExp_log (I := circleTorusModel r) (G := CircleTorus r))
  have hev_δ : ∀ᶠ k in atTop, ‖π₂ (ξ k)‖ < δ := by
    have := hη_lim.eventually (Metric.ball_mem_nhds (0 : W) hδ)
    filter_upwards [this] with k hk
    simpa [Metric.mem_ball, dist_zero_right] using hk
  obtain ⟨k, hexp_k, hδ_k⟩ := (hev_exp.and hev_δ).exists
  let ξk' : 𝔤_x := (eCompl.symm (ξ k)).1
  let ηk : W := π₂ (ξ k)
  have hsum : (ξk' : E_T) + (ηk : E_T) = ξ k :=
    eCompl.apply_symm_apply (ξ k)
  let k_stab : CircleTorus r :=
    mulInvariantExp (I := circleTorusModel r) (G := CircleTorus r) (eG.symm (ξk' : E_T))
  have hk_stab_mem : k_stab ∈ MulAction.stabilizer (CircleTorus r) x := by
    have hmem : eG.symm (ξk' : E_T) ∈
        (InfinitesimalAction.fundamental (circleTorusModel r) (CircleTorus r) I M).isotropy x :=
      ξk'.2
    have h1 := (TauCeti.Lie.mem_isotropy_fundamental_iff (I := circleTorusModel r)
      (I' := I)).mp hmem 1
    simpa [one_smul, k_stab] using h1
  have hhk_eq : h k = mulInvariantExp (I := circleTorusModel r) (G := CircleTorus r)
      (eG.symm (ηk : E_T)) * k_stab := by
    rw [← hexp_k, ← hsum, map_add, mulInvariantExp_add_circleTorus, mul_comm]
  have hη_ne : ηk ≠ 0 := by
    intro hzero
    apply hh_not_mem k
    rw [hhk_eq, hzero]
    simpa [mulInvariantExp_zero] using hk_stab_mem
  have hv_lt : ‖v (φ k)‖ < ε₀ := (hv (φ k)).trans_le (min_le_left _ _)
  let ginv : CircleTorus r := g₀⁻¹
  have hginv_mem : ginv ∈ MulAction.stabilizer (CircleTorus r) x :=
    (MulAction.stabilizer (CircleTorus r) x).inv_mem hg₀_mem
  have hginv_eq : ginv • x = x := MulAction.mem_stabilizer_iff.mp hginv_mem
  let w_k : TangentSpace I x :=
    hginv_eq ▸ mfderiv I I (fun y ↦ ginv • y) x (v (φ k) : TangentSpace I x)
  have hw_orth : w_k ∈ ((InfinitesimalAction.fundamental
      (circleTorusModel r) (CircleTorus r) I M).orbitTangent x)ᗮ :=
    mfderiv_smul_mem_orthogonal_orbitTangent hisom hginv_mem (v (φ k)).2
  have hw_norm : ‖w_k‖ = ‖v (φ k)‖ := by
    rw [eqRec_norm hginv_eq]
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hisom ginv x _ _]
    rfl
  let Φinv := smulRiemannianIsometry hisom ginv
  have hexp_ginv : ginv • riemannianExp I M x (v (φ k) : TangentSpace I x) =
      riemannianExp I M x w_k := by
    have hri := Φinv.riemannianExp_mfderiv x (v (φ k) : TangentSpace I x)
    have hΦm : Φinv (riemannianExp I M x (v (φ k) : TangentSpace I x)) =
        ginv • riemannianExp I M x (v (φ k) : TangentSpace I x) := rfl
    rw [hΦm] at hri
    rw [← hri]
    exact (eqRec_riemannianExp hginv_eq
      (mfderiv I I (fun y ↦ ginv • y) x (v (φ k) : TangentSpace I x))).symm
  have hk_eq : k_stab • x = x := MulAction.mem_stabilizer_iff.mp hk_stab_mem
  let u_k : TangentSpace I x :=
    hk_eq ▸ mfderiv I I (fun y ↦ k_stab • y) x (v (φ k) : TangentSpace I x)
  have hu_orth : u_k ∈ ((InfinitesimalAction.fundamental
      (circleTorusModel r) (CircleTorus r) I M).orbitTangent x)ᗮ :=
    mfderiv_smul_mem_orthogonal_orbitTangent hisom hk_stab_mem (v (φ k)).2
  have hu_norm : ‖u_k‖ = ‖v (φ k)‖ := by
    rw [eqRec_norm hk_eq]
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hisom k_stab x _ _]
    rfl
  let Φk := smulRiemannianIsometry hisom k_stab
  have hexp_k_smul : k_stab • riemannianExp I M x (v (φ k) : TangentSpace I x) =
      riemannianExp I M x u_k := by
    have hri := Φk.riemannianExp_mfderiv x (v (φ k) : TangentSpace I x)
    have hΦm : Φk (riemannianExp I M x (v (φ k) : TangentSpace I x)) =
        k_stab • riemannianExp I M x (v (φ k) : TangentSpace I x) := rfl
    rw [hΦm] at hri
    rw [← hri]
    exact (eqRec_riemannianExp hk_eq
      (mfderiv I I (fun y ↦ k_stab • y) x (v (φ k) : TangentSpace I x))).symm
  have hΨ_eq : mulInvariantExp (I := circleTorusModel r) (G := CircleTorus r) (eG.symm (ηk : E_T)) •
        riemannianExp I M x u_k =
      mulInvariantExp (I := circleTorusModel r) (G := CircleTorus r) (eG.symm (0 : E_T)) •
        riemannianExp I M x w_k := by
    rw [← hexp_k_smul, ← mul_smul, ← hhk_eq]
    have hg_fix : g (φ k) • riemannianExp I M x (v (φ k) : TangentSpace I x) =
        riemannianExp I M x (v (φ k) : TangentSpace I x) :=
      MulAction.mem_stabilizer_iff.mp (hg1 (φ k))
    have h1 : h k • riemannianExp I M x (v (φ k) : TangentSpace I x) =
        ginv • riemannianExp I M x (v (φ k) : TangentSpace I x) := by
      dsimp [h, ginv]
      rw [mul_smul, hg_fix]
    rw [h1, hexp_ginv]
    simp [map_zero, mulInvariantExp_zero, one_smul]
  have hcontra := hinj ηk 0 ⟨u_k, hu_orth⟩ ⟨w_k, hw_orth⟩ hδ_k (by simpa using hδ)
    (by change ‖u_k‖ < ε₀; rw [hu_norm]; exact hv_lt)
    (by change ‖w_k‖ < ε₀; rw [hw_norm]; exact hv_lt) hΨ_eq
  exact hη_ne hcontra.1

private lemma stabilizer_le_of_isometric_circleTorusAction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (TangentSpace I (M := M))]
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I (M := M))]
    {r : ℕ} [MulAction (CircleTorus r) M]
    [ContMDiffSMul (circleTorusModel r) I ∞ (CircleTorus r) M]
    (hisom : ∀ (t : CircleTorus r) (x : M) (v w : TangentSpace I x),
      inner ℝ (mfderiv I I (fun y ↦ t • y) x v) (mfderiv I I (fun y ↦ t • y) x w) = inner ℝ v w)
    (x : M) :
    ∀ᶠ y in 𝓝 x,
      MulAction.stabilizer (CircleTorus r) y ≤ MulAction.stabilizer (CircleTorus r) x := by
  obtain ⟨W, hW, δ, ε₀, hδ, hε₀, hdom, _, hinj, hopen⟩ :=
    exists_slice_ball_of_isometric_circleTorusAction (I := I) (M := M) (r := r) x
  obtain ⟨ε, hε, hεle, hstab⟩ := stabilizer_riemannianExp_le_of_isNormal hisom x W hW hδ hε₀ hdom
    hinj
  let eG := groupLieAlgebraEquivModelVectorSpace (I := circleTorusModel r) (G := CircleTorus r)
  let Ψ : W × ((InfinitesimalAction.fundamental
      (circleTorusModel r) (CircleTorus r) I M).orbitTangent x)ᗮ → M := fun p ↦
    mulInvariantExp (I := circleTorusModel r) (G := CircleTorus r) (eG.symm (p.1 : _)) •
      riemannianExp I M x (p.2 : TangentSpace I x)
  let V := Ψ '' (Metric.ball 0 δ ×ˢ Metric.ball 0 ε)
  have hV_open : IsOpen V := hopen ε hε hεle
  have hxV : x ∈ V :=
    ⟨(0, 0), ⟨Metric.mem_ball_self hδ, Metric.mem_ball_self hε⟩,
      by simp [Ψ, mulInvariantExp_zero, riemannianExp_zero]⟩
  filter_upwards [hV_open.mem_nhds hxV] with y hy
  obtain ⟨⟨η, v⟩, ⟨_, hv⟩, rfl⟩ := hy
  intro s hs
  have hs' : s ∈ MulAction.stabilizer (CircleTorus r)
      (riemannianExp I M x (v : TangentSpace I x)) := by
    rw [MulAction.mem_stabilizer_iff] at hs ⊢
    let t := mulInvariantExp (I := circleTorusModel r) (G := CircleTorus r) (eG.symm (η : _))
    have hts : t • (s • riemannianExp I M x (v : TangentSpace I x)) =
        t • riemannianExp I M x (v : TangentSpace I x) := by
      rw [← mul_smul, mul_comm t s, mul_smul]
      exact hs
    exact MulAction.toPerm t |>.injective hts
  exact hstab v (by simpa [Metric.mem_ball, dist_zero_right] using hv) hs'

/-- For any smooth isometric action of `CircleTorus r` on a boundaryless Hausdorff
finite-dimensional smooth Riemannian manifold `M`, the locus of points with trivial stabilizer is
open in `M`. -/
theorem isOpen_setOf_stabilizer_eq_bot_of_isometric_circleTorusAction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (TangentSpace I (M := M))]
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I (M := M))]
    {r : ℕ} [MulAction (CircleTorus r) M]
    [ContMDiffSMul (circleTorusModel r) I ∞ (CircleTorus r) M]
    (hisom : ∀ (t : CircleTorus r) (x : M) (v w : TangentSpace I x),
      inner ℝ (mfderiv I I (fun y ↦ t • y) x v) (mfderiv I I (fun y ↦ t • y) x w) = inner ℝ v w) :
    IsOpen {x : M | MulAction.stabilizer (CircleTorus r) x = ⊥} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
  filter_upwards [stabilizer_le_of_isometric_circleTorusAction hisom x] with y hy
  exact le_bot_iff.mp (hy.trans (le_of_eq hx))

private lemma exists_strict_lt_stabilizer_of_ne_bot
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [ConnectedSpace M]
    [RiemannianBundle (TangentSpace I (M := M))]
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I (M := M))]
    {r : ℕ} [MulAction (CircleTorus r) M] [FaithfulSMul (CircleTorus r) M]
    [ContMDiffSMul (circleTorusModel r) I ∞ (CircleTorus r) M]
    (hisom : ∀ (t : CircleTorus r) (x : M) (v w : TangentSpace I x),
      inner ℝ (mfderiv I I (fun y ↦ t • y) x v) (mfderiv I I (fun y ↦ t • y) x w) = inner ℝ v w)
    {U : Set M} (hU : IsOpen U) {x : M} (hxU : x ∈ U)
    (hne : MulAction.stabilizer (CircleTorus r) x ≠ ⊥) :
    ∃ y ∈ U, MulAction.stabilizer (CircleTorus r) y < MulAction.stabilizer (CircleTorus r) x := by
  obtain ⟨t, ht_mem, ht_ne⟩ : ∃ t ∈ MulAction.stabilizer (CircleTorus r) x, t ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hne
    ext g
    exact ⟨fun hg ↦ Subgroup.mem_bot.mpr (hall g hg),
      fun hg ↦ (Subgroup.mem_bot.mp hg) ▸ (MulAction.stabilizer (CircleTorus r) x).one_mem⟩
  have htx : t • x = x := MulAction.mem_stabilizer_iff.mp ht_mem
  let Φ := smulRiemannianIsometry hisom t
  let Φid : RiemannianIsometry I I M M :=
    { toDiffeomorph := Diffeomorph.refl I M ∞
      inner_mfderiv' := fun y v w ↦ by
        have hid : (Diffeomorph.refl I M ∞ : M → M) = id := rfl
        rw [hid, mfderiv_id, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply] }
  have hderiv_ne : ∃ w : TangentSpace I x,
      (htx ▸ mfderiv I I (fun y : M ↦ t • y) x w : TangentSpace I x) ≠ w := by
    by_contra hEq
    push Not at hEq
    have hΦx : Φ x = Φid x := htx
    have hmf : mfderiv I I Φ x = mfderiv I I Φid x := by
      ext w
      have hΦid_mf : mfderiv I I Φid x w = w := by
        have hid : (Φid : M → M) = id := funext fun _ ↦ rfl
        rw [hid, mfderiv_id, ContinuousLinearMap.id_apply]
      have hsub : ∀ (y : M) (hy : y = x) (z : TangentSpace I y),
          (hy ▸ z : TangentSpace I x) = w → z = w := by
        rintro _ rfl _ h
        exact h
      exact (hsub (Φ x) htx _ (hEq w)).trans hΦid_mf.symm
    have heq_iso := RiemannianIsometry.ext_of_mfderiv_eq Φ Φid hΦx hmf
    apply ht_ne
    apply eq_of_smul_eq_smul (α := M)
    intro y
    have hxy : t • y = y := DFunLike.congr_fun heq_iso y
    rwa [one_smul]
  obtain ⟨w, hw⟩ := hderiv_ne
  let a := InfinitesimalAction.fundamental (circleTorusModel r) (CircleTorus r) I M
  obtain ⟨u, hu, v₀, hv₀, huv⟩ := Submodule.mem_sup.mp
    ((a.orbitTangent x).isCompl_orthogonal.sup_eq_top ▸ Submodule.mem_top : w ∈ _)
  have hu_fix := mfderiv_smul_mem_orbitTangent ht_mem hu
  have hv₀_ne : (htx ▸ mfderiv I I (fun y : M ↦ t • y) x v₀ : TangentSpace I x) ≠ v₀ := by
    intro hv₀_eq
    apply hw
    rw [← huv, map_add]
    have heqAdd : ∀ (y : M) (hy : y = x) (a₁ a₂ : TangentSpace I y),
        (hy ▸ (a₁ + a₂) : TangentSpace I x) = (hy ▸ a₁ : TangentSpace I x) + (hy ▸ a₂) := by
      rintro _ rfl _ _
      rfl
    rw [heqAdd (t • x) htx, hu_fix, hv₀_eq]
  obtain ⟨W, hW, δ, ε₀, hδ, hε₀, hdom, hnorm, hinj, _⟩ :=
    exists_slice_ball_of_isometric_circleTorusAction (I := I) (M := M) (r := r) x
  obtain ⟨ε, hε, hεle, hstab⟩ := stabilizer_riemannianExp_le_of_isNormal hisom x W hW hδ hε₀ hdom
    hinj
  have hray : Continuous fun s : ℝ ↦ s • v₀ := continuous_id.smul continuous_const
  have hray0 : ContinuousAt (fun s : ℝ ↦ s • v₀) 0 := hray.continuousAt
  have h0eq : (0 : ℝ) • v₀ = 0 := zero_smul ℝ v₀
  have hcont : ContinuousAt (fun s : ℝ ↦ riemannianExp I M x (s • v₀)) 0 :=
    (continuousAt_riemannianExp (I := I) (M := M)
      (by simp [h0eq])).comp hray0
  have hmemU : ∀ᶠ s in 𝓝[>] (0 : ℝ), riemannianExp I M x (s • v₀) ∈ U :=
    nhdsWithin_le_nhds
      (hcont.preimage_mem_nhds (by simpa [riemannianExp_zero] using hU.mem_nhds hxU))
  have hmemBall : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖s • v₀‖ < ε := by
    have hs_lim : Tendsto (fun s : ℝ ↦ s • v₀) (𝓝 (0 : ℝ)) (𝓝 (0 : TangentSpace I x)) := by
      rw [← h0eq]
      exact hray0.tendsto
    have := (hs_lim.eventually (Metric.ball_mem_nhds (0 : TangentSpace I x) hε)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    filter_upwards [this] with s hs
    simpa [Metric.mem_ball, dist_zero_right] using hs
  have hne0 : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s ≠ 0 :=
    eventually_nhdsWithin_of_forall fun _ hs ↦ ne_of_gt hs
  obtain ⟨s, hs0, hsU, hsBall⟩ := (hne0.and (hmemU.and hmemBall)).exists
  have hsmul_orth : s • v₀ ∈ (a.orbitTangent x)ᗮ := Submodule.smul_mem _ s hv₀
  let y := riemannianExp I M x (s • v₀)
  refine ⟨y, hsU, lt_of_le_of_ne (hstab ⟨s • v₀, hsmul_orth⟩ hsBall) ?_⟩
  intro heq_stab
  have ht_y : t ∈ MulAction.stabilizer (CircleTorus r) y := heq_stab ▸ ht_mem
  have hty : t • y = y := MulAction.mem_stabilizer_iff.mp ht_y
  have hri : t • riemannianExp I M x (s • v₀) =
      riemannianExp I M x (htx ▸ mfderiv I I (fun z : M ↦ t • z) x (s • v₀)) := by
    have h1 := Φ.riemannianExp_mfderiv x (s • v₀)
    have hΦm : Φ (riemannianExp I M x (s • v₀)) = t • riemannianExp I M x (s • v₀) := rfl
    rw [hΦm] at h1
    rw [← h1]
    exact (eqRec_riemannianExp htx _).symm
  have hnorm_lhs :
      ‖(htx ▸ mfderiv I I (fun z : M ↦ t • z) x (s • v₀) : TangentSpace I x)‖ < ε₀ := by
    rw [eqRec_norm htx, norm_eq_sqrt_real_inner, hisom t x _ _, ← norm_eq_sqrt_real_inner]
    exact hsBall.trans_le hεle
  have hinj_exp := hnorm.injOn
    (by simpa [Metric.mem_ball, dist_zero_right] using hnorm_lhs)
    (by simpa [Metric.mem_ball, dist_zero_right] using hsBall.trans_le hεle)
    (hri.symm.trans hty)
  have heqSmul : ∀ (z : M) (hz : z = x) (u : TangentSpace I z),
      (hz ▸ (s • u) : TangentSpace I x) = s • (hz ▸ u : TangentSpace I x) := by
    rintro _ rfl _
    rfl
  rw [map_smul, heqSmul (t • x) htx] at hinj_exp
  exact hv₀_ne (smul_right_injective (TangentSpace I x) hs0 hinj_exp)

private lemma isTorus_connectedComponentOfOne_map {r : ℕ} {K : Subgroup (CircleTorus r)}
    (hK : IsClosed (K : Set (CircleTorus r))) :
    TauCeti.Lie.IsTorus ((Subgroup.connectedComponentOfOne K).map K.subtype) where
  isCompact := by
    have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
    rw [Subgroup.coe_map]
    exact (isClosed_connectedComponent.isCompact).image continuous_subtype_val
  isConnected := by
    rw [Subgroup.coe_map]
    exact isConnected_connectedComponent.image K.subtype continuous_subtype_val.continuousOn
  isMulCommutative := inferInstance

private lemma lieSubalgebraOfSubgroup_connectedComponentOfOne_map {r : ℕ}
    {K : Subgroup (CircleTorus r)} (hK : IsClosed (K : Set (CircleTorus r))) :
    TauCeti.Lie.lieSubalgebraOfSubgroup (I := circleTorusModel r)
        ((Subgroup.connectedComponentOfOne K).map K.subtype) =
      TauCeti.Lie.lieSubalgebraOfSubgroup (I := circleTorusModel r) K := by
  refine le_antisymm (TauCeti.Lie.lieSubalgebraOfSubgroup_mono (by
    rintro _ ⟨k, _, rfl⟩
    exact k.2)) ?_
  intro X hX
  rw [TauCeti.Lie.mem_lieSubalgebraOfSubgroup hK] at hX
  apply TauCeti.Lie.mem_lieSubalgebraOfSubgroup_of_forall
  intro t
  let γ : ℝ → K := fun s ↦
    ⟨lieExp (I := circleTorusModel r) (s • X), hX s⟩
  have hγ_cont : Continuous γ :=
    ((contMDiff_lieExp (I := circleTorusModel r) (G := CircleTorus r)).continuous.comp
      (continuous_id.smul continuous_const)).subtype_mk _
  have hγ0 : γ 0 = 1 := Subtype.ext (by simp [γ, zero_smul, lieExp_zero])
  have hconn : γ t ∈ connectedComponent (1 : K) := by
    rw [← hγ0]
    exact isPreconnected_univ.image γ hγ_cont.continuousOn |>.subset_connectedComponent
      (mem_image_of_mem γ (mem_univ 0)) (mem_image_of_mem γ (mem_univ t))
  exact ⟨γ t, hconn, rfl⟩

private lemma finite_quotient_connectedComponentOfOne_of_isClosed {r : ℕ}
    {K : Subgroup (CircleTorus r)} (hK : IsClosed (K : Set (CircleTorus r))) :
    Finite (K ⧸ Subgroup.connectedComponentOfOne K) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let _ : CompactSpace (K ⧸ Subgroup.connectedComponentOfOne K) := Quotient.compactSpace
  let d := TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed (I := circleTorusModel r) hK
  let _ := d.chartedSpace
  let _ := d.lieGroup
  have hopen : IsOpen ((Subgroup.connectedComponentOfOne K : Subgroup K) : Set K) := by
    have hrange := TauCeti.range_lieExp
      (I := 𝓘(ℝ, (TauCeti.Lie.lieSubalgebraOfSubgroup (I := circleTorusModel r) K).toSubmodule))
      (G := K)
    rw [Subgroup.coe_connectedComponentOfOne] at hrange ⊢
    rw [← hrange]
    exact (TauCeti.isOpenMap_lieExp
      (I := 𝓘(ℝ, (TauCeti.Lie.lieSubalgebraOfSubgroup (I := circleTorusModel r) K).toSubmodule))
      (G := K)).isOpen_range
  have _ : DiscreteTopology (K ⧸ Subgroup.connectedComponentOfOne K) :=
    QuotientGroup.discreteTopology hopen
  exact finite_of_compact_of_discrete

private noncomputable def stabilizerRank {r : ℕ} (K : Subgroup (CircleTorus r)) :
    ℕ ×ₗ ℕ :=
  toLex (Module.finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := circleTorusModel r) K),
    Nat.card (K ⧸ Subgroup.connectedComponentOfOne K))

private lemma stabilizerRank_lt_of_lt {r : ℕ} {K₁ K₂ : Subgroup (CircleTorus r)}
    (hK₁ : IsClosed (K₁ : Set (CircleTorus r))) (hK₂ : IsClosed (K₂ : Set (CircleTorus r)))
    (hlt : K₁ < K₂) :
    stabilizerRank K₁ < stabilizerRank K₂ := by
  let L₁ := TauCeti.Lie.lieSubalgebraOfSubgroup (I := circleTorusModel r) K₁
  let L₂ := TauCeti.Lie.lieSubalgebraOfSubgroup (I := circleTorusModel r) K₂
  have hL_le : L₁.toSubmodule ≤ L₂.toSubmodule := TauCeti.Lie.lieSubalgebraOfSubgroup_mono hlt.le
  by_cases hL_eq : L₁ = L₂
  · rw [stabilizerRank, stabilizerRank, Prod.Lex.lt_iff]
    right
    refine ⟨congrArg (fun L : LieSubalgebra ℝ _ ↦ Module.finrank ℝ L.toSubmodule) hL_eq, ?_⟩
    have _ : Finite (K₁ ⧸ Subgroup.connectedComponentOfOne K₁) :=
      finite_quotient_connectedComponentOfOne_of_isClosed hK₁
    have _ : Finite (K₂ ⧸ Subgroup.connectedComponentOfOne K₂) :=
      finite_quotient_connectedComponentOfOne_of_isClosed hK₂
    let _ : Fintype (K₁ ⧸ Subgroup.connectedComponentOfOne K₁) := Fintype.ofFinite _
    let _ : Fintype (K₂ ⧸ Subgroup.connectedComponentOfOne K₂) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    let T₁ := (Subgroup.connectedComponentOfOne K₁).map K₁.subtype
    let T₂ := (Subgroup.connectedComponentOfOne K₂).map K₂.subtype
    have hT₁ := isTorus_connectedComponentOfOne_map hK₁
    have hT₂ := isTorus_connectedComponentOfOne_map hK₂
    have hT_eq : T₁ = T₂ := by
      apply hT₁.eq_of_lieSubalgebraOfSubgroup_eq (I := circleTorusModel r) hT₂
      rw [lieSubalgebraOfSubgroup_connectedComponentOfOne_map hK₁,
        lieSubalgebraOfSubgroup_connectedComponentOfOne_map hK₂]
      exact hL_eq
    let ι : K₁ →* K₂ := Subgroup.inclusion hlt.le
    let f : K₁ ⧸ Subgroup.connectedComponentOfOne K₁ → K₂ ⧸ Subgroup.connectedComponentOfOne K₂ :=
      QuotientGroup.map (Subgroup.connectedComponentOfOne K₁) (Subgroup.connectedComponentOfOne K₂)
        ι (Subgroup.map_le_iff_le_comap.mp
          (Subgroup.map_connectedComponentOfOne_le (Subgroup.continuous_inclusion hlt.le)))
    have hf_inj : Injective f := by
      intro q₁ q₂ hq
      induction q₁ using QuotientGroup.induction_on with | H a =>
      induction q₂ using QuotientGroup.induction_on with | H b =>
      simp only [f, QuotientGroup.map_mk, QuotientGroup.eq] at hq ⊢
      have hmemT₂ : (a⁻¹ * b : CircleTorus r) ∈ T₂ :=
        ⟨⟨(a⁻¹ * b : CircleTorus r), K₂.mul_mem (K₂.inv_mem (hlt.le a.2)) (hlt.le b.2)⟩, hq, rfl⟩
      rw [← hT_eq] at hmemT₂
      obtain ⟨c, hc, hceq⟩ := hmemT₂
      have hcab : c = a⁻¹ * b := Subtype.ext hceq
      rwa [← hcab]
    obtain ⟨x, hx₂, hx₁⟩ : ∃ x ∈ K₂, x ∉ K₁ := by
      by_contra hall
      push Not at hall
      exact hlt.ne (le_antisymm hlt.le hall)
    have hf_not_mem : QuotientGroup.mk (⟨x, hx₂⟩ : K₂) ∉ Set.range f := by
      rintro ⟨q, hq⟩
      induction q using QuotientGroup.induction_on with | H a =>
      simp only [f, QuotientGroup.map_mk, QuotientGroup.eq] at hq
      have hmemT₂ : (a⁻¹ * x : CircleTorus r) ∈ T₂ :=
        ⟨(ι a)⁻¹ * ⟨x, hx₂⟩, hq, by simp [ι]⟩
      rw [← hT_eq] at hmemT₂
      obtain ⟨c, _, hceq⟩ := hmemT₂
      have hx_eq : x = (a : CircleTorus r) * (c : CircleTorus r) := by
        have hceq' : (c : CircleTorus r) = (a : CircleTorus r)⁻¹ * x := hceq
        rw [hceq']
        group
      exact hx₁ (hx_eq ▸ K₁.mul_mem a.2 c.2)
    exact Fintype.card_lt_of_injective_of_notMem f hf_inj hf_not_mem
  · rw [stabilizerRank, stabilizerRank, Prod.Lex.lt_iff]
    left
    have hlt_sub : L₁.toSubmodule < L₂.toSubmodule :=
      lt_of_le_of_ne hL_le (fun h ↦ hL_eq (LieSubalgebra.toSubmodule_injective h))
    exact Submodule.finrank_lt_finrank_of_lt hlt_sub

/-- For any smooth effective isometric action of `CircleTorus r` on a connected, boundaryless,
Hausdorff, finite-dimensional smooth Riemannian manifold `M`, the locus of points with trivial
stabilizer is dense in `M`. -/
theorem dense_setOf_stabilizer_eq_bot_of_isometric_circleTorusAction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [ConnectedSpace M]
    [RiemannianBundle (TangentSpace I (M := M))]
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I (M := M))]
    {r : ℕ} [MulAction (CircleTorus r) M] [FaithfulSMul (CircleTorus r) M]
    [ContMDiffSMul (circleTorusModel r) I ∞ (CircleTorus r) M]
    (hisom : ∀ (t : CircleTorus r) (x : M) (v w : TangentSpace I x),
      inner ℝ (mfderiv I I (fun y ↦ t • y) x v) (mfderiv I I (fun y ↦ t • y) x w) = inner ℝ v w) :
    Dense {x : M | MulAction.stabilizer (CircleTorus r) x = ⊥} := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨x₀, hx₀⟩ := hUne
  have key : ∀ (k : ℕ ×ₗ ℕ) (x : M), x ∈ U →
      stabilizerRank (MulAction.stabilizer (CircleTorus r) x) = k →
      ∃ y ∈ U, MulAction.stabilizer (CircleTorus r) y = ⊥ := by
    intro k
    induction k using WellFoundedLT.induction with | ind k ih =>
    intro x hxU hkx
    by_cases hbot : MulAction.stabilizer (CircleTorus r) x = ⊥
    · exact ⟨x, hxU, hbot⟩
    · obtain ⟨y, hyU, hlt⟩ := exists_strict_lt_stabilizer_of_ne_bot hisom hU hxU hbot
      have hx_cl : IsClosed (MulAction.stabilizer (CircleTorus r) x : Set (CircleTorus r)) :=
        isClosed_singleton.preimage ((ContMDiffSMul.contMDiff_smul_const (I := circleTorusModel r)
          (I' := I) (n := ∞) x).continuous)
      have hy_cl : IsClosed (MulAction.stabilizer (CircleTorus r) y : Set (CircleTorus r)) :=
        isClosed_singleton.preimage ((ContMDiffSMul.contMDiff_smul_const (I := circleTorusModel r)
          (I' := I) (n := ∞) y).continuous)
      exact ih _ (hkx ▸ stabilizerRank_lt_of_lt hy_cl hx_cl hlt) y hyU rfl
  obtain ⟨y, hyU, hybot⟩ := key _ x₀ hx₀ rfl
  exact ⟨y, hyU, hybot⟩

/-- At any point `x` with trivial stabilizer, the orbit map `t ↦ t • x` of a smooth action of
`CircleTorus r` on a Hausdorff boundaryless manifold is a smooth embedding. -/
theorem isSmoothEmbedding_orbit_of_stabilizer_eq_bot
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    {r : ℕ} [MulAction (CircleTorus r) M]
    [ContMDiffSMul (circleTorusModel r) I ∞ (CircleTorus r) M]
    {x : M} (hx : MulAction.stabilizer (CircleTorus r) x = ⊥) :
    IsSmoothEmbedding (circleTorusModel r) I ∞ (fun t : CircleTorus r ↦ t • x) := by
  have : ContinuousSMul (CircleTorus r) M :=
    ContMDiffSMul.continuousSMul (I := circleTorusModel r) (I' := I) ∞
  have : ProperSMul (CircleTorus r) M := TauCeti.properSMul_of_compactSpace (CircleTorus r) M
  exact TauCeti.isSmoothEmbedding_smul_const hx

section OrbitPullback

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I (M := M))]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I (M := M))]
  {r : ℕ} [MulAction (CircleTorus r) M]
  [ContMDiffSMul (circleTorusModel r) I ∞ (CircleTorus r) M]

variable (I M) in
/-- The smooth Riemannian metric on `CircleTorus r` obtained by pulling back the ambient metric
on `M` along the orbit embedding `t ↦ t • x` at a free point `x`. -/
def orbitPullbackMetric (x : M) (hx : MulAction.stabilizer (CircleTorus r) x = ⊥) :
    Bundle.ContMDiffRiemannianMetric (circleTorusModel r) ∞
      (Fin r → EuclideanSpace ℝ (Fin 1))
      (TangentSpace (circleTorusModel r) (M := CircleTorus r)) :=
  (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := TangentSpace I (M := M))).pullback
    (fun t : CircleTorus r ↦ t • x)
    (by show ContMDiff (circleTorusModel r) I (∞ + 1) _
        exact (isSmoothEmbedding_orbit_of_stabilizer_eq_bot (I := I) hx).contMDiff)
    (fun t ↦ (isSmoothEmbedding_orbit_of_stabilizer_eq_bot
      (I := I) hx).isImmersion.mfderiv_injective (by simp) t)

/-- Definitional unfolding of `orbitPullbackMetric`. -/
theorem orbitPullbackMetric_def (x : M) (hx : MulAction.stabilizer (CircleTorus r) x = ⊥) :
    orbitPullbackMetric I M x hx =
      (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := I) (n := ∞) (F := E) (V := TangentSpace I (M := M))).pullback
        (fun t : CircleTorus r ↦ t • x)
        (by show ContMDiff (circleTorusModel r) I (∞ + 1) _
            exact (isSmoothEmbedding_orbit_of_stabilizer_eq_bot (I := I) hx).contMDiff)
        (fun t ↦ (isSmoothEmbedding_orbit_of_stabilizer_eq_bot
          (I := I) hx).isImmersion.mfderiv_injective (by simp) t) := by
  rw [orbitPullbackMetric]

/-- Evaluation of `orbitPullbackMetric` on two tangent vectors at `t : CircleTorus r`. -/
@[simp]
theorem orbitPullbackMetric_inner (x : M) (hx : MulAction.stabilizer (CircleTorus r) x = ⊥)
    (t : CircleTorus r) (u v : TangentSpace (circleTorusModel r) t) :
    (orbitPullbackMetric I M x hx).inner t u v =
      inner ℝ (mfderiv (circleTorusModel r) I (fun s : CircleTorus r ↦ s • x) t u)
        (mfderiv (circleTorusModel r) I (fun s : CircleTorus r ↦ s • x) t v) := by
  rw [orbitPullbackMetric_def]
  simp only [Bundle.ContMDiffRiemannianMetric.pullback_inner,
    Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
  rfl

/-- Equipped with `orbitPullbackMetric`, the orbit map `t ↦ t • x` at a free point `x` is a `C^∞`
isometric immersion into `M`. -/
theorem isIsometricImmersion_orbit_of_stabilizer_eq_bot
    (x : M) (hx : MulAction.stabilizer (CircleTorus r) x = ⊥) :
    let _ : RiemannianBundle (TangentSpace (circleTorusModel r) (M := CircleTorus r)) :=
      ⟨(orbitPullbackMetric I M x hx).toRiemannianMetric⟩
    IsIsometricImmersion (circleTorusModel r) I ∞ (fun t : CircleTorus r ↦ t • x) := by
  let _ : RiemannianBundle (TangentSpace (circleTorusModel r) (M := CircleTorus r)) :=
    ⟨(orbitPullbackMetric I M x hx).toRiemannianMetric⟩
  rw [isIsometricImmersion_iff]
  exact ⟨(isSmoothEmbedding_orbit_of_stabilizer_eq_bot (I := I) hx).isImmersion,
    fun t u v ↦ (orbitPullbackMetric_inner x hx t u v).symm⟩

private lemma orbitPullbackMetric_leftInvariant
    (hisom : ∀ (t : CircleTorus r) (y : M) (v w : TangentSpace I y),
      inner ℝ (mfderiv I I (fun z ↦ t • z) y v) (mfderiv I I (fun z ↦ t • z) y w) = inner ℝ v w)
    (x : M) (hx : MulAction.stabilizer (CircleTorus r) x = ⊥)
    (s t : CircleTorus r) (u v : TangentSpace (circleTorusModel r) t) :
    let _ : RiemannianBundle (TangentSpace (circleTorusModel r) (M := CircleTorus r)) :=
      ⟨(orbitPullbackMetric I M x hx).toRiemannianMetric⟩
    inner ℝ (mfderiv (circleTorusModel r) (circleTorusModel r) (fun y ↦ s * y) t u)
      (mfderiv (circleTorusModel r) (circleTorusModel r) (fun y ↦ s * y) t v) =
      inner ℝ u v := by
  let _ : RiemannianBundle (TangentSpace (circleTorusModel r) (M := CircleTorus r)) :=
    ⟨(orbitPullbackMetric I M x hx).toRiemannianMetric⟩
  change (orbitPullbackMetric I M x hx).inner (s * t) _ _ =
    (orbitPullbackMetric I M x hx).inner t u v
  rw [orbitPullbackMetric_inner, orbitPullbackMetric_inner]
  have hcomp_eq : (fun y : CircleTorus r ↦ y • x) ∘ (fun y : CircleTorus r ↦ s * y) =
      (fun z : M ↦ s • z) ∘ (fun y : CircleTorus r ↦ y • x) :=
    funext fun y ↦ by change (s * y) • x = s • (y • x); exact mul_smul s y x
  have hm₁ : MDifferentiableAt (circleTorusModel r) I (fun y : CircleTorus r ↦ y • x) (s * t) :=
    (ContMDiffSMul.contMDiff_smul_const x).mdifferentiableAt (n := ∞) (by simp)
  have hm₂ : MDifferentiableAt (circleTorusModel r) (circleTorusModel r) (fun y ↦ s * y) t :=
    (contMDiff_mul_left (I := circleTorusModel r) (a := s) (n := ∞)).mdifferentiableAt (n := ∞)
      (by simp)
  have hm₃ : MDifferentiableAt I I (fun z : M ↦ s • z) (t • x) :=
    (ContMDiffSMul.contMDiff_const_smul (I := circleTorusModel r) s).mdifferentiableAt (n := ∞)
      (by simp)
  have hm₄ : MDifferentiableAt (circleTorusModel r) I (fun y : CircleTorus r ↦ y • x) t :=
    (ContMDiffSMul.contMDiff_smul_const x).mdifferentiableAt (n := ∞) (by simp)
  have heq (w : TangentSpace (circleTorusModel r) t) :
      mfderiv (circleTorusModel r) I (fun y : CircleTorus r ↦ y • x) (s * t)
        (mfderiv (circleTorusModel r) (circleTorusModel r) (fun y ↦ s * y) t w) =
      mfderiv I I (fun z : M ↦ s • z) (t • x)
        (mfderiv (circleTorusModel r) I (fun y : CircleTorus r ↦ y • x) t w) := by
    have hlhs : mfderiv (circleTorusModel r) I (fun y : CircleTorus r ↦ y • x) (s * t)
        (mfderiv (circleTorusModel r) (circleTorusModel r) (fun y ↦ s * y) t w) =
        mfderiv (circleTorusModel r) I ((fun y : CircleTorus r ↦ y • x) ∘ fun y ↦ s * y) t w :=
      (mfderiv_comp_apply t hm₁ hm₂ w).symm
    have hrhs : mfderiv I I (fun z : M ↦ s • z) (t • x)
        (mfderiv (circleTorusModel r) I (fun y : CircleTorus r ↦ y • x) t w) =
        mfderiv (circleTorusModel r) I ((fun z : M ↦ s • z) ∘ fun y : CircleTorus r ↦ y • x) t w :=
      (mfderiv_comp_apply t hm₃ hm₄ w).symm
    rw [hlhs, hrhs]
    exact congrArg (fun f ↦ mfderiv (circleTorusModel r) I f t w) hcomp_eq
  have key : ∀ (y₁ y₂ : M) (hy : y₁ = y₂)
      (v₁ w₁ : TangentSpace I y₁) (v₂ w₂ : TangentSpace I y₂),
      HEq v₁ v₂ → HEq w₁ w₂ →
      inner ℝ v₁ w₁ = inner ℝ v₂ w₂ := by
    rintro _ _ rfl _ _ _ _ rfl rfl
    rfl
  exact (key ((s * t) • x) (s • (t • x)) (mul_smul s t x) _ _ _ _
    (heq_of_eq (heq u)) (heq_of_eq (heq v))).trans (hisom s (t • x) _ _)

/-- Under an isometric `CircleTorus r`-action, every coordinate vector field
`circleTorusCoordField r i` is a Killing field on `CircleTorus r` with `orbitPullbackMetric`. -/
theorem isKillingField_circleTorusCoordField_orbitPullbackMetric
    (hisom : ∀ (t : CircleTorus r) (y : M) (v w : TangentSpace I y),
      inner ℝ (mfderiv I I (fun z ↦ t • z) y v) (mfderiv I I (fun z ↦ t • z) y w) = inner ℝ v w)
    (x : M) (hx : MulAction.stabilizer (CircleTorus r) x = ⊥) (i : Fin r) :
    let _ : RiemannianBundle (TangentSpace (circleTorusModel r) (M := CircleTorus r)) :=
      ⟨(orbitPullbackMetric I M x hx).toRiemannianMetric⟩
    IsKillingField (circleTorusModel r) (circleTorusCoordField r i) := by
  let _ : RiemannianBundle (TangentSpace (circleTorusModel r) (M := CircleTorus r)) :=
    ⟨(orbitPullbackMetric I M x hx).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (circleTorusModel r) 1
      (Fin r → EuclideanSpace ℝ (Fin 1))
      (TangentSpace (circleTorusModel r) (M := CircleTorus r)) :=
    (Bundle.instIsContMDiffRiemannianBundle (orbitPullbackMetric I M x hx)).of_le (by simp)
  exact isKillingField_circleTorusCoordField r (orbitPullbackMetric_leftInvariant hisom x hx) i

/-- Under an isometric `CircleTorus r`-action, the orbit pullback metric at any free point `x`
is flat: its Levi-Civita Riemann curvature tensor vanishes identically. -/
theorem curvatureTensor_orbitPullbackMetric_eq_zero
    (hisom : ∀ (t : CircleTorus r) (y : M) (v w : TangentSpace I y),
      inner ℝ (mfderiv I I (fun z ↦ t • z) y v) (mfderiv I I (fun z ↦ t • z) y w) = inner ℝ v w)
    (x : M) (hx : MulAction.stabilizer (CircleTorus r) x = ⊥)
    (t : CircleTorus r) (u v w : TangentSpace (circleTorusModel r) t) :
    let _ : RiemannianBundle (TangentSpace (circleTorusModel r) (M := CircleTorus r)) :=
      ⟨(orbitPullbackMetric I M x hx).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (circleTorusModel r) ∞
        (Fin r → EuclideanSpace ℝ (Fin 1))
        (TangentSpace (circleTorusModel r) (M := CircleTorus r)) :=
      Bundle.instIsContMDiffRiemannianBundle (orbitPullbackMetric I M x hx)
    (leviCivitaConnection (circleTorusModel r) (CircleTorus r)).curvatureTensor t u v w = 0 := by
  let _ : RiemannianBundle (TangentSpace (circleTorusModel r) (M := CircleTorus r)) :=
    ⟨(orbitPullbackMetric I M x hx).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (circleTorusModel r) ∞
      (Fin r → EuclideanSpace ℝ (Fin 1))
      (TangentSpace (circleTorusModel r) (M := CircleTorus r)) :=
    Bundle.instIsContMDiffRiemannianBundle (orbitPullbackMetric I M x hx)
  exact curvatureTensor_eq_zero_of_commuting_killingFields
    (circleTorusCoordField r) t
    (isKillingField_circleTorusCoordField_orbitPullbackMetric hisom x hx)
    (mlieBracket_circleTorusCoordField r)
    (span_circleTorusCoordField r t) u v w

end OrbitPullback

end IsometricTorusAction

/-! ### 4. Symmetry rank and round circle witness -/

section SymmetryRank

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (TangentSpace I (M := M))]

/-- A Riemannian manifold `(M, g)` admits an **effective isometric `r`-torus action** if there
exists a faithful smooth isometric left action of `CircleTorus r` on `M`. -/
def HasEffectiveIsometricTorusAction (r : ℕ) : Prop :=
  ∃ (_ : MulAction (CircleTorus r) M),
    FaithfulSMul (CircleTorus r) M ∧
    ContMDiffSMul (circleTorusModel r) I ∞ (CircleTorus r) M ∧
    ∀ (t : CircleTorus r) (x : M) (v w : TangentSpace I x),
      inner ℝ (mfderiv I I (fun y ↦ t • y) x v) (mfderiv I I (fun y ↦ t • y) x w) = inner ℝ v w

/-- Characterization of `HasEffectiveIsometricTorusAction`. -/
@[simp, grind =]
theorem hasEffectiveIsometricTorusAction_iff (r : ℕ) :
    HasEffectiveIsometricTorusAction I M r ↔
      ∃ (_ : MulAction (CircleTorus r) M),
        FaithfulSMul (CircleTorus r) M ∧
        ContMDiffSMul (circleTorusModel r) I ∞ (CircleTorus r) M ∧
        ∀ (t : CircleTorus r) (x : M) (v w : TangentSpace I x),
          inner ℝ (mfderiv I I (fun y ↦ t • y) x v) (mfderiv I I (fun y ↦ t • y) x w) =
            inner ℝ v w := by
  rfl

/-- The **symmetry rank** of a Riemannian manifold `(M, g)`: the supremum of all `r : ℕ` for which
`M` admits an effective smooth isometric action of `CircleTorus r`. -/
def symmetryRank : ℕ :=
  sSup {r : ℕ | HasEffectiveIsometricTorusAction I M r}

/-- Definitional unfolding of `symmetryRank`. -/
theorem symmetryRank_def :
    symmetryRank I M = sSup {r : ℕ | HasEffectiveIsometricTorusAction I M r} := by
  rw [symmetryRank]

/-- Every Riemannian manifold admits an effective isometric `0`-torus action. -/
theorem hasEffectiveIsometricTorusAction_zero :
    HasEffectiveIsometricTorusAction I M 0 := by
  let _ : MulAction (CircleTorus 0) M :=
    { smul := fun _ x ↦ x
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  refine ⟨inferInstance, ⟨fun {g₁ g₂} _ ↦ Subsingleton.elim g₁ g₂⟩, ⟨contMDiff_snd⟩, ?_⟩
  intro t x v w
  have hid : (fun y : M ↦ t • y) = id := rfl
  rw [hid, mfderiv_id, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]

/-- If `∀ r, HasEffectiveIsometricTorusAction I M r → r ≤ b`, then `symmetryRank I M ≤ b`. -/
theorem symmetryRank_le_of_forall {b : ℕ}
    (hb : ∀ r, HasEffectiveIsometricTorusAction I M r → r ≤ b) :
    symmetryRank I M ≤ b := by
  rw [symmetryRank_def]
  exact csSup_le ⟨0, hasEffectiveIsometricTorusAction_zero I M⟩ fun r hr ↦ hb r hr

section FiniteDimBound

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [ConnectedSpace M] [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I (M := M))]

/-- On a connected boundaryless Hausdorff finite-dimensional smooth Riemannian manifold `M`, any
effective isometric `r`-torus action satisfies `r ≤ dim M`. -/
theorem le_finrank_of_hasEffectiveIsometricTorusAction {r : ℕ}
    (h : HasEffectiveIsometricTorusAction I M r) :
    r ≤ Module.finrank ℝ E := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact Nat.zero_le _
  obtain ⟨_, hfaith, hsm, hisom⟩ := h
  have hnonempty : Nonempty M := by
    let t : CircleTorus r := fun _ ↦ (-1 : Circle)
    have ht1 : t ≠ 1 := by
      intro heq
      exact Circle.neg_ne_self 1 (congrFun heq ⟨0, hr⟩)
    by_contra hmt
    rw [not_nonempty_iff] at hmt
    exact ht1 (eq_of_smul_eq_smul fun x : M ↦ isEmptyElim x)
  have _ : Nonempty M := hnonempty
  obtain ⟨x, -, hx⟩ := (dense_setOf_stabilizer_eq_bot_of_isometric_circleTorusAction
    (I := I) (M := M) hisom).inter_open_nonempty Set.univ isOpen_univ Set.univ_nonempty
  have hemb := isSmoothEmbedding_orbit_of_stabilizer_eq_bot (I := I) hx
  have hinj : Injective
      (mfderiv (circleTorusModel r) I (fun t : CircleTorus r ↦ t • x) 1).toLinearMap :=
    hemb.isImmersion.mfderiv_injective (by simp) 1
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  change Module.finrank ℝ (Fin r → EuclideanSpace ℝ (Fin 1)) ≤ Module.finrank ℝ E at hle
  rwa [finrank_circleTorusModel] at hle

/-- The set of dimensions `r` admitting effective isometric `r`-torus actions on a connected
boundaryless Hausdorff finite-dimensional smooth Riemannian manifold is bounded above. -/
theorem bddAbove_setOf_hasEffectiveIsometricTorusAction :
    BddAbove {r : ℕ | HasEffectiveIsometricTorusAction I M r} :=
  ⟨Module.finrank ℝ E, fun _ hr ↦ le_finrank_of_hasEffectiveIsometricTorusAction I M hr⟩

/-- If `M` admits an effective isometric `r`-torus action, then `r ≤ symmetryRank I M`. -/
theorem le_symmetryRank_of_hasEffectiveIsometricTorusAction {r : ℕ}
    (h : HasEffectiveIsometricTorusAction I M r) :
    r ≤ symmetryRank I M := by
  rw [symmetryRank_def]
  exact le_csSup (bddAbove_setOf_hasEffectiveIsometricTorusAction I M) h

/-- The symmetry rank of a connected boundaryless Hausdorff finite-dimensional smooth Riemannian
manifold is at most its dimension. -/
theorem symmetryRank_le_finrank :
    symmetryRank I M ≤ Module.finrank ℝ E :=
  symmetryRank_le_of_forall I M fun _ hr ↦
    le_finrank_of_hasEffectiveIsometricTorusAction I M hr

end FiniteDimBound

end SymmetryRank

section CircleWitness

attribute [local instance] finrank_real_complex_fact'

private local instance instIsContMDiffRiemannianBundleSphereComplex :
    IsContMDiffRiemannianBundle (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (TangentSpace (𝓡 1) (M := Metric.sphere (0 : ℂ) 1)) :=
  (TauCeti.instIsContMDiffRiemannianBundleSphere (E := ℂ) (n := 1)).of_le le_top

/-- **Round circle symmetry witness.** The round unit circle `Metric.sphere (0 : ℂ) 1` admits an
effective smooth isometric `1`-torus action. -/
theorem hasEffectiveIsometricTorusAction_circle_one :
    HasEffectiveIsometricTorusAction (𝓡 1) (Metric.sphere (0 : ℂ) 1) 1 := by
  let smulFn : CircleTorus 1 → Metric.sphere (0 : ℂ) 1 → Metric.sphere (0 : ℂ) 1 :=
    fun t z ↦ ⟨(t 0 : ℂ) * (z : ℂ), by
      rw [mem_sphere_zero_iff_norm, norm_mul, Circle.norm_coe, norm_eq_of_mem_sphere z, mul_one]⟩
  let _ : MulAction (CircleTorus 1) (Metric.sphere (0 : ℂ) 1) :=
    { smul := smulFn
      one_smul := fun z ↦ Subtype.ext (one_mul (z : ℂ))
      mul_smul := fun s t z ↦ Subtype.ext (mul_assoc (s 0 : ℂ) (t 0 : ℂ) (z : ℂ)) }
  have hfaith : FaithfulSMul (CircleTorus 1) (Metric.sphere (0 : ℂ) 1) := by
    refine ⟨fun {s t} hst ↦ funext fun i ↦ ?_⟩
    fin_cases i
    have h1 := congrArg Subtype.val (hst ⟨1, by simp⟩)
    change (s 0 : ℂ) * 1 = (t 0 : ℂ) * 1 at h1
    rw [mul_one, mul_one] at h1
    exact Subtype.ext h1
  have hcmd : ContMDiffSMul (circleTorusModel 1) (𝓡 1) ∞
      (CircleTorus 1) (Metric.sphere (0 : ℂ) 1) := by
    refine ⟨?_⟩
    have hfst : ContMDiff ((circleTorusModel 1).prod (𝓡 1)) (𝓡 1) ∞
        fun p : CircleTorus 1 × Metric.sphere (0 : ℂ) 1 ↦ p.1 0 :=
      (contMDiff_apply (Ii := fun _ : Fin 1 ↦ 𝓡 1) (Mi := fun _ ↦ Circle)).comp contMDiff_fst
    have hmulC : ContMDiff ((circleTorusModel 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
        fun p : CircleTorus 1 × Metric.sphere (0 : ℂ) 1 ↦ (p.1 0 : ℂ) * (p.2 : ℂ) :=
      (ContinuousLinearMap.mul ℝ ℂ).isBoundedBilinearMap.contDiff.contMDiff.comp
        (((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp hfst).prodMk_space
          ((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp contMDiff_snd))
    exact hmulC.codRestrict_sphere _
  refine ⟨inferInstance, hfaith, hcmd, fun t z v w ↦ ?_⟩
  rw [TauCeti.inner_tangentSpace_sphere, TauCeti.inner_tangentSpace_sphere]
  let L : ℂ →ₗᵢ[ℝ] ℂ :=
    { toLinearMap := LinearMap.mul ℝ ℂ (t 0 : ℂ)
      norm_map' := fun c ↦ by simp }
  have hcomp : ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) ∘ (fun y : Metric.sphere (0 : ℂ) 1 ↦ t • y) =
      (L : ℂ → ℂ) ∘ ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) :=
    funext fun y ↦ rfl
  have hι : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) (t • z) :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1)).mdifferentiableAt (n := ∞) (by simp)
  have hιz : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) z :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1)).mdifferentiableAt (n := ∞) (by simp)
  have hsmul_z : MDifferentiableAt (𝓡 1) (𝓡 1) (fun y : Metric.sphere (0 : ℂ) 1 ↦ t • y) z :=
    (hcmd.contMDiff_const_smul (I := circleTorusModel 1) t).mdifferentiableAt (n := ∞) (by simp)
  have heq (u : TangentSpace (𝓡 1) z) :
      mvfderiv (𝓡 1) ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) (t • z)
        (mfderiv (𝓡 1) (𝓡 1) (fun y : Metric.sphere (0 : ℂ) 1 ↦ t • y) z u) =
      L (mvfderiv (𝓡 1) ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) z u) := by
    rw [← mvfderiv_comp_apply z hι hsmul_z u]
    have h1 : mvfderiv (𝓡 1)
          (((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) ∘ fun y : Metric.sphere (0 : ℂ) 1 ↦ t • y) z u =
        mvfderiv (𝓡 1) ((L : ℂ → ℂ) ∘ ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ)) z u := by
      rw [hcomp]
    rw [h1]
    exact L.toContinuousLinearMap.mvfderiv_comp_apply hιz u
  rw [heq v, heq w, L.inner_map_map]

/-- The round unit circle `Metric.sphere (0 : ℂ) 1` has symmetry rank `1`. -/
theorem symmetryRank_circle :
    symmetryRank (𝓡 1) (Metric.sphere (0 : ℂ) 1) = 1 := by
  have : Fact (1 < Module.finrank ℝ ℂ) :=
    ⟨by rw [finrank_real_complex_fact'.out]; norm_num⟩
  have hconn : ConnectedSpace (Metric.sphere (0 : ℂ) 1) := by
    let expSphere : ℝ → Metric.sphere (0 : ℂ) 1 := fun θ ↦
      ⟨Complex.exp ((θ : ℂ) * Complex.I), by
        rw [mem_sphere_zero_iff_norm, Complex.norm_exp_ofReal_mul_I]⟩
    have hcont : Continuous expSphere :=
      Continuous.subtype_mk
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)) _
    have hsurj : Function.Surjective expSphere := fun z ↦ by
      refine ⟨Complex.arg (z : ℂ), Subtype.ext ?_⟩
      have hz1 : (‖(z : ℂ)‖ : ℂ) = 1 := by
        rw [norm_eq_of_mem_sphere z, Complex.ofReal_one]
      have harg := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
      rw [hz1, one_mul] at harg
      exact harg
    exact hsurj.connectedSpace hcont
  have hle : symmetryRank (𝓡 1) (Metric.sphere (0 : ℂ) 1) ≤ 1 := by
    have h := symmetryRank_le_finrank (𝓡 1) (Metric.sphere (0 : ℂ) 1)
    rwa [finrank_euclideanSpace_fin] at h
  have hge : 1 ≤ symmetryRank (𝓡 1) (Metric.sphere (0 : ℂ) 1) :=
    le_symmetryRank_of_hasEffectiveIsometricTorusAction (𝓡 1) (Metric.sphere (0 : ℂ) 1)
      hasEffectiveIsometricTorusAction_circle_one
  exact le_antisymm hle hge

end CircleWitness

end RiemannianGeometry

end
