/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.CartanHadamard
public import PaperLib.Geometry.Riemannian.SpaceForm
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic

import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Comparison

/-!
# Geodesic Extensions and Nonpositive Space-Form Classification

Extends `PaperLib.Geometry.Riemannian.CartanHadamard` under standard Lean axioms with:

1. **Complete exponential-domain and radial geodesic curve lemmas**:
   `expDomain_eq_univ_of_complete`, `contMDiff_riemannianExp_of_complete`,
   `isGeodesicCurve_riemannianExp`, `dist_riemannianExp_smul_eq`,
   `eqOn_riemannianExp_of_isGeodesicCurveOn`.
2. **Global nonpositive space-form classification** (`κ ≤ 0`):
   `riemannianIsometryOfHasConstantSectionalCurvature` (`_apply`, `_base`, `_mfderiv_base`).
3. **Hyperbolic simple connectedness & space-form realization**:
   `simplyConnectedSpace_upperHalfSpace`, `exists_riemannianIsometry_euclidean_of_zero`,
   `exists_riemannianIsometry_hyperbolicModel_of_neg`.
4. **Concrete witnesses**: `euclideanPlane_cartanHadamard_witness`,
   `hyperbolicPlane_cartanHadamard_witness`.

## Formalization notes

None.
-/

public section

noncomputable section

open Bundle CovariantDerivative Function Manifold Metric Set Topology
open scoped ContDiff InnerProductSpace Manifold

namespace Geometry.Riemannian

/-! ### 1. Complete exponential-domain and radial geodesic uniqueness lemmas -/

section GeodesicProperties

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- On a complete boundaryless smooth Riemannian manifold, the exponential map at every base point
is defined on the entire tangent space. -/
theorem expDomain_eq_univ_of_complete [CompleteSpace M] (p : M) :
    TauCeti.Manifold.expDomain I M p = Set.univ :=
  TauCeti.Manifold.expDomain_eq_univ_of_completeSpace p

/-- On a complete boundaryless smooth Riemannian manifold, the exponential map at every base point
is globally smooth (`C^∞`). -/
theorem contMDiff_riemannianExp_of_complete [CompleteSpace M] (p : M) :
    ContMDiff 𝓘(ℝ, TangentSpace I p) I ∞ (TauCeti.Manifold.riemannianExp I M p) := by
  rw [← contMDiffOn_univ, ← expDomain_eq_univ_of_complete p]
  exact TauCeti.Manifold.contMDiffOn_riemannianExp p

/-- On a complete boundaryless smooth Riemannian manifold, every radial curve
`t ↦ exp_p (t • v)` is an all-time geodesic. -/
theorem isGeodesicCurve_riemannianExp [CompleteSpace M] (p : M) (v : TangentSpace I p) :
    TauCeti.Manifold.IsGeodesicCurve I
      (fun t : ℝ ↦ TauCeti.Manifold.riemannianExp I M p (t • v)) := by
  have hfun : (fun t : ℝ ↦ TauCeti.Manifold.riemannianExp I M p (t • v)) =
      TauCeti.Manifold.maximalGeodesic I M p v :=
    funext fun t ↦ TauCeti.Manifold.riemannianExp_smul p v t
  rw [hfun, ← TauCeti.Manifold.isGeodesicCurveOn_univ]
  exact (TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic_univ p v).isGeodesicCurveOn

section NonposGeodesics

variable [CompleteSpace M] [SimplyConnectedSpace M]

/-- On a Cartan–Hadamard manifold, every radial geodesic `t ↦ exp_p (t • v)` is globally
distance-minimizing with constant speed `‖v‖`. -/
theorem dist_riemannianExp_smul_eq
    (hK : ∀ (x : M) (u z : TangentSpace I x), LinearIndependent ℝ ![u, z] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u z ≤ 0)
    (p : M) (v : TangentSpace I p) (s t : ℝ) :
    dist (TauCeti.Manifold.riemannianExp I M p (s • v))
      (TauCeti.Manifold.riemannianExp I M p (t • v)) = |s - t| * ‖v‖ := by
  let _ : Manifold.IsHadamardManifold I M :=
    (Manifold.isHadamardManifold_iff_sectionalCurvature_nonpos I).2 hK
  have hJ : TauCeti.Manifold.geodesicInterval I M p v = Set.univ := by
    rw [TauCeti.Manifold.geodesicInterval_eq_preimage_expDomain,
      expDomain_eq_univ_of_complete p, Set.preimage_univ]
  have hsJ : s ∈ TauCeti.Manifold.geodesicInterval I M p v := hJ ▸ Set.mem_univ s
  have hstJ : s + (t - s) ∈ TauCeti.Manifold.geodesicInterval I M p v :=
    hJ ▸ Set.mem_univ (s + (t - s))
  set q := TauCeti.Manifold.maximalGeodesic I M p v s
  set w := TauCeti.Manifold.curveVelocityWithin I
    (TauCeti.Manifold.maximalGeodesic I M p v)
    (TauCeti.Manifold.geodesicInterval I M p v) s
  have hnorm_w : ‖w‖ = ‖v‖ := TauCeti.Manifold.norm_curveVelocityWithin_maximalGeodesic hsJ
  have hqs : TauCeti.Manifold.riemannianExp I M p (s • v) = q :=
    TauCeti.Manifold.riemannianExp_smul p v s
  have hqt : TauCeti.Manifold.riemannianExp I M p (t • v) =
      TauCeti.Manifold.riemannianExp I M q ((t - s) • w) := by
    rw [TauCeti.Manifold.riemannianExp_smul p v t,
      TauCeti.Manifold.riemannianExp_smul q w (t - s),
      ← TauCeti.Manifold.maximalGeodesic_add hsJ hstJ, add_sub_cancel]
  have hdw : dist q (TauCeti.Manifold.riemannianExp I M q ((t - s) • w)) = ‖(t - s) • w‖ := by
    simpa [Manifold.hadamardLog_riemannianExp] using
      (Manifold.norm_hadamardLog I q
        (TauCeti.Manifold.riemannianExp I M q ((t - s) • w))).symm
  rw [hqs, hqt, hdw, norm_smul, Real.norm_eq_abs, abs_sub_comm, hnorm_w]

/-- **Uniqueness of geodesics on a Cartan–Hadamard manifold**: any Riemannian geodesic on `[0, 1]`
joining `p` to `q` coincides on `[0, 1]` with `t ↦ exp_p (t • hadamardLog I p q)`. -/
theorem eqOn_riemannianExp_of_isGeodesicCurveOn
    (hK : ∀ (x : M) (u z : TangentSpace I x), LinearIndependent ℝ ![u, z] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u z ≤ 0)
    {γ : ℝ → M} {p q : M}
    (hγ : TauCeti.Manifold.IsGeodesicCurveOn I γ (Set.Icc 0 1)) (h0 : γ 0 = p) (h1 : γ 1 = q) :
    let _ : Manifold.IsHadamardManifold I M :=
      (Manifold.isHadamardManifold_iff_sectionalCurvature_nonpos I).2 hK
    Set.EqOn γ
      (fun t : ℝ ↦ TauCeti.Manifold.riemannianExp I M p (t • Manifold.hadamardLog I p q))
      (Set.Icc 0 1) := by
  intro _; subst p
  set v : TangentSpace I (γ 0) :=
    TauCeti.Manifold.curveVelocityWithin I γ (Set.Icc 0 1) 0
  set δ : ℝ → M := fun t : ℝ ↦ TauCeti.Manifold.riemannianExp I M (γ 0) (t • v)
  have hδ_univ : TauCeti.Manifold.IsGeodesicCurveOn I δ Set.univ :=
    TauCeti.Manifold.isGeodesicCurveOn_univ.mpr (isGeodesicCurve_riemannianExp (γ 0) v)
  have hδ_geod : TauCeti.Manifold.IsGeodesicCurveOn I δ (Set.Icc 0 1) :=
    hδ_univ.mono (uniqueDiffOn_Icc zero_lt_one) (Set.subset_univ _)
  have hmem0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
  have hvelδ : TauCeti.Manifold.curveVelocityWithin I δ (Set.Icc 0 1) 0 = v := by
    have hδ_mdiff : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I δ Set.univ 0 :=
      hδ_univ.mdifferentiableOn 0 (Set.mem_univ 0)
    rw [TauCeti.Manifold.curveVelocityWithin_subset (Set.subset_univ _)
        ((uniqueDiffOn_Icc zero_lt_one) 0 hmem0) hδ_mdiff,
      TauCeti.Manifold.curveVelocityWithin_univ,
      TauCeti.Manifold.curveVelocity_riemannianExp_smul_zero]
  have hlift : TauCeti.Manifold.curveVelocityLiftWithin I γ (Set.Icc 0 1) 0 =
      TauCeti.Manifold.curveVelocityLiftWithin I δ (Set.Icc 0 1) 0 := by
    rw [TauCeti.Manifold.curveVelocityLiftWithin_apply,
      TauCeti.Manifold.curveVelocityLiftWithin_apply, hvelδ]
    dsimp only [δ]
    rw [zero_smul, TauCeti.Manifold.riemannianExp_zero]
  have heq : Set.EqOn γ δ (Set.Icc 0 1) :=
    hγ.eqOn_of_curveVelocityLiftWithin_eq hδ_geod isPreconnected_Icc hmem0 hlift
  have hv_eq : Manifold.hadamardLog I (γ 0) q = v := by
    have hq : q = TauCeti.Manifold.riemannianExp I M (γ 0) v := by
      rw [← h1, heq (Set.right_mem_Icc.mpr zero_le_one)]
      simp [δ]
    rw [hq, Manifold.hadamardLog_riemannianExp]
  simpa only [hv_eq] using heq

end NonposGeodesics

end GeodesicProperties

/-! ### 2. Global classification of nonpositive constant-curvature space forms -/

private theorem sectionalCurvature_nonpos_of_hasConstant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {κ : ℝ} (hκ : κ ≤ 0)
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) κ) :
    ∀ (x : M) (u z : TangentSpace I x), LinearIndependent ℝ ![u, z] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u z ≤ 0 := fun x u z huz ↦ by
  rw [(hK.hasSectionalCurvatureAt x).sectionalCurvature_eq u z huz]
  exact hκ

section SpaceFormClassification

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [SimplyConnectedSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  [IsRiemannianManifold J N] [CompleteSpace N] [SimplyConnectedSpace N]

private theorem isLocalRiemannianIsometry_spaceFormMap
    {κ : ℝ} (hκ : κ ≤ 0)
    (hKM : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) κ)
    (hKN : (leviCivitaConnection J N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection J) κ)
    (p : M) (q : N) (L : TangentSpace I p ≃ₗᵢ[ℝ] TangentSpace J q) :
    TauCeti.IsLocalRiemannianIsometry I J
      (fun x : M ↦ TauCeti.Manifold.riemannianExp J N q
        (L (TauCeti.Manifold.riemannianLog I M p Set.univ x))) := by
  let _ : Manifold.IsHadamardManifold I M :=
    (Manifold.isHadamardManifold_iff_sectionalCurvature_nonpos I).2
      (sectionalCurvature_nonpos_of_hasConstant hκ hKM)
  let _ : Manifold.IsHadamardManifold J N :=
    (Manifold.isHadamardManifold_iff_sectionalCurvature_nonpos J).2
      (sectionalCurvature_nonpos_of_hasConstant hκ hKN)
  have hNormM := Manifold.isNormalDomain_univ I p
  have hNormN := Manifold.isNormalDomain_univ J q
  have hlog_eq (x : M) :
      TauCeti.Manifold.riemannianLog I M p Set.univ x = Manifold.hadamardLog I p x :=
    (Manifold.hadamardLog_eq_riemannianLog I p x).symm
  let f : M → N := fun x ↦
    TauCeti.Manifold.riemannianExp J N q (L (Manifold.hadamardLog I p x))
  have hf_eq_main :
      (fun x : M ↦ TauCeti.Manifold.riemannianExp J N q
        (L (TauCeti.Manifold.riemannianLog I M p Set.univ x))) = f :=
    funext fun x ↦ by rw [hlog_eq]
  rw [hf_eq_main]
  have hL_smooth : ContMDiff 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace J q) ∞
      (L : TangentSpace I p → TangentSpace J q) :=
    L.toContinuousLinearEquiv.contDiff.contMDiff
  have hlog_smooth : ContMDiff I 𝓘(ℝ, TangentSpace I p) ∞ (Manifold.hadamardLog I p) := by
    rw [show Manifold.hadamardLog I p = ⇑(Manifold.hadamardExpDiffeomorph I p).symm from
      funext fun x ↦ Manifold.hadamardLog_def I p x]
    exact (Manifold.hadamardExpDiffeomorph I p).symm.contMDiff
  have hf_smooth : ContMDiff I J ∞ f :=
    (contMDiff_riemannianExp_of_complete q).comp (hL_smooth.comp hlog_smooth)
  have hmd_log : ∀ x : M,
      MDifferentiableAt I 𝓘(ℝ, TangentSpace I p) (Manifold.hadamardLog I p) x := fun x ↦
    (hlog_smooth x).mdifferentiableAt (by simp)
  have hmd_L : ∀ v : TangentSpace I p,
      MDifferentiableAt 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace J q)
        (L : TangentSpace I p → TangentSpace J q) v := fun v ↦
    hL_smooth.mdifferentiableAt (by simp)
  have hmd_expN : ∀ w : TangentSpace J q,
      MDifferentiableAt 𝓘(ℝ, TangentSpace J q) J (TauCeti.Manifold.riemannianExp J N q) w :=
    fun w ↦ (contMDiff_riemannianExp_of_complete q w).mdifferentiableAt (by simp)
  have hmd_expM : ∀ v : TangentSpace I p,
      MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (TauCeti.Manifold.riemannianExp I M p) v :=
    fun v ↦ (contMDiff_riemannianExp_of_complete p v).mdifferentiableAt (by simp)
  have hL_hasMF (v : TangentSpace I p) :
      HasMFDerivAt 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace J q) L v
        L.toContinuousLinearEquiv.toContinuousLinearMap :=
    L.toContinuousLinearEquiv.toContinuousLinearMap.hasMFDerivAt
  have hmf_eq (x : M) :
      mfderiv I J f x =
        (mfderiv 𝓘(ℝ, TangentSpace J q) J (TauCeti.Manifold.riemannianExp J N q)
          (L (Manifold.hadamardLog I p x))).comp
        (L.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (mfderiv I 𝓘(ℝ, TangentSpace I p) (Manifold.hadamardLog I p) x)) :=
    ((hmd_expN (L (Manifold.hadamardLog I p x))).hasMFDerivAt.comp x
      ((hL_hasMF (Manifold.hadamardLog I p x)).comp x (hmd_log x).hasMFDerivAt)).mfderiv
  have hexp_img : TauCeti.Manifold.riemannianExp I M p '' Set.univ = Set.univ := by
    rw [Set.image_univ]; exact Set.eq_univ_iff_forall.mpr fun x ↦
      ⟨Manifold.hadamardLog I p x, Manifold.riemannianExp_hadamardLog I p x⟩
  have hexp_surj : Function.Surjective (TauCeti.Manifold.riemannianExp I M p) := by
    intro x; exact ⟨Manifold.hadamardLog I p x, Manifold.riemannianExp_hadamardLog I p x⟩
  refine ⟨hf_smooth, fun x ↦ ?_, fun x a b ↦ ?_⟩
  · have hinv_log : (mfderiv I 𝓘(ℝ, TangentSpace I p)
        (Manifold.hadamardLog I p) x).IsInvertible := by
      have heq_f : Manifold.hadamardLog I p = TauCeti.Manifold.riemannianLog I M p Set.univ :=
        funext fun y ↦ Manifold.hadamardLog_eq_riemannianLog I p y
      rw [heq_f]
      exact hNormM.isInvertible_mfderiv_riemannianLog (hexp_img.symm ▸ Set.mem_univ x)
    have hinv_L : (L.toContinuousLinearEquiv.toContinuousLinearMap).IsInvertible :=
      ⟨L.toContinuousLinearEquiv, rfl⟩
    have hinv_expN :=
      (hNormN.isLocalDiffeomorphOn ⟨L (Manifold.hadamardLog I p x), Set.mem_univ _⟩
        ).isInvertible_mfderiv (by simp)
    exact (congrArg ContinuousLinearMap.IsInvertible (hmf_eq x)).mpr
      (hinv_expN.comp (hinv_L.comp hinv_log))
  · obtain ⟨v, rfl⟩ := hexp_surj x
    have hlog_eq_f :
        Manifold.hadamardLog I p = TauCeti.Manifold.riemannianLog I M p Set.univ :=
      funext fun y ↦ Manifold.hadamardLog_eq_riemannianLog I p y
    set u : TangentSpace I p :=
      mfderiv I 𝓘(ℝ, TangentSpace I p) (TauCeti.Manifold.riemannianLog I M p Set.univ)
        (TauCeti.Manifold.riemannianExp I M p v) a
    set w : TangentSpace I p :=
      mfderiv I 𝓘(ℝ, TangentSpace I p) (TauCeti.Manifold.riemannianLog I M p Set.univ)
        (TauCeti.Manifold.riemannianExp I M p v) b
    have ha_eq : mfderiv 𝓘(ℝ, TangentSpace I p) I (TauCeti.Manifold.riemannianExp I M p) v u = a :=
      DFunLike.congr_fun
        (hNormM.mfderiv_riemannianExp_comp_mfderiv_riemannianLog (Set.mem_univ v)) a
    have hb_eq : mfderiv 𝓘(ℝ, TangentSpace I p) I (TauCeti.Manifold.riemannianExp I M p) v w = b :=
      DFunLike.congr_fun
        (hNormM.mfderiv_riemannianExp_comp_mfderiv_riemannianLog (Set.mem_univ v)) b
    have hfc : f ∘ TauCeti.Manifold.riemannianExp I M p =
        TauCeti.Manifold.riemannianExp J N q ∘ L := by
      ext y; simp [f]
    have hmf_fexp (z : TangentSpace I p) :
        mfderiv I J f (TauCeti.Manifold.riemannianExp I M p v)
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (TauCeti.Manifold.riemannianExp I M p) v z) =
        mfderiv 𝓘(ℝ, TangentSpace J q) J (TauCeti.Manifold.riemannianExp J N q) (L v) (L z) := by
      have h1 := mfderiv_comp_apply v
        (hf_smooth.mdifferentiableAt (by simp) (x := TauCeti.Manifold.riemannianExp I M p v))
        (hmd_expM v) z
      have h2 := mfderiv_comp_apply v (hmd_expN (L v)) (hmd_L v) z
      have hL_mf : mfderiv 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace J q)
          (L : TangentSpace I p → TangentSpace J q) v =
          L.toContinuousLinearEquiv.toContinuousLinearMap :=
        (hL_hasMF v).mfderiv
      have h3 : mfderiv 𝓘(ℝ, TangentSpace I p) J (f ∘ TauCeti.Manifold.riemannianExp I M p) v z =
          mfderiv 𝓘(ℝ, TangentSpace I p) J (TauCeti.Manifold.riemannianExp J N q ∘ L) v z :=
        congrFun (congrArg (fun g ↦ mfderiv 𝓘(ℝ, TangentSpace I p) J g v) hfc) z
      exact h1.symm.trans (h3.trans (h2.trans (congrArg _ (DFunLike.congr_fun hL_mf z))))
    have hfa : mfderiv I J f (TauCeti.Manifold.riemannianExp I M p v) a =
        mfderiv 𝓘(ℝ, TangentSpace J q) J (TauCeti.Manifold.riemannianExp J N q) (L v) (L u) :=
      (congrArg _ ha_eq.symm).trans (hmf_fexp u)
    have hfb : mfderiv I J f (TauCeti.Manifold.riemannianExp I M p v) b =
        mfderiv 𝓘(ℝ, TangentSpace J q) J (TauCeti.Manifold.riemannianExp J N q) (L v) (L w) :=
      (congrArg _ hb_eq.symm).trans (hmf_fexp w)
    have hinnerN := TauCeti.Manifold.inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt
      (I := J) (M := N) (p := q) (v := L v) (κ := κ)
      (expDomain_eq_univ_of_complete (I := J) q ▸ Set.mem_univ (L v))
      (fun _ _ ↦ hKN.hasSectionalCurvatureAt _) (L u) (L w)
    have hinnerM := TauCeti.Manifold.inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt
      (I := I) (M := M) (p := p) (v := v) (κ := κ)
      (expDomain_eq_univ_of_complete (I := I) p ▸ Set.mem_univ v)
      (fun _ _ ↦ hKM.hasSectionalCurvatureAt _) u w
    have hproj (z : TangentSpace I p) :
        (ℝ ∙ L v).starProjection (L z) = L ((ℝ ∙ v).starProjection z) := by
      simp only [Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id, id_eq,
        LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.norm_map, map_smul]
    have hpt : f (TauCeti.Manifold.riemannianExp I M p v) =
        TauCeti.Manifold.riemannianExp J N q (L v) := by
      simp [f]
    have hinner_congr : ∀ {y₁ y₂ : N} (hy : y₁ = y₂)
        {ξ₁ : TangentSpace J y₁} {ξ₂ : TangentSpace J y₂}
        {η₁ : TangentSpace J y₁} {η₂ : TangentSpace J y₂},
        HEq ξ₁ ξ₂ → HEq η₁ η₂ → ⟪ξ₁, η₁⟫_ℝ = ⟪ξ₂, η₂⟫_ℝ := by
      rintro y₁ y₂ rfl ξ₁ ξ₂ η₁ η₂ hξ hη
      rw [eq_of_heq hξ, eq_of_heq hη]
    refine (hinner_congr hpt (heq_of_eq hfa) (heq_of_eq hfb)).trans ?_
    rw [hinnerN, ← ha_eq, ← hb_eq, hinnerM, hproj u, hproj w, ← map_sub, ← map_sub,
      L.inner_map_map, L.inner_map_map, L.norm_map]

/-- **Global classification of complete simply connected space forms of nonpositive curvature**:
any two complete, simply connected, smooth boundaryless Riemannian manifolds `(M, I)` and `(N, J)`
of the same constant sectional curvature `κ ≤ 0`, given `p : M`, `q : N`, and a linear isometry
`L : T_p M ≃ₗᵢ T_q N`, admit a global smooth Riemannian isometry `Φ : M → N` given by
`Φ x = exp_q (L (riemannianLog I M p Set.univ x))` satisfying `Φ p = q` and `dΦ_p = L`. -/
def riemannianIsometryOfHasConstantSectionalCurvature
    {κ : ℝ} (hκ : κ ≤ 0)
    (hKM : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) κ)
    (hKN : (leviCivitaConnection J N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection J) κ)
    (p : M) (q : N) (L : TangentSpace I p ≃ₗᵢ[ℝ] TangentSpace J q) :
    TauCeti.RiemannianIsometry I J M N :=
  (isLocalRiemannianIsometry_spaceFormMap hκ hKM hKN p q L).toRiemannianIsometry

/-- Explicit formula for `riemannianIsometryOfHasConstantSectionalCurvature`. -/
@[simp]
theorem riemannianIsometryOfHasConstantSectionalCurvature_apply
    {κ : ℝ} (hκ : κ ≤ 0)
    (hKM : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) κ)
    (hKN : (leviCivitaConnection J N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection J) κ)
    (p : M) (q : N) (L : TangentSpace I p ≃ₗᵢ[ℝ] TangentSpace J q) (x : M) :
    riemannianIsometryOfHasConstantSectionalCurvature hκ hKM hKN p q L x =
      TauCeti.Manifold.riemannianExp J N q
        (L (TauCeti.Manifold.riemannianLog I M p Set.univ x)) := by
  exact TauCeti.IsLocalRiemannianIsometry.coe_toRiemannianIsometry _ x

/-- The space-form isometry sends the chosen base point `p` to `q`. -/
theorem riemannianIsometryOfHasConstantSectionalCurvature_base
    {κ : ℝ} (hκ : κ ≤ 0)
    (hKM : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) κ)
    (hKN : (leviCivitaConnection J N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection J) κ)
    (p : M) (q : N) (L : TangentSpace I p ≃ₗᵢ[ℝ] TangentSpace J q) :
    riemannianIsometryOfHasConstantSectionalCurvature hκ hKM hKN p q L p = q := by
  let _ : Manifold.IsHadamardManifold I M :=
    (Manifold.isHadamardManifold_iff_sectionalCurvature_nonpos I).2
      (sectionalCurvature_nonpos_of_hasConstant hκ hKM)
  simp [← Manifold.hadamardLog_eq_riemannianLog, Manifold.hadamardLog_self,
    TauCeti.Manifold.riemannianExp_zero]

/-- The differential of the space-form isometry at the base point `p` is `L`. -/
theorem riemannianIsometryOfHasConstantSectionalCurvature_mfderiv_base
    {κ : ℝ} (hκ : κ ≤ 0)
    (hKM : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) κ)
    (hKN : (leviCivitaConnection J N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection J) κ)
    (p : M) (q : N) (L : TangentSpace I p ≃ₗᵢ[ℝ] TangentSpace J q) :
    mfderiv I J (riemannianIsometryOfHasConstantSectionalCurvature hκ hKM hKN p q L) p =
      L.toContinuousLinearMap := by
  let Φ := riemannianIsometryOfHasConstantSectionalCurvature hκ hKM hKN p q L
  let _ : Manifold.IsHadamardManifold I M :=
    (Manifold.isHadamardManifold_iff_sectionalCurvature_nonpos I).2
      (sectionalCurvature_nonpos_of_hasConstant hκ hKM)
  have hcomp : (Φ : M → N) ∘ TauCeti.Manifold.riemannianExp I M p =
      TauCeti.Manifold.riemannianExp J N q ∘ L := by
    ext v
    simp [Φ, ← Manifold.hadamardLog_eq_riemannianLog, Manifold.hadamardLog_riemannianExp]
  ext v
  have h1 := mfderiv_comp_apply (0 : TangentSpace I p)
    (Φ.mdifferentiableAt (x := TauCeti.Manifold.riemannianExp I M p 0))
    ((contMDiff_riemannianExp_of_complete p 0).mdifferentiableAt (by simp)) v
  rw [TauCeti.Manifold.riemannianExp_zero] at h1
  have h1' : mfderiv 𝓘(ℝ, TangentSpace I p) J
      ((Φ : M → N) ∘ TauCeti.Manifold.riemannianExp I M p) 0 v = mfderiv I J Φ p v :=
    h1.trans (congrArg (mfderiv I J Φ p) (TauCeti.Manifold.mfderiv_riemannianExp_apply_zero p v))
  have hL_smooth : ContMDiff 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace J q) ∞
      (L : TangentSpace I p → TangentSpace J q) :=
    L.toContinuousLinearEquiv.contDiff.contMDiff
  have hL_mf : mfderiv 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace J q)
      (L : TangentSpace I p → TangentSpace J q) 0 =
      L.toContinuousLinearEquiv.toContinuousLinearMap :=
    L.toContinuousLinearEquiv.toContinuousLinearMap.hasMFDerivAt.mfderiv
  have h2 := mfderiv_comp_apply (0 : TangentSpace I p)
    ((contMDiff_riemannianExp_of_complete q (L 0)).mdifferentiableAt (by simp))
    (hL_smooth.mdifferentiableAt (by simp)) v
  rw [map_zero] at h2
  have h2' : mfderiv 𝓘(ℝ, TangentSpace I p) J (TauCeti.Manifold.riemannianExp J N q ∘ L) 0 v =
      L v :=
    h2.trans ((congrArg (mfderiv 𝓘(ℝ, TangentSpace J q) J (TauCeti.Manifold.riemannianExp J N q) 0)
      (DFunLike.congr_fun hL_mf v)).trans
      (TauCeti.Manifold.mfderiv_riemannianExp_apply_zero q (L v)))
  have h3 : mfderiv 𝓘(ℝ, TangentSpace I p) J
      ((Φ : M → N) ∘ TauCeti.Manifold.riemannianExp I M p) 0 v =
      mfderiv 𝓘(ℝ, TangentSpace I p) J (TauCeti.Manifold.riemannianExp J N q ∘ L) 0 v :=
    congrFun (congrArg (fun g ↦ mfderiv 𝓘(ℝ, TangentSpace I p) J g 0) hcomp) v
  exact (h1'.symm.trans (h3.trans h2'))

end SpaceFormClassification

/-! ### 4. Hyperbolic simple connectedness and space-form realization -/

section SpaceFormRealization

/-- Every finite-dimensional hyperbolic upper half-space `TauCeti.UpperHalfSpace E` is simply
connected, via the global exponential diffeomorphism `TauCeti.upperHalfSpaceExpDiffeomorph`. -/
theorem simplyConnectedSpace_upperHalfSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    SimplyConnectedSpace (TauCeti.UpperHalfSpace E) :=
  (TauCeti.upperHalfSpaceExpDiffeomorph
    (TauCeti.upperHalfSpaceOrigin E)).toHomeomorph.toHomotopyEquiv.symm.simplyConnectedSpace

/-- **Flat Cartan–Hadamard realization**: every complete, simply connected, smooth boundaryless
`m`-dimensional Riemannian manifold of constant sectional curvature `0` is globally isometric to
`EuclideanSpace ℝ (Fin m)`, sending any chosen base point `p` to `0`. -/
theorem exists_riemannianIsometry_euclidean_of_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M] [SimplyConnectedSpace M]
    {m : ℕ} (hdim : Module.finrank ℝ E = m)
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) 0)
    (p : M) :
    ∃ Φ : TauCeti.RiemannianIsometry I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) M
        (EuclideanSpace ℝ (Fin m)),
      Φ p = 0 := by
  have hfinM : Module.finrank ℝ (TangentSpace I p) = m := by
    rw [TauCeti.finrank_tangentSpace, hdim]
  have hfinE : Module.finrank ℝ
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (0 : EuclideanSpace ℝ (Fin m))) = m := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
  let L : TangentSpace I p ≃ₗᵢ[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (0 : EuclideanSpace ℝ (Fin m)) :=
    ((stdOrthonormalBasis ℝ (TangentSpace I p)).reindex (finCongr hfinM)).repr.trans
      ((stdOrthonormalBasis ℝ
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
          (0 : EuclideanSpace ℝ (Fin m)))).reindex (finCongr hfinE)).repr.symm
  have hKE : (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin m))).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) 0 :=
    CovariantDerivative.hasConstantSectionalCurvature_zero_of_curvatureTensor_eq_zero _ _
      TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space
  exact ⟨riemannianIsometryOfHasConstantSectionalCurvature le_rfl hK hKE p 0 L,
    riemannianIsometryOfHasConstantSectionalCurvature_base le_rfl hK hKE p 0 L⟩

/-- **Hyperbolic Cartan–Hadamard realization**: every complete, simply connected, smooth
boundaryless `(d + 1)`-dimensional Riemannian manifold of constant sectional curvature `κ < 0` is
globally isometric to the rescaled hyperbolic upper half-space model
`WithMetric (hyperbolicModelMetric d hκ)`, sending any chosen base point `p` to the rescaled
origin. -/
theorem exists_riemannianIsometry_hyperbolicModel_of_neg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M] [SimplyConnectedSpace M]
    {d : ℕ} (hdim : Module.finrank ℝ E = d + 1)
    {κ : ℝ} (hκ : κ < 0)
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) κ)
    (p : M) :
    ∃ Φ : TauCeti.RiemannianIsometry I 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) M
        (TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hκ)),
      Φ p = TauCeti.WithMetric.toWithMetric _
        (TauCeti.upperHalfSpaceOrigin (EuclideanSpace ℝ (Fin d))) := by
  let gH := TauCeti.hyperbolicModelMetric d hκ
  let F := WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)
  let N := TauCeti.WithMetric gH
  have _ : T3Space N := (TauCeti.WithMetric.homeomorph gH).isEmbedding.t3Space
  have _ : PreconnectedSpace N :=
    DenseRange.preconnectedSpace (TauCeti.WithMetric.homeomorph gH).symm.surjective.denseRange
      (TauCeti.WithMetric.homeomorph gH).symm.continuous
  have _ : SimplyConnectedSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin d))) :=
    simplyConnectedSpace_upperHalfSpace
  have _ : SimplyConnectedSpace N :=
    (TauCeti.WithMetric.homeomorph gH).toHomotopyEquiv.simplyConnectedSpace
  let _ : MetricSpace N := TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, F) N
  let _ : RiemannianBundle (fun x : TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin d)) ↦
      TangentSpace 𝓘(ℝ, F) x) := ⟨gH.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F
      (fun x : TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin d)) ↦
        TangentSpace 𝓘(ℝ, F) x) := Bundle.instIsContMDiffRiemannianBundle gH
  let _ : IsContinuousRiemannianBundle F
      (fun x : TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin d)) ↦
        TangentSpace 𝓘(ℝ, F) x) :=
    Bundle.instIsContinuousRiemannianBundle gH.toContinuousRiemannianMetric
  let Ψ : TauCeti.RiemannianIsometry 𝓘(ℝ, F) 𝓘(ℝ, F) N
      (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin d))) :=
    { toDiffeomorph := TauCeti.WithMetric.diffeomorph gH ∞
      inner_mfderiv' := fun x v w ↦ by
        rw [show ⇑(TauCeti.WithMetric.diffeomorph gH ∞) = TauCeti.WithMetric.ofWithMetric from
          TauCeti.WithMetric.coe_diffeomorph ∞, TauCeti.WithMetric.inner_def]
        rfl }
  have _ : CompleteSpace N := by
    let _ : MetricSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin d))) :=
      TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, F)
        (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin d)))
    exact (IsometryClass.toIsometryEquiv Ψ).completeSpace_iff.2
      (TauCeti.completeSpace_hyperbolicModel d hκ)
  have hKN : (leviCivitaConnection 𝓘(ℝ, F) N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, F)) κ :=
    (Ψ.hasConstantSectionalCurvature_iff κ).1
      (TauCeti.hasConstantSectionalCurvature_hyperbolicModel d hκ)
  let q : N := TauCeti.WithMetric.toWithMetric gH
    (TauCeti.upperHalfSpaceOrigin (EuclideanSpace ℝ (Fin d)))
  have hfinM : Module.finrank ℝ (TangentSpace I p) = d + 1 := by
    rw [TauCeti.finrank_tangentSpace, hdim]
  have hdimF : Module.finrank ℝ F = d + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d) × ℝ)).finrank_eq,
      Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  have hfinN : Module.finrank ℝ (TangentSpace 𝓘(ℝ, F) q) = d + 1 := by
    rw [TauCeti.finrank_tangentSpace, hdimF]
  let L : TangentSpace I p ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, F) q :=
    ((stdOrthonormalBasis ℝ (TangentSpace I p)).reindex (finCongr hfinM)).repr.trans
      ((stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, F) q)).reindex (finCongr hfinN)).repr.symm
  exact ⟨riemannianIsometryOfHasConstantSectionalCurvature hκ.le hK hKN p q L,
    riemannianIsometryOfHasConstantSectionalCurvature_base hκ.le hK hKN p q L⟩

end SpaceFormRealization

/-! ### 4. Concrete witnesses -/

section Witnesses

/-- **Concrete Euclidean plane witness**: on `EuclideanSpace ℝ (Fin 2)` based at `e₀`, the
Cartan–Hadamard exponential diffeomorphism is translation `v ↦ e₀ + v` and reflection across `e₀`
yields a nontrivial self-isometry `Φ x = e₀ - x` with `Φ e₀ = 0`. -/
theorem euclideanPlane_cartanHadamard_witness :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let p : E2 := EuclideanSpace.single 0 1
    (∀ v : TangentSpace 𝓘(ℝ, E2) p,
      Manifold.hadamardExpDiffeomorph 𝓘(ℝ, E2) p v = p + NormedSpace.fromTangentSpace p v) ∧
    (∃ Φ : TauCeti.RiemannianIsometry 𝓘(ℝ, E2) 𝓘(ℝ, E2) E2 E2,
      Φ p = 0 ∧ ∀ x : E2, Φ x = p - x) := by
  intro E2 p
  let _ : Manifold.IsHadamardManifold 𝓘(ℝ, E2) E2 := inferInstance
  refine ⟨fun v ↦ ?_, ?_⟩
  · have hcoe := Manifold.coe_hadamardExpDiffeomorph 𝓘(ℝ, E2) p v
    rw [hcoe, TauCeti.Manifold.riemannianExp_model_space]
  · have hKE : (leviCivitaConnection 𝓘(ℝ, E2) E2).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E2)) 0 :=
      CovariantDerivative.hasConstantSectionalCurvature_zero_of_curvatureTensor_eq_zero _ _
        TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space
    let L : TangentSpace 𝓘(ℝ, E2) p ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E2) (0 : E2) :=
      { toFun := fun v ↦ (NormedSpace.fromTangentSpace (0 : E2)).symm
          (-(NormedSpace.fromTangentSpace p v))
        invFun := fun w ↦ (NormedSpace.fromTangentSpace p).symm
          (-(NormedSpace.fromTangentSpace (0 : E2) w))
        left_inv := fun v ↦ by simp
        right_inv := fun w ↦ by simp
        map_add' := fun u v ↦ by
          simp only [map_add, neg_add_rev]
          exact add_comm _ _
        map_smul' := fun c v ↦ by simp [smul_neg]
        norm_map' := fun v ↦ by
          rw [norm_tangentSpace_vectorSpace (x := (0 : E2)),
            norm_tangentSpace_vectorSpace (x := p) (v := v)]
          simp [norm_neg] }
    refine ⟨riemannianIsometryOfHasConstantSectionalCurvature le_rfl hKE hKE p 0 L,
      riemannianIsometryOfHasConstantSectionalCurvature_base le_rfl hKE hKE p 0 L, fun x ↦ ?_⟩
    rw [riemannianIsometryOfHasConstantSectionalCurvature_apply,
      TauCeti.Manifold.riemannianExp_model_space, zero_add]
    let v : TangentSpace 𝓘(ℝ, E2) p := (NormedSpace.fromTangentSpace p).symm (x - p)
    have hlog : TauCeti.Manifold.riemannianLog 𝓘(ℝ, E2) E2 p Set.univ x = v := by
      have hexp : TauCeti.Manifold.riemannianExp 𝓘(ℝ, E2) E2 p v = x := by
        rw [TauCeti.Manifold.riemannianExp_model_space]
        exact add_sub_cancel p x
      rw [← Manifold.hadamardLog_eq_riemannianLog, ← hexp, Manifold.hadamardLog_riemannianExp]
    rw [hlog]
    simp [L, v, neg_sub]

/-- **Concrete hyperbolic plane witness**: on `UpperHalfSpace (EuclideanSpace ℝ (Fin 1))`
equipped with its Riemannian distance, the global exponential map at the origin is a smooth
diffeomorphism, the hyperbolic plane is a geodesic metric space, and antipodal tangent reflection
gives a nontrivial self-isometry fixing the origin. -/
theorem hyperbolicPlane_cartanHadamard_witness :
    let E := EuclideanSpace ℝ (Fin 1)
    let P := WithLp 2 (E × ℝ)
    let H2 := TauCeti.UpperHalfSpace E
    let _ : MetricSpace H2 := TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, P) H2
    let _ : CompleteSpace H2 := TauCeti.UpperHalfSpace.completeSpace_of_riemannianMetric
    let _ : SimplyConnectedSpace H2 := simplyConnectedSpace_upperHalfSpace
    let p₀ := TauCeti.upperHalfSpaceOrigin E
    TauCeti.IsGeodesicSpace H2 ∧
    (∃ (d : Diffeomorph 𝓘(ℝ, TangentSpace 𝓘(ℝ, P) p₀) 𝓘(ℝ, P) (TangentSpace 𝓘(ℝ, P) p₀) H2 ∞),
      ⇑d = TauCeti.Manifold.riemannianExp 𝓘(ℝ, P) H2 p₀) ∧
    (∃ Φ : TauCeti.RiemannianIsometry 𝓘(ℝ, P) 𝓘(ℝ, P) H2 H2,
      Φ p₀ = p₀ ∧ mfderiv 𝓘(ℝ, P) 𝓘(ℝ, P) Φ p₀ = -ContinuousLinearMap.id ℝ _) := by
  intro E P H2 _ _ _ p₀
  let _ : Manifold.IsHadamardManifold 𝓘(ℝ, P) H2 := Manifold.isHadamardManifold_upperHalfSpace
  have hκ : (-1 : ℝ) ≤ 0 := by norm_num
  let L : TangentSpace 𝓘(ℝ, P) p₀ ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, P) p₀ :=
    LinearIsometryEquiv.neg ℝ (E := TangentSpace 𝓘(ℝ, P) p₀)
  refine ⟨(Manifold.isCATZeroSpace_of_isHadamardManifold 𝓘(ℝ, P) H2).toIsGeodesicSpace,
    ⟨Manifold.hadamardExpDiffeomorph 𝓘(ℝ, P) p₀,
      funext (Manifold.coe_hadamardExpDiffeomorph 𝓘(ℝ, P) p₀)⟩,
    ⟨riemannianIsometryOfHasConstantSectionalCurvature hκ
        TauCeti.UpperHalfSpace.hasConstantSectionalCurvature
        TauCeti.UpperHalfSpace.hasConstantSectionalCurvature p₀ p₀ L,
      riemannianIsometryOfHasConstantSectionalCurvature_base hκ
        TauCeti.UpperHalfSpace.hasConstantSectionalCurvature
        TauCeti.UpperHalfSpace.hasConstantSectionalCurvature p₀ p₀ L, ?_⟩⟩
  rw [riemannianIsometryOfHasConstantSectionalCurvature_mfderiv_base]
  ext v
  simp [L]

end Witnesses

end Geometry.Riemannian

end
