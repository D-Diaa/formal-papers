/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.BoxCover
public import PaperLib.Geometry.IndexTheory.CartanLocalization
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
public import TauCeti.Geometry.Manifold.Orientation.OpenSubset
public import TauCeti.Geometry.Manifold.Orientation.Sign
import TauCeti.Geometry.Manifold.Degree.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Orientation.Preserving

/-!
# Local Fixed-Point Degree Integral on Open Subsets of Euclidean Space

For open subsets `V ≤ U` of `EuclideanSpace ℝ (Fin N)` such that `closure V` is compact and every
closed ball of radius `ε₀ > 0` around a point of `closure V` lies inside `U`, and a smooth map
`F : U → V` whose induced self-map `F̃ : U → U` has only nondegenerate fixed points, we consider the
displacement map `g : U → ℝ^N`, `g u = u - F u`.

Because `g ⁻¹' closedBall 0 (ε₀ / 2)` is contained in a compact subset `K ⊆ U`, the fixed-point set
`Fix(F̃) = g ⁻¹' {0}` is finite, `0` is a regular value of `g`, and the stack-of-records argument
yields a radius `ε ∈ (0, ε₀)` such that for every integrable top form `φ` on `ℝ^N` supported in
`ball 0 ε`,
$$\int_U g^*\varphi = \Bigl(\sum_{x \in \mathrm{Fix}(\tilde F)}
  \mathrm{localLefschetzSign}(\tilde F, x)\Bigr) \int_{\mathbb{R}^N} \varphi.$$

## Main declarations

* `TauCeti.isCompact_closure_openBox`, `TauCeti.isCompact_closure_listBoxUnion`: closures of finite
  box unions in `ℝ^N` are compact.
* `TauCeti.finite_fixedPoints_boxSelfMap`: finiteness of the fixed-point set of `F̃ : U → U`.
* `TauCeti.orientationSign_boxDisplacement_eq_localLefschetzSign`: the orientation sign of
  `u ↦ u - F u` at a fixed point equals `localLefschetzSign`.
* `TauCeti.exists_ball_integralTopForm_mpullback_boxDisplacement`: local degree integral formula.
-/

public section

noncomputable section

open Set Filter TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti

/-! ### 1. Compactness of Closures of Finite Box Unions -/

/-- The closure of an axis-aligned open box in `ℝ^N` is compact. -/
theorem isCompact_closure_openBox {N : ℕ} (B : OpenBox N) :
    IsCompact (closure (B.toOpens : Set (EuclideanSpace ℝ (Fin N)))) := by
  let e := EuclideanSpace.equiv (Fin N) ℝ
  let K : Set (EuclideanSpace ℝ (Fin N)) :=
    e.symm '' (Set.univ.pi fun i : Fin N ↦ Set.Icc (B.lower i) (B.upper i))
  have hK : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.symm.continuous
  have hsub : (B.toOpens : Set (EuclideanSpace ℝ (Fin N))) ⊆ K := by
    intro x hx
    refine ⟨e x, fun i _ ↦ ?_, e.symm_apply_apply x⟩
    have hxi := (B.mem_toOpens x).mp hx i
    exact ⟨hxi.1.le, hxi.2.le⟩
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)

/-- The closure of any finite union of open boxes in `ℝ^N` is compact. -/
theorem isCompact_closure_listBoxUnion {N : ℕ} (L : List (OpenBox N)) :
    IsCompact (closure (listBoxUnion L : Set (EuclideanSpace ℝ (Fin N)))) := by
  induction L with
  | nil =>
    rw [listBoxUnion_nil, Opens.coe_bot, closure_empty]
    exact isCompact_empty
  | cons B L ih =>
    rw [listBoxUnion_cons, Opens.coe_sup, closure_union]
    exact (isCompact_closure_openBox B).union ih

/-! ### 2. Displacement Derivative and Local Lefschetz Sign -/

section DisplacementSign

variable {N : ℕ} {U V : Opens (EuclideanSpace ℝ (Fin N))} (hVU : V ≤ U)
  (F : U → V)

/-- The self-map `U → U` induced by `F : U → V` when `V ≤ U`. -/
def boxSelfMap : U → U := fun u ↦ ⟨(F u).1, hVU (F u).2⟩

theorem boxSelfMap_apply (u : U) : boxSelfMap hVU F u = Opens.inclusion hVU (F u) := by rfl

/-- The displacement map `u ↦ u - F u` from `U` into `ℝ^N`. -/
def boxDisplacement : U → EuclideanSpace ℝ (Fin N) := fun u ↦ u.1 - (F u).1

theorem boxDisplacement_apply (u : U) : boxDisplacement F u = u.1 - (F u).1 := by rfl

/-- Smoothness of the induced self-map `boxSelfMap hVU F : U → U`. -/
theorem contMDiff_boxSelfMap (hF : ContMDiff (𝓡 N) (𝓡 N) ∞ F) :
    ContMDiff (𝓡 N) (𝓡 N) ∞ (boxSelfMap hVU F) :=
  (contMDiff_inclusion hVU).comp hF

/-- Smoothness of the displacement map `boxDisplacement F : U → ℝ^N`. -/
theorem contMDiff_boxDisplacement (hF : ContMDiff (𝓡 N) (𝓡 N) ∞ F) :
    ContMDiff (𝓡 N) (𝓡 N) ∞ (boxDisplacement F) := by
  let subCLM : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) →L[ℝ]
      EuclideanSpace ℝ (Fin N) :=
    ContinuousLinearMap.fst ℝ _ _ - ContinuousLinearMap.snd ℝ _ _
  have hpair : ContMDiff (𝓡 N) 𝓘(ℝ, EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) ∞
      (fun u : U ↦ (u.1, (F u).1)) :=
    contMDiff_subtype_val.prodMk_space (contMDiff_subtype_val.comp hF)
  exact subCLM.contMDiff.comp hpair

/-- Zeros of `boxDisplacement F` coincide with fixed points of `boxSelfMap hVU F`. -/
theorem boxDisplacement_eq_zero_iff (u : U) :
    boxDisplacement F u = 0 ↔ boxSelfMap hVU F u = u := by
  simp only [boxDisplacement, boxSelfMap, sub_eq_zero, Subtype.ext_iff, eq_comm]

/-- The manifold derivative of `u ↦ u - F u` at `u` is `v ↦ v - dF̃_u v`. -/
theorem mfderiv_boxDisplacement_apply (hF : ContMDiff (𝓡 N) (𝓡 N) ∞ F)
    (u : U) (v : TangentSpace (𝓡 N) u) :
    (id : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
        (mfderiv (𝓡 N) (𝓡 N) (boxDisplacement F) u v) =
      (id : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) v -
        (id : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
          (mfderiv (𝓡 N) (𝓡 N) (boxSelfMap hVU F) u v) := by
  let EN := EuclideanSpace ℝ (Fin N)
  let subCLM : EN × EN →L[ℝ] EN :=
    ContinuousLinearMap.fst ℝ EN EN - ContinuousLinearMap.snd ℝ EN EN
  have h1 : HasMFDerivAt (𝓡 N) (𝓡 N) (Subtype.val : U → EN) u
      (mfderiv (𝓡 N) (𝓡 N) (Subtype.val : U → EN) u) :=
    (contMDiff_subtype_val (n := ∞) |>.mdifferentiableAt (by simp)).hasMFDerivAt
  have hFtilde : ContMDiff (𝓡 N) (𝓡 N) ∞ (boxSelfMap hVU F) :=
    contMDiff_boxSelfMap hVU F hF
  have h2 : HasMFDerivAt (𝓡 N) (𝓡 N) ((Subtype.val : U → EN) ∘ boxSelfMap hVU F) u
      (mfderiv (𝓡 N) (𝓡 N) ((Subtype.val : U → EN) ∘ boxSelfMap hVU F) u) :=
    ((contMDiff_subtype_val.comp hFtilde).mdifferentiableAt (by simp)).hasMFDerivAt
  have hpair : HasMFDerivAt (𝓡 N) ((𝓡 N).prod (𝓡 N))
      (fun w : U ↦ (w.1, (boxSelfMap hVU F w).1)) u
      ((mfderiv (𝓡 N) (𝓡 N) (Subtype.val : U → EN) u).prod
        (mfderiv (𝓡 N) (𝓡 N) ((Subtype.val : U → EN) ∘ boxSelfMap hVU F) u)) :=
    h1.prodMk h2
  have hsub : HasMFDerivAt ((𝓡 N).prod (𝓡 N)) (𝓡 N) subCLM
      (u.1, (boxSelfMap hVU F u).1) subCLM :=
    (subCLM.hasFDerivAt (x := (u.1, (boxSelfMap hVU F u).1))).hasMFDerivAt
  have hcomp := hsub.comp u hpair
  have hEq : (subCLM ∘ fun w : U ↦ (w.1, (boxSelfMap hVU F w).1)) = boxDisplacement F := by
    funext w; rfl
  rw [hEq] at hcomp
  rw [hcomp.mfderiv]
  change (id : EN → EN) ((mfderiv (𝓡 N) (𝓡 N) (Subtype.val : U → EN) u) v) -
      (id : EN → EN)
        ((mfderiv (𝓡 N) (𝓡 N) ((Subtype.val : U → EN) ∘ boxSelfMap hVU F) u) v) = _
  rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply,
    TauCeti.Manifold.mfderiv_subtype_val_comp_apply]

/-- At a fixed point `x` of `F̃`, the linear map underlying `d(boxDisplacement)_x` equals
`id - fixedPointDerivative F̃ x`. -/
theorem mfderiv_boxDisplacement_eq_id_sub (hF : ContMDiff (𝓡 N) (𝓡 N) ∞ F)
    (x : {u : U // boxSelfMap hVU F u = u}) :
    (mfderiv (𝓡 N) (𝓡 N) (boxDisplacement F) x.1).toLinearMap =
      LinearMap.id - fixedPointDerivative (𝓡 N) (boxSelfMap hVU F) x := by
  ext v
  change (id : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (mfderiv (𝓡 N) (𝓡 N) (boxDisplacement F) x.1 v) =
    (id : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) v -
      (id : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
        (fixedPointDerivative (𝓡 N) (boxSelfMap hVU F) x v)
  rw [mfderiv_boxDisplacement_apply hVU F hF x.1 v, fixedPointDerivative_apply]

/-- At a fixed point `x` of `F̃`, the orientation sign of `u ↦ u - F u` with respect to the standard
Euclidean orientation equals `localLefschetzSign F̃ x`. -/
theorem orientationSign_boxDisplacement_eq_localLefschetzSign
    (hF : ContMDiff (𝓡 N) (𝓡 N) ∞ F)
    (x : {u : U // boxSelfMap hVU F u = u}) :
    Manifold.Orientation.orientationSign ((euclideanOrientation N).restrict U)
        (euclideanOrientation N) (boxDisplacement F) x.1 =
      localLefschetzSign (𝓡 N) (boxSelfMap hVU F) x := by
  let EN := EuclideanSpace ℝ (Fin N)
  let oN := euclideanOrientation N
  let oU := oN.restrict U
  let g := boxDisplacement F
  let L : EN →L[ℝ] EN := mfderiv (𝓡 N) (𝓡 N) g x.1
  have hdet_eq : LinearMap.det (L : EN →ₗ[ℝ] EN) =
      localLefschetzDet (𝓡 N) (boxSelfMap hVU F) x := by
    rw [localLefschetzDet_def]
    exact congrArg LinearMap.det (mfderiv_boxDisplacement_eq_id_sub hVU F hF x)
  have horient_eq :
      (oU.orientationAt x.1 : _root_.Orientation ℝ EN (Fin N)) = oN.orientationAt (g x.1) := by
    have hpres : Manifold.Orientation.IsOrientationPreservingAt oU oN Subtype.val x.1 :=
      oN.isOrientationPreservingAt_restrict U x.1
    have hmap := (Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq oU oN
      Subtype.val x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 N) x.1)
      (TauCeti.Manifold.mfderiv_subtype_val x.1).symm).mp hpres
    have hid : (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 N) x.1).toLinearEquiv =
        LinearEquiv.refl ℝ EN := by
      ext v
      exact TauCeti.Manifold.tangentSpaceOpenEquiv_apply x.1 v
    have hmap' : (oU.orientationAt x.1 : _root_.Orientation ℝ EN (Fin N)) =
        oN.orientationAt x.1.1 := by
      have h1 : _root_.Orientation.map (Fin N)
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 N) x.1).toLinearEquiv
          (oU.orientationAt x.1) =
          _root_.Orientation.map (Fin N) (LinearEquiv.refl ℝ EN)
            (oU.orientationAt x.1 : _root_.Orientation ℝ EN (Fin N)) :=
        congrArg (fun f ↦ _root_.Orientation.map (Fin N) f _) hid
      rw [h1, _root_.Orientation.map_refl] at hmap
      exact hmap
    exact hmap'.trans (Manifold.Orientation.orientationAt_eq_orientationAt oN x.1.1 (g x.1))
  rcases lt_trichotomy (localLefschetzDet (𝓡 N) (boxSelfMap hVU F) x) 0 with
    hneg | hzero | hpos
  · have hLneg : LinearMap.det (L : EN →ₗ[ℝ] EN) < 0 := hdet_eq.symm ▸ hneg
    let D : EN ≃L[ℝ] EN := L.toContinuousLinearEquivOfDetNeZero hLneg.ne
    have hDcoe : (D : EN →L[ℝ] EN) = L := L.coe_toContinuousLinearEquivOfDetNeZero hLneg.ne
    have hrev : Manifold.Orientation.IsOrientationReversingAt oU oN g x.1 := by
      refine (Manifold.Orientation.isOrientationReversingAt_iff_of_coe_eq oU oN g x.1 D
        hDcoe).mpr ?_
      change _root_.Orientation.map (Fin N) D.toLinearEquiv
        (oU.orientationAt x.1 : _root_.Orientation ℝ EN (Fin N)) = -oN.orientationAt (g x.1)
      rw [horient_eq]
      refine (_root_.Orientation.map_eq_neg_iff_det_neg (oN.orientationAt (g x.1))
        D.toLinearEquiv oN.card_eq).mpr ?_
      have hDc : (D.toLinearEquiv : EN →ₗ[ℝ] EN) = (L : EN →ₗ[ℝ] EN) :=
        congrArg ContinuousLinearMap.toLinearMap hDcoe
      rw [hDc]
      exact hLneg
    rw [Manifold.Orientation.orientationSign_of_isOrientationReversingAt hrev,
      localLefschetzSign_of_neg hneg]
  · have hLzero : LinearMap.det (L : EN →ₗ[ℝ] EN) = 0 := hdet_eq.trans hzero
    have hnotinv : ¬(mfderiv (𝓡 N) (𝓡 N) g x.1).IsInvertible := by
      rintro ⟨D, hD⟩
      let DL : EN ≃ₗ[ℝ] EN := D.toLinearEquiv
      have hDc : (DL : EN →ₗ[ℝ] EN) = (L : EN →ₗ[ℝ] EN) :=
        congrArg ContinuousLinearMap.toLinearMap hD
      have hne : LinearMap.det (DL : EN →ₗ[ℝ] EN) ≠ 0 := by
        rw [← LinearEquiv.coe_det]
        exact (LinearEquiv.det DL).ne_zero
      exact hne (hDc.symm ▸ hLzero)
    rw [Manifold.Orientation.orientationSign_of_not_isInvertible hnotinv,
      localLefschetzSign_of_eq_zero hzero]
  · have hLpos : 0 < LinearMap.det (L : EN →ₗ[ℝ] EN) := hdet_eq.symm ▸ hpos
    let D : EN ≃L[ℝ] EN := L.toContinuousLinearEquivOfDetNeZero hLpos.ne'
    have hDcoe : (D : EN →L[ℝ] EN) = L := L.coe_toContinuousLinearEquivOfDetNeZero hLpos.ne'
    have hpres : Manifold.Orientation.IsOrientationPreservingAt oU oN g x.1 := by
      refine (Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq oU oN g x.1 D
        hDcoe).mpr ?_
      change _root_.Orientation.map (Fin N) D.toLinearEquiv
        (oU.orientationAt x.1 : _root_.Orientation ℝ EN (Fin N)) = oN.orientationAt (g x.1)
      rw [horient_eq]
      refine (_root_.Orientation.map_eq_iff_det_pos (oN.orientationAt (g x.1))
        D.toLinearEquiv oN.card_eq).mpr ?_
      have hDc : (D.toLinearEquiv : EN →ₗ[ℝ] EN) = (L : EN →ₗ[ℝ] EN) :=
        congrArg ContinuousLinearMap.toLinearMap hDcoe
      rw [hDc]
      exact hLpos
    rw [Manifold.Orientation.orientationSign_of_isOrientationPreservingAt hpres,
      localLefschetzSign_of_pos hpos]

end DisplacementSign

/-! ### 3. Compact Preimage Bound and Stack-of-Records Integral Formula -/

section LocalDegreeIntegral

variable {N : ℕ} {U V : Opens (EuclideanSpace ℝ (Fin N))} (hVU : V ≤ U)
  (hV_comp : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin N)))))
  {ε₀ : ℝ} (hε₀ : 0 < ε₀)
  (hball : ∀ y ∈ closure (V : Set (EuclideanSpace ℝ (Fin N))),
    Metric.closedBall y ε₀ ⊆ (U : Set (EuclideanSpace ℝ (Fin N))))
  (F : U → V) (hF : ContMDiff (𝓡 N) (𝓡 N) ∞ F)

include hV_comp hε₀ hball in
/-- The compact collar `K ⊆ U` containing `boxDisplacement F ⁻¹' closedBall 0 (ε₀ / 2)`. -/
theorem exists_compact_preimage_closedBall :
    ∃ K : Set U, IsCompact K ∧
      boxDisplacement F ⁻¹' Metric.closedBall 0 (ε₀ / 2) ⊆ K := by
  let EN := EuclideanSpace ℝ (Fin N)
  let K_E : Set EN :=
    (fun p : EN × EN ↦ p.1 + p.2) ''
      (closure (V : Set EN) ×ˢ Metric.closedBall (0 : EN) (ε₀ / 2))
  have hK_E_comp : IsCompact K_E :=
    (hV_comp.prod (isCompact_closedBall (0 : EN) (ε₀ / 2))).image continuous_add
  have hK_E_sub : K_E ⊆ (U : Set EN) := by
    rintro _ ⟨⟨y, w⟩, ⟨hy, hw⟩, rfl⟩
    apply hball y hy
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    linarith
  refine ⟨(Subtype.val : U → EN) ⁻¹' K_E, ?_, ?_⟩
  · exact Topology.IsInducing.subtypeVal.isCompact_preimage' hK_E_comp
      (by rwa [Subtype.range_coe])
  · intro u hu
    refine ⟨((F u).1, boxDisplacement F u), ⟨subset_closure (F u).2, hu⟩, ?_⟩
    simp [boxDisplacement]

include hV_comp hε₀ hball hF in
/-- The fixed-point set of `F̃ : U → U` is finite whenever every fixed point is nondegenerate. -/
theorem finite_fixedPoints_boxSelfMap
    (hnd : ∀ x : {u : U // boxSelfMap hVU F u = u},
      IsNondegenerateFixedPt (𝓡 N) (boxSelfMap hVU F) x.1) :
    {u : U | boxSelfMap hVU F u = u}.Finite := by
  obtain ⟨K, hK, hpre⟩ := exists_compact_preimage_closedBall hV_comp hε₀ hball F
  have hFtilde := contMDiff_boxSelfMap hVU F hF
  have hsub : {u : U | boxSelfMap hVU F u = u} ⊆ K := fun u hu ↦
    hpre (by
      rw [Set.mem_preimage, (boxDisplacement_eq_zero_iff hVU F u).mpr hu,
        Metric.mem_closedBall, dist_self]
      linarith)
  have hcl : IsClosed {u : U | boxSelfMap hVU F u = u} :=
    isClosed_eq hFtilde.continuous continuous_id
  have hcomp : IsCompact {u : U | boxSelfMap hVU F u = u} :=
    hK.of_isClosed_subset hcl hsub
  exact hcomp.finite_of_isNondegenerateFixedPt (I := 𝓡 N) fun u hu ↦ hnd ⟨u, hu⟩

/-- One sheet of the stack of records for `g : U → ℝ^N`. -/
private theorem integrable_and_integral_sheet
    {g : U → EuclideanSpace ℝ (Fin N)} (hg : ContMDiff (𝓡 N) (𝓡 N) 1 g)
    (e : OpenPartialHomeomorph U (EuclideanSpace ℝ (Fin N))) (hge : EqOn g e e.source) {x : U}
    (hx : IsRegularPoint (𝓡 N) (𝓡 N) g x)
    (hsgn : ∀ z ∈ e.source,
      Manifold.Orientation.orientationSign ((euclideanOrientation N).restrict U)
        (euclideanOrientation N) g z =
      Manifold.Orientation.orientationSign ((euclideanOrientation N).restrict U)
        (euclideanOrientation N) g x)
    {φ : RoughForm (𝓡 N) (EuclideanSpace ℝ (Fin N)) ℝ N} {ψ : RoughForm (𝓡 N) U ℝ N}
    (hφ : IntegrableTopForm φ)
    (hφt : _root_.tsupport (α := EuclideanSpace ℝ (Fin N) [⋀^Fin N]→L[ℝ] ℝ) φ ⊆ e.target)
    (hψ0 : ∀ z ∉ e.source, ψ z = 0)
    (hψφ : ∀ z ∈ e.source, ψ z = mpullback (𝓡 N) (𝓡 N) g φ z) :
    IntegrableTopForm ψ ∧
      integralTopForm ((euclideanOrientation N).restrict U) ψ =
        Manifold.Orientation.orientationSign ((euclideanOrientation N).restrict U)
          (euclideanOrientation N) g x *
        integralTopForm (euclideanOrientation N) φ := by
  let oN := euclideanOrientation N
  let oU := oN.restrict U
  set K := _root_.tsupport (α := EuclideanSpace ℝ (Fin N) [⋀^Fin N]→L[ℝ] ℝ) φ
  have hK : IsCompact (e.symm '' K) :=
    hφ.isCompact.image_of_continuousOn (e.continuousOn_symm.mono hφt)
  have hψs : _root_.tsupport (α := EuclideanSpace ℝ (Fin N) [⋀^Fin N]→L[ℝ] ℝ) ψ ⊆ e.source := by
    refine (closure_minimal (fun z hz ↦ ?_) hK.isClosed).trans
      (image_subset_iff.mpr fun q hq ↦ e.map_target (hφt hq))
    have hzs : z ∈ e.source := by_contra fun h ↦ hz (hψ0 z h)
    have hgz : g z ∈ K := by_contra fun h ↦ hz ((hψφ z hzs).trans
      (mpullback_apply_eq_zero (image_eq_zero_of_notMem_tsupport h)))
    exact ⟨g z, hgz, by rw [hge hzs, e.left_inv hzs]⟩
  have hmd : ∀ z ∈ e.source, MDifferentiableAt (𝓡 N) (𝓡 N) g z :=
    fun z _ ↦ hg.mdifferentiable one_ne_zero z
  refine ⟨e.integrableTopForm_of_eq_mpullback hge hmd rfl hφ hφt hψs hψφ, ?_⟩
  rcases Manifold.Orientation.orientationSign_eq_one_or_eq_neg_one_of_isRegularPoint
      (o := oU) (o' := oN) hx with h | h
  · rw [h, Int.cast_one, one_mul]
    exact e.integralTopForm_of_eq_mpullback_of_isOrientationPreservingAt hge
      (fun z hz ↦ Manifold.Orientation.orientationSign_eq_one_iff.mp ((hsgn z hz).trans h))
      hφ hφt hψs hψφ
  · rw [h, Int.cast_neg, Int.cast_one, neg_one_mul]
    exact e.integralTopForm_of_eq_mpullback_of_isOrientationReversingAt hge
      (fun z hz ↦ Manifold.Orientation.orientationSign_eq_neg_one_iff.mp ((hsgn z hz).trans h))
      hφ hφt hψs hψφ

/-- Local diffeomorphic sheet around a regular zero with constant orientation sign inside a
prescribed open neighborhood `W`. -/
private theorem exists_local_sheet_box
    {g : U → EuclideanSpace ℝ (Fin N)} (hg : ContMDiff (𝓡 N) (𝓡 N) 1 g)
    {x : U} (hx : IsRegularPoint (𝓡 N) (𝓡 N) g x)
    {W : Set U} (hxW : x ∈ W) (hW : IsOpen W) :
    ∃ e : OpenPartialHomeomorph U (EuclideanSpace ℝ (Fin N)),
      x ∈ e.source ∧ EqOn g e e.source ∧ e.source ⊆ W ∧
      ∀ z ∈ e.source,
        Manifold.Orientation.orientationSign ((euclideanOrientation N).restrict U)
          (euclideanOrientation N) g z =
        Manifold.Orientation.orientationSign ((euclideanOrientation N).restrict U)
          (euclideanOrientation N) g x := by
  let oN := euclideanOrientation N
  let oU := oN.restrict U
  obtain ⟨D, hD⟩ := (isRegularPoint_iff_isInvertible_mfderiv rfl).mp hx
  have hld : IsLocalDiffeomorphAt (𝓡 N) (𝓡 N) 1 g x :=
    isLocalDiffeomorphAt_of_mfderiv_eq hg.contMDiffOn isOpen_univ (mem_univ _)
      BoundarylessManifold.isInteriorPoint le_rfl hD
  have hlh : IsLocalHomeomorphOn g {x} :=
    ((isLocalDiffeomorphOn_iff _).mpr fun z ↦
      (mem_singleton_iff.mp z.2) ▸ hld).isLocalHomeomorphOn
  obtain ⟨Φ, hxΦ, hgΦ⟩ := hlh x rfl
  obtain ⟨W₀, hW₀sub, hW₀o, hxW₀⟩ := mem_nhds_iff.mp
    (inter_mem (hW.mem_nhds hxW)
      (Manifold.Orientation.eventually_orientationSign_eq
        (o := oU) (o' := oN) hg.contMDiffAt ⟨D, hD⟩))
  exact ⟨Φ.restrOpen W₀ hW₀o, ⟨hxΦ, hxW₀⟩, fun z _ ↦ congrFun hgΦ z,
    fun z hz ↦ (hW₀sub hz.2).1, fun z hz ↦ (hW₀sub hz.2).2⟩

/-- Pairwise disjoint local diffeomorphic sheets over a finite set `s` of regular zeros of `g`. -/
private theorem exists_disjoint_sheets_box
    {g : U → EuclideanSpace ℝ (Fin N)} (hg : ContMDiff (𝓡 N) (𝓡 N) 1 g)
    (hreg : IsRegularValue (𝓡 N) (𝓡 N) g 0)
    (s : Finset U) (hs : ∀ u : U, u ∈ s ↔ g u = 0) :
    ∃ e : s → OpenPartialHomeomorph U (EuclideanSpace ℝ (Fin N)),
      (∀ x, (x : U) ∈ (e x).source) ∧
      (∀ x, EqOn g (e x) (e x).source) ∧
      (∀ x, ∀ z ∈ (e x).source,
        Manifold.Orientation.orientationSign ((euclideanOrientation N).restrict U)
          (euclideanOrientation N) g z =
        Manifold.Orientation.orientationSign ((euclideanOrientation N).restrict U)
          (euclideanOrientation N) g x) ∧
      Pairwise (fun x x' ↦ Disjoint (e x).source (e x').source) := by
  obtain ⟨W_sep, hW_sep, hW_disj⟩ := s.finite_toSet.t2_separation
  obtain ⟨e, he⟩ := Classical.axiomOfChoice fun x : s ↦
    exists_local_sheet_box hg (hreg.isRegularPoint ((hs x).mp x.2)) (hW_sep x).1 (hW_sep x).2
  refine ⟨e, fun x ↦ (he x).1, fun x ↦ (he x).2.1, fun x ↦ (he x).2.2.2, fun x x' hxx' ↦ ?_⟩
  exact (hW_disj x.2 x'.2 (Subtype.coe_injective.ne hxx')).mono (he x).2.2.1 (he x').2.2.1

/-- Given open sheets `e x` around each `y₀`-preimage `x ∈ s` of a continuous map `g : α → X`
whose preimage of `closedBall y₀ (ε₀ / 2)` lies in a compact `K ⊆ α`, find `ε ∈ (0, ε₀)` such that
`ball y₀ ε` lies in every sheet target and its `g`-preimage lies in `⋃ x, (e x).source`. -/
private theorem exists_ball_in_sheets_box {α X : Type*} [TopologicalSpace α] [MetricSpace X]
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {y₀ : X} {g : α → X} (hg : Continuous g)
    (s : Finset α) (hs : ∀ u : α, u ∈ s ↔ g u = y₀)
    {K : Set α} (hK : IsCompact K) (hpre : g ⁻¹' Metric.closedBall y₀ (ε₀ / 2) ⊆ K)
    (e : s → OpenPartialHomeomorph α X)
    (hxe : ∀ x, (x : α) ∈ (e x).source)
    (hge : ∀ x, EqOn g (e x) (e x).source) :
    ∃ ε : ℝ, 0 < ε ∧ ε < ε₀ ∧
      (∀ x, Metric.ball y₀ ε ⊆ (e x).target) ∧
      g ⁻¹' Metric.ball y₀ ε ⊆ ⋃ x, (e x).source := by
  let C : Set α := K \ ⋃ x : s, (e x).source
  have hC_comp : IsCompact C := hK.diff (isOpen_iUnion fun x ↦ (e x).open_source)
  have h0_notMem : y₀ ∉ g '' C := by
    rintro ⟨u, ⟨_, huC⟩, hgu⟩
    exact huC (mem_iUnion.mpr ⟨⟨u, (hs u).mpr hgu⟩, hxe _⟩)
  let W : Set X := Metric.ball y₀ (ε₀ / 2) ∩ (g '' C)ᶜ ∩ ⋂ x : s, (e x).target
  have hW_open : IsOpen W :=
    (Metric.isOpen_ball.inter (hC_comp.image hg).isClosed.isOpen_compl).inter
      (isOpen_iInter_of_finite fun x ↦ (e x).open_target)
  have h0_mem : y₀ ∈ W := by
    refine ⟨⟨Metric.mem_ball_self (half_pos hε₀), h0_notMem⟩, mem_iInter.mpr fun x ↦ ?_⟩
    rw [← (hs x).mp x.2, hge x (hxe x)]
    exact (e x).map_source (hxe x)
  obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.mp hW_open y₀ h0_mem
  let ε : ℝ := min δ (ε₀ / 2)
  have hball_sub : Metric.ball y₀ ε ⊆ W :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hδsub
  refine ⟨ε, lt_min hδpos (half_pos hε₀),
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε₀),
    fun x ↦ hball_sub.trans (inter_subset_right.trans (iInter_subset _ x)), fun u hu ↦ ?_⟩
  have huW := hball_sub hu
  have huK : u ∈ K := hpre (Metric.ball_subset_closedBall huW.1.1)
  by_contra huU
  exact huW.1.2 ⟨u, ⟨huK, huU⟩, rfl⟩

include hV_comp hε₀ hball hF in
/-- **Local fixed-point degree integral formula.** There exists `ε ∈ (0, ε₀)` such that for every
integrable top form `φ` on `ℝ^N` supported in `ball 0 ε`, the pullback `(u ↦ u - F u)^* φ`
integrates over `U` to `(∑_{x ∈ Fix(F̃)} localLefschetzSign F̃ x) * ∫ φ`. -/
theorem exists_ball_integralTopForm_mpullback_boxDisplacement
    (hnd : ∀ x : {u : U // boxSelfMap hVU F u = u},
      IsNondegenerateFixedPt (𝓡 N) (boxSelfMap hVU F) x.1) :
    ∃ ε : ℝ, 0 < ε ∧ ε < ε₀ ∧
      ∀ φ : RoughForm (𝓡 N) (EuclideanSpace ℝ (Fin N)) ℝ N,
        IntegrableTopForm φ →
        _root_.tsupport (α := EuclideanSpace ℝ (Fin N) [⋀^Fin N]→L[ℝ] ℝ) φ ⊆
          Metric.ball (0 : EuclideanSpace ℝ (Fin N)) ε →
        integralTopForm ((euclideanOrientation N).restrict U)
            (mpullback (𝓡 N) (𝓡 N) (boxDisplacement F) φ) =
          (∑ x ∈ (finite_fixedPoints_boxSelfMap hVU hV_comp hε₀ hball F hF hnd).toFinset.attach,
            (localLefschetzSign (𝓡 N) (boxSelfMap hVU F)
              ⟨x.1, (Set.Finite.mem_toFinset _).mp x.2⟩ : ℝ)) *
            integralTopForm (euclideanOrientation N) φ := by
  classical
  let oN := euclideanOrientation N
  let oU := oN.restrict U
  let g := boxDisplacement F
  have hg : ContMDiff (𝓡 N) (𝓡 N) 1 g :=
    (contMDiff_boxDisplacement F hF).of_le (by simp)
  have hFtilde := contMDiff_boxSelfMap hVU F hF
  set s := (finite_fixedPoints_boxSelfMap hVU hV_comp hε₀ hball F hF hnd).toFinset
  have hs (u : U) : u ∈ s ↔ g u = 0 := by
    simp [s, g, boxDisplacement_eq_zero_iff hVU F u]
  have hreg : IsRegularValue (𝓡 N) (𝓡 N) g 0 := by
    refine isRegularValue_iff.mpr fun u hu ↦ ?_
    have hfix : boxSelfMap hVU F u = u := (boxDisplacement_eq_zero_iff hVU F u).mp hu
    have hdet_ne : localLefschetzDet (𝓡 N) (boxSelfMap hVU F) ⟨u, hfix⟩ ≠ 0 :=
      (isNondegenerateFixedPt_iff_localLefschetzDet_ne_zero ⟨u, hfix⟩
        (hFtilde.mdifferentiableAt (by simp))).mp (hnd ⟨u, hfix⟩)
    let L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      mfderiv (𝓡 N) (𝓡 N) g u
    have hLdet : LinearMap.det L.toLinearMap ≠ 0 := by
      have hdet_eq : LinearMap.det L.toLinearMap =
          localLefschetzDet (𝓡 N) (boxSelfMap hVU F) ⟨u, hfix⟩ := by
        rw [localLefschetzDet_def]
        exact congrArg LinearMap.det (mfderiv_boxDisplacement_eq_id_sub hVU F hF ⟨u, hfix⟩)
      exact hdet_eq.symm ▸ hdet_ne
    rw [isRegularPoint_iff_isInvertible_mfderiv rfl]
    exact ⟨L.toContinuousLinearEquivOfDetNeZero hLdet,
      L.coe_toContinuousLinearEquivOfDetNeZero hLdet⟩
  obtain ⟨K, hK, hpre⟩ := exists_compact_preimage_closedBall hV_comp hε₀ hball F
  obtain ⟨e, hxe, hge, hsgn, hdisj⟩ := exists_disjoint_sheets_box hg hreg s hs
  obtain ⟨ε, hεpos, hεlt, hVt, hVs⟩ :=
    exists_ball_in_sheets_box hε₀ hg.continuous s hs hK hpre e hxe hge
  refine ⟨ε, hεpos, hεlt, fun φ hφ hφ_ball ↦ ?_⟩
  let ψ (x : s) : RoughForm (𝓡 N) U ℝ N := fun z ↦
    (e x).source.indicator (fun _ ↦ (1 : ℝ)) z • mpullback (𝓡 N) (𝓡 N) g φ z
  have hψ_eq (x : s) (z : U) (hz : z ∈ (e x).source) :
      ψ x z = mpullback (𝓡 N) (𝓡 N) g φ z := by
    simp only [ψ, indicator_of_mem hz, one_smul]
  have hψ_zero (x : s) (z : U) (hz : z ∉ (e x).source) : ψ x z = 0 := by
    simp only [ψ, indicator_of_notMem hz, zero_smul]
  have hsheet (x : s) := integrable_and_integral_sheet hg (e x) (hge x)
    (hreg.isRegularPoint ((hs x).mp x.2)) (hsgn x) hφ
    (hφ_ball.trans (hVt x)) (hψ_zero x) (hψ_eq x)
  have hsum : mpullback (𝓡 N) (𝓡 N) g φ = ∑ x : s, ψ x := by
    funext z
    rw [Finset.sum_apply]
    by_cases hz : ∃ x : s, z ∈ (e x).source
    · obtain ⟨x, hx⟩ := hz
      rw [Finset.sum_eq_single x (fun x' _ hx' ↦ hψ_zero x' z fun h ↦
        (hdisj hx').le_bot ⟨h, hx⟩) (by simp), hψ_eq x z hx]
    · simp only [not_exists] at hz
      rw [Finset.sum_eq_zero fun x _ ↦ hψ_zero x z (hz x)]
      refine mpullback_apply_eq_zero (image_eq_zero_of_notMem_tsupport fun hgz ↦ ?_)
      obtain ⟨x, hx⟩ := mem_iUnion.mp (hVs (hφ_ball hgz))
      exact hz x hx
  rw [hsum, integralTopForm_sum oU ψ Finset.univ fun x _ ↦ (hsheet x).1]
  have hsum_eq :
      ∑ x : s, integralTopForm oU (ψ x) =
        ∑ x ∈ s.attach,
          ((localLefschetzSign (𝓡 N) (boxSelfMap hVU F)
              ⟨x.1, (Set.Finite.mem_toFinset _).mp x.2⟩ : ℝ) *
            integralTopForm oN φ) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [(hsheet x).2]
    congr 1
    exact_mod_cast orientationSign_boxDisplacement_eq_localLefschetzSign hVU F hF
      ⟨x.1, (Set.Finite.mem_toFinset _).mp x.2⟩
  rw [hsum_eq, ← Finset.sum_mul]

end LocalDegreeIntegral

end TauCeti
