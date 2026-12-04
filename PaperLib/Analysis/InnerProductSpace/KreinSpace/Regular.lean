/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.KreinSpace.Adjoint
public import Mathlib.Data.List.TFAE

import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.InnerProductSpace.Modulus
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

/-!
# Regular Subspaces and Kreĭn Projections in Complex Kreĭn Spaces

Theory of regular subspaces, Hilbert Gram operators, Kreĭn projections, invariant fundamental
symmetries, and orthogonal definite decompositions in complex Kreĭn spaces, built under standard
Lean axioms on top of `PaperLib.Analysis.InnerProductSpace.KreinSpace.Adjoint`:

1. **Transport of Kreĭn structures along equivalences**: `PaperLib.KreinSpace.ofCLESymmetry` pulls
   back a Kreĭn space structure along a continuous linear equivalence `e : V ≃L[ℂ] K` from a Hilbert
   self-adjoint involution `J : K →L[ℂ] K`.
2. **Regular subspaces and five-way characterization**: `PaperLib.KreinSpace.IsRegular`, intrinsic
   Kreĭn space structure `IsRegular.kreinSpace`, the Hilbert Gram operator `AssocHilbert.gramOp` and
   polar-decomposition invertibility criterion, existence and uniqueness of the Kreĭn projection
   `IsRegular.proj` onto a regular subspace, invariant fundamental symmetries, orthogonal
   decomposition into closed uniformly definite subspaces, `isRegular_tfae`, and inheritance of
   regularity across orthogonal summands.
3. **Concrete indefinite witnesses**: explicit witnesses on `WithLp 2 (ℂ × ℂ)` exhibiting positive
   and negative regular lines, an indefinite regular hyperbolic plane, and a closed non-regular
   neutral line.

## Main declarations

* `PaperLib.KreinSpace.ofCLESymmetry`, `PaperLib.KreinSpace.ofCLESymmetry_kreinInner`.
* `PaperLib.KreinSpace.IsRegular`, `PaperLib.KreinSpace.IsRegular.kreinSpace`,
  `PaperLib.KreinSpace.IsRegular.proj`, `PaperLib.KreinSpace.AssocHilbert.gramOp`,
  `PaperLib.KreinSpace.AssocHilbert.isRegular_iff_bijective_gramOp`,
  `PaperLib.KreinSpace.AssocHilbert.isRegular_iff_isUnit_gramOp`.
* `PaperLib.KreinSpace.isRegular_tfae`,
  `PaperLib.KreinSpace.isRegular_iff_isClosed_and_sup_kreinOrthogonal`,
  `PaperLib.KreinSpace.isRegular_iff_exists_isKreinProj`,
  `PaperLib.KreinSpace.isRegular_iff_existsUnique_isKreinProj`,
  `PaperLib.KreinSpace.isRegular_iff_exists_assocHilbert_symmetry_mem`,
  `PaperLib.KreinSpace.isRegular_iff_exists_uniformlyDefinite_decomposition`.
* `PaperLib.KreinSpace.IsUniformlyPositive.isRegular_of_isClosed`,
  `PaperLib.KreinSpace.IsUniformlyNegative.isRegular_of_isClosed`,
  `PaperLib.KreinSpace.IsRegular.kreinOrthogonal`,
  `PaperLib.KreinSpace.isRegular_kreinOrthogonal_iff`,
  `PaperLib.KreinSpace.IsRegular.sup_of_areKreinOrthogonal`,
  `PaperLib.KreinSpace.IsRegular.of_sup_of_isClosed_left`,
  `PaperLib.KreinSpace.IsRegular.and_of_sup_of_isClosed_left`.
-/

public section

open Filter Topology
open scoped InnerProductSpace ENNReal

namespace PaperLib

open KreinSpace
open scoped KreinSpace

universe u v w

/-! ### Internal Pullback Helpers -/

section PullbackHelpers

@[instance_reducible]
private noncomputable def pullbackNormedAddCommGroup
    {V : Type u} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    {K : Type v} [NormedAddCommGroup K] [NormedSpace ℂ K] (e : V ≃L[ℂ] K) :
    NormedAddCommGroup V where
  norm v := ‖e v‖
  dist v w := dist (e v) (e w)
  dist_self v := dist_self (e v)
  dist_comm v w := dist_comm (e v) (e w)
  dist_triangle u v w := dist_triangle (e u) (e v) (e w)
  eq_of_dist_eq_zero h := e.injective (eq_of_dist_eq_zero h)
  dist_eq v w := by
    change dist (e v) (e w) = ‖e (-v + w)‖
    rw [map_add, map_neg, neg_add_eq_sub, dist_eq_norm, norm_sub_rev]

@[instance_reducible]
private noncomputable def pullbackInnerProductSpace
    {V : Type u} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (e : V ≃L[ℂ] K) :
    @InnerProductSpace ℂ V _ (pullbackNormedAddCommGroup e).toSeminormedAddCommGroup :=
  let _ := pullbackNormedAddCommGroup e
  { inner := fun v w ↦ ⟪e v, e w⟫_ℂ
    norm_smul_le := fun c v ↦ by
      change ‖e (c • v)‖ ≤ ‖c‖ * ‖e v‖; rw [map_smul, norm_smul]
    norm_sq_eq_re_inner := fun v ↦ InnerProductSpace.norm_sq_eq_re_inner (e v)
    conj_inner_symm := fun v w ↦ inner_conj_symm (e v) (e w)
    add_left := fun u v w ↦ by
      change ⟪e (u + v), e w⟫_ℂ = ⟪e u, e w⟫_ℂ + ⟪e v, e w⟫_ℂ; rw [map_add, inner_add_left]
    smul_left := fun u v c ↦ by
      change ⟪e (c • u), e v⟫_ℂ = starRingEnd ℂ c * ⟪e u, e v⟫_ℂ; rw [map_smul, inner_smul_left] }

private lemma pullbackCompleteSpace
    {V : Type u} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    {K : Type v} [NormedAddCommGroup K] [NormedSpace ℂ K] [CompleteSpace K] (e : V ≃L[ℂ] K) :
    @CompleteSpace V (pullbackNormedAddCommGroup e).toUniformSpace := by
  let n := pullbackNormedAddCommGroup e
  let ue : @UniformEquiv V K n.toUniformSpace _ :=
    { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv
      uniformContinuous_toFun := (@Metric.uniformContinuous_iff V K
        n.toPseudoMetricSpace _ _).mpr fun ε hε ↦ ⟨ε, hε, fun _ _ h ↦ h⟩
      uniformContinuous_invFun := (@Metric.uniformContinuous_iff K V
        _ n.toPseudoMetricSpace _).mpr fun ε hε ↦ ⟨ε, hε, fun a b h ↦ by
          change dist (e (e.symm a)) (e (e.symm b)) < ε; simpa using h⟩ }
  exact (@UniformEquiv.completeSpace_iff V K n.toUniformSpace _ ue).mpr inferInstance

private lemma pullbackTopology_eq
    {V : Type u} [AddCommGroup V] [Module ℂ V] [t : TopologicalSpace V]
    {K : Type v} [NormedAddCommGroup K] [NormedSpace ℂ K] (e : V ≃L[ℂ] K) :
    (pullbackNormedAddCommGroup e).toUniformSpace.toTopologicalSpace = t := by
  let n := pullbackNormedAddCommGroup e
  ext s
  have h1 : @IsOpen V n.toUniformSpace.toTopologicalSpace s ↔ IsOpen (e.symm ⁻¹' s) := by
    refine ⟨fun hs ↦ Metric.isOpen_iff.mpr fun u hu ↦ ?_,
      fun hs ↦ (@Metric.isOpen_iff V n.toPseudoMetricSpace s).mpr fun v hv ↦ ?_⟩
    · obtain ⟨ε, hε, hball⟩ :=
        (@Metric.isOpen_iff V n.toPseudoMetricSpace s).mp hs (e.symm u) hu
      refine ⟨ε, hε, fun w hw ↦ hball ?_⟩
      change dist (e (e.symm w)) (e (e.symm u)) < ε; simpa using hw
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs (e v) (by simpa using hv)
      exact ⟨ε, hε, fun w hw ↦ by simpa using hball hw⟩
  have h2 : @IsOpen V t s ↔ IsOpen (e.symm ⁻¹' s) :=
    ⟨fun hs ↦ hs.preimage e.symm.continuous, fun hs ↦ by
      have : s = e ⁻¹' (e.symm ⁻¹' s) := by ext x; simp
      rw [this]; exact hs.preimage e.continuous⟩
  exact h1.trans h2.symm

@[instance_reducible]
private noncomputable def kreinSpaceOfCLESymmetry
    {V : Type u} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (e : V ≃L[ℂ] K) (J : K →L[ℂ] K) (hJsa : IsSelfAdjoint J) (hJsq : J.comp J = 1) :
    KreinSpace V where
  kreinInner x y := ⟪J (e x), e y⟫_ℂ
  kreinInner_add_right x y z := by rw [map_add, inner_add_right]
  kreinInner_smul_right x y c := by rw [map_smul, inner_smul_right]
  kreinInner_conj_symm x y := by rw [inner_conj_symm]; exact (hJsa.isSymmetric (e x) (e y)).symm
  exists_fundamentalSymmetry := by
    refine ⟨pullbackNormedAddCommGroup e, pullbackInnerProductSpace e,
      pullbackCompleteSpace e, pullbackTopology_eq e,
      e.symm.toContinuousLinearMap.comp (J.comp e.toContinuousLinearMap), ?_, ?_, ?_⟩
    · ext x; have hJ2 : J (J (e x)) = e x := DFunLike.congr_fun hJsq (e x)
      change e.symm (J (e (e.symm (J (e x))))) = x; rw [e.apply_symm_apply, hJ2, e.symm_apply_apply]
    · intro x y; change ⟪e (e.symm (J (e x))), e y⟫_ℂ = ⟪e x, e (e.symm (J (e y)))⟫_ℂ
      rw [e.apply_symm_apply, e.apply_symm_apply]; exact hJsa.isSymmetric (e x) (e y)
    · intro x y; change ⟪J (e x), e y⟫_ℂ = ⟪e (e.symm (J (e x))), e y⟫_ℂ; rw [e.apply_symm_apply]

private noncomputable def assocHilbertOfCLESymmetry
    {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [KreinSpace H]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (e : H ≃L[ℂ] K) (J : K →L[ℂ] K) (hJsa : IsSelfAdjoint J) (hJsq : J.comp J = 1)
    (hinner : ∀ x y : H, kreinInner x y = ⟪J (e x), e y⟫_ℂ) : AssocHilbert H where
  normedAddCommGroup := pullbackNormedAddCommGroup e
  innerProductSpace := pullbackInnerProductSpace e
  completeSpace := pullbackCompleteSpace e
  topology_eq := pullbackTopology_eq e
  symmetry := e.symm.toContinuousLinearMap.comp (J.comp e.toContinuousLinearMap)
  symmetry_sq := by
    ext x; have hJ2 : J (J (e x)) = e x := DFunLike.congr_fun hJsq (e x)
    change e.symm (J (e (e.symm (J (e x))))) = x; rw [e.apply_symm_apply, hJ2, e.symm_apply_apply]
  symmetry_selfAdjoint x y := by
    change ⟪e (e.symm (J (e x))), e y⟫_ℂ = ⟪e x, e (e.symm (J (e y)))⟫_ℂ
    rw [e.apply_symm_apply, e.apply_symm_apply]; exact hJsa.isSymmetric (e x) (e y)
  kreinInner_eq x y := by
    rw [hinner x y]; change ⟪J (e x), e y⟫_ℂ = ⟪e (e.symm (J (e x))), e y⟫_ℂ
    rw [e.apply_symm_apply]

private noncomputable def submoduleToCarrierEquiv
    {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [KreinSpace H]
    (A : AssocHilbert H) (M : _root_.Submodule ℂ H) : M ≃L[ℂ] M.map A.toCarrier.toLinearMap where
  toFun x := ⟨A.toCarrier (x : H), _root_.Submodule.mem_map_of_mem x.2⟩
  invFun u := ⟨A.toCarrier.symm (u : A.Carrier), by
    obtain ⟨y, hy, hyu⟩ := u.2
    have h1 : A.toCarrier.symm (u : A.Carrier) = y := by
      rw [← hyu]; exact A.toCarrier.symm_apply_apply y
    rwa [h1]⟩
  left_inv x := Subtype.ext (A.toCarrier.symm_apply_apply (x : H))
  right_inv u := Subtype.ext (A.toCarrier.apply_symm_apply (u : A.Carrier))
  map_add' x y := Subtype.ext (map_add A.toCarrier (x : H) (y : H))
  map_smul' c x := Subtype.ext (map_smul A.toCarrier c (x : H))
  continuous_toFun := (A.toCarrier.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (A.toCarrier.symm.continuous.comp continuous_subtype_val).subtype_mk _


end PullbackHelpers

namespace KreinSpace

section Transport

/-- Pull back a `KreinSpace` structure along a continuous linear equivalence `e : V ≃L[ℂ] K` from
a complete complex inner product space `K` equipped with a self-adjoint unitary involution `J`. -/
@[instance_reducible]
noncomputable def ofCLESymmetry
    {V : Type u} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (e : V ≃L[ℂ] K) (J : K →L[ℂ] K) (hJsa : IsSelfAdjoint J) (hJsq : J.comp J = 1) :
    KreinSpace V :=
  kreinSpaceOfCLESymmetry e J hJsa hJsq

/-- Indefinite inner product formula for `KreinSpace.ofCLESymmetry`. -/
theorem ofCLESymmetry_kreinInner
    {V : Type u} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (e : V ≃L[ℂ] K) (J : K →L[ℂ] K) (hJsa : IsSelfAdjoint J) (hJsq : J.comp J = 1) (x y : V) :
    @kreinInner V _ _ _ (ofCLESymmetry e J hJsa hJsq) x y = ⟪J (e x), e y⟫_ℂ := by
  rfl

end Transport

end KreinSpace

/-! ### 1. Regular Subspaces, Gram Operators, and Five-Way Characterization -/

namespace KreinSpace

section RegularDefs

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [KreinSpace H]

/-- A submodule `M` of a complex Kreĭn space `H` is *regular* if `M` is closed in `H` and is
itself a Kreĭn space in the restricted inner product of `H` with the induced subspace topology. -/
def IsRegular (M : _root_.Submodule ℂ H) : Prop :=
  IsClosed (M : Set H) ∧
    ∃ k : KreinSpace M, ∀ x y : M, @kreinInner M _ _ _ k x y = kreinInner (x : H) (y : H)

theorem isRegular_def (M : _root_.Submodule ℂ H) :
    IsRegular M = (IsClosed (M : Set H) ∧
      ∃ k : KreinSpace M, ∀ x y : M, @kreinInner M _ _ _ k x y = kreinInner (x : H) (y : H)) := by
  rfl

/-- Unfolding equivalence for `KreinSpace.IsRegular`. -/
@[grind =] theorem isRegular_iff {M : _root_.Submodule ℂ H} :
    IsRegular M ↔ IsClosed (M : Set H) ∧
      ∃ k : KreinSpace M, ∀ x y : M, @kreinInner M _ _ _ k x y = kreinInner (x : H) (y : H) := by
  rfl

/-- Every regular subspace is closed in the ambient Kreĭn space. -/
theorem IsRegular.isClosed {M : _root_.Submodule ℂ H} (hM : IsRegular M) : IsClosed (M : Set H) :=
  hM.1

/-- The intrinsic `KreinSpace` structure on a regular subspace `M`, compatible with the induced
subspace topology and restricted inner product. -/
@[instance_reducible]
noncomputable def IsRegular.kreinSpace {M : _root_.Submodule ℂ H} (hM : IsRegular M) :
    KreinSpace M :=
  hM.2.choose

@[simp, grind =] theorem IsRegular.kreinSpace_kreinInner {M : _root_.Submodule ℂ H}
    (hM : IsRegular M) (x y : M) :
    @kreinInner M _ _ _ hM.kreinSpace x y = kreinInner (x : H) (y : H) :=
  hM.2.choose_spec x y

end RegularDefs

namespace AssocHilbert

section GramOp

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [KreinSpace H]

/-- The bounded self-adjoint Gram operator on the Hilbert image `M.map A.toCarrier.toLinearMap`
representing the restricted Kreĭn inner product of a closed subspace `M`. -/
noncomputable def gramOp (A : AssocHilbert H) (M : _root_.Submodule ℂ H)
    (hM : IsClosed (M : Set H)) :
    M.map A.toCarrier.toLinearMap →L[ℂ] M.map A.toCarrier.toLinearMap :=
  let U := M.map A.toCarrier.toLinearMap
  have : CompleteSpace U := ((A.isClosed_map_toCarrier_iff M).mpr hM).completeSpace_coe
  U.subtypeL.adjoint.comp (A.symmetryCLM.comp U.subtypeL)

theorem gramOp_def (A : AssocHilbert H) (M : _root_.Submodule ℂ H) (hM : IsClosed (M : Set H)) :
    let _ : CompleteSpace (M.map A.toCarrier.toLinearMap) :=
      ((A.isClosed_map_toCarrier_iff M).mpr hM).completeSpace_coe
    A.gramOp M hM = (M.map A.toCarrier.toLinearMap).subtypeL.adjoint.comp
      (A.symmetryCLM.comp (M.map A.toCarrier.toLinearMap).subtypeL) := by
  rfl

/-- Hilbert inner product of `A.gramOp M hM u` with `v` equals `kreinInner` of the underlying
elements of `H`. -/
@[grind =] theorem inner_gramOp (A : AssocHilbert H) (M : _root_.Submodule ℂ H)
    (hM : IsClosed (M : Set H)) (u v : M.map A.toCarrier.toLinearMap) :
    ⟪A.gramOp M hM u, v⟫_ℂ = kreinInner u.val.val v.val.val := by
  let U := M.map A.toCarrier.toLinearMap
  have : CompleteSpace U := ((A.isClosed_map_toCarrier_iff M).mpr hM).completeSpace_coe
  change ⟪U.subtypeL.adjoint (A.symmetryCLM (U.subtypeL u)), v⟫_ℂ = kreinInner u.val.val v.val.val
  rw [_root_.ContinuousLinearMap.adjoint_inner_left]
  have hu : u.val = A.toCarrier u.val.val := (Carrier.ext (A.val_toCarrier _)).symm
  have hv : v.val = A.toCarrier v.val.val := (Carrier.ext (A.val_toCarrier _)).symm
  change ⟪A.symmetryCLM u.val, v.val⟫_ℂ = kreinInner u.val.val v.val.val
  conv_lhs => rw [hu, hv]
  exact (A.kreinInner_eq_inner_symmetryCLM u.val.val v.val.val).symm

/-- The Gram operator `A.gramOp M hM` is Hilbert self-adjoint. -/
theorem isSelfAdjoint_gramOp (A : AssocHilbert H) (M : _root_.Submodule ℂ H)
    (hM : IsClosed (M : Set H)) :
    let _ : CompleteSpace (M.map A.toCarrier.toLinearMap) :=
      ((A.isClosed_map_toCarrier_iff M).mpr hM).completeSpace_coe
    IsSelfAdjoint (A.gramOp M hM) := by
  have : CompleteSpace (M.map A.toCarrier.toLinearMap) :=
    ((A.isClosed_map_toCarrier_iff M).mpr hM).completeSpace_coe
  rw [_root_.ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v
  change ⟪A.gramOp M hM u, v⟫_ℂ = ⟪u, A.gramOp M hM v⟫_ℂ
  rw [A.inner_gramOp M hM u v]
  calc kreinInner u.val.val v.val.val
      = starRingEnd ℂ (kreinInner v.val.val u.val.val) := (kreinInner_conj_symm _ _).symm
    _ = starRingEnd ℂ ⟪A.gramOp M hM v, u⟫_ℂ := by rw [A.inner_gramOp M hM v u]
    _ = ⟪u, A.gramOp M hM v⟫_ℂ := _root_.inner_conj_symm u (A.gramOp M hM v)

private lemma exists_polar_symmetry_of_isUnit
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (G : K →L[ℂ] K) (hG : IsUnit G) (hGsa : IsSelfAdjoint G) :
    ∃ (eK : K ≃L[ℂ] K) (J : K →L[ℂ] K),
      IsSelfAdjoint J ∧ J.comp J = 1 ∧ ∀ u v : K, ⟪J (eK u), eK v⟫_ℂ = ⟪G u, v⟫_ℂ := by
  have hGadj : G.adjoint = G := hGsa.adjoint_eq
  let P_mod : K →L[ℂ] K := G.modulus
  have hP : IsStrictlyPositive P_mod :=
    _root_.ContinuousLinearMap.isStrictlyPositive_modulus_of_isInvertible
      ⟨_root_.ContinuousLinearEquiv.unitsEquiv ℂ K hG.unit, rfl⟩
  have hP0 : 0 ≤ P_mod := _root_.ContinuousLinearMap.modulus_nonneg G
  have hPsa : IsSelfAdjoint P_mod := _root_.ContinuousLinearMap.isSelfAdjoint_modulus G
  have hGG : G * G = P_mod * P_mod := by
    have h1 := _root_.ContinuousLinearMap.modulus_comp_modulus G; rw [hGadj] at h1; exact h1.symm
  have hcommGP : Commute G P_mod := by
    refine _root_.ContinuousLinearMap.commute_modulus_of_commute ?_
    change G * (G.adjoint * G) = (G.adjoint * G) * G; rw [hGadj, mul_assoc]
  have hcommGSinv : Commute G (_root_.ContinuousLinearMap.invSqrt P_mod) := by
    rw [_root_.ContinuousLinearMap.invSqrt_def]
    exact (Commute.cfc_real hcommGP.symm (fun t : ℝ ↦ (Real.sqrt t)⁻¹)).symm
  have hsqrt_eq : CFC.sqrt P_mod = P_mod * _root_.ContinuousLinearMap.invSqrt P_mod := by
    calc CFC.sqrt P_mod
        = (CFC.sqrt P_mod * CFC.sqrt P_mod) * _root_.ContinuousLinearMap.invSqrt P_mod := by
          rw [mul_assoc, show CFC.sqrt P_mod * _root_.ContinuousLinearMap.invSqrt P_mod = 1 from
            _root_.ContinuousLinearMap.cfcSqrt_comp_invSqrt hP, mul_one]
      _ = P_mod * _root_.ContinuousLinearMap.invSqrt P_mod := by
          rw [show CFC.sqrt P_mod * CFC.sqrt P_mod = P_mod from
            _root_.ContinuousLinearMap.cfcSqrt_comp_cfcSqrt hP0]
  have hcommGS : Commute G (CFC.sqrt P_mod) := hsqrt_eq ▸ Commute.mul_right hcommGP hcommGSinv
  let Pinv : K →L[ℂ] K :=
    (_root_.ContinuousLinearMap.invSqrt P_mod).comp (_root_.ContinuousLinearMap.invSqrt P_mod)
  have hPPinv : P_mod * Pinv = 1 :=
    _root_.ContinuousLinearMap.self_comp_invSqrt_comp_invSqrt hP
  have hPinvP : Pinv * P_mod = 1 :=
    _root_.ContinuousLinearMap.invSqrt_comp_invSqrt_comp_self hP
  have hcommGPinv : Commute G Pinv := Commute.mul_right hcommGSinv hcommGSinv
  let J : K →L[ℂ] K := G.comp Pinv
  have hJsq : J.comp J = 1 := by
    change (G * Pinv) * (G * Pinv) = 1
    calc (G * Pinv) * (G * Pinv) = G * (Pinv * G) * Pinv := by simp only [mul_assoc]
      _ = G * (G * Pinv) * Pinv := by rw [hcommGPinv.symm.eq]
      _ = (G * G) * Pinv * Pinv := by simp only [mul_assoc]
      _ = (P_mod * P_mod) * Pinv * Pinv := by rw [hGG]
      _ = P_mod * (P_mod * Pinv) * Pinv := by simp only [mul_assoc]
      _ = 1 := by rw [hPPinv, mul_one, hPPinv]
  have hJsa : IsSelfAdjoint J := by
    rw [_root_.ContinuousLinearMap.isSelfAdjoint_iff']
    change (G.comp ((_root_.ContinuousLinearMap.invSqrt P_mod).comp
      (_root_.ContinuousLinearMap.invSqrt P_mod))).adjoint = G * Pinv
    rw [_root_.ContinuousLinearMap.adjoint_comp, _root_.ContinuousLinearMap.adjoint_comp,
      _root_.ContinuousLinearMap.adjoint_invSqrt, hGadj]
    exact hcommGPinv.symm.eq
  have hcommJS : Commute J (CFC.sqrt P_mod) := by
    have h1 : (_root_.ContinuousLinearMap.invSqrt P_mod).comp (CFC.sqrt P_mod) =
        (CFC.sqrt P_mod).comp (_root_.ContinuousLinearMap.invSqrt P_mod) := by
      rw [_root_.ContinuousLinearMap.invSqrt_comp_cfcSqrt hP,
        _root_.ContinuousLinearMap.cfcSqrt_comp_invSqrt hP]
    exact Commute.mul_left hcommGS (Commute.mul_left h1 h1)
  have hJP : J.comp P_mod = G := by
    change (G * Pinv) * P_mod = G; rw [mul_assoc, hPinvP, mul_one]
  refine ⟨_root_.ContinuousLinearMap.cfcSqrtEquiv hP, J, hJsa, hJsq, fun u v ↦ ?_⟩
  have hex : (_root_.ContinuousLinearMap.cfcSqrtEquiv hP) u = (CFC.sqrt P_mod) u :=
    _root_.ContinuousLinearMap.cfcSqrtEquiv_apply hP u
  have hey : (_root_.ContinuousLinearMap.cfcSqrtEquiv hP) v = (CFC.sqrt P_mod) v :=
    _root_.ContinuousLinearMap.cfcSqrtEquiv_apply hP v
  have h1 : J ((CFC.sqrt P_mod) u) = (CFC.sqrt P_mod) (J u) :=
    DFunLike.congr_fun hcommJS.eq u
  have h2 : ⟪(CFC.sqrt P_mod) (J u), (CFC.sqrt P_mod) v⟫_ℂ = ⟪J u, P_mod v⟫_ℂ :=
    (_root_.ContinuousLinearMap.inner_apply_eq_inner_cfcSqrt hP0 (J u) v).symm
  have h3 : ⟪J u, P_mod v⟫_ℂ = ⟪P_mod (J u), v⟫_ℂ := (hPsa.isSymmetric (J u) v).symm
  have hPJ : P_mod (J u) = G u := by
    have hcommPJ : P_mod.comp J = J.comp P_mod := by
      change P_mod * (G * Pinv) = (G * Pinv) * P_mod
      calc P_mod * (G * Pinv) = (P_mod * G) * Pinv := (mul_assoc _ _ _).symm
        _ = G * (P_mod * Pinv) := by rw [hcommGP.symm.eq, mul_assoc]
        _ = G := by rw [hPPinv, mul_one]
        _ = G * (Pinv * P_mod) := by rw [hPinvP, mul_one]
        _ = (G * Pinv) * P_mod := (mul_assoc _ _ _).symm
    calc P_mod (J u) = (P_mod.comp J) u := rfl
      _ = (J.comp P_mod) u := by rw [hcommPJ]
      _ = G u := by rw [hJP]
  rw [hex, hey, h1, h2, h3, hPJ]

/-- Polar-decomposition construction: if a closed subspace `M` has an invertible (`IsUnit`)
Hilbert Gram operator `A.gramOp M hM`, then `M` is regular. -/
theorem isRegular_of_isUnit_gramOp (A : AssocHilbert H) {M : _root_.Submodule ℂ H}
    (hM : IsClosed (M : Set H)) (hG : IsUnit (A.gramOp M hM)) : IsRegular M := by
  let U := M.map A.toCarrier.toLinearMap
  have : CompleteSpace U := ((A.isClosed_map_toCarrier_iff M).mpr hM).completeSpace_coe
  refine ⟨hM, ?_⟩
  obtain ⟨eK, J, hJsa, hJsq, heK⟩ :=
    exists_polar_symmetry_of_isUnit (A.gramOp M hM) hG (A.isSelfAdjoint_gramOp M hM)
  let e : M ≃L[ℂ] U := (submoduleToCarrierEquiv A M).trans eK
  refine ⟨kreinSpaceOfCLESymmetry e J hJsa hJsq, fun x y ↦ ?_⟩
  let ux : U := submoduleToCarrierEquiv A M x
  let uy : U := submoduleToCarrierEquiv A M y
  change ⟪J (e x), e y⟫_ℂ = kreinInner (x : H) (y : H)
  change ⟪J (eK ux), eK uy⟫_ℂ = kreinInner (x : H) (y : H)
  rw [heK ux uy, A.inner_gramOp M hM ux uy]
  dsimp [ux, uy, submoduleToCarrierEquiv]
  rw [A.val_toCarrier, A.val_toCarrier]

/-- If a closed subspace `M` has a bijective Hilbert Gram operator `A.gramOp M hM`, then `M` is
regular. -/
theorem isRegular_of_bijective_gramOp (A : AssocHilbert H) {M : _root_.Submodule ℂ H}
    (hM : IsClosed (M : Set H)) (hG : Function.Bijective (A.gramOp M hM)) : IsRegular M := by
  have hc : CompleteSpace (M.map A.toCarrier.toLinearMap) :=
    ((A.isClosed_map_toCarrier_iff M).mpr hM).completeSpace_coe
  let eG := _root_.ContinuousLinearEquiv.ofBijective (A.gramOp M hM)
    (LinearMap.ker_eq_bot.mpr hG.1) (LinearMap.range_eq_top.mpr hG.2)
  exact A.isRegular_of_isUnit_gramOp hM
    ⟨{ val := A.gramOp M hM, inv := eG.symm.toContinuousLinearMap
       val_inv := _root_.ContinuousLinearMap.ext fun u ↦ eG.apply_symm_apply u
       inv_val := _root_.ContinuousLinearMap.ext fun u ↦ eG.symm_apply_apply u }, rfl⟩

end GramOp

end AssocHilbert

end KreinSpace

namespace ContinuousLinearMap

section KreinProjRange

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [KreinSpace H]

/-- The range of any Kreĭn projection is closed. -/
theorem IsKreinProj.isClosed_range {P : H →L[ℂ] H} (hP : IsKreinProj P) :
    IsClosed (LinearMap.range P.toLinearMap : Set H) := by
  rw [IsIdempotentElem.range_eq_ker_id_sub hP.isIdempotentElem]
  exact isClosed_singleton.preimage (_root_.ContinuousLinearMap.id ℂ H - P).continuous

/-- The kernel of any Kreĭn projection equals the Kreĭn orthogonal complement of its range. -/
theorem IsKreinProj.ker_eq_kreinOrthogonal_range {P : H →L[ℂ] H} (hP : IsKreinProj P) :
    LinearMap.ker P.toLinearMap = Submodule.kreinOrthogonal (LinearMap.range P.toLinearMap) := by
  have h := ker_kreinAdjoint P; rwa [hP.isKreinSelfAdjoint.kreinAdjoint_eq] at h

/-- Two Kreĭn projections with the same range are equal. -/
theorem IsKreinProj.eq_of_range_eq {P₁ P₂ : H →L[ℂ] H} (h₁ : IsKreinProj P₁)
    (h₂ : IsKreinProj P₂) (hr : LinearMap.range P₁.toLinearMap = LinearMap.range P₂.toLinearMap) :
    P₁ = P₂ := by
  have hex := KreinSpace.existsUnique_isIdempotentElem_range_ker h₁.isClosed_range
    (Submodule.isClosed_kreinOrthogonal (LinearMap.range P₁.toLinearMap))
    (by rw [← h₁.ker_eq_kreinOrthogonal_range]
        exact IsIdempotentElem.disjoint_range_ker h₁.isIdempotentElem)
    (by rw [← h₁.ker_eq_kreinOrthogonal_range]
        exact IsIdempotentElem.range_sup_ker h₁.isIdempotentElem)
  exact hex.unique ⟨h₁.isIdempotentElem, rfl, h₁.ker_eq_kreinOrthogonal_range⟩
    ⟨h₂.isIdempotentElem, hr.symm, by rw [h₂.ker_eq_kreinOrthogonal_range, hr]⟩

private lemma bijective_gramOp_of_isKreinProj (A : AssocHilbert H) {P : H →L[ℂ] H}
    (hP : IsKreinProj P) :
    Function.Bijective (A.gramOp (LinearMap.range P.toLinearMap) hP.isClosed_range) := by
  let M := LinearMap.range P.toLinearMap
  have hM : IsClosed (M : Set H) := hP.isClosed_range
  refine ⟨?_, ?_⟩
  · intro u₁ u₂ hu
    have h0 : A.gramOp M hM (u₁ - u₂) = 0 := by rw [map_sub, hu, sub_self]
    let d : H := (u₁ - u₂).val.val
    have hdM : d ∈ M := by
      obtain ⟨y, hy, hyval⟩ := (u₁ - u₂).2
      have : d = y := (congrArg AssocHilbert.Carrier.val hyval.symm).trans (A.val_toCarrier y)
      rwa [this]
    have hdO : d ∈ Submodule.kreinOrthogonal M := Submodule.mem_kreinOrthogonal_iff'.mpr
      fun y hy ↦ by
        let v : M.map A.toCarrier.toLinearMap :=
          ⟨A.toCarrier y, _root_.Submodule.mem_map_of_mem hy⟩
        have hinner := A.inner_gramOp M hM (u₁ - u₂) v
        rw [h0, _root_.inner_zero_left, A.val_toCarrier] at hinner
        exact hinner.symm
    have hdisj : Disjoint M (Submodule.kreinOrthogonal M) := by
      rw [← hP.ker_eq_kreinOrthogonal_range]
      exact IsIdempotentElem.disjoint_range_ker hP.isIdempotentElem
    apply Subtype.ext; apply AssocHilbert.Carrier.ext
    exact sub_eq_zero.mp (_root_.Submodule.disjoint_def.mp hdisj d hdM hdO)
  · intro w
    let z : H := A.symmetry w.val.val
    let u : M.map A.toCarrier.toLinearMap :=
      ⟨A.toCarrier (P z), _root_.Submodule.mem_map_of_mem (LinearMap.mem_range_self _ z)⟩
    refine ⟨u, ?_⟩
    have : CompleteSpace (M.map A.toCarrier.toLinearMap) :=
      ((A.isClosed_map_toCarrier_iff M).mpr hM).completeSpace_coe
    refine ext_inner_right ℂ fun v ↦ ?_
    rw [A.inner_gramOp M hM u v]
    obtain ⟨y, hyM, hyv⟩ := v.2
    have huy : u.val.val = P z := A.val_toCarrier (P z)
    have hvy : v.val.val = y :=
      (congrArg AssocHilbert.Carrier.val hyv.symm).trans (A.val_toCarrier y)
    have hPy : P y = y := by
      obtain ⟨t, rfl⟩ := hyM; exact IsIdempotentElem.apply_idem hP.isIdempotentElem t
    have hwy : A.toCarrier w.val.val = w.val := by
      rw [← A.toCarrier_symm_apply w.val, A.toCarrier.apply_symm_apply]
    rw [huy, hvy, hP.isKreinSelfAdjoint.kreinInner_eq z y, hPy, A.kreinInner_eq_assoc_inner,
      A.symmetry_symmetry, A.inner_def, hwy]
    exact congrArg (⟪(w : A.Carrier), ·⟫_ℂ) hyv

/-- The range of every Kreĭn projection is a regular subspace. -/
theorem IsKreinProj.isRegular_range {P : H →L[ℂ] H} (hP : IsKreinProj P) :
    IsRegular (LinearMap.range P.toLinearMap) := by
  obtain ⟨A⟩ := nonempty_assocHilbert H
  exact A.isRegular_of_bijective_gramOp hP.isClosed_range (bijective_gramOp_of_isKreinProj A hP)

end KreinProjRange

end ContinuousLinearMap

namespace KreinSpace

section Characterizations

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [KreinSpace H]

/-- If `M` is closed and `M ⊔ Submodule.kreinOrthogonal M = ⊤`, then `M` and
`Submodule.kreinOrthogonal M` are automatically disjoint. -/
theorem disjoint_kreinOrthogonal_of_isClosed_of_sup_eq_top {M : _root_.Submodule ℂ H}
    (hM : IsClosed (M : Set H)) (hsup : M ⊔ Submodule.kreinOrthogonal M = ⊤) :
    Disjoint M (Submodule.kreinOrthogonal M) := by
  rw [disjoint_iff]
  calc M ⊓ Submodule.kreinOrthogonal M
      = Submodule.kreinOrthogonal (Submodule.kreinOrthogonal M) ⊓
          Submodule.kreinOrthogonal M := by
        rw [Submodule.kreinOrthogonal_kreinOrthogonal_eq_self hM]
    _ = Submodule.kreinOrthogonal (Submodule.kreinOrthogonal M ⊔ M) :=
        (Submodule.kreinOrthogonal_sup _ _).symm
    _ = Submodule.kreinOrthogonal (⊤ : _root_.Submodule ℂ H) := by rw [sup_comm, hsup]
    _ = ⊥ := Submodule.kreinOrthogonal_top

/-- If `M` is closed and `M ⊔ Submodule.kreinOrthogonal M = ⊤`, there exists a unique Kreĭn
projection with range `M`. -/
theorem existsUnique_isKreinProj_of_isClosed_of_sup_eq_top {M : _root_.Submodule ℂ H}
    (hM : IsClosed (M : Set H)) (hsup : M ⊔ Submodule.kreinOrthogonal M = ⊤) :
    ∃! P : H →L[ℂ] H,
      ContinuousLinearMap.IsKreinProj P ∧ LinearMap.range P.toLinearMap = M := by
  have hd := disjoint_kreinOrthogonal_of_isClosed_of_sup_eq_top hM hsup
  obtain ⟨P, ⟨hidem, hr, hk⟩, _⟩ :=
    existsUnique_isIdempotentElem_range_ker hM (Submodule.isClosed_kreinOrthogonal M) hd hsup
  have hsa : ContinuousLinearMap.IsKreinSelfAdjoint P := by
    rw [ContinuousLinearMap.isKreinSelfAdjoint_iff_kreinInner]; intro x y
    have hx : x - P x ∈ Submodule.kreinOrthogonal M := by
      rw [← hk, LinearMap.mem_ker, _root_.ContinuousLinearMap.coe_coe, map_sub,
        ContinuousLinearMap.IsIdempotentElem.apply_idem hidem, sub_self]
    have hy : y - P y ∈ Submodule.kreinOrthogonal M := by
      rw [← hk, LinearMap.mem_ker, _root_.ContinuousLinearMap.coe_coe, map_sub,
        ContinuousLinearMap.IsIdempotentElem.apply_idem hidem, sub_self]
    have h1 : kreinInner (P x) (y - P y) = 0 :=
      Submodule.mem_kreinOrthogonal_iff.mp hy (P x) (hr ▸ LinearMap.mem_range_self _ x)
    have h2 : kreinInner (x - P x) (P y) = 0 :=
      Submodule.mem_kreinOrthogonal_iff'.mp hx (P y) (hr ▸ LinearMap.mem_range_self _ y)
    calc kreinInner (P x) y
        = kreinInner (P x) (P y + (y - P y)) := by rw [add_sub_cancel]
      _ = kreinInner (P x) (P y) + kreinInner (x - P x) (P y) := by
          rw [kreinInner_add_right, h1, h2]
      _ = kreinInner x (P y) := by rw [← kreinInner_add_left, add_sub_cancel]
  have hP : ContinuousLinearMap.IsKreinProj P :=
    ContinuousLinearMap.isKreinProj_iff.mpr ⟨hidem, hsa⟩
  exact ⟨P, ⟨hP, hr⟩, fun Q ⟨hQ, hrQ⟩ ↦ hQ.eq_of_range_eq hP (hrQ.trans hr.symm)⟩

/-- Every regular subspace `M` decomposes `H` as `M ⊔ Submodule.kreinOrthogonal M = ⊤`. -/
theorem IsRegular.sup_kreinOrthogonal {M : _root_.Submodule ℂ H} (hM : IsRegular M) :
    M ⊔ Submodule.kreinOrthogonal M = ⊤ := by
  let _ : KreinSpace M := hM.kreinSpace
  let ιM : M →L[ℂ] H := M.subtypeL
  let πM : H →L[ℂ] M := ContinuousLinearMap.kreinAdjoint ιM
  rw [eq_top_iff]; intro z _
  have hz2 : z - (πM z : H) ∈ Submodule.kreinOrthogonal M := by
    rw [Submodule.mem_kreinOrthogonal_iff]; intro y hy
    rw [kreinInner_sub_right, sub_eq_zero]
    calc kreinInner y z = kreinInner (ιM ⟨y, hy⟩) z := rfl
      _ = @kreinInner M _ _ _ hM.kreinSpace ⟨y, hy⟩ (πM z) :=
          ContinuousLinearMap.kreinInner_kreinAdjoint_right ιM ⟨y, hy⟩ z
      _ = kreinInner y (πM z : H) := hM.kreinSpace_kreinInner ⟨y, hy⟩ (πM z)
  rw [← add_sub_cancel (πM z : H) z]; exact _root_.Submodule.add_mem_sup (πM z).2 hz2

/-- Every regular subspace is disjoint from its Kreĭn orthogonal complement. -/
theorem IsRegular.disjoint_kreinOrthogonal {M : _root_.Submodule ℂ H} (hM : IsRegular M) :
    Disjoint M (Submodule.kreinOrthogonal M) :=
  disjoint_kreinOrthogonal_of_isClosed_of_sup_eq_top hM.isClosed hM.sup_kreinOrthogonal

/-- Every regular subspace is nondegenerate. -/
theorem IsRegular.isNondegenerate {M : _root_.Submodule ℂ H} (hM : IsRegular M) :
    IsNondegenerate M :=
  disjoint_kreinOrthogonal_iff_isNondegenerate.mp hM.disjoint_kreinOrthogonal

@[grind =] theorem IsRegular.isotropicPart_eq_bot {M : _root_.Submodule ℂ H} (hM : IsRegular M) :
    Submodule.isotropicPart M = ⊥ :=
  isNondegenerate_iff.mp hM.isNondegenerate

/-- Every regular subspace admits a unique Kreĭn projection with range `M`. -/
theorem IsRegular.existsUnique_isKreinProj {M : _root_.Submodule ℂ H} (hM : IsRegular M) :
    ∃! P : H →L[ℂ] H,
      ContinuousLinearMap.IsKreinProj P ∧ LinearMap.range P.toLinearMap = M :=
  existsUnique_isKreinProj_of_isClosed_of_sup_eq_top hM.isClosed hM.sup_kreinOrthogonal

/-- The unique Kreĭn projection onto a regular subspace `M`. -/
noncomputable def IsRegular.proj {M : _root_.Submodule ℂ H} (hM : IsRegular M) : H →L[ℂ] H :=
  hM.existsUnique_isKreinProj.choose

theorem IsRegular.proj_isKreinProj {M : _root_.Submodule ℂ H} (hM : IsRegular M) :
    ContinuousLinearMap.IsKreinProj hM.proj :=
  hM.existsUnique_isKreinProj.choose_spec.1.1

theorem IsRegular.proj_isIdempotentElem {M : _root_.Submodule ℂ H} (hM : IsRegular M) :
    IsIdempotentElem hM.proj :=
  hM.proj_isKreinProj.isIdempotentElem

theorem IsRegular.proj_isKreinSelfAdjoint {M : _root_.Submodule ℂ H} (hM : IsRegular M) :
    ContinuousLinearMap.IsKreinSelfAdjoint hM.proj :=
  hM.proj_isKreinProj.isKreinSelfAdjoint

@[simp, grind =] theorem IsRegular.kreinAdjoint_proj {M : _root_.Submodule ℂ H}
    (hM : IsRegular M) :
    ContinuousLinearMap.kreinAdjoint hM.proj = hM.proj :=
  hM.proj_isKreinSelfAdjoint.kreinAdjoint_eq

@[simp, grind =] theorem IsRegular.proj_comp_self {M : _root_.Submodule ℂ H} (hM : IsRegular M) :
    hM.proj.comp hM.proj = hM.proj :=
  ContinuousLinearMap.IsIdempotentElem.comp_self hM.proj_isIdempotentElem

@[simp, grind =] theorem IsRegular.proj_idem {M : _root_.Submodule ℂ H} (hM : IsRegular M)
    (x : H) :
    hM.proj (hM.proj x) = hM.proj x :=
  ContinuousLinearMap.IsIdempotentElem.apply_idem hM.proj_isIdempotentElem x

@[simp, grind =] theorem IsRegular.range_proj {M : _root_.Submodule ℂ H} (hM : IsRegular M) :
    LinearMap.range hM.proj.toLinearMap = M :=
  hM.existsUnique_isKreinProj.choose_spec.1.2

@[simp, grind =] theorem IsRegular.ker_proj {M : _root_.Submodule ℂ H} (hM : IsRegular M) :
    LinearMap.ker hM.proj.toLinearMap = Submodule.kreinOrthogonal M := by
  rw [hM.proj_isKreinProj.ker_eq_kreinOrthogonal_range, hM.range_proj]

/-- Characterization of `hM.proj` as the unique Kreĭn projection with range `M`. -/
theorem IsRegular.eq_proj_iff {M : _root_.Submodule ℂ H} (hM : IsRegular M) {P : H →L[ℂ] H} :
    P = hM.proj ↔ ContinuousLinearMap.IsKreinProj P ∧ LinearMap.range P.toLinearMap = M :=
  ⟨fun h ↦ h ▸ ⟨hM.proj_isKreinProj, hM.range_proj⟩,
    fun h ↦ hM.existsUnique_isKreinProj.unique h ⟨hM.proj_isKreinProj, hM.range_proj⟩⟩

theorem IsRegular.proj_apply_mem {M : _root_.Submodule ℂ H} (hM : IsRegular M) (x : H) :
    hM.proj x ∈ M :=
  Eq.mp (congrArg (hM.proj x ∈ ·) hM.range_proj) (LinearMap.mem_range_self hM.proj.toLinearMap x)

theorem IsRegular.proj_eq_self_of_mem {M : _root_.Submodule ℂ H} (hM : IsRegular M) {x : H}
    (hx : x ∈ M) : hM.proj x = x := by
  obtain ⟨y, hy⟩ := (hM.range_proj.symm ▸ hx : x ∈ LinearMap.range hM.proj.toLinearMap)
  rw [← hy]; exact hM.proj_idem y

@[simp] theorem IsRegular.proj_eq_self_iff {M : _root_.Submodule ℂ H} (hM : IsRegular M)
    {x : H} : hM.proj x = x ↔ x ∈ M :=
  ⟨fun h ↦ h ▸ hM.proj_apply_mem x, hM.proj_eq_self_of_mem⟩

theorem IsRegular.proj_eq_zero_of_mem_kreinOrthogonal {M : _root_.Submodule ℂ H}
    (hM : IsRegular M) {x : H} (hx : x ∈ Submodule.kreinOrthogonal M) : hM.proj x = 0 := by
  rw [← hM.ker_proj, LinearMap.mem_ker] at hx; exact hx

@[simp] theorem IsRegular.proj_eq_zero_iff {M : _root_.Submodule ℂ H} (hM : IsRegular M)
    {x : H} : hM.proj x = 0 ↔ x ∈ Submodule.kreinOrthogonal M := by
  rw [← hM.ker_proj, LinearMap.mem_ker]; rfl

theorem IsRegular.sub_proj_mem_kreinOrthogonal {M : _root_.Submodule ℂ H} (hM : IsRegular M)
    (x : H) :
    x - hM.proj x ∈ Submodule.kreinOrthogonal M := by
  rw [← hM.proj_eq_zero_iff, map_sub, hM.proj_idem, sub_self]

/-- Characterization of regular subspaces by closedness and
`M ⊔ Submodule.kreinOrthogonal M = ⊤`. -/
theorem isRegular_iff_isClosed_and_sup_kreinOrthogonal {M : _root_.Submodule ℂ H} :
    IsRegular M ↔ IsClosed (M : Set H) ∧ M ⊔ Submodule.kreinOrthogonal M = ⊤ :=
  ⟨fun hM ↦ ⟨hM.isClosed, hM.sup_kreinOrthogonal⟩, fun ⟨hM, hsup⟩ ↦ by
    obtain ⟨_, ⟨hP, hr⟩, _⟩ := existsUnique_isKreinProj_of_isClosed_of_sup_eq_top hM hsup
    exact hr ▸ hP.isRegular_range⟩

/-- Characterization of regular subspaces as ranges of Kreĭn projections. -/
theorem isRegular_iff_exists_isKreinProj {M : _root_.Submodule ℂ H} :
    IsRegular M ↔
      ∃ P : H →L[ℂ] H, ContinuousLinearMap.IsKreinProj P ∧ LinearMap.range P.toLinearMap = M :=
  ⟨fun hM ↦ ⟨hM.proj, hM.proj_isKreinProj, hM.range_proj⟩,
    fun ⟨_, hP, hr⟩ ↦ hr ▸ hP.isRegular_range⟩

/-- Characterization of regular subspaces by unique existence of a Kreĭn projection. -/
theorem isRegular_iff_existsUnique_isKreinProj {M : _root_.Submodule ℂ H} :
    IsRegular M ↔
      ∃! P : H →L[ℂ] H, ContinuousLinearMap.IsKreinProj P ∧ LinearMap.range P.toLinearMap = M :=
  ⟨IsRegular.existsUnique_isKreinProj, fun ⟨_, ⟨hP, hr⟩, _⟩ ↦ hr ▸ hP.isRegular_range⟩

/-- A closed subspace `M` is regular if and only if its Hilbert Gram operator is bijective. -/
theorem AssocHilbert.isRegular_iff_bijective_gramOp (A : AssocHilbert H)
    {M : _root_.Submodule ℂ H} (hM : IsClosed (M : Set H)) :
    IsRegular M ↔ Function.Bijective (A.gramOp M hM) := by
  refine ⟨fun hreg ↦ ?_, A.isRegular_of_bijective_gramOp hM⟩
  have hbij := ContinuousLinearMap.bijective_gramOp_of_isKreinProj A hreg.proj_isKreinProj
  have hr : LinearMap.range hreg.proj.toLinearMap = M := hreg.range_proj
  revert hM; rw [← hr]; intro _; exact hbij

/-- A closed subspace `M` is regular if and only if its Hilbert Gram operator is invertible. -/
theorem AssocHilbert.isRegular_iff_isUnit_gramOp (A : AssocHilbert H) {M : _root_.Submodule ℂ H}
    (hM : IsClosed (M : Set H)) :
    IsRegular M ↔ IsUnit (A.gramOp M hM) := by
  refine ⟨fun hreg ↦ ?_, A.isRegular_of_isUnit_gramOp hM⟩
  have hc : CompleteSpace (M.map A.toCarrier.toLinearMap) :=
    ((A.isClosed_map_toCarrier_iff M).mpr hM).completeSpace_coe
  have hbij := (A.isRegular_iff_bijective_gramOp hM).mp hreg
  let eG := _root_.ContinuousLinearEquiv.ofBijective (A.gramOp M hM)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  exact ⟨{ val := A.gramOp M hM, inv := eG.symm.toContinuousLinearMap
           val_inv := _root_.ContinuousLinearMap.ext fun u ↦ eG.apply_symm_apply u
           inv_val := _root_.ContinuousLinearMap.ext fun u ↦ eG.symm_apply_apply u }, rfl⟩

/-- The zero subspace `⊥` is regular. -/
@[simp] theorem isRegular_bot : IsRegular (⊥ : _root_.Submodule ℂ H) :=
  isRegular_iff_exists_isKreinProj.mpr ⟨0,
    ContinuousLinearMap.isKreinProj_iff_kreinAdjoint.mpr
      ⟨IsIdempotentElem.zero, ContinuousLinearMap.kreinAdjoint_zero⟩, LinearMap.range_zero⟩

/-- The full space `⊤` is regular. -/
@[simp] theorem isRegular_top : IsRegular (⊤ : _root_.Submodule ℂ H) :=
  isRegular_iff_exists_isKreinProj.mpr ⟨_root_.ContinuousLinearMap.id ℂ H,
    ContinuousLinearMap.isKreinProj_iff_kreinAdjoint.mpr
      ⟨IsIdempotentElem.one, ContinuousLinearMap.kreinAdjoint_id⟩, LinearMap.range_id⟩

@[simp, grind =] theorem proj_bot : (isRegular_bot (H := H)).proj = 0 := by
  symm; rw [IsRegular.eq_proj_iff]
  exact ⟨ContinuousLinearMap.isKreinProj_iff_kreinAdjoint.mpr
    ⟨IsIdempotentElem.zero, ContinuousLinearMap.kreinAdjoint_zero⟩, LinearMap.range_zero⟩

@[simp, grind =] theorem proj_top :
    (isRegular_top (H := H)).proj = _root_.ContinuousLinearMap.id ℂ H := by
  symm; rw [IsRegular.eq_proj_iff]
  exact ⟨ContinuousLinearMap.isKreinProj_iff_kreinAdjoint.mpr
    ⟨IsIdempotentElem.one, ContinuousLinearMap.kreinAdjoint_id⟩, LinearMap.range_id⟩

/-- The Kreĭn orthogonal complement of a regular subspace is regular, with projection `id - P`. -/
theorem IsRegular.kreinOrthogonal {M : _root_.Submodule ℂ H} (hM : IsRegular M) :
    IsRegular (Submodule.kreinOrthogonal M) :=
  isRegular_iff_exists_isKreinProj.mpr ⟨_root_.ContinuousLinearMap.id ℂ H - hM.proj,
    hM.proj_isKreinProj.id_sub,
    by rw [← ContinuousLinearMap.IsIdempotentElem.ker_eq_range_id_sub hM.proj_isIdempotentElem,
      hM.ker_proj]⟩

@[simp, grind =] theorem IsRegular.proj_kreinOrthogonal {M : _root_.Submodule ℂ H}
    (hM : IsRegular M) :
    hM.kreinOrthogonal.proj = _root_.ContinuousLinearMap.id ℂ H - hM.proj := by
  symm; rw [IsRegular.eq_proj_iff]
  exact ⟨hM.proj_isKreinProj.id_sub,
    by rw [← ContinuousLinearMap.IsIdempotentElem.ker_eq_range_id_sub hM.proj_isIdempotentElem,
      hM.ker_proj]⟩

/-- A closed subspace `M` is regular if and only if `Submodule.kreinOrthogonal M` is regular. -/
theorem isRegular_kreinOrthogonal_iff {M : _root_.Submodule ℂ H} (hM : IsClosed (M : Set H)) :
    IsRegular (Submodule.kreinOrthogonal M) ↔ IsRegular M :=
  ⟨fun hO ↦ by
    have := hO.kreinOrthogonal
    rwa [Submodule.kreinOrthogonal_kreinOrthogonal_eq_self hM] at this,
   IsRegular.kreinOrthogonal⟩

/-- If an associated fundamental symmetry leaves `M` invariant, it also leaves
`Submodule.kreinOrthogonal M` invariant. -/
theorem AssocHilbert.symmetry_mem_kreinOrthogonal_of_symmetry_mem (A : AssocHilbert H)
    {M : _root_.Submodule ℂ H} (hinv : ∀ x ∈ M, A.symmetry x ∈ M) {y : H}
    (hy : y ∈ Submodule.kreinOrthogonal M) : A.symmetry y ∈ Submodule.kreinOrthogonal M := by
  rw [Submodule.mem_kreinOrthogonal_iff] at hy ⊢; intro x hx
  rw [A.kreinInner_eq_assoc_inner, ← A.assoc_inner_symmetry_left (A.symmetry x) y,
    A.symmetry_symmetry, ← A.symmetry_symmetry x, ← A.kreinInner_eq_assoc_inner]
  exact hy (A.symmetry x) (hinv x hx)

/-- If an associated fundamental symmetry leaves `M` invariant, then `M` and
`Submodule.kreinOrthogonal M` are Hilbert-orthogonal in `A`. -/
theorem AssocHilbert.inner_eq_zero_of_symmetry_mem (A : AssocHilbert H) {M : _root_.Submodule ℂ H}
    (hinv : ∀ x ∈ M, A.symmetry x ∈ M) {x y : H} (hx : x ∈ M)
    (hy : y ∈ Submodule.kreinOrthogonal M) :
    A.inner x y = 0 := by
  rw [← A.symmetry_symmetry x, ← A.kreinInner_eq_assoc_inner]
  exact Submodule.mem_kreinOrthogonal_iff.mp hy (A.symmetry x) (hinv x hx)

/-- Every regular subspace `M` admits an associated Hilbert structure whose fundamental symmetry
leaves `M` invariant. -/
theorem IsRegular.exists_assocHilbert_symmetry_mem {M : _root_.Submodule ℂ H} (hM : IsRegular M) :
    ∃ A : AssocHilbert H, ∀ x ∈ M, A.symmetry x ∈ M := by
  let hN := hM.kreinOrthogonal
  let _ := hM.kreinSpace; let _ := hN.kreinSpace
  obtain ⟨A₁⟩ := @nonempty_assocHilbert M _ _ _ hM.kreinSpace
  obtain ⟨A₂⟩ := @nonempty_assocHilbert (Submodule.kreinOrthogonal M) _ _ _ hN.kreinSpace
  let P := hM.proj; let Q := _root_.ContinuousLinearMap.id ℂ H - P
  have hQmem (x : H) : Q x ∈ Submodule.kreinOrthogonal M := hM.sub_proj_mem_kreinOrthogonal x
  let pM : H →L[ℂ] M :=
    { toLinearMap := { toFun := fun x ↦ ⟨P x, hM.proj_apply_mem x⟩
                       map_add' := fun x y ↦ Subtype.ext (map_add P x y)
                       map_smul' := fun c x ↦ Subtype.ext (map_smul P c x) }
      cont := P.continuous.subtype_mk _ }
  let pN : H →L[ℂ] Submodule.kreinOrthogonal M :=
    { toLinearMap := { toFun := fun x ↦ ⟨Q x, hQmem x⟩
                       map_add' := fun x y ↦ Subtype.ext (map_add Q x y)
                       map_smul' := fun c x ↦ Subtype.ext (map_smul Q c x) }
      cont := Q.continuous.subtype_mk _ }
  let K := WithLp 2 (A₁.Carrier × A₂.Carrier)
  let pe := WithLp.prodContinuousLinearEquiv 2 ℂ A₁.Carrier A₂.Carrier
  let fwd : H →L[ℂ] K := pe.symm.toContinuousLinearMap.comp
    ((A₁.toCarrier.toContinuousLinearMap.comp pM).prod
      (A₂.toCarrier.toContinuousLinearMap.comp pN))
  let bwd : K →L[ℂ] H :=
    (M.subtypeL.comp A₁.toCarrier.symm.toContinuousLinearMap).comp
      ((_root_.ContinuousLinearMap.fst ℂ A₁.Carrier A₂.Carrier).comp pe.toContinuousLinearMap) +
    ((Submodule.kreinOrthogonal M).subtypeL.comp A₂.toCarrier.symm.toContinuousLinearMap).comp
      ((_root_.ContinuousLinearMap.snd ℂ A₁.Carrier A₂.Carrier).comp pe.toContinuousLinearMap)
  have hleft (x : H) : bwd (fwd x) = x := by
    simp only [bwd, fwd, add_apply, _root_.ContinuousLinearMap.comp_apply,
      _root_.ContinuousLinearEquiv.coe_coe, _root_.Submodule.coe_subtypeL,
      _root_.Submodule.coe_subtype, _root_.ContinuousLinearMap.coe_fst',
      _root_.ContinuousLinearMap.coe_snd', _root_.ContinuousLinearMap.prod_apply,
      pe.apply_symm_apply, A₁.toCarrier.symm_apply_apply, A₂.toCarrier.symm_apply_apply]
    exact add_sub_cancel (P x) x
  have hright (w : K) : fwd (bwd w) = w := by
    let m : M := A₁.toCarrier.symm w.fst
    let n : Submodule.kreinOrthogonal M := A₂.toCarrier.symm w.snd
    have hPm : P ((m : H) + (n : H)) = (m : H) := by
      rw [map_add, hM.proj_eq_self_of_mem m.2,
        hM.proj_eq_zero_of_mem_kreinOrthogonal n.2, add_zero]
    have hQn : Q ((m : H) + (n : H)) = (n : H) := by
      change ((m : H) + (n : H)) - P ((m : H) + (n : H)) = (n : H); rw [hPm, add_sub_cancel_left]
    apply pe.injective; apply Prod.ext
    · have hm : (⟨P ((m : H) + (n : H)), hM.proj_apply_mem _⟩ : M) = m := Subtype.ext hPm
      change A₁.toCarrier ⟨P ((m : H) + (n : H)), hM.proj_apply_mem _⟩ = w.fst
      rw [hm]; exact A₁.toCarrier.apply_symm_apply w.fst
    · have hn : (⟨Q ((m : H) + (n : H)), hQmem _⟩ : Submodule.kreinOrthogonal M) = n :=
        Subtype.ext hQn
      change A₂.toCarrier ⟨Q ((m : H) + (n : H)), hQmem _⟩ = w.snd
      rw [hn]; exact A₂.toCarrier.apply_symm_apply w.snd
  let e : H ≃L[ℂ] K :=
    { toFun := fwd, invFun := bwd, left_inv := hleft, right_inv := hright
      map_add' := fwd.map_add, map_smul' := fwd.map_smul
      continuous_toFun := fwd.continuous, continuous_invFun := bwd.continuous }
  let J : K →L[ℂ] K := pe.symm.toContinuousLinearMap.comp
    ((A₁.symmetryCLM.comp ((_root_.ContinuousLinearMap.fst ℂ A₁.Carrier A₂.Carrier).comp
        pe.toContinuousLinearMap)).prod
      (A₂.symmetryCLM.comp ((_root_.ContinuousLinearMap.snd ℂ A₁.Carrier A₂.Carrier).comp
        pe.toContinuousLinearMap)))
  have hJapply (w : K) :
      J w = WithLp.toLp 2 (A₁.symmetryCLM w.fst, A₂.symmetryCLM w.snd) := rfl
  have hJsa : IsSelfAdjoint J := by
    rw [_root_.ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v
    change ⟪J u, v⟫_ℂ = ⟪u, J v⟫_ℂ
    rw [hJapply, hJapply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    exact congrArg₂ (· + ·) (A₁.isSelfAdjoint_symmetryCLM.isSymmetric _ _)
      (A₂.isSelfAdjoint_symmetryCLM.isSymmetric _ _)
  have hJsq : J.comp J = 1 := by
    ext w; change J (J w) = w; rw [hJapply, hJapply]; apply pe.injective; apply Prod.ext
    · change (A₁.symmetryCLM.comp A₁.symmetryCLM) w.fst = w.fst
      rw [A₁.symmetryCLM_comp_self]; rfl
    · change (A₂.symmetryCLM.comp A₂.symmetryCLM) w.snd = w.snd
      rw [A₂.symmetryCLM_comp_self]; rfl
  have hinner (x y : H) : kreinInner x y = ⟪J (e x), e y⟫_ℂ := by
    have hx : x = P x + Q x := (add_sub_cancel (P x) x).symm
    have hy : y = P y + Q y := (add_sub_cancel (P y) y).symm
    have h1 : kreinInner x y = kreinInner (P x) (P y) + kreinInner (Q x) (Q y) := by
      conv_lhs => rw [hx, hy]
      rw [kreinInner_add_left, kreinInner_add_right, kreinInner_add_right,
        Submodule.mem_kreinOrthogonal_iff.mp (hQmem y) (P x) (hM.proj_apply_mem x),
        Submodule.mem_kreinOrthogonal_iff'.mp (hQmem x) (P y) (hM.proj_apply_mem y),
        add_zero, zero_add]
    have hJex : J (e x) =
        WithLp.toLp 2 (A₁.symmetryCLM (A₁.toCarrier (pM x)),
          A₂.symmetryCLM (A₂.toCarrier (pN x))) := rfl
    have hey : e y = WithLp.toLp 2 (A₁.toCarrier (pM y), A₂.toCarrier (pN y)) := rfl
    rw [h1, hJex, hey, WithLp.prod_inner_apply,
      ← A₁.kreinInner_eq_inner_symmetryCLM, ← A₂.kreinInner_eq_inner_symmetryCLM,
      hM.kreinSpace_kreinInner (pM x) (pM y), hN.kreinSpace_kreinInner (pN x) (pN y)]; rfl
  refine ⟨assocHilbertOfCLESymmetry e J hJsa hJsq hinner, fun x hx ↦ ?_⟩
  have hpN : pN x = 0 :=
    Subtype.ext (by change x - P x = 0; rw [hM.proj_eq_self_of_mem hx, sub_self])
  have hJfwd : J (e x) = WithLp.toLp 2 (A₁.symmetryCLM (A₁.toCarrier (pM x)), 0) := by
    rw [hJapply]; apply pe.injective; apply Prod.ext
    · rfl
    · change A₂.symmetryCLM (A₂.toCarrier (pN x)) = 0; rw [hpN, map_zero, map_zero]
  change bwd (J (e x)) ∈ M
  rw [hJfwd]
  change (A₁.toCarrier.symm (A₁.symmetryCLM (A₁.toCarrier (pM x))) : H) +
    (A₂.toCarrier.symm 0 : H) ∈ M
  rw [map_zero, _root_.Submodule.coe_zero, add_zero]
  exact (A₁.toCarrier.symm (A₁.symmetryCLM (A₁.toCarrier (pM x)))).2

/-- Characterization of regular subspaces by closedness and existence of a fundamental symmetry
leaving `M` invariant. -/
theorem isRegular_iff_exists_assocHilbert_symmetry_mem {M : _root_.Submodule ℂ H} :
    IsRegular M ↔ IsClosed (M : Set H) ∧ ∃ A : AssocHilbert H, ∀ x ∈ M, A.symmetry x ∈ M := by
  refine ⟨fun hM ↦ ⟨hM.isClosed, hM.exists_assocHilbert_symmetry_mem⟩, fun ⟨hM, A, hinv⟩ ↦ ?_⟩
  rw [isRegular_iff_isClosed_and_sup_kreinOrthogonal]; refine ⟨hM, ?_⟩
  let U := M.map A.toCarrier.toLinearMap
  have : U.HasOrthogonalProjection :=
    _root_.Submodule.hasOrthogonalProjection_iff_isClosed.mpr
      ((A.isClosed_map_toCarrier_iff M).mpr hM)
  have hmapJ : M.map (A.toCarrier.toContinuousLinearMap.comp A.symmetry).toLinearMap = U := by
    ext u; simp only [_root_.Submodule.mem_map]
    refine ⟨fun ⟨x, hx, hux⟩ ↦ ⟨A.symmetry x, hinv x hx, hux⟩,
      fun ⟨y, hy, huy⟩ ↦ ⟨A.symmetry y, hinv y hy, ?_⟩⟩
    change A.toCarrier (A.symmetry (A.symmetry y)) = u; rwa [A.symmetry_symmetry]
  have htop : (M ⊔ Submodule.kreinOrthogonal M).map A.toCarrier.toLinearMap = ⊤ := by
    rw [_root_.Submodule.map_sup, A.map_toCarrier_kreinOrthogonal, hmapJ]
    exact _root_.Submodule.sup_orthogonal_of_hasOrthogonalProjection
  rw [eq_top_iff]; intro x _
  have hxU : A.toCarrier x ∈ (M ⊔ Submodule.kreinOrthogonal M).map A.toCarrier.toLinearMap := by
    rw [htop]; trivial
  obtain ⟨y, hy, hyx⟩ := hxU; rwa [← A.toCarrier.injective hyx]

/-- Every closed uniformly positive subspace of a Kreĭn space is regular. -/
theorem IsUniformlyPositive.isRegular_of_isClosed {M : _root_.Submodule ℂ H}
    (hpos : IsUniformlyPositive M) (hM : IsClosed (M : Set H)) : IsRegular M := by
  obtain ⟨A, δ, hδ, hcoer⟩ := isUniformlyPositive_iff.mp hpos
  have : CompleteSpace (M.map A.toCarrier.toLinearMap) :=
    ((A.isClosed_map_toCarrier_iff M).mpr hM).completeSpace_coe
  have hGcoer : ∀ u : M.map A.toCarrier.toLinearMap,
      δ * ‖u‖ ^ 2 ≤ (⟪A.gramOp M hM u, u⟫_ℂ).re := fun u ↦ by
    rw [A.inner_gramOp M hM u u]
    obtain ⟨x, hxM, hxu⟩ := u.2
    have hval : u.val.val = x :=
      (congrArg AssocHilbert.Carrier.val hxu.symm).trans (A.val_toCarrier x)
    have hnorm : ‖u‖ = A.norm x := by
      rw [A.norm_def]; exact congrArg (fun z : A.Carrier ↦ ‖z‖) hxu.symm
    rw [hval, hnorm]; exact hcoer x hxM
  exact A.isRegular_of_isUnit_gramOp hM (_root_.ContinuousLinearMap.isUnit_of_coercive _ hδ hGcoer)

/-- Every closed uniformly negative subspace of a Kreĭn space is regular. -/
theorem IsUniformlyNegative.isRegular_of_isClosed {M : _root_.Submodule ℂ H}
    (hneg : IsUniformlyNegative M) (hM : IsClosed (M : Set H)) : IsRegular M := by
  obtain ⟨A, δ, hδ, hcoer⟩ := isUniformlyNegative_iff.mp hneg
  have : CompleteSpace (M.map A.toCarrier.toLinearMap) :=
    ((A.isClosed_map_toCarrier_iff M).mpr hM).completeSpace_coe
  have hGcoer : ∀ u : M.map A.toCarrier.toLinearMap,
      δ * ‖u‖ ^ 2 ≤ (⟪(-A.gramOp M hM) u, u⟫_ℂ).re := fun u ↦ by
    rw [neg_apply, inner_neg_left, Complex.neg_re, A.inner_gramOp M hM u u]
    obtain ⟨x, hxM, hxu⟩ := u.2
    have hval : u.val.val = x :=
      (congrArg AssocHilbert.Carrier.val hxu.symm).trans (A.val_toCarrier x)
    have hnorm : ‖u‖ = A.norm x := by
      rw [A.norm_def]; exact congrArg (fun z : A.Carrier ↦ ‖z‖) hxu.symm
    rw [hval, hnorm]; exact hcoer x hxM
  have hunitNeg : IsUnit (-A.gramOp M hM) :=
    _root_.ContinuousLinearMap.isUnit_of_coercive _ hδ hGcoer
  exact A.isRegular_of_isUnit_gramOp hM (neg_neg (A.gramOp M hM) ▸ hunitNeg.neg)

/-- The fundamental positive subspace `A.posSubspace` is regular. -/
theorem AssocHilbert.isRegular_posSubspace (A : AssocHilbert H) : IsRegular A.posSubspace :=
  A.isUniformlyPositive_posSubspace.isRegular_of_isClosed A.isClosed_posSubspace

/-- The fundamental negative subspace `A.negSubspace` is regular. -/
theorem AssocHilbert.isRegular_negSubspace (A : AssocHilbert H) : IsRegular A.negSubspace :=
  A.isUniformlyNegative_negSubspace.isRegular_of_isClosed A.isClosed_negSubspace

@[simp, grind =] theorem AssocHilbert.proj_posSubspace (A : AssocHilbert H) :
    A.isRegular_posSubspace.proj = A.posProj := by
  symm; rw [IsRegular.eq_proj_iff]
  refine ⟨ContinuousLinearMap.isKreinProj_iff_kreinAdjoint.mpr
    ⟨A.posProj_comp_self, A.kreinAdjoint_posProj⟩, ?_⟩
  ext x
  refine ⟨fun ⟨y, hy⟩ ↦ hy ▸ A.posProj_mem_posSubspace y, fun hx ↦ ⟨x, ?_⟩⟩
  change A.posProj x = x
  rw [A.posProj_apply, A.mem_posSubspace_iff.mp hx, ← two_smul ℂ x, smul_smul]; norm_num

@[simp, grind =] theorem AssocHilbert.proj_negSubspace (A : AssocHilbert H) :
    A.isRegular_negSubspace.proj = A.negProj := by
  symm; rw [IsRegular.eq_proj_iff]
  refine ⟨ContinuousLinearMap.isKreinProj_iff_kreinAdjoint.mpr
    ⟨A.negProj_comp_self, A.kreinAdjoint_negProj⟩, ?_⟩
  ext x
  refine ⟨fun ⟨y, hy⟩ ↦ hy ▸ A.negProj_mem_negSubspace y, fun hx ↦ ⟨x, ?_⟩⟩
  change A.negProj x = x
  rw [A.negProj_apply, A.mem_negSubspace_iff.mp hx, sub_neg_eq_add, ← two_smul ℂ x, smul_smul]
  norm_num

/-- Any subspace Kreĭn-orthogonal to a regular subspace is disjoint from it. -/
theorem AreKreinOrthogonal.disjoint_of_isRegular_left {M₁ M₂ : _root_.Submodule ℂ H}
    (horth : AreKreinOrthogonal M₁ M₂) (h₁ : IsRegular M₁) : Disjoint M₁ M₂ :=
  h₁.disjoint_kreinOrthogonal.mono_right (areKreinOrthogonal_iff_le_kreinOrthogonal.mp horth)

theorem AreKreinOrthogonal.disjoint_of_isRegular_right {M₁ M₂ : _root_.Submodule ℂ H}
    (horth : AreKreinOrthogonal M₁ M₂) (h₂ : IsRegular M₂) : Disjoint M₁ M₂ :=
  (horth.symm.disjoint_of_isRegular_left h₂).symm

/-- For Kreĭn-orthogonal regular subspaces `M₁` and `M₂`, their Kreĭn projections satisfy
`P₁ ∘ P₂ = 0`. -/
theorem IsRegular.proj_comp_proj_of_areKreinOrthogonal {M₁ M₂ : _root_.Submodule ℂ H}
    (h₁ : IsRegular M₁) (h₂ : IsRegular M₂) (horth : AreKreinOrthogonal M₁ M₂) :
    h₁.proj.comp h₂.proj = 0 := by
  rw [← h₁.kreinAdjoint_proj, ← ContinuousLinearMap.areKreinOrthogonal_range_iff,
    h₁.range_proj, h₂.range_proj]
  exact horth

private lemma isKreinProj_add_of_areKreinOrthogonal {M₁ M₂ : _root_.Submodule ℂ H}
    (h₁ : IsRegular M₁) (h₂ : IsRegular M₂) (horth : AreKreinOrthogonal M₁ M₂) :
    ContinuousLinearMap.IsKreinProj (h₁.proj + h₂.proj) ∧
      LinearMap.range (h₁.proj + h₂.proj).toLinearMap = M₁ ⊔ M₂ := by
  refine ⟨ContinuousLinearMap.isKreinProj_iff_kreinAdjoint.mpr ⟨?_, ?_⟩, ?_⟩
  · change (h₁.proj + h₂.proj).comp (h₁.proj + h₂.proj) = h₁.proj + h₂.proj
    rw [_root_.ContinuousLinearMap.comp_add, _root_.ContinuousLinearMap.add_comp,
      _root_.ContinuousLinearMap.add_comp, h₁.proj_comp_self,
      h₁.proj_comp_proj_of_areKreinOrthogonal h₂ horth,
      h₂.proj_comp_proj_of_areKreinOrthogonal h₁ horth.symm, h₂.proj_comp_self,
      add_zero, zero_add]
  · rw [ContinuousLinearMap.kreinAdjoint_add, h₁.kreinAdjoint_proj, h₂.kreinAdjoint_proj]
  · apply le_antisymm
    · rintro y ⟨x, rfl⟩
      exact _root_.Submodule.add_mem_sup (h₁.proj_apply_mem x) (h₂.proj_apply_mem x)
    · refine sup_le (fun x hx ↦ ⟨x, ?_⟩) (fun y hy ↦ ⟨y, ?_⟩)
      · change h₁.proj x + h₂.proj x = x
        rw [h₁.proj_eq_self_of_mem hx, h₂.proj_eq_zero_of_mem_kreinOrthogonal
          (areKreinOrthogonal_iff_le_kreinOrthogonal.mp horth.symm hx), add_zero]
      · change h₁.proj y + h₂.proj y = y
        rw [h₂.proj_eq_self_of_mem hy, h₁.proj_eq_zero_of_mem_kreinOrthogonal
          (areKreinOrthogonal_iff_le_kreinOrthogonal.mp horth hy), zero_add]

/-- The supremum of two Kreĭn-orthogonal regular subspaces is regular. -/
theorem IsRegular.sup_of_areKreinOrthogonal {M₁ M₂ : _root_.Submodule ℂ H}
    (h₁ : IsRegular M₁) (h₂ : IsRegular M₂) (horth : AreKreinOrthogonal M₁ M₂) :
    IsRegular (M₁ ⊔ M₂) := by
  obtain ⟨hP, hr⟩ := isKreinProj_add_of_areKreinOrthogonal h₁ h₂ horth
  exact hr ▸ hP.isRegular_range

/-- The Kreĭn projection onto `M₁ ⊔ M₂` for Kreĭn-orthogonal regular subspaces is `P₁ + P₂`. -/
theorem IsRegular.proj_sup_of_areKreinOrthogonal {M₁ M₂ : _root_.Submodule ℂ H}
    (h₁ : IsRegular M₁) (h₂ : IsRegular M₂) (horth : AreKreinOrthogonal M₁ M₂) :
    (h₁.sup_of_areKreinOrthogonal h₂ horth).proj = h₁.proj + h₂.proj := by
  symm; rw [IsRegular.eq_proj_iff]; exact isKreinProj_add_of_areKreinOrthogonal h₁ h₂ horth

/-- Every regular subspace decomposes as a direct Kreĭn-orthogonal sum of closed uniformly
positive and closed uniformly negative subspaces. -/
theorem IsRegular.exists_uniformlyDefinite_decomposition {M : _root_.Submodule ℂ H}
    (hM : IsRegular M) :
    ∃ Mpos Mneg : _root_.Submodule ℂ H, IsClosed (Mpos : Set H) ∧ IsClosed (Mneg : Set H) ∧
      IsUniformlyPositive Mpos ∧ IsUniformlyNegative Mneg ∧
      AreKreinOrthogonal Mpos Mneg ∧ Disjoint Mpos Mneg ∧ Mpos ⊔ Mneg = M := by
  obtain ⟨A, hinv⟩ := hM.exists_assocHilbert_symmetry_mem
  refine ⟨M ⊓ A.posSubspace, M ⊓ A.negSubspace, hM.isClosed.inter A.isClosed_posSubspace,
    hM.isClosed.inter A.isClosed_negSubspace, ?_, ?_, ?_, ?_, ?_⟩
  · exact isUniformlyPositive_iff.mpr ⟨A, 1, one_pos, fun x hx ↦ by
      rw [one_mul, A.kreinInner_eq_inner_of_mem_posSubspace hx.2, ← A.norm_sq_eq_re_inner]⟩
  · exact isUniformlyNegative_iff.mpr ⟨A, 1, one_pos, fun x hx ↦ by
      rw [one_mul, A.kreinInner_eq_neg_inner_of_mem_negSubspace hx.2, Complex.neg_re, neg_neg,
        ← A.norm_sq_eq_re_inner]⟩
  · exact areKreinOrthogonal_iff.mpr fun x hx y hy ↦ A.kreinInner_pos_neg hx.2 hy.2
  · exact A.disjoint_posSubspace_negSubspace.mono inf_le_right inf_le_right
  · apply le_antisymm (sup_le inf_le_left inf_le_left)
    intro x hx
    have hPx : A.posProj x ∈ M ⊓ A.posSubspace := ⟨by
      rw [A.posProj_apply]; exact M.smul_mem _ (M.add_mem hx (hinv x hx)),
      A.posProj_mem_posSubspace x⟩
    have hQx : A.negProj x ∈ M ⊓ A.negSubspace := ⟨by
      rw [A.negProj_apply]; exact M.smul_mem _ (M.sub_mem hx (hinv x hx)),
      A.negProj_mem_negSubspace x⟩
    have hsum : A.posProj x + A.negProj x = x := DFunLike.congr_fun A.posProj_add_negProj x
    rw [← hsum]; exact _root_.Submodule.add_mem_sup hPx hQx

/-- A subspace `M` is regular if and only if it decomposes as a direct Kreĭn-orthogonal sum of
closed uniformly positive and closed uniformly negative subspaces. -/
theorem isRegular_iff_exists_uniformlyDefinite_decomposition {M : _root_.Submodule ℂ H} :
    IsRegular M ↔
      ∃ Mpos Mneg : _root_.Submodule ℂ H, IsClosed (Mpos : Set H) ∧ IsClosed (Mneg : Set H) ∧
        IsUniformlyPositive Mpos ∧ IsUniformlyNegative Mneg ∧
        AreKreinOrthogonal Mpos Mneg ∧ Disjoint Mpos Mneg ∧ Mpos ⊔ Mneg = M :=
  ⟨IsRegular.exists_uniformlyDefinite_decomposition,
    fun ⟨_, _, hcpos, hcneg, hup, hun, horth, _, hsup⟩ ↦
      hsup ▸ (hup.isRegular_of_isClosed hcpos).sup_of_areKreinOrthogonal
        (hun.isRegular_of_isClosed hcneg) horth⟩

/-- Fundamental five-way characterization of regular subspaces in a complex Kreĭn space. -/
theorem isRegular_tfae (M : _root_.Submodule ℂ H) :
    List.TFAE [
      IsRegular M,
      IsClosed (M : Set H) ∧ M ⊔ Submodule.kreinOrthogonal M = ⊤,
      ∃ P : H →L[ℂ] H, ContinuousLinearMap.IsKreinProj P ∧ LinearMap.range P.toLinearMap = M,
      IsClosed (M : Set H) ∧ ∃ A : AssocHilbert H, ∀ x ∈ M, A.symmetry x ∈ M,
      ∃ Mpos Mneg : _root_.Submodule ℂ H, IsClosed (Mpos : Set H) ∧ IsClosed (Mneg : Set H) ∧
        IsUniformlyPositive Mpos ∧ IsUniformlyNegative Mneg ∧
        AreKreinOrthogonal Mpos Mneg ∧ Disjoint Mpos Mneg ∧ Mpos ⊔ Mneg = M ] := by
  tfae_have 1 ↔ 2 := isRegular_iff_isClosed_and_sup_kreinOrthogonal
  tfae_have 1 ↔ 3 := isRegular_iff_exists_isKreinProj
  tfae_have 1 ↔ 4 := isRegular_iff_exists_assocHilbert_symmetry_mem
  tfae_have 1 ↔ 5 := isRegular_iff_exists_uniformlyDefinite_decomposition
  tfae_finish

/-- If `R₁` is closed, `R₁` and `R₂` are Kreĭn-orthogonal, and `R₁ ⊔ R₂` is regular, then `R₁` is
regular. -/
theorem IsRegular.of_sup_of_isClosed_left {R₁ R₂ : _root_.Submodule ℂ H}
    (hsup : IsRegular (R₁ ⊔ R₂)) (horth : AreKreinOrthogonal R₁ R₂)
    (hc₁ : IsClosed (R₁ : Set H)) : IsRegular R₁ := by
  refine isRegular_iff_isClosed_and_sup_kreinOrthogonal.mpr ⟨hc₁, eq_top_iff.mpr ?_⟩
  have hle₁ : R₂ ≤ Submodule.kreinOrthogonal R₁ :=
    areKreinOrthogonal_iff_le_kreinOrthogonal.mp horth
  have hle₂ : Submodule.kreinOrthogonal (R₁ ⊔ R₂) ≤ Submodule.kreinOrthogonal R₁ :=
    Submodule.kreinOrthogonal_le_kreinOrthogonal le_sup_left
  calc (⊤ : _root_.Submodule ℂ H)
      = (R₁ ⊔ R₂) ⊔ Submodule.kreinOrthogonal (R₁ ⊔ R₂) := hsup.sup_kreinOrthogonal.symm
    _ = R₁ ⊔ (R₂ ⊔ Submodule.kreinOrthogonal (R₁ ⊔ R₂)) := sup_assoc _ _ _
    _ ≤ R₁ ⊔ Submodule.kreinOrthogonal R₁ := sup_le_sup_left (sup_le hle₁ hle₂) R₁

theorem IsRegular.of_sup_of_isClosed_right {R₁ R₂ : _root_.Submodule ℂ H}
    (hsup : IsRegular (R₁ ⊔ R₂)) (horth : AreKreinOrthogonal R₁ R₂)
    (hc₂ : IsClosed (R₂ : Set H)) : IsRegular R₂ := by
  rw [sup_comm] at hsup; exact hsup.of_sup_of_isClosed_left horth.symm hc₂

/-- If `R₁` is regular, `R₁` and `R₂` are Kreĭn-orthogonal, and `R₁ ⊔ R₂` is regular, then `R₂`
is automatically closed and regular. -/
theorem IsRegular.of_sup_of_isRegular_left {R₁ R₂ : _root_.Submodule ℂ H}
    (hsup : IsRegular (R₁ ⊔ R₂)) (horth : AreKreinOrthogonal R₁ R₂) (h₁ : IsRegular R₁) :
    IsRegular R₂ := by
  have heq : R₂ = (R₁ ⊔ R₂) ⊓ Submodule.kreinOrthogonal R₁ := by
    apply le_antisymm
      (le_inf le_sup_right (areKreinOrthogonal_iff_le_kreinOrthogonal.mp horth))
    rintro x ⟨hx12, hxO⟩
    obtain ⟨r₁, hr₁, r₂, hr₂, rfl⟩ := _root_.Submodule.mem_sup.mp hx12
    have hr₂O : r₂ ∈ Submodule.kreinOrthogonal R₁ :=
      areKreinOrthogonal_iff_le_kreinOrthogonal.mp horth hr₂
    have hr₁O : r₁ ∈ Submodule.kreinOrthogonal R₁ := by
      have := (Submodule.kreinOrthogonal R₁).sub_mem hxO hr₂O
      rwa [add_sub_cancel_right] at this
    have hr₁0 : r₁ = 0 :=
      _root_.Submodule.disjoint_def.mp h₁.disjoint_kreinOrthogonal r₁ hr₁ hr₁O
    simpa [hr₁0] using hr₂
  exact hsup.of_sup_of_isClosed_right horth
    (by rw [heq]; exact hsup.isClosed.inter (Submodule.isClosed_kreinOrthogonal R₁))

theorem IsRegular.of_sup_of_isRegular_right {R₁ R₂ : _root_.Submodule ℂ H}
    (hsup : IsRegular (R₁ ⊔ R₂)) (horth : AreKreinOrthogonal R₁ R₂) (h₂ : IsRegular R₂) :
    IsRegular R₁ := by
  rw [sup_comm] at hsup; exact hsup.of_sup_of_isRegular_left horth.symm h₂

/-- If `R₁` is closed, `R₁` and `R₂` are Kreĭn-orthogonal, and `R₁ ⊔ R₂` is regular, then both
`R₁` and `R₂` are regular and disjoint. -/
theorem IsRegular.and_of_sup_of_isClosed_left {R₁ R₂ : _root_.Submodule ℂ H}
    (hsup : IsRegular (R₁ ⊔ R₂)) (horth : AreKreinOrthogonal R₁ R₂)
    (hc₁ : IsClosed (R₁ : Set H)) :
    IsRegular R₁ ∧ IsRegular R₂ ∧ Disjoint R₁ R₂ := by
  have h₁ := hsup.of_sup_of_isClosed_left horth hc₁
  exact ⟨h₁, hsup.of_sup_of_isRegular_left horth h₁, horth.disjoint_of_isRegular_left h₁⟩

end Characterizations

/-! ### 2. Concrete Non-Degenerate Witnesses -/

section Witnesses

/-- Explicit 2-dimensional indefinite witness on `WithLp 2 (ℂ × ℂ)` (`KreinSpace.ofProd ℂ ℂ`)
exhibiting a positive regular subspace `ℂ × {0}`, a negative regular subspace `{0} × ℂ`, the
regular indefinite hyperbolic plane `⊤`, and a closed non-regular neutral line `span {(1, 1)}`. -/
private theorem witness_complex_prod_regular_and_nonregular :
    let _ := ofProd ℂ ℂ
    let H₂ := WithLp 2 (ℂ × ℂ)
    let Mpos : _root_.Submodule ℂ H₂ :=
      { carrier := {x | x.snd = 0}
        add_mem' := fun {a b} ha hb ↦ by
          change a.snd + b.snd = 0; rw [show a.snd = 0 from ha, show b.snd = 0 from hb, add_zero]
        zero_mem' := rfl
        smul_mem' := fun c {x} hx ↦ by
          change c * x.snd = 0; rw [show x.snd = 0 from hx, mul_zero] }
    let Mneg : _root_.Submodule ℂ H₂ :=
      { carrier := {x | x.fst = 0}
        add_mem' := fun {a b} ha hb ↦ by
          change a.fst + b.fst = 0; rw [show a.fst = 0 from ha, show b.fst = 0 from hb, add_zero]
        zero_mem' := rfl
        smul_mem' := fun c {x} hx ↦ by
          change c * x.fst = 0; rw [show x.fst = 0 from hx, mul_zero] }
    let N : _root_.Submodule ℂ H₂ := _root_.Submodule.span ℂ {WithLp.toLp 2 ((1 : ℂ), (1 : ℂ))}
    IsRegular Mpos ∧ IsUniformlyPositive Mpos ∧
      IsRegular Mneg ∧ IsUniformlyNegative Mneg ∧
      AreKreinOrthogonal Mpos Mneg ∧ Mpos ⊔ Mneg = ⊤ ∧
      IsRegular (⊤ : _root_.Submodule ℂ H₂) ∧
      IsClosed (N : Set H₂) ∧ IsNeutral N ∧ ¬ IsRegular N := by
  let _ := ofProd ℂ ℂ
  let A := ofProdAssocHilbert ℂ ℂ
  let H₂ := WithLp 2 (ℂ × ℂ)
  let Mpos : _root_.Submodule ℂ H₂ :=
    { carrier := {x | x.snd = 0}
      add_mem' := fun {a b} ha hb ↦ by
        change a.snd + b.snd = 0; rw [show a.snd = 0 from ha, show b.snd = 0 from hb, add_zero]
      zero_mem' := rfl
      smul_mem' := fun c {x} hx ↦ by
        change c * x.snd = 0; rw [show x.snd = 0 from hx, mul_zero] }
  let Mneg : _root_.Submodule ℂ H₂ :=
    { carrier := {x | x.fst = 0}
      add_mem' := fun {a b} ha hb ↦ by
        change a.fst + b.fst = 0; rw [show a.fst = 0 from ha, show b.fst = 0 from hb, add_zero]
      zero_mem' := rfl
      smul_mem' := fun c {x} hx ↦ by
        change c * x.fst = 0; rw [show x.fst = 0 from hx, mul_zero] }
  let v : H₂ := WithLp.toLp 2 ((1 : ℂ), (1 : ℂ))
  let N : _root_.Submodule ℂ H₂ := _root_.Submodule.span ℂ {v}
  have hcpos : IsClosed (Mpos : Set H₂) := isClosed_singleton.preimage
    (continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ).continuous)
  have hcneg : IsClosed (Mneg : Set H₂) := isClosed_singleton.preimage
    (continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ).continuous)
  have hup : IsUniformlyPositive Mpos :=
    isUniformlyPositive_iff.mpr ⟨A, 1, one_pos, fun x hx ↦ by
      have hxs : x.snd = 0 := hx
      have hnorm : A.norm x ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 := by
        rw [A.norm_def, AssocHilbert.Carrier.norm_eq, A.val_toCarrier]
        change ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2; rw [WithLp.prod_norm_sq_eq_of_L2]
      rw [one_mul, ofProd_kreinInner, hnorm, hxs]
      rw [norm_zero, zero_pow two_ne_zero, add_zero, _root_.inner_zero_left, sub_zero]
      exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x.fst).le⟩
  have hun : IsUniformlyNegative Mneg :=
    isUniformlyNegative_iff.mpr ⟨A, 1, one_pos, fun x hx ↦ by
      have hxf : x.fst = 0 := hx
      have hnorm : A.norm x ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 := by
        rw [A.norm_def, AssocHilbert.Carrier.norm_eq, A.val_toCarrier]
        change ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2; rw [WithLp.prod_norm_sq_eq_of_L2]
      rw [one_mul, ofProd_kreinInner, hnorm, hxf]
      rw [norm_zero, zero_pow two_ne_zero, zero_add, _root_.inner_zero_left, zero_sub,
        Complex.neg_re, neg_neg]
      exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x.snd).le⟩
  have horth : AreKreinOrthogonal Mpos Mneg :=
    areKreinOrthogonal_iff.mpr fun x hx y hy ↦ by
      have hxs : x.snd = 0 := hx; have hyf : y.fst = 0 := hy
      rw [ofProd_kreinInner, hxs, hyf]; simp
  have hsup : Mpos ⊔ Mneg = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx : x = WithLp.toLp 2 (x.fst, (0 : ℂ)) + WithLp.toLp 2 ((0 : ℂ), x.snd) := by
      apply (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ).injective; apply Prod.ext <;> simp
    rw [hx]; exact _root_.Submodule.add_mem_sup rfl rfl
  have hneut : IsNeutral N := isNeutral_iff_self.mpr fun x hx ↦ by
    obtain ⟨c, rfl⟩ := _root_.Submodule.mem_span_singleton.mp hx
    rw [kreinInner_smul_left, kreinInner_smul_right, ofProd_kreinInner]
    change starRingEnd ℂ c * (c * (⟪(1 : ℂ), (1 : ℂ)⟫_ℂ - ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ)) = 0; ring
  have hnotreg : ¬ IsRegular N := fun hreg ↦ by
    have hnd := hreg.isotropicPart_eq_bot
    rw [Submodule.isotropicPart_eq_self_iff_isNeutral.mpr hneut] at hnd
    have hvmem : v ∈ (⊥ : _root_.Submodule ℂ H₂) :=
      hnd ▸ _root_.Submodule.mem_span_singleton_self v
    exact one_ne_zero (congrArg WithLp.fst hvmem)
  exact ⟨hup.isRegular_of_isClosed hcpos, hup, hun.isRegular_of_isClosed hcneg, hun,
    horth, hsup, isRegular_top, N.isClosed_of_finiteDimensional, hneut, hnotreg⟩

end Witnesses

end KreinSpace

end PaperLib
