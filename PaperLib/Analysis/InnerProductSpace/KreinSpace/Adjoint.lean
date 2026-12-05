/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.KreinSpace.Basic
public import PaperLib.Analysis.InnerProductSpace.OperatorRange.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent

import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.LinearAlgebra.Projection
import Mathlib.Topology.Algebra.Module.Complement

/-!
# Indefinite Adjoints, Kreĭn Orthogonality, and Operator Ranges

Theory of bounded linear operators and subspaces in complex Kreĭn spaces, built on standard Lean
axioms on top of `PaperLib.Analysis.InnerProductSpace.KreinSpace.Basic` and
`PaperLib.Analysis.InnerProductSpace.OperatorRange.Basic`:

1. **Indefinite adjoints**: for `T : H₁ →L[ℂ] H₂` between complex Kreĭn spaces,
   `PaperLib.ContinuousLinearMap.kreinAdjoint T : H₂ →L[ℂ] H₁` is the unique bounded operator
   satisfying `[T x, y] = [x, T♯ y]`, represented for any `A₁, A₂` by `J₁ (T_{A₁, A₂})† J₂` and
   preserving every associated Hilbert operator norm
   (`A.opNorm (ContinuousLinearMap.kreinAdjoint T) = A.opNorm T`).
2. **Kreĭn self-adjoint, normal, and idempotent operators**: `IsKreinSelfAdjoint`,
   `IsKreinNormal`, `IsKreinProj`, `IsKreinNormalProj`, topological direct-sum properties of
   bounded idempotents (`IsIdempotentElem`), existence and uniqueness of bounded projections onto
   closed complementary subspaces, and the Dunford–Schwartz range/kernel order characterizations.
3. **Kreĭn orthogonality, orthogonal complements, and isotropic parts**: `AreKreinOrthogonal`,
   `Submodule.kreinOrthogonal`, Hilbert-orthogonal representation via fundamental symmetries, the
   double orthogonal theorem
   `(M.kreinOrthogonal).kreinOrthogonal = M.topologicalClosure`, closed intersection duality,
   range-kernel duality, `Submodule.isotropicPart`, and `IsNondegenerate`.
4. **Operator ranges in Kreĭn spaces**: transport of `PaperLib.Submodule.IsOperatorRange` across
   associated Hilbert carriers and lifting of the Fillmore–Williams lattice, closed-disjoint-sum,
   and closed-subspace decomposition theorems to arbitrary complex Kreĭn spaces.

## Main declarations

* `PaperLib.ContinuousLinearMap.kreinAdjoint`,
  `PaperLib.ContinuousLinearMap.kreinInner_kreinAdjoint_right`,
  `PaperLib.ContinuousLinearMap.eq_kreinAdjoint_iff`,
  `PaperLib.KreinSpace.AssocHilbert.kreinAdjoint_eq`,
  `PaperLib.KreinSpace.AssocHilbert.conjCLM_kreinAdjoint`,
  `PaperLib.KreinSpace.AssocHilbert.opNorm_kreinAdjoint`.
* `PaperLib.ContinuousLinearMap.IsKreinSelfAdjoint`,
  `PaperLib.ContinuousLinearMap.IsKreinNormal`,
  `PaperLib.ContinuousLinearMap.IsKreinProj`,
  `PaperLib.ContinuousLinearMap.IsKreinNormalProj`,
  `PaperLib.ContinuousLinearMap.IsIdempotentElem.apply_idem`,
  `PaperLib.ContinuousLinearMap.IsIdempotentElem.range_eq_ker_id_sub`,
  `PaperLib.ContinuousLinearMap.IsIdempotentElem.ker_eq_range_id_sub`,
  `PaperLib.ContinuousLinearMap.IsIdempotentElem.range_le_and_ker_le_iff`,
  `PaperLib.KreinSpace.existsUnique_isIdempotentElem_range_ker`.
* `PaperLib.KreinSpace.AreKreinOrthogonal`, `PaperLib.Submodule.kreinOrthogonal`,
  `PaperLib.Submodule.kreinOrthogonal_kreinOrthogonal`,
  `PaperLib.Submodule.kreinOrthogonal_inf_closed`,
  `PaperLib.ContinuousLinearMap.ker_kreinAdjoint`,
  `PaperLib.ContinuousLinearMap.areKreinOrthogonal_range_iff`,
  `PaperLib.Submodule.isotropicPart`, `PaperLib.KreinSpace.IsNondegenerate`.
* `PaperLib.KreinSpace.AssocHilbert.isOperatorRange_map_toCarrier_iff`,
  `PaperLib.KreinSpace.isOperatorRange_of_isClosed`,
  `PaperLib.KreinSpace.isOperatorRange_kreinOrthogonal`,
  `PaperLib.KreinSpace.isOperatorRange_range_clm`,
  `PaperLib.KreinSpace.IsOperatorRange.sup`,
  `PaperLib.KreinSpace.IsOperatorRange.inf`,
  `PaperLib.KreinSpace.IsOperatorRange.isotropicPart`,
  `PaperLib.KreinSpace.IsOperatorRange.isClosed_of_isClosed_sup_disjoint`,
  `PaperLib.KreinSpace.IsOperatorRange.exists_closed_le_sup_eq_disjoint`.
-/

public section

open Filter Topology
open scoped InnerProductSpace

namespace PaperLib

open KreinSpace
open scoped KreinSpace

universe u v w

/-! ### 1. Indefinite Adjoint -/

private lemma kreinInner_symmetry_adjoint_formula
    {H₁ : Type u} [AddCommGroup H₁] [Module ℂ H₁] [TopologicalSpace H₁] [KreinSpace H₁]
    {H₂ : Type v} [AddCommGroup H₂] [Module ℂ H₂] [TopologicalSpace H₂] [KreinSpace H₂]
    (A₁ : AssocHilbert H₁) (A₂ : AssocHilbert H₂) (T : H₁ →L[ℂ] H₂) (x : H₁) (y : H₂) :
    kreinInner (T x) y =
      kreinInner x (A₁.symmetry (A₁.toCarrier.symm
        ((A₁.mapCLM A₂ T).adjoint (A₂.toCarrier (A₂.symmetry y))))) := by
  let w : A₁.Carrier := (A₁.mapCLM A₂ T).adjoint (A₂.toCarrier (A₂.symmetry y))
  have hw : A₁.toCarrier (A₁.symmetry (A₁.toCarrier.symm w)) = A₁.symmetryCLM w := by
    rw [AssocHilbert.symmetryCLM_apply, AssocHilbert.toCarrier_symm_apply]
  have hJ₁ : ⟪A₁.symmetryCLM (A₁.toCarrier x), A₁.symmetryCLM w⟫_ℂ = ⟪A₁.toCarrier x, w⟫_ℂ := by
    calc ⟪A₁.symmetryCLM (A₁.toCarrier x), A₁.symmetryCLM w⟫_ℂ
        = ⟪A₁.symmetryCLM (A₁.symmetryCLM (A₁.toCarrier x)), w⟫_ℂ :=
          (A₁.isSelfAdjoint_symmetryCLM.isSymmetric _ w).symm
      _ = ⟪(A₁.symmetryCLM.comp A₁.symmetryCLM) (A₁.toCarrier x), w⟫_ℂ := rfl
      _ = ⟪A₁.toCarrier x, w⟫_ℂ := by rw [A₁.symmetryCLM_comp_self]; rfl
  rw [A₁.kreinInner_eq_inner_symmetryCLM, hw, hJ₁]; dsimp only [w]
  rw [_root_.ContinuousLinearMap.adjoint_inner_right, AssocHilbert.mapCLM_apply,
    AssocHilbert.val_toCarrier]
  have hy : A₂.toCarrier (A₂.symmetry y) = A₂.symmetryCLM (A₂.toCarrier y) := by
    rw [AssocHilbert.symmetryCLM_apply, AssocHilbert.val_toCarrier]
  have hsym2 : ⟪A₂.toCarrier (T x), A₂.symmetryCLM (A₂.toCarrier y)⟫_ℂ =
      ⟪A₂.symmetryCLM (A₂.toCarrier (T x)), A₂.toCarrier y⟫_ℂ :=
    (A₂.isSelfAdjoint_symmetryCLM.isSymmetric _ _).symm
  rw [hy, hsym2, ← A₂.kreinInner_eq_inner_symmetryCLM]

namespace ContinuousLinearMap

section KreinAdjoint

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [KreinSpace H]
variable {H₁ : Type u} [AddCommGroup H₁] [Module ℂ H₁] [TopologicalSpace H₁] [KreinSpace H₁]
variable {H₂ : Type v} [AddCommGroup H₂] [Module ℂ H₂] [TopologicalSpace H₂] [KreinSpace H₂]
variable {H₃ : Type w} [AddCommGroup H₃] [Module ℂ H₃] [TopologicalSpace H₃] [KreinSpace H₃]

/-- The indefinite (Kreĭn) adjoint `T♯ : H₂ →L[ℂ] H₁` of a continuous `ℂ`-linear operator
`T : H₁ →L[ℂ] H₂` between complex Kreĭn spaces, uniquely characterized by
`kreinInner (T x) y = kreinInner x (kreinAdjoint T y)`. -/
noncomputable def kreinAdjoint (T : H₁ →L[ℂ] H₂) : H₂ →L[ℂ] H₁ :=
  let A₁ := Classical.choice (KreinSpace.nonempty_assocHilbert H₁)
  let A₂ := Classical.choice (KreinSpace.nonempty_assocHilbert H₂)
  A₁.symmetry.comp (A₁.toCarrier.symm.toContinuousLinearMap.comp
    ((A₁.mapCLM A₂ T).adjoint.comp (A₂.toCarrier.toContinuousLinearMap.comp A₂.symmetry)))

theorem kreinAdjoint_def (T : H₁ →L[ℂ] H₂) :
    kreinAdjoint T =
      let A₁ := Classical.choice (KreinSpace.nonempty_assocHilbert H₁)
      let A₂ := Classical.choice (KreinSpace.nonempty_assocHilbert H₂)
      A₁.symmetry.comp (A₁.toCarrier.symm.toContinuousLinearMap.comp
        ((A₁.mapCLM A₂ T).adjoint.comp
          (A₂.toCarrier.toContinuousLinearMap.comp A₂.symmetry))) := by rfl

/-- Right adjointness identity `[T x, y] = [x, T♯ y]` for the Kreĭn adjoint. -/
theorem kreinInner_kreinAdjoint_right (T : H₁ →L[ℂ] H₂) (x : H₁) (y : H₂) :
    kreinInner (T x) y = kreinInner x (kreinAdjoint T y) := by
  rw [kreinAdjoint_def]; exact kreinInner_symmetry_adjoint_formula _ _ T x y

/-- Left adjointness identity `[T♯ x, y] = [x, T y]` for the Kreĭn adjoint. -/
theorem kreinInner_kreinAdjoint_left (T : H₁ →L[ℂ] H₂) (x : H₂) (y : H₁) :
    kreinInner (kreinAdjoint T x) y = kreinInner x (T y) := by
  apply (starRingEnd ℂ).injective
  rw [kreinInner_conj_symm, kreinInner_conj_symm, kreinInner_kreinAdjoint_right]

/-- Uniqueness characterization `S = kreinAdjoint T ↔ ∀ x y, [T x, y] = [x, S y]`. -/
theorem eq_kreinAdjoint_iff {T : H₁ →L[ℂ] H₂} {S : H₂ →L[ℂ] H₁} :
    S = kreinAdjoint T ↔ ∀ x y, kreinInner (T x) y = kreinInner x (S y) := by
  refine ⟨fun h x y ↦ h ▸ kreinInner_kreinAdjoint_right T x y, fun h ↦ ?_⟩
  ext y; refine kreinInner_eq_of_forall_eq fun x ↦ ?_
  apply (starRingEnd ℂ).injective
  rw [kreinInner_conj_symm, kreinInner_conj_symm, ← h x y, kreinInner_kreinAdjoint_right]

theorem kreinAdjoint_eq_iff {T : H₁ →L[ℂ] H₂} {S : H₂ →L[ℂ] H₁} :
    kreinAdjoint T = S ↔ ∀ x y, kreinInner (T x) y = kreinInner x (S y) :=
  eq_comm.trans eq_kreinAdjoint_iff

@[simp, grind =] theorem kreinAdjoint_kreinAdjoint (T : H₁ →L[ℂ] H₂) :
    kreinAdjoint (kreinAdjoint T) = T :=
  (eq_kreinAdjoint_iff.mpr fun x y ↦ kreinInner_kreinAdjoint_left T x y).symm

@[simp, grind =] theorem kreinAdjoint_id :
    kreinAdjoint (_root_.ContinuousLinearMap.id ℂ H) = _root_.ContinuousLinearMap.id ℂ H :=
  (eq_kreinAdjoint_iff.mpr fun _ _ ↦ rfl).symm

theorem kreinAdjoint_one : kreinAdjoint (1 : H →L[ℂ] H) = 1 := kreinAdjoint_id

@[simp, grind =] theorem kreinAdjoint_zero : kreinAdjoint (0 : H₁ →L[ℂ] H₂) = 0 :=
  (eq_kreinAdjoint_iff.mpr fun _ _ ↦ by simp).symm

@[simp, grind =] theorem kreinAdjoint_add (T S : H₁ →L[ℂ] H₂) :
    kreinAdjoint (T + S) = kreinAdjoint T + kreinAdjoint S :=
  (eq_kreinAdjoint_iff.mpr fun x y ↦ by
    rw [add_apply, add_apply, kreinInner_add_left, kreinInner_add_right,
      kreinInner_kreinAdjoint_right, kreinInner_kreinAdjoint_right]).symm

@[simp, grind =] theorem kreinAdjoint_neg (T : H₁ →L[ℂ] H₂) :
    kreinAdjoint (-T) = -kreinAdjoint T :=
  (eq_kreinAdjoint_iff.mpr fun x y ↦ by
    rw [neg_apply, neg_apply, kreinInner_neg_left, kreinInner_neg_right,
      kreinInner_kreinAdjoint_right]).symm

@[simp, grind =] theorem kreinAdjoint_sub (T S : H₁ →L[ℂ] H₂) :
    kreinAdjoint (T - S) = kreinAdjoint T - kreinAdjoint S := by
  rw [sub_eq_add_neg, kreinAdjoint_add, kreinAdjoint_neg, sub_eq_add_neg]

@[simp, grind =] theorem kreinAdjoint_smul (c : ℂ) (T : H₁ →L[ℂ] H₂) :
    kreinAdjoint (c • T) = starRingEnd ℂ c • kreinAdjoint T :=
  (eq_kreinAdjoint_iff.mpr fun x y ↦ by
    rw [smul_apply, smul_apply, kreinInner_smul_left, kreinInner_smul_right,
      kreinInner_kreinAdjoint_right]).symm

theorem kreinAdjoint_sum {ι : Type*} (s : Finset ι) (T : ι → H₁ →L[ℂ] H₂) :
    kreinAdjoint (∑ i ∈ s, T i) = ∑ i ∈ s, kreinAdjoint (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, kreinAdjoint_add, ih]

@[simp, grind =] theorem kreinAdjoint_comp (S : H₂ →L[ℂ] H₃) (T : H₁ →L[ℂ] H₂) :
    kreinAdjoint (S.comp T) = (kreinAdjoint T).comp (kreinAdjoint S) :=
  (eq_kreinAdjoint_iff.mpr fun x y ↦ by
    rw [_root_.ContinuousLinearMap.comp_apply, _root_.ContinuousLinearMap.comp_apply,
      kreinInner_kreinAdjoint_right, kreinInner_kreinAdjoint_right]).symm

theorem kreinAdjoint_mul (S T : H →L[ℂ] H) :
    kreinAdjoint (S * T) = kreinAdjoint T * kreinAdjoint S := kreinAdjoint_comp S T

end KreinAdjoint

end ContinuousLinearMap

namespace KreinSpace.AssocHilbert

section KreinAdjoint

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [KreinSpace H]
variable {H₁ : Type u} [AddCommGroup H₁] [Module ℂ H₁] [TopologicalSpace H₁] [KreinSpace H₁]
variable {H₂ : Type v} [AddCommGroup H₂] [Module ℂ H₂] [TopologicalSpace H₂] [KreinSpace H₂]

/-- Representation of `ContinuousLinearMap.kreinAdjoint T` in terms of arbitrary associated
Hilbert structures `A₁ : AssocHilbert H₁` and `A₂ : AssocHilbert H₂`. -/
theorem kreinAdjoint_eq (A₁ : AssocHilbert H₁) (A₂ : AssocHilbert H₂) (T : H₁ →L[ℂ] H₂) :
    ContinuousLinearMap.kreinAdjoint T =
      A₁.symmetry.comp (A₁.toCarrier.symm.toContinuousLinearMap.comp
        ((A₁.mapCLM A₂ T).adjoint.comp (A₂.toCarrier.toContinuousLinearMap.comp A₂.symmetry))) :=
  ContinuousLinearMap.kreinAdjoint_eq_iff.mpr fun x y ↦
    kreinInner_symmetry_adjoint_formula A₁ A₂ T x y

/-- Transport of `ContinuousLinearMap.kreinAdjoint T` to `A.Carrier` equals
`J (A.conjCLM T)† J`. -/
theorem conjCLM_kreinAdjoint (A : AssocHilbert H) (T : H →L[ℂ] H) :
    A.conjCLM (ContinuousLinearMap.kreinAdjoint T) =
      A.symmetryCLM.comp ((A.conjCLM T).adjoint.comp A.symmetryCLM) := by
  ext u; rw [conjCLM_apply, A.kreinAdjoint_eq A T]
  simp only [_root_.ContinuousLinearMap.comp_apply, _root_.ContinuousLinearEquiv.coe_coe,
    symmetryCLM_apply, toCarrier_symm_apply, conjCLM_def]

/-- Every associated Hilbert operator norm is invariant under `kreinAdjoint`. -/
@[simp, grind =] theorem opNorm_kreinAdjoint (A : AssocHilbert H) (T : H →L[ℂ] H) :
    A.opNorm (ContinuousLinearMap.kreinAdjoint T) = A.opNorm T := by
  have hle : ∀ S : H →L[ℂ] H,
      A.opNorm (ContinuousLinearMap.kreinAdjoint S) ≤ A.opNorm S := fun S ↦ by
    rw [A.opNorm_def, A.opNorm_def, A.conjCLM_kreinAdjoint S]
    refine _root_.ContinuousLinearMap.opNorm_le_bound _ (_root_.norm_nonneg _) fun u ↦ ?_
    simp only [_root_.ContinuousLinearMap.comp_apply, A.norm_symmetryCLM_apply]
    calc ‖(A.conjCLM S).adjoint (A.symmetryCLM u)‖
        ≤ ‖(A.conjCLM S).adjoint‖ * ‖A.symmetryCLM u‖ := (A.conjCLM S).adjoint.le_opNorm _
      _ = ‖A.conjCLM S‖ * ‖u‖ := by
          rw [_root_.ContinuousLinearMap.adjoint.norm_map, A.norm_symmetryCLM_apply]
  exact le_antisymm (hle T)
    (by simpa only [ContinuousLinearMap.kreinAdjoint_kreinAdjoint] using
      hle (ContinuousLinearMap.kreinAdjoint T))

@[simp, grind =] theorem kreinAdjoint_symmetry (A : AssocHilbert H) :
    ContinuousLinearMap.kreinAdjoint A.symmetry = A.symmetry :=
  ContinuousLinearMap.kreinAdjoint_eq_iff.mpr fun x y ↦ by
    rw [A.kreinInner_eq_assoc_inner, A.kreinInner_eq_assoc_inner, A.symmetry_symmetry,
      ← A.assoc_inner_symmetry_left, A.symmetry_symmetry]

@[simp, grind =] theorem kreinAdjoint_posProj (A : AssocHilbert H) :
    ContinuousLinearMap.kreinAdjoint A.posProj = A.posProj := by
  rw [A.posProj_def, ContinuousLinearMap.kreinAdjoint_smul, ContinuousLinearMap.kreinAdjoint_add,
    ContinuousLinearMap.kreinAdjoint_id, A.kreinAdjoint_symmetry]
  rw [show starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 by simp [map_ofNat]]

@[simp, grind =] theorem kreinAdjoint_negProj (A : AssocHilbert H) :
    ContinuousLinearMap.kreinAdjoint A.negProj = A.negProj := by
  rw [A.negProj_def, ContinuousLinearMap.kreinAdjoint_smul, ContinuousLinearMap.kreinAdjoint_sub,
    ContinuousLinearMap.kreinAdjoint_id, A.kreinAdjoint_symmetry]
  rw [show starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 by simp [map_ofNat]]

/-- Transporting `M : _root_.Submodule ℂ H` to `A.Carrier` preserves and reflects closedness. -/
theorem isClosed_map_toCarrier_iff (A : AssocHilbert H) (M : _root_.Submodule ℂ H) :
    IsClosed ((M.map A.toCarrier.toLinearMap : _root_.Submodule ℂ A.Carrier) : Set A.Carrier) ↔
      IsClosed (M : Set H) := by
  let S : Set A.Carrier := (M.map A.toCarrier.toLinearMap : _root_.Submodule ℂ A.Carrier)
  change IsClosed S ↔ IsClosed (M : Set H)
  have h1 : S = A.toCarrier.symm ⁻¹' (M : Set H) := by
    ext u; exact ⟨fun ⟨x, hx, hxu⟩ ↦ hxu ▸ by simpa using hx,
      fun hu ↦ ⟨A.toCarrier.symm u, hu, A.toCarrier.apply_symm_apply u⟩⟩
  have h2 : (M : Set H) = A.toCarrier ⁻¹' S := by
    ext x; exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ A.toCarrier.injective hyx ▸ hy⟩
  exact ⟨fun hc ↦ h2 ▸ hc.preimage A.toCarrier.continuous,
    fun hc ↦ h1 ▸ hc.preimage A.toCarrier.symm.continuous⟩

end KreinAdjoint

end KreinSpace.AssocHilbert

/-! ### 2. Kreĭn Self-Adjoint, Normal, and Idempotent Projections -/

namespace ContinuousLinearMap

section SelfAdjointAndNormal

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [KreinSpace H]

/-- A continuous linear endomorphism `T : H →L[ℂ] H` on a Kreĭn space is **Kreĭn self-adjoint**
if `kreinAdjoint T = T`. -/
def IsKreinSelfAdjoint (T : H →L[ℂ] H) : Prop := kreinAdjoint T = T

theorem isKreinSelfAdjoint_def (T : H →L[ℂ] H) :
    IsKreinSelfAdjoint T = (kreinAdjoint T = T) := by rfl

@[simp, grind =] theorem isKreinSelfAdjoint_iff {T : H →L[ℂ] H} :
    IsKreinSelfAdjoint T ↔ kreinAdjoint T = T := by rfl

theorem isKreinSelfAdjoint_iff_kreinInner {T : H →L[ℂ] H} :
    IsKreinSelfAdjoint T ↔ ∀ x y, kreinInner (T x) y = kreinInner x (T y) :=
  kreinAdjoint_eq_iff

theorem IsKreinSelfAdjoint.kreinInner_eq {T : H →L[ℂ] H} (hT : IsKreinSelfAdjoint T) (x y : H) :
    kreinInner (T x) y = kreinInner x (T y) := isKreinSelfAdjoint_iff_kreinInner.mp hT x y

theorem IsKreinSelfAdjoint.kreinAdjoint_eq {T : H →L[ℂ] H} (hT : IsKreinSelfAdjoint T) :
    kreinAdjoint T = T := hT

theorem isKreinSelfAdjoint_kreinAdjoint_comp_self
    {H₁ : Type u} [AddCommGroup H₁] [Module ℂ H₁] [TopologicalSpace H₁] [KreinSpace H₁]
    {H₂ : Type v} [AddCommGroup H₂] [Module ℂ H₂] [TopologicalSpace H₂] [KreinSpace H₂]
    (T : H₁ →L[ℂ] H₂) : IsKreinSelfAdjoint ((kreinAdjoint T).comp T) := by simp

theorem isKreinSelfAdjoint_self_comp_kreinAdjoint
    {H₁ : Type u} [AddCommGroup H₁] [Module ℂ H₁] [TopologicalSpace H₁] [KreinSpace H₁]
    {H₂ : Type v} [AddCommGroup H₂] [Module ℂ H₂] [TopologicalSpace H₂] [KreinSpace H₂]
    (T : H₁ →L[ℂ] H₂) : IsKreinSelfAdjoint (T.comp (kreinAdjoint T)) := by simp

/-- A continuous linear endomorphism `T : H →L[ℂ] H` on a Kreĭn space is **Kreĭn normal** if it
commutes with its Kreĭn adjoint (`(kreinAdjoint T).comp T = T.comp (kreinAdjoint T)`). -/
def IsKreinNormal (T : H →L[ℂ] H) : Prop := (kreinAdjoint T).comp T = T.comp (kreinAdjoint T)

theorem isKreinNormal_def (T : H →L[ℂ] H) :
    IsKreinNormal T = ((kreinAdjoint T).comp T = T.comp (kreinAdjoint T)) := by rfl

@[simp, grind =] theorem isKreinNormal_iff {T : H →L[ℂ] H} :
    IsKreinNormal T ↔ (kreinAdjoint T).comp T = T.comp (kreinAdjoint T) := by rfl

theorem IsKreinNormal.comp_eq {T : H →L[ℂ] H} (hT : IsKreinNormal T) :
    (kreinAdjoint T).comp T = T.comp (kreinAdjoint T) := hT

theorem IsKreinSelfAdjoint.isKreinNormal {T : H →L[ℂ] H} (hT : IsKreinSelfAdjoint T) :
    IsKreinNormal T := by rw [isKreinNormal_iff, hT.kreinAdjoint_eq]

theorem IsKreinNormal.kreinAdjoint {T : H →L[ℂ] H} (hT : IsKreinNormal T) :
    IsKreinNormal (kreinAdjoint T) := by
  rw [isKreinNormal_iff, kreinAdjoint_kreinAdjoint]; exact hT.comp_eq.symm

/-- `T` is Kreĭn normal if and only if `[T♯ x, T♯ y] = [T x, T y]` for all `x, y : H`. -/
theorem isKreinNormal_iff_kreinInner_kreinAdjoint_eq {T : H →L[ℂ] H} :
    IsKreinNormal T ↔ ∀ x y, kreinInner (kreinAdjoint T x) (kreinAdjoint T y) =
      kreinInner (T x) (T y) := by
  refine ⟨fun hT x y ↦ ?_, fun h ↦ ?_⟩
  · rw [kreinInner_kreinAdjoint_left, kreinInner_kreinAdjoint_right]
    exact congrArg (kreinInner x) (DFunLike.congr_fun hT.comp_eq.symm y)
  · rw [isKreinNormal_iff]; ext y
    refine sub_eq_zero.mp (kreinInner_nondegenerate_right fun (x : H) ↦ ?_)
    rw [kreinInner_sub_right]
    have hxy := h x y
    rw [kreinInner_kreinAdjoint_left, kreinInner_kreinAdjoint_right] at hxy
    exact sub_eq_zero.mpr hxy.symm

theorem IsKreinNormal.kreinInner_kreinAdjoint_eq {T : H →L[ℂ] H} (hT : IsKreinNormal T)
    (x y : H) : kreinInner (ContinuousLinearMap.kreinAdjoint T x)
      (ContinuousLinearMap.kreinAdjoint T y) = kreinInner (T x) (T y) :=
  isKreinNormal_iff_kreinInner_kreinAdjoint_eq.mp hT x y

/-- Polarization characterization of Kreĭn normality via `[T♯ x, T♯ x] = [T x, T x]`. -/
theorem isKreinNormal_iff_kreinInner_kreinAdjoint_self {T : H →L[ℂ] H} :
    IsKreinNormal T ↔ ∀ x, kreinInner (kreinAdjoint T x) (kreinAdjoint T x) =
      kreinInner (T x) (T x) := by
  refine ⟨fun hT x ↦ IsKreinNormal.kreinInner_kreinAdjoint_eq hT x x,
    fun h ↦ isKreinNormal_iff_kreinInner_kreinAdjoint_eq.mpr fun x y ↦ ?_⟩
  have h4eq : 4 * kreinInner (kreinAdjoint T x) (kreinAdjoint T y) =
      4 * kreinInner (T x) (T y) := by
    rw [kreinInner_polarization, kreinInner_polarization]
    have h1 := h (x + y); have h2 := h (x - y)
    have h3 := h (x + Complex.I • y); have h4 := h (x - Complex.I • y)
    simp only [map_add, map_sub, map_smul] at h1 h2 h3 h4; rw [h1, h2, h3, h4]
  exact mul_left_cancel₀ (by norm_num) h4eq

end SelfAdjointAndNormal

/-! ### Bounded Idempotents and Kreĭn Projections -/

namespace IsIdempotentElem

section TopologicalModule

variable {R : Type*} [Ring R] {E : Type*} [AddCommGroup E] [Module R E] [TopologicalSpace E]

theorem comp_self {P : E →L[R] E} (hP : IsIdempotentElem P) : P.comp P = P := hP

theorem apply_idem {P : E →L[R] E} (hP : IsIdempotentElem P) (x : E) : P (P x) = P x :=
  DFunLike.congr_fun (comp_self hP) x

theorem range_sup_ker {P : E →L[R] E} (hP : IsIdempotentElem P) :
    LinearMap.range P.toLinearMap ⊔ LinearMap.ker P.toLinearMap = ⊤ :=
  codisjoint_iff.mp (LinearMap.IsIdempotentElem.isCompl
    (_root_.ContinuousLinearMap.isIdempotentElem_toLinearMap_iff.mpr hP)).codisjoint

theorem disjoint_range_ker {P : E →L[R] E} (hP : IsIdempotentElem P) :
    Disjoint (LinearMap.range P.toLinearMap) (LinearMap.ker P.toLinearMap) :=
  (LinearMap.IsIdempotentElem.isCompl
    (_root_.ContinuousLinearMap.isIdempotentElem_toLinearMap_iff.mpr hP)).disjoint

/-- **Dunford–Schwartz range order lemma.** For idempotent `P₂`, `range P₁ ≤ range P₂` holds iff
`P₂.comp P₁ = P₁`. -/
theorem range_le_iff {P₁ P₂ : E →L[R] E} (h₂ : IsIdempotentElem P₂) :
    LinearMap.range P₁.toLinearMap ≤ LinearMap.range P₂.toLinearMap ↔ P₂.comp P₁ = P₁ := by
  rw [← LinearMap.IsIdempotentElem.comp_eq_right_iff
    (_root_.ContinuousLinearMap.isIdempotentElem_toLinearMap_iff.mpr h₂) P₁.toLinearMap]
  exact ⟨fun h ↦ _root_.ContinuousLinearMap.coe_inj.mp h,
    fun h ↦ congrArg _root_.ContinuousLinearMap.toLinearMap h⟩

/-- **Dunford–Schwartz kernel order lemma.** For idempotent `P₂`, `ker P₂ ≤ ker P₁` holds iff
`P₁.comp P₂ = P₁`. -/
theorem ker_le_iff {P₁ P₂ : E →L[R] E} (h₂ : IsIdempotentElem P₂) :
    LinearMap.ker P₂.toLinearMap ≤ LinearMap.ker P₁.toLinearMap ↔ P₁.comp P₂ = P₁ := by
  rw [← LinearMap.IsIdempotentElem.comp_eq_left_iff
    (_root_.ContinuousLinearMap.isIdempotentElem_toLinearMap_iff.mpr h₂) P₁.toLinearMap]
  exact ⟨fun h ↦ _root_.ContinuousLinearMap.coe_inj.mp h,
    fun h ↦ congrArg _root_.ContinuousLinearMap.toLinearMap h⟩

/-- **Dunford–Schwartz combined range-kernel order lemma.** -/
theorem range_le_and_ker_le_iff {P₁ P₂ : E →L[R] E} (h₂ : IsIdempotentElem P₂) :
    LinearMap.range P₁.toLinearMap ≤ LinearMap.range P₂.toLinearMap ∧
      LinearMap.ker P₂.toLinearMap ≤ LinearMap.ker P₁.toLinearMap ↔
      P₂.comp P₁ = P₁ ∧ P₁.comp P₂ = P₁ :=
  and_congr (range_le_iff h₂) (ker_le_iff h₂)

section TopologicalAddGroup

variable [IsTopologicalAddGroup E]

theorem one_sub {P : E →L[R] E} (hP : IsIdempotentElem P) :
    IsIdempotentElem (_root_.ContinuousLinearMap.id R E - P) := _root_.IsIdempotentElem.one_sub hP

theorem range_eq_ker_id_sub {P : E →L[R] E} (hP : IsIdempotentElem P) :
    LinearMap.range P.toLinearMap =
      LinearMap.ker ((_root_.ContinuousLinearMap.id R E - P).toLinearMap) :=
  LinearMap.IsIdempotentElem.range_eq_ker
    (_root_.ContinuousLinearMap.isIdempotentElem_toLinearMap_iff.mpr hP)

theorem ker_eq_range_id_sub {P : E →L[R] E} (hP : IsIdempotentElem P) :
    LinearMap.ker P.toLinearMap =
      LinearMap.range ((_root_.ContinuousLinearMap.id R E - P).toLinearMap) :=
  LinearMap.IsIdempotentElem.ker_eq_range
    (_root_.ContinuousLinearMap.isIdempotentElem_toLinearMap_iff.mpr hP)

end TopologicalAddGroup

end TopologicalModule

section KreinIdempotent

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [KreinSpace H]

theorem kreinAdjoint {P : H →L[ℂ] H} (hP : IsIdempotentElem P) :
    IsIdempotentElem (ContinuousLinearMap.kreinAdjoint P) := by
  change (ContinuousLinearMap.kreinAdjoint P).comp (ContinuousLinearMap.kreinAdjoint P) =
    ContinuousLinearMap.kreinAdjoint P
  rw [← ContinuousLinearMap.kreinAdjoint_comp, comp_self hP]

end KreinIdempotent

end IsIdempotentElem

section KreinProjections

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [KreinSpace H]

/-- A **Kreĭn projection** is an idempotent Kreĭn self-adjoint operator `P : H →L[ℂ] H`. -/
def IsKreinProj (P : H →L[ℂ] H) : Prop := IsIdempotentElem P ∧ IsKreinSelfAdjoint P

theorem isKreinProj_def (P : H →L[ℂ] H) :
    IsKreinProj P = (IsIdempotentElem P ∧ IsKreinSelfAdjoint P) := by rfl

@[grind =] theorem isKreinProj_iff {P : H →L[ℂ] H} :
    IsKreinProj P ↔ IsIdempotentElem P ∧ IsKreinSelfAdjoint P := by rfl

@[simp] theorem isKreinProj_iff_kreinAdjoint {P : H →L[ℂ] H} :
    IsKreinProj P ↔ IsIdempotentElem P ∧ kreinAdjoint P = P := by rfl

theorem IsKreinProj.isIdempotentElem {P : H →L[ℂ] H} (hP : IsKreinProj P) :
    IsIdempotentElem P := hP.1

theorem IsKreinProj.isKreinSelfAdjoint {P : H →L[ℂ] H} (hP : IsKreinProj P) :
    IsKreinSelfAdjoint P := hP.2

theorem IsKreinProj.one_sub {P : H →L[ℂ] H} (hP : IsKreinProj P) : IsKreinProj (1 - P) :=
  ⟨_root_.IsIdempotentElem.one_sub hP.1, by
    rw [isKreinSelfAdjoint_iff, kreinAdjoint_sub, kreinAdjoint_one, hP.2.kreinAdjoint_eq]⟩

theorem IsKreinProj.id_sub {P : H →L[ℂ] H} (hP : IsKreinProj P) :
    IsKreinProj (_root_.ContinuousLinearMap.id ℂ H - P) := hP.one_sub

theorem IsKreinProj.range_le_iff_comp_eq_left {P₁ P₂ : H →L[ℂ] H}
    (h₁ : IsKreinProj P₁) (h₂ : IsKreinProj P₂) :
    LinearMap.range P₁.toLinearMap ≤ LinearMap.range P₂.toLinearMap ↔ P₁.comp P₂ = P₁ := by
  rw [IsIdempotentElem.range_le_iff h₂.isIdempotentElem]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    (have hadj := congrArg kreinAdjoint h
     rwa [kreinAdjoint_comp, h₁.2.kreinAdjoint_eq, h₂.2.kreinAdjoint_eq] at hadj)

/-- A **Kreĭn-normal projection** is an idempotent Kreĭn-normal operator `Q : H →L[ℂ] H`. -/
def IsKreinNormalProj (Q : H →L[ℂ] H) : Prop := IsIdempotentElem Q ∧ IsKreinNormal Q

theorem isKreinNormalProj_def (Q : H →L[ℂ] H) :
    IsKreinNormalProj Q = (IsIdempotentElem Q ∧ IsKreinNormal Q) := by rfl

@[grind =] theorem isKreinNormalProj_iff {Q : H →L[ℂ] H} :
    IsKreinNormalProj Q ↔ IsIdempotentElem Q ∧ IsKreinNormal Q := by rfl

@[simp] theorem isKreinNormalProj_iff_kreinAdjoint {Q : H →L[ℂ] H} :
    IsKreinNormalProj Q ↔
      IsIdempotentElem Q ∧ (kreinAdjoint Q).comp Q = Q.comp (kreinAdjoint Q) := by rfl

theorem IsKreinNormalProj.isIdempotentElem {Q : H →L[ℂ] H} (hQ : IsKreinNormalProj Q) :
    IsIdempotentElem Q := hQ.1

theorem IsKreinNormalProj.isKreinNormal {Q : H →L[ℂ] H} (hQ : IsKreinNormalProj Q) :
    IsKreinNormal Q := hQ.2

theorem IsKreinProj.isKreinNormalProj {P : H →L[ℂ] H} (hP : IsKreinProj P) :
    IsKreinNormalProj P := ⟨hP.1, hP.2.isKreinNormal⟩

theorem IsKreinNormalProj.kreinAdjoint {Q : H →L[ℂ] H} (hQ : IsKreinNormalProj Q) :
    IsKreinNormalProj (ContinuousLinearMap.kreinAdjoint Q) :=
  ⟨IsIdempotentElem.kreinAdjoint hQ.1, hQ.2.kreinAdjoint⟩

theorem IsKreinNormalProj.one_sub {Q : H →L[ℂ] H} (hQ : IsKreinNormalProj Q) :
    IsKreinNormalProj (1 - Q) := by
  refine ⟨_root_.IsIdempotentElem.one_sub hQ.1, ?_⟩
  rw [isKreinNormal_iff, kreinAdjoint_sub, kreinAdjoint_one]; ext x
  have hc : ContinuousLinearMap.kreinAdjoint Q (Q x) = Q (ContinuousLinearMap.kreinAdjoint Q x) :=
    DFunLike.congr_fun hQ.2.comp_eq x
  simp only [_root_.ContinuousLinearMap.comp_apply, sub_apply,
    _root_.ContinuousLinearMap.one_def, _root_.ContinuousLinearMap.id_apply, map_sub]
  rw [hc]; abel

theorem IsKreinNormalProj.isKreinProj_kreinAdjoint_comp_self {Q : H →L[ℂ] H}
    (hQ : IsKreinNormalProj Q) : IsKreinProj ((ContinuousLinearMap.kreinAdjoint Q).comp Q) := by
  refine ⟨?_, isKreinSelfAdjoint_kreinAdjoint_comp_self Q⟩
  change ((ContinuousLinearMap.kreinAdjoint Q).comp Q).comp
      ((ContinuousLinearMap.kreinAdjoint Q).comp Q) =
    (ContinuousLinearMap.kreinAdjoint Q).comp Q
  calc ((ContinuousLinearMap.kreinAdjoint Q).comp Q).comp
        ((ContinuousLinearMap.kreinAdjoint Q).comp Q)
      = (ContinuousLinearMap.kreinAdjoint Q).comp
          ((Q.comp (ContinuousLinearMap.kreinAdjoint Q)).comp Q) := rfl
    _ = (ContinuousLinearMap.kreinAdjoint Q).comp
          (((ContinuousLinearMap.kreinAdjoint Q).comp Q).comp Q) := by rw [← hQ.2.comp_eq]
    _ = ((ContinuousLinearMap.kreinAdjoint Q).comp (ContinuousLinearMap.kreinAdjoint Q)).comp
          (Q.comp Q) := rfl
    _ = (ContinuousLinearMap.kreinAdjoint Q).comp Q := by
        rw [IsIdempotentElem.comp_self (IsIdempotentElem.kreinAdjoint hQ.1),
          IsIdempotentElem.comp_self hQ.1]

end KreinProjections

end ContinuousLinearMap

namespace KreinSpace

section ClosedComplementedProj

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [KreinSpace H]

/-- **Bounded projection onto closed complementary subspaces.** On any complex Kreĭn space `H`,
if `M` and `N` are closed subspaces with `Disjoint M N` and `M ⊔ N = ⊤`, there exists a unique
bounded idempotent operator `P : H →L[ℂ] H` with `range P = M` and `ker P = N`. -/
theorem existsUnique_isIdempotentElem_range_ker {M N : _root_.Submodule ℂ H}
    (hM : IsClosed (M : Set H)) (hN : IsClosed (N : Set H))
    (hd : Disjoint M N) (hsup : M ⊔ N = ⊤) :
    ∃! P : H →L[ℂ] H, IsIdempotentElem P ∧
      LinearMap.range P.toLinearMap = M ∧ LinearMap.ker P.toLinearMap = N := by
  obtain ⟨A⟩ := nonempty_assocHilbert H
  let e := A.toCarrier
  let M' : _root_.Submodule ℂ A.Carrier := M.map e.toLinearMap
  let N' : _root_.Submodule ℂ A.Carrier := N.map e.toLinearMap
  have hM' : IsClosed (M' : Set A.Carrier) := (A.isClosed_map_toCarrier_iff M).mpr hM
  have hN' : IsClosed (N' : Set A.Carrier) := (A.isClosed_map_toCarrier_iff N).mpr hN
  have hcompl' : IsCompl M' N' := by
    refine ⟨?_, codisjoint_iff.mpr ?_⟩
    · rw [disjoint_iff, ← _root_.Submodule.map_inf _ e.injective, hd.eq_bot,
        _root_.Submodule.map_bot]
    · rw [← _root_.Submodule.map_sup, hsup, eq_top_iff]
      intro u _; exact ⟨e.symm u, _root_.Submodule.mem_top, e.apply_symm_apply u⟩
  have htop' : M'.IsTopCompl N' := _root_.Submodule.IsCompl.isTopCompl_of_isClosed hcompl' hM' hN'
  let P' : A.Carrier →L[ℂ] A.Carrier := M'.projectionL N' htop'
  let P : H →L[ℂ] H := e.symm.toContinuousLinearMap.comp (P'.comp e.toContinuousLinearMap)
  have hPidem : IsIdempotentElem P := by
    change P.comp P = P; ext x
    simp only [P, _root_.ContinuousLinearMap.comp_apply, _root_.ContinuousLinearEquiv.coe_coe,
      e.apply_symm_apply]
    rw [ContinuousLinearMap.IsIdempotentElem.apply_idem
      (M'.isIdempotentElem_projectionL htop') (e x)]
  have hPrange : LinearMap.range P.toLinearMap = M := by
    ext x
    simp only [LinearMap.mem_range, _root_.ContinuousLinearMap.coe_coe, P,
      _root_.ContinuousLinearMap.comp_apply, _root_.ContinuousLinearEquiv.coe_coe]
    refine ⟨?_, fun hx ↦ ⟨x, ?_⟩⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨m, hm, hmEq⟩ := M'.projectionL_apply_mem htop' (e y)
      have hmEq' : e m = P' (e y) := hmEq
      rwa [← hmEq', e.symm_apply_apply]
    · rw [(M'.projectionL_eq_self_iff htop' (e x)).mpr ⟨x, hx, rfl⟩, e.symm_apply_apply]
  have hPker : LinearMap.ker P.toLinearMap = N := by
    ext x
    simp only [LinearMap.mem_ker, _root_.ContinuousLinearMap.coe_coe, P,
      _root_.ContinuousLinearMap.comp_apply, _root_.ContinuousLinearEquiv.coe_coe]
    rw [_root_.ContinuousLinearEquiv.map_eq_zero_iff, M'.projectionL_apply_eq_zero_iff htop']
    exact ⟨fun ⟨n, hn, hne⟩ ↦ e.injective hne ▸ hn, fun hx ↦ ⟨x, hx, rfl⟩⟩
  refine ⟨P, ⟨hPidem, hPrange, hPker⟩, fun Q ⟨hQidem, hQrange, hQker⟩ ↦ ?_⟩
  exact (_root_.ContinuousLinearMap.IsIdempotentElem.ext_iff hQidem hPidem).mpr
    ⟨hQrange.trans hPrange.symm, hQker.trans hPker.symm⟩

end ClosedComplementedProj

/-! ### 3. Kreĭn Orthogonality, Orthogonal Complements, and Isotropic Parts -/

section Orthogonality

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [KreinSpace H]

/-- Two subspaces `M₁, M₂ : _root_.Submodule ℂ H` are **Kreĭn orthogonal** if `[x, y] = 0` for all
`x ∈ M₁` and `y ∈ M₂`. -/
def AreKreinOrthogonal (M₁ M₂ : _root_.Submodule ℂ H) : Prop :=
  ∀ x ∈ M₁, ∀ y ∈ M₂, kreinInner x y = 0

theorem areKreinOrthogonal_def (M₁ M₂ : _root_.Submodule ℂ H) :
    AreKreinOrthogonal M₁ M₂ = (∀ x ∈ M₁, ∀ y ∈ M₂, kreinInner x y = 0) := by rfl

@[grind =] theorem areKreinOrthogonal_iff {M₁ M₂ : _root_.Submodule ℂ H} :
    AreKreinOrthogonal M₁ M₂ ↔ ∀ x ∈ M₁, ∀ y ∈ M₂, kreinInner x y = 0 := by rfl

theorem AreKreinOrthogonal.symm {M₁ M₂ : _root_.Submodule ℂ H} (h : AreKreinOrthogonal M₁ M₂) :
    AreKreinOrthogonal M₂ M₁ := fun y hy x hx ↦ by
  rw [← kreinInner_conj_symm, h x hx y hy, map_zero]

theorem areKreinOrthogonal_comm {M₁ M₂ : _root_.Submodule ℂ H} :
    AreKreinOrthogonal M₁ M₂ ↔ AreKreinOrthogonal M₂ M₁ :=
  ⟨AreKreinOrthogonal.symm, AreKreinOrthogonal.symm⟩

theorem AreKreinOrthogonal.mono {M₁ M₂ N₁ N₂ : _root_.Submodule ℂ H}
    (h₁ : N₁ ≤ M₁) (h₂ : N₂ ≤ M₂) (h : AreKreinOrthogonal M₁ M₂) :
    AreKreinOrthogonal N₁ N₂ := fun x hx y hy ↦ h x (h₁ hx) y (h₂ hy)

theorem AreKreinOrthogonal.mono_left {M₁ M₂ N₁ : _root_.Submodule ℂ H}
    (h₁ : N₁ ≤ M₁) (h : AreKreinOrthogonal M₁ M₂) : AreKreinOrthogonal N₁ M₂ := h.mono h₁ le_rfl

theorem AreKreinOrthogonal.mono_right {M₁ M₂ N₂ : _root_.Submodule ℂ H}
    (h₂ : N₂ ≤ M₂) (h : AreKreinOrthogonal M₁ M₂) : AreKreinOrthogonal M₁ N₂ := h.mono le_rfl h₂

theorem AreKreinOrthogonal.sup_left {M₁ M₂ N : _root_.Submodule ℂ H}
    (h₁ : AreKreinOrthogonal M₁ N) (h₂ : AreKreinOrthogonal M₂ N) :
    AreKreinOrthogonal (M₁ ⊔ M₂) N := fun x hx y hy ↦ by
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := _root_.Submodule.mem_sup.mp hx
  rw [kreinInner_add_left, h₁ x₁ hx₁ y hy, h₂ x₂ hx₂ y hy, add_zero]

theorem AreKreinOrthogonal.sup_right {M N₁ N₂ : _root_.Submodule ℂ H}
    (h₁ : AreKreinOrthogonal M N₁) (h₂ : AreKreinOrthogonal M N₂) :
    AreKreinOrthogonal M (N₁ ⊔ N₂) := (h₁.symm.sup_left h₂.symm).symm

theorem AreKreinOrthogonal.topologicalClosure_left {M₁ M₂ : _root_.Submodule ℂ H}
    (h : AreKreinOrthogonal M₁ M₂) : AreKreinOrthogonal M₁.topologicalClosure M₂ :=
  fun _ hx y hy ↦ closure_minimal (fun z hz ↦ h z hz y hy)
    (isClosed_eq (continuous_kreinInner.comp (continuous_id.prodMk continuous_const))
      continuous_const) hx

theorem AreKreinOrthogonal.topologicalClosure_right {M₁ M₂ : _root_.Submodule ℂ H}
    (h : AreKreinOrthogonal M₁ M₂) : AreKreinOrthogonal M₁ M₂.topologicalClosure :=
  (h.symm.topologicalClosure_left).symm

theorem AreKreinOrthogonal.topologicalClosure {M₁ M₂ : _root_.Submodule ℂ H}
    (h : AreKreinOrthogonal M₁ M₂) :
    AreKreinOrthogonal M₁.topologicalClosure M₂.topologicalClosure :=
  h.topologicalClosure_left.topologicalClosure_right

end Orthogonality

end KreinSpace

namespace Submodule

section KreinOrthogonal

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [KreinSpace H]

/-- The **Kreĭn orthogonal complement** `kreinOrthogonal M` of a submodule
`M : _root_.Submodule ℂ H`, consisting of all vectors `x : H` such that `kreinInner y x = 0` for
every `y ∈ M`. -/
def kreinOrthogonal (M : _root_.Submodule ℂ H) : _root_.Submodule ℂ H where
  carrier := {x : H | ∀ y ∈ M, kreinInner y x = 0}
  add_mem' hx₁ hx₂ y hy := by rw [kreinInner_add_right, hx₁ y hy, hx₂ y hy, add_zero]
  zero_mem' y _ := kreinInner_zero_right y
  smul_mem' c x hx y hy := by rw [kreinInner_smul_right, hx y hy, mul_zero]

theorem kreinOrthogonal_def (M : _root_.Submodule ℂ H) :
    (kreinOrthogonal M : Set H) = {x : H | ∀ y ∈ M, kreinInner y x = 0} := by rfl

@[grind =] theorem mem_kreinOrthogonal_iff {M : _root_.Submodule ℂ H} {x : H} :
    x ∈ kreinOrthogonal M ↔ ∀ y ∈ M, kreinInner y x = 0 := by rfl

theorem mem_kreinOrthogonal_iff' {M : _root_.Submodule ℂ H} {x : H} :
    x ∈ kreinOrthogonal M ↔ ∀ y ∈ M, kreinInner x y = 0 :=
  ⟨fun hx y hy ↦ by rw [← kreinInner_conj_symm, hx y hy, map_zero],
   fun hx y hy ↦ by rw [← kreinInner_conj_symm, hx y hy, map_zero]⟩

end KreinOrthogonal

end Submodule

namespace KreinSpace

section OrthogonalBridge

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [KreinSpace H]

theorem areKreinOrthogonal_iff_le_kreinOrthogonal {M₁ M₂ : _root_.Submodule ℂ H} :
    AreKreinOrthogonal M₁ M₂ ↔ M₂ ≤ Submodule.kreinOrthogonal M₁ :=
  ⟨fun h y hy x hx ↦ h x hx y hy, fun h x hx _ hy ↦ h hy x hx⟩

theorem areKreinOrthogonal_iff_le_kreinOrthogonal_left {M₁ M₂ : _root_.Submodule ℂ H} :
    AreKreinOrthogonal M₁ M₂ ↔ M₁ ≤ Submodule.kreinOrthogonal M₂ :=
  areKreinOrthogonal_comm.trans areKreinOrthogonal_iff_le_kreinOrthogonal

theorem areKreinOrthogonal_kreinOrthogonal_right (M : _root_.Submodule ℂ H) :
    AreKreinOrthogonal M (Submodule.kreinOrthogonal M) :=
  areKreinOrthogonal_iff_le_kreinOrthogonal.mpr le_rfl

theorem areKreinOrthogonal_kreinOrthogonal_left (M : _root_.Submodule ℂ H) :
    AreKreinOrthogonal (Submodule.kreinOrthogonal M) M :=
  (areKreinOrthogonal_kreinOrthogonal_right M).symm

namespace AssocHilbert

/-- Transport of `Submodule.kreinOrthogonal M` to `A.Carrier` equals the Hilbert orthogonal
complement of `(J M)` in `A.Carrier`. -/
theorem map_toCarrier_kreinOrthogonal (A : AssocHilbert H) (M : _root_.Submodule ℂ H) :
    (Submodule.kreinOrthogonal M).map A.toCarrier.toLinearMap =
      (M.map (A.toCarrier.toContinuousLinearMap.comp A.symmetry).toLinearMap)ᗮ := by
  ext u; rw [_root_.Submodule.mem_map, _root_.Submodule.mem_orthogonal]
  constructor
  · rintro ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    change ⟪A.toCarrier (A.symmetry y), A.toCarrier x⟫_ℂ = 0
    have hsym : A.toCarrier (A.symmetry y) = A.symmetryCLM (A.toCarrier y) := by
      rw [A.symmetryCLM_apply, A.val_toCarrier]
    rw [hsym, ← A.kreinInner_eq_inner_symmetryCLM]; exact hx y hy
  · intro hu
    refine ⟨u.val, fun y hy ↦ ?_, by ext; exact A.val_toCarrier u.val⟩
    rw [A.kreinInner_eq_inner_symmetryCLM]
    have hsym : A.symmetryCLM (A.toCarrier y) = A.toCarrier (A.symmetry y) := by
      rw [A.symmetryCLM_apply, A.val_toCarrier]
    have hu_eq : A.toCarrier u.val = u := by ext; exact A.val_toCarrier u.val
    rw [hsym, hu_eq]
    exact hu (A.toCarrier (A.symmetry y)) ⟨y, hy, rfl⟩

/-- Explicit representation of `Submodule.kreinOrthogonal M` as the image under `A.symmetry` of
the Hilbert orthogonal complement of `M` in `A.Carrier`. -/
theorem kreinOrthogonal_eq_map_orthogonal (A : AssocHilbert H) (M : _root_.Submodule ℂ H) :
    Submodule.kreinOrthogonal M = (M.map A.toCarrier.toLinearMap)ᗮ.map
      (A.symmetry.comp A.toCarrier.symm.toContinuousLinearMap).toLinearMap := by
  ext x; rw [Submodule.mem_kreinOrthogonal_iff, _root_.Submodule.mem_map]
  constructor
  · intro hx
    refine ⟨A.toCarrier (A.symmetry x), ?_, by
      simp only [_root_.ContinuousLinearMap.coe_coe, _root_.ContinuousLinearMap.comp_apply,
        _root_.ContinuousLinearEquiv.coe_coe, A.toCarrier_symm_apply, A.val_toCarrier,
        A.symmetry_symmetry]⟩
    rw [_root_.Submodule.mem_orthogonal]; rintro _ ⟨y, hy, rfl⟩
    change ⟪A.toCarrier y, A.toCarrier (A.symmetry x)⟫_ℂ = 0
    have hsym : A.toCarrier (A.symmetry x) = A.symmetryCLM (A.toCarrier x) := by
      rw [A.symmetryCLM_apply, A.val_toCarrier]
    have hsym2 : ⟪A.toCarrier y, A.symmetryCLM (A.toCarrier x)⟫_ℂ =
        ⟪A.symmetryCLM (A.toCarrier y), A.toCarrier x⟫_ℂ :=
      (A.isSelfAdjoint_symmetryCLM.isSymmetric _ _).symm
    rw [hsym, hsym2, ← A.kreinInner_eq_inner_symmetryCLM]; exact hx y hy
  · rintro ⟨w, hw, rfl⟩ y hy
    simp only [_root_.ContinuousLinearMap.coe_coe, _root_.ContinuousLinearMap.comp_apply,
      _root_.ContinuousLinearEquiv.coe_coe, A.toCarrier_symm_apply]
    rw [A.kreinInner_eq_inner_symmetryCLM]
    have hsym : A.toCarrier (A.symmetry w.val) = A.symmetryCLM w := (A.symmetryCLM_apply w).symm
    have hJ : ⟪A.symmetryCLM (A.toCarrier y), A.symmetryCLM w⟫_ℂ = ⟪A.toCarrier y, w⟫_ℂ := by
      calc ⟪A.symmetryCLM (A.toCarrier y), A.symmetryCLM w⟫_ℂ
          = ⟪A.symmetryCLM (A.symmetryCLM (A.toCarrier y)), w⟫_ℂ :=
            (A.isSelfAdjoint_symmetryCLM.isSymmetric _ w).symm
        _ = ⟪(A.symmetryCLM.comp A.symmetryCLM) (A.toCarrier y), w⟫_ℂ := rfl
        _ = ⟪A.toCarrier y, w⟫_ℂ := by rw [A.symmetryCLM_comp_self]; rfl
    rw [hsym, hJ]; rw [_root_.Submodule.mem_orthogonal] at hw
    exact hw (A.toCarrier y) ⟨y, hy, rfl⟩

end AssocHilbert

end OrthogonalBridge

end KreinSpace

namespace Submodule

section KreinOrthogonalCalculus

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [KreinSpace H]

theorem isClosed_kreinOrthogonal (M : _root_.Submodule ℂ H) :
    IsClosed (kreinOrthogonal M : Set H) := by
  have hset : (kreinOrthogonal M : Set H) = ⋂ y ∈ (M : Set H), {x : H | kreinInner y x = 0} := by
    ext x; simp [mem_kreinOrthogonal_iff]
  rw [hset]
  exact isClosed_biInter fun y _ ↦
    isClosed_eq (continuous_kreinInner.comp (continuous_const.prodMk continuous_id))
      continuous_const

@[simp, grind =] theorem kreinOrthogonal_bot :
    kreinOrthogonal (⊥ : _root_.Submodule ℂ H) = ⊤ := by
  ext x; simp [mem_kreinOrthogonal_iff]

@[simp, grind =] theorem kreinOrthogonal_top :
    kreinOrthogonal (⊤ : _root_.Submodule ℂ H) = ⊥ := by
  ext x
  simp only [mem_kreinOrthogonal_iff, _root_.Submodule.mem_top, forall_true_left,
    _root_.Submodule.mem_bot]
  exact ⟨kreinInner_nondegenerate_right, fun hx y ↦ by rw [hx, kreinInner_zero_right]⟩

theorem kreinOrthogonal_antitone :
    Antitone (kreinOrthogonal : _root_.Submodule ℂ H → _root_.Submodule ℂ H) :=
  fun _ _ h _ hx y hy ↦ hx y (h hy)

theorem kreinOrthogonal_le_kreinOrthogonal {M₁ M₂ : _root_.Submodule ℂ H} (h : M₁ ≤ M₂) :
    kreinOrthogonal M₂ ≤ kreinOrthogonal M₁ := kreinOrthogonal_antitone h

theorem kreinOrthogonal_sup (M₁ M₂ : _root_.Submodule ℂ H) :
    kreinOrthogonal (M₁ ⊔ M₂) = kreinOrthogonal M₁ ⊓ kreinOrthogonal M₂ := by
  ext x; simp only [mem_kreinOrthogonal_iff, _root_.Submodule.mem_inf]
  refine ⟨fun h ↦ ⟨fun y hy ↦ h y (_root_.Submodule.mem_sup_left hy),
      fun y hy ↦ h y (_root_.Submodule.mem_sup_right hy)⟩, fun ⟨h₁, h₂⟩ y hy ↦ ?_⟩
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := _root_.Submodule.mem_sup.mp hy
  rw [kreinInner_add_left, h₁ y₁ hy₁, h₂ y₂ hy₂, add_zero]

theorem kreinOrthogonal_iSup {ι : Type*} (M : ι → _root_.Submodule ℂ H) :
    kreinOrthogonal (⨆ i, M i) = ⨅ i, kreinOrthogonal (M i) := by
  refine le_antisymm (le_iInf fun i ↦ kreinOrthogonal_antitone (le_iSup M i)) fun x hx ↦ ?_
  rw [_root_.Submodule.mem_iInf] at hx; rw [mem_kreinOrthogonal_iff]; intro y hy
  refine _root_.Submodule.iSup_induction M (motive := fun y ↦ kreinInner y x = 0) hy
    (fun i y hyi ↦ hx i y hyi) (kreinInner_zero_left x)
    (fun y₁ y₂ h₁ h₂ ↦ by rw [kreinInner_add_left, h₁, h₂, add_zero])

@[simp, grind =] theorem kreinOrthogonal_topologicalClosure (M : _root_.Submodule ℂ H) :
    kreinOrthogonal M.topologicalClosure = kreinOrthogonal M := by
  refine le_antisymm (kreinOrthogonal_antitone M.le_topologicalClosure) ?_
  rw [← areKreinOrthogonal_iff_le_kreinOrthogonal]
  exact (areKreinOrthogonal_kreinOrthogonal_right M).topologicalClosure_left

theorem le_kreinOrthogonal_kreinOrthogonal (M : _root_.Submodule ℂ H) :
    M ≤ kreinOrthogonal (kreinOrthogonal M) :=
  areKreinOrthogonal_iff_le_kreinOrthogonal_left.mp (areKreinOrthogonal_kreinOrthogonal_right M)

theorem kreinOrthogonal_kreinOrthogonal_eq_self {M : _root_.Submodule ℂ H}
    (hM : IsClosed (M : Set H)) : kreinOrthogonal (kreinOrthogonal M) = M := by
  obtain ⟨A⟩ := nonempty_assocHilbert H
  let K : _root_.Submodule ℂ A.Carrier := M.map A.toCarrier.toLinearMap
  have hKc : IsClosed (K : Set A.Carrier) := (A.isClosed_map_toCarrier_iff M).mpr hM
  have : CompleteSpace K := hKc.completeSpace_coe
  have h2 := A.map_toCarrier_kreinOrthogonal (kreinOrthogonal M)
  have hJ : (kreinOrthogonal M).map
      (A.toCarrier.toContinuousLinearMap.comp A.symmetry).toLinearMap = Kᗮ := by
    rw [A.kreinOrthogonal_eq_map_orthogonal M, ← _root_.Submodule.map_comp]
    ext u; simp only [_root_.Submodule.mem_map, LinearMap.comp_apply,
      _root_.ContinuousLinearMap.coe_coe]
    refine ⟨fun ⟨w, hw, hwu⟩ ↦ ?_, fun hu ↦ ⟨u, hu, ?_⟩⟩
    · have hwEq : w = u := by
        ext; simpa [AssocHilbert.symmetry_symmetry] using congrArg AssocHilbert.Carrier.val hwu
      exact hwEq ▸ hw
    · ext
      simp only [_root_.ContinuousLinearMap.comp_apply, _root_.ContinuousLinearEquiv.coe_coe,
        A.val_toCarrier, A.toCarrier_symm_apply, A.symmetry_symmetry]
  rw [hJ, K.orthogonal_orthogonal] at h2
  exact _root_.Submodule.map_injective_of_injective A.toCarrier.injective h2

/-- **Double Kreĭn orthogonal theorem.** For any subspace `M : _root_.Submodule ℂ H`,
`kreinOrthogonal (kreinOrthogonal M) = M.topologicalClosure`. -/
@[simp, grind =] theorem kreinOrthogonal_kreinOrthogonal (M : _root_.Submodule ℂ H) :
    kreinOrthogonal (kreinOrthogonal M) = M.topologicalClosure := by
  rw [← kreinOrthogonal_topologicalClosure M,
    kreinOrthogonal_kreinOrthogonal_eq_self M.isClosed_topologicalClosure]

/-- **Kreĭn orthogonal complement of an intersection of closed subspaces.** -/
theorem kreinOrthogonal_inf_closed {M₁ M₂ : _root_.Submodule ℂ H}
    (h₁ : IsClosed (M₁ : Set H)) (h₂ : IsClosed (M₂ : Set H)) :
    kreinOrthogonal (M₁ ⊓ M₂) = (kreinOrthogonal M₁ ⊔ kreinOrthogonal M₂).topologicalClosure := by
  have hsup := kreinOrthogonal_sup (kreinOrthogonal M₁) (kreinOrthogonal M₂)
  rw [kreinOrthogonal_kreinOrthogonal_eq_self h₁,
    kreinOrthogonal_kreinOrthogonal_eq_self h₂] at hsup
  rw [← hsup, kreinOrthogonal_kreinOrthogonal]

/-- Closure-intersection orthogonal complement identity for arbitrary subspaces. -/
theorem kreinOrthogonal_topologicalClosure_inf_kreinOrthogonal (M : _root_.Submodule ℂ H) :
    kreinOrthogonal (M.topologicalClosure ⊓ kreinOrthogonal M) =
      (M ⊔ kreinOrthogonal M).topologicalClosure := by
  rw [kreinOrthogonal_inf_closed M.isClosed_topologicalClosure (isClosed_kreinOrthogonal M),
    kreinOrthogonal_topologicalClosure, kreinOrthogonal_kreinOrthogonal]
  apply le_antisymm
  · refine closure_minimal ?_ (M ⊔ kreinOrthogonal M).isClosed_topologicalClosure
    rw [sup_comm]
    exact sup_le (M.topologicalClosure_mono le_sup_left)
      (le_sup_right.trans (M ⊔ kreinOrthogonal M).le_topologicalClosure)
  · refine (M ⊔ kreinOrthogonal M).topologicalClosure_minimal ?_
      (kreinOrthogonal M ⊔ M.topologicalClosure).isClosed_topologicalClosure
    exact sup_le (M.le_topologicalClosure.trans
      (le_sup_right.trans (kreinOrthogonal M ⊔ M.topologicalClosure).le_topologicalClosure))
      (le_sup_left.trans (kreinOrthogonal M ⊔ M.topologicalClosure).le_topologicalClosure)

/-! ### Isotropic Part -/

/-- The **isotropic part** `M ⊓ kreinOrthogonal M` of a subspace `M : _root_.Submodule ℂ H`. -/
def isotropicPart (M : _root_.Submodule ℂ H) : _root_.Submodule ℂ H := M ⊓ kreinOrthogonal M

theorem isotropicPart_def (M : _root_.Submodule ℂ H) :
    isotropicPart M = M ⊓ kreinOrthogonal M := by rfl

@[grind =] theorem mem_isotropicPart_iff {M : _root_.Submodule ℂ H} {x : H} :
    x ∈ isotropicPart M ↔ x ∈ M ∧ ∀ y ∈ M, kreinInner y x = 0 := by rfl

theorem mem_isotropicPart_iff' {M : _root_.Submodule ℂ H} {x : H} :
    x ∈ isotropicPart M ↔ x ∈ M ∧ ∀ y ∈ M, kreinInner x y = 0 :=
  and_congr_right' mem_kreinOrthogonal_iff'

theorem isNeutral_isotropicPart (M : _root_.Submodule ℂ H) : IsNeutral (isotropicPart M) :=
  isNeutral_iff.mpr fun x hx _ hy ↦
    (mem_isotropicPart_iff.mp hy).2 x (mem_isotropicPart_iff.mp hx).1

theorem le_kreinOrthogonal_iff_isNeutral {M : _root_.Submodule ℂ H} :
    M ≤ kreinOrthogonal M ↔ IsNeutral M := by
  rw [← areKreinOrthogonal_iff_le_kreinOrthogonal, areKreinOrthogonal_iff, isNeutral_iff]

theorem isotropicPart_eq_self_iff_isNeutral {M : _root_.Submodule ℂ H} :
    isotropicPart M = M ↔ IsNeutral M := by
  rw [isotropicPart_def, inf_eq_left, le_kreinOrthogonal_iff_isNeutral]

theorem isClosed_isotropicPart_of_isClosed {M : _root_.Submodule ℂ H}
    (hM : IsClosed (M : Set H)) :
    IsClosed (isotropicPart M : Set H) := hM.inter (isClosed_kreinOrthogonal M)

theorem isotropicPart_kreinOrthogonal_of_isClosed {M : _root_.Submodule ℂ H}
    (hM : IsClosed (M : Set H)) : isotropicPart (kreinOrthogonal M) = isotropicPart M := by
  rw [isotropicPart_def, isotropicPart_def, kreinOrthogonal_kreinOrthogonal_eq_self hM, inf_comm]

@[simp, grind =] theorem isotropicPart_bot :
    isotropicPart (⊥ : _root_.Submodule ℂ H) = ⊥ := by
  rw [isotropicPart_def, bot_inf_eq]

@[simp, grind =] theorem isotropicPart_top :
    isotropicPart (⊤ : _root_.Submodule ℂ H) = ⊥ := by
  rw [isotropicPart_def, kreinOrthogonal_top, inf_bot_eq]
end KreinOrthogonalCalculus
end Submodule

namespace ContinuousLinearMap

section RangeKernelDuality

variable {H₁ : Type u} [AddCommGroup H₁] [Module ℂ H₁] [TopologicalSpace H₁]
variable {H₂ : Type v} [AddCommGroup H₂] [Module ℂ H₂] [TopologicalSpace H₂]
variable {H : Type w} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [KreinSpace H]

/-- Range-kernel duality `ker T♯ = (range T)^[⊥]`. -/
theorem ker_kreinAdjoint [KreinSpace H₁] [KreinSpace H₂] (T : H₁ →L[ℂ] H₂) :
    LinearMap.ker (kreinAdjoint T).toLinearMap =
      Submodule.kreinOrthogonal (LinearMap.range T.toLinearMap) := by
  ext y
  simp only [LinearMap.mem_ker, _root_.ContinuousLinearMap.coe_coe,
    Submodule.mem_kreinOrthogonal_iff, LinearMap.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff]
  refine ⟨fun hy x ↦ by rw [kreinInner_kreinAdjoint_right, hy, kreinInner_zero_right],
    fun hy ↦ kreinInner_nondegenerate_right fun (x : H₁) ↦ ?_⟩
  rw [← kreinInner_kreinAdjoint_right]; exact hy x

/-- Dual range-kernel identity `(range T♯)^[⊥] = ker T`. -/
theorem kreinOrthogonal_range_kreinAdjoint [KreinSpace H₁] [KreinSpace H₂] (T : H₁ →L[ℂ] H₂) :
    Submodule.kreinOrthogonal (LinearMap.range (kreinAdjoint T).toLinearMap) =
      LinearMap.ker T.toLinearMap := by
  have h := ker_kreinAdjoint (kreinAdjoint T); rw [kreinAdjoint_kreinAdjoint] at h; exact h.symm

theorem kreinOrthogonal_ker_kreinAdjoint [KreinSpace H₁] [KreinSpace H₂] (T : H₁ →L[ℂ] H₂) :
    Submodule.kreinOrthogonal (LinearMap.ker (kreinAdjoint T).toLinearMap) =
      (LinearMap.range T.toLinearMap).topologicalClosure := by
  rw [ker_kreinAdjoint, Submodule.kreinOrthogonal_kreinOrthogonal]

/-- Two bounded operators `S : H₁ →L[ℂ] H` and `T : H₂ →L[ℂ] H` have Kreĭn-orthogonal ranges if
and only if `(kreinAdjoint S).comp T = 0`. -/
theorem areKreinOrthogonal_range_iff [KreinSpace H₁] {S : H₁ →L[ℂ] H} {T : H₂ →L[ℂ] H} :
    AreKreinOrthogonal (LinearMap.range S.toLinearMap) (LinearMap.range T.toLinearMap) ↔
      (kreinAdjoint S).comp T = 0 := by
  rw [areKreinOrthogonal_iff]
  simp only [LinearMap.mem_range, _root_.ContinuousLinearMap.coe_coe, forall_exists_index,
    forall_apply_eq_imp_iff]
  refine ⟨fun h ↦ ?_, fun h u v ↦ ?_⟩
  · ext v; exact kreinInner_nondegenerate_right fun (u : H₁) ↦ by
      rw [_root_.ContinuousLinearMap.comp_apply, ← kreinInner_kreinAdjoint_right]; exact h u v
  · rw [kreinInner_kreinAdjoint_right]
    have hv : kreinAdjoint S (T v) = 0 := DFunLike.congr_fun h v
    rw [hv, kreinInner_zero_right]

theorem areKreinOrthogonal_range_iff' [KreinSpace H₂] {S : H₁ →L[ℂ] H} {T : H₂ →L[ℂ] H} :
    AreKreinOrthogonal (LinearMap.range S.toLinearMap) (LinearMap.range T.toLinearMap) ↔
      (kreinAdjoint T).comp S = 0 :=
  areKreinOrthogonal_comm.trans areKreinOrthogonal_range_iff

end RangeKernelDuality

end ContinuousLinearMap

namespace KreinSpace

section Nondegeneracy

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [KreinSpace H]

/-- A subspace `M : _root_.Submodule ℂ H` is **nondegenerate** in `H` if
`Submodule.isotropicPart M = ⊥`. -/
def IsNondegenerate (M : _root_.Submodule ℂ H) : Prop := Submodule.isotropicPart M = ⊥

theorem isNondegenerate_def (M : _root_.Submodule ℂ H) :
    IsNondegenerate M = (Submodule.isotropicPart M = ⊥) := by rfl

@[simp, grind =] theorem isNondegenerate_iff {M : _root_.Submodule ℂ H} :
    IsNondegenerate M ↔ Submodule.isotropicPart M = ⊥ := by rfl

theorem disjoint_kreinOrthogonal_iff_isNondegenerate {M : _root_.Submodule ℂ H} :
    Disjoint M (Submodule.kreinOrthogonal M) ↔ IsNondegenerate M := by
  rw [disjoint_iff, isNondegenerate_iff, Submodule.isotropicPart_def]

theorem isNondegenerate_iff_forall {M : _root_.Submodule ℂ H} :
    IsNondegenerate M ↔ ∀ x ∈ M, (∀ y ∈ M, kreinInner x y = 0) → x = 0 := by
  rw [isNondegenerate_iff, _root_.Submodule.eq_bot_iff]
  refine ⟨fun h x hx hxy ↦ h x (Submodule.mem_isotropicPart_iff'.mpr ⟨hx, hxy⟩),
    fun h x hx ↦ ?_⟩
  obtain ⟨hxM, hxy⟩ := Submodule.mem_isotropicPart_iff'.mp hx; exact h x hxM hxy

theorem isNondegenerate_bot : IsNondegenerate (⊥ : _root_.Submodule ℂ H) := by simp

theorem isNondegenerate_top : IsNondegenerate (⊤ : _root_.Submodule ℂ H) := by simp

theorem IsStrictlyPositiveSubspace.isNondegenerate {M : _root_.Submodule ℂ H}
    (hM : IsStrictlyPositiveSubspace M) : IsNondegenerate M :=
  isNondegenerate_iff_forall.mpr fun x hx h0 ↦ by
    by_contra hx0; have hpos := isStrictlyPositiveSubspace_iff.mp hM x hx hx0
    rw [h0 x hx, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos

theorem IsStrictlyNegativeSubspace.isNondegenerate {M : _root_.Submodule ℂ H}
    (hM : IsStrictlyNegativeSubspace M) : IsNondegenerate M :=
  isNondegenerate_iff_forall.mpr fun x hx h0 ↦ by
    by_contra hx0; have hneg := isStrictlyNegativeSubspace_iff.mp hM x hx hx0
    rw [h0 x hx, Complex.zero_re] at hneg; exact lt_irrefl 0 hneg
end Nondegeneracy

/-! ### 4. Operator Ranges in Kreĭn Spaces -/

namespace AssocHilbert

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [KreinSpace H]

/-- Transporting `M : _root_.Submodule ℂ H` to `A.Carrier` preserves and reflects
`Submodule.IsOperatorRange`. -/
theorem isOperatorRange_map_toCarrier_iff (A : AssocHilbert H) (M : _root_.Submodule ℂ H) :
    Submodule.IsOperatorRange (M.map A.toCarrier.toLinearMap) ↔ Submodule.IsOperatorRange M :=
  ContinuousLinearEquiv.isOperatorRange_map_iff A.toCarrier M

end AssocHilbert

section OperatorRanges

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [KreinSpace H]
variable {H₁ : Type u} [AddCommGroup H₁] [Module ℂ H₁] [TopologicalSpace H₁] [KreinSpace H₁]
variable {H₂ : Type v} [AddCommGroup H₂] [Module ℂ H₂] [TopologicalSpace H₂] [KreinSpace H₂]

/-- Every closed subspace of a complex Kreĭn space is an operator range. -/
theorem isOperatorRange_of_isClosed {M : _root_.Submodule ℂ H} (hM : IsClosed (M : Set H)) :
    Submodule.IsOperatorRange M := by
  obtain ⟨A⟩ := nonempty_assocHilbert H
  exact (A.isOperatorRange_map_toCarrier_iff M).mp
    (Submodule.IsOperatorRange.of_isClosed ((A.isClosed_map_toCarrier_iff M).mpr hM))

/-- The Kreĭn orthogonal complement `Submodule.kreinOrthogonal M` of any subspace is an operator
range. -/
theorem isOperatorRange_kreinOrthogonal (M : _root_.Submodule ℂ H) :
    Submodule.IsOperatorRange (Submodule.kreinOrthogonal M) :=
  isOperatorRange_of_isClosed (Submodule.isClosed_kreinOrthogonal M)

/-- The range of any bounded linear operator `T : H₁ →L[ℂ] H₂` between complex Kreĭn spaces
(in arbitrary universes) is an operator range in `H₂`. -/
theorem isOperatorRange_range_clm (T : H₁ →L[ℂ] H₂) :
    Submodule.IsOperatorRange (LinearMap.range T.toLinearMap) := by
  obtain ⟨A₁⟩ := nonempty_assocHilbert H₁
  obtain ⟨A₂⟩ := nonempty_assocHilbert H₂
  rw [← A₂.isOperatorRange_map_toCarrier_iff]
  have hrange : (LinearMap.range T.toLinearMap).map A₂.toCarrier.toLinearMap =
      LinearMap.range (A₁.mapCLM A₂ T).toLinearMap := by
    ext u
    simp only [_root_.Submodule.mem_map, LinearMap.mem_range, _root_.ContinuousLinearMap.coe_coe,
      AssocHilbert.mapCLM_apply]
    refine ⟨?_, fun ⟨v, hv⟩ ↦ ⟨T v.val, ⟨v.val, rfl⟩, hv⟩⟩
    rintro ⟨_, ⟨x, rfl⟩, hxu⟩; exact ⟨A₁.toCarrier x, by simpa [A₁.val_toCarrier] using hxu⟩
  rw [hrange]; exact Submodule.isOperatorRange_range_of_clm (A₁.mapCLM A₂ T)

namespace IsOperatorRange

/-- **Fillmore–Williams Theorem 2.2 in Kreĭn spaces.** The sum `M₁ ⊔ M₂` of two operator ranges
in a Kreĭn space is an operator range. -/
theorem sup {M₁ M₂ : _root_.Submodule ℂ H}
    (h₁ : Submodule.IsOperatorRange M₁) (h₂ : Submodule.IsOperatorRange M₂) :
    Submodule.IsOperatorRange (M₁ ⊔ M₂) := by
  obtain ⟨A⟩ := nonempty_assocHilbert H
  rw [← A.isOperatorRange_map_toCarrier_iff, _root_.Submodule.map_sup]
  exact ((A.isOperatorRange_map_toCarrier_iff M₁).mpr h₁).sup
    ((A.isOperatorRange_map_toCarrier_iff M₂).mpr h₂)

theorem iSup_finset {ι : Type*} (s : Finset ι) (M : ι → _root_.Submodule ℂ H)
    (hM : ∀ i ∈ s, Submodule.IsOperatorRange (M i)) :
    Submodule.IsOperatorRange (⨆ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.notMem_empty, iSup_false, iSup_bot] using
      Submodule.isOperatorRange_bot
  | insert a s _ ih =>
    rw [Finset.iSup_insert]
    exact sup (hM a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hM i (Finset.mem_insert_of_mem hi))

/-- **Fillmore–Williams Corollary 2 in Kreĭn spaces.** The intersection `M₁ ⊓ M₂` of two operator
ranges in a Kreĭn space is an operator range. -/
theorem inf {M₁ M₂ : _root_.Submodule ℂ H}
    (h₁ : Submodule.IsOperatorRange M₁) (h₂ : Submodule.IsOperatorRange M₂) :
    Submodule.IsOperatorRange (M₁ ⊓ M₂) := by
  obtain ⟨A⟩ := nonempty_assocHilbert H
  rw [← A.isOperatorRange_map_toCarrier_iff, _root_.Submodule.map_inf _ A.toCarrier.injective]
  exact ((A.isOperatorRange_map_toCarrier_iff M₁).mpr h₁).inf
    ((A.isOperatorRange_map_toCarrier_iff M₂).mpr h₂)

theorem iInf_finset {ι : Type*} (s : Finset ι) (M : ι → _root_.Submodule ℂ H)
    (hM : ∀ i ∈ s, Submodule.IsOperatorRange (M i)) :
    Submodule.IsOperatorRange (⨅ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.notMem_empty, iInf_false, iInf_top] using
      Submodule.isOperatorRange_top
  | insert a s _ ih =>
    rw [Finset.iInf_insert]
    exact inf (hM a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hM i (Finset.mem_insert_of_mem hi))

theorem isotropicPart {M : _root_.Submodule ℂ H} (hM : Submodule.IsOperatorRange M) :
    Submodule.IsOperatorRange (Submodule.isotropicPart M) := by
  rw [Submodule.isotropicPart_def]; exact inf hM (isOperatorRange_kreinOrthogonal M)

/-- **Fillmore–Williams Theorem 2.3 in Kreĭn spaces.** If two disjoint operator ranges `M₁` and
`M₂` in a Kreĭn space have closed sum `M₁ ⊔ M₂`, then both `M₁` and `M₂` are closed. -/
theorem isClosed_of_isClosed_sup_disjoint {M₁ M₂ : _root_.Submodule ℂ H}
    (h₁ : Submodule.IsOperatorRange M₁) (h₂ : Submodule.IsOperatorRange M₂)
    (hd : Disjoint M₁ M₂) (hc : IsClosed ((M₁ ⊔ M₂ : _root_.Submodule ℂ H) : Set H)) :
    IsClosed (M₁ : Set H) ∧ IsClosed (M₂ : Set H) := by
  obtain ⟨A⟩ := nonempty_assocHilbert H
  let e := A.toCarrier
  have h₁' := (A.isOperatorRange_map_toCarrier_iff M₁).mpr h₁
  have h₂' := (A.isOperatorRange_map_toCarrier_iff M₂).mpr h₂
  have hd' : Disjoint (M₁.map e.toLinearMap) (M₂.map e.toLinearMap) := by
    rw [disjoint_iff, ← _root_.Submodule.map_inf _ e.injective, hd.eq_bot,
      _root_.Submodule.map_bot]
  have hc' : IsClosed (((M₁.map e.toLinearMap) ⊔ (M₂.map e.toLinearMap) :
      _root_.Submodule ℂ A.Carrier) : Set A.Carrier) := by
    rw [← _root_.Submodule.map_sup]; exact (A.isClosed_map_toCarrier_iff (M₁ ⊔ M₂)).mpr hc
  obtain ⟨hM₁', hM₂'⟩ := h₁'.isClosed_of_isClosed_sup_disjoint h₂' hd' hc'
  exact ⟨(A.isClosed_map_toCarrier_iff M₁).mp hM₁', (A.isClosed_map_toCarrier_iff M₂).mp hM₂'⟩

/-- **Fillmore–Williams Theorem 2.4 in Kreĭn spaces.** If two operator ranges `M₁` and `M₂` in a
Kreĭn space have closed sum `M₁ ⊔ M₂`, there exist closed disjoint subspaces `N₁ ≤ M₁` and
`N₂ ≤ M₂` such that `N₁ ⊔ N₂ = M₁ ⊔ M₂`. -/
theorem exists_closed_le_sup_eq_disjoint {M₁ M₂ : _root_.Submodule ℂ H}
    (h₁ : Submodule.IsOperatorRange M₁) (h₂ : Submodule.IsOperatorRange M₂)
    (hc : IsClosed ((M₁ ⊔ M₂ : _root_.Submodule ℂ H) : Set H)) :
    ∃ N₁ N₂ : _root_.Submodule ℂ H, IsClosed (N₁ : Set H) ∧ IsClosed (N₂ : Set H) ∧
      N₁ ≤ M₁ ∧ N₂ ≤ M₂ ∧ Disjoint N₁ N₂ ∧ N₁ ⊔ N₂ = M₁ ⊔ M₂ := by
  obtain ⟨A⟩ := nonempty_assocHilbert H
  let e := A.toCarrier
  have h₁' := (A.isOperatorRange_map_toCarrier_iff M₁).mpr h₁
  have h₂' := (A.isOperatorRange_map_toCarrier_iff M₂).mpr h₂
  have hc' : IsClosed (((M₁.map e.toLinearMap) ⊔ (M₂.map e.toLinearMap) :
      _root_.Submodule ℂ A.Carrier) : Set A.Carrier) := by
    rw [← _root_.Submodule.map_sup]; exact (A.isClosed_map_toCarrier_iff (M₁ ⊔ M₂)).mpr hc
  obtain ⟨N₁', N₂', hN₁'c, hN₂'c, hle₁', hle₂', hd', hsup'⟩ :=
    h₁'.exists_closed_le_sup_eq_disjoint h₂' hc'
  let N₁ := N₁'.map e.symm.toLinearMap
  let N₂ := N₂'.map e.symm.toLinearMap
  have hback : ∀ K : _root_.Submodule ℂ H, (K.map e.toLinearMap).map e.symm.toLinearMap = K :=
    fun K ↦ by ext x; simp
  have hfwd : ∀ K' : _root_.Submodule ℂ A.Carrier,
      (K'.map e.symm.toLinearMap).map e.toLinearMap = K' :=
    fun K' ↦ by ext u; simp
  refine ⟨N₁, N₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (A.isClosed_map_toCarrier_iff N₁).mp (by rwa [hfwd])
  · exact (A.isClosed_map_toCarrier_iff N₂).mp (by rwa [hfwd])
  · exact (_root_.Submodule.map_mono hle₁').trans_eq (hback M₁)
  · exact (_root_.Submodule.map_mono hle₂').trans_eq (hback M₂)
  · rw [disjoint_iff, ← _root_.Submodule.map_inf _ e.symm.injective, hd'.eq_bot,
      _root_.Submodule.map_bot]
  · rw [← _root_.Submodule.map_sup, hsup', ← _root_.Submodule.map_sup, hback (M₁ ⊔ M₂)]

end IsOperatorRange

end OperatorRanges

/-! ### 5. Concrete Indefinite Witnesses on `WithLp 2 (ℂ × ℂ)` -/

section Witnesses

/-- On `WithLp 2 (ℂ × ℂ)` (`KreinSpace.ofProd ℂ ℂ`), the neutral line `L = span {(1, 1)}` is
equal to its own Kreĭn orthogonal complement (`Submodule.kreinOrthogonal L = L`), so
`Submodule.isotropicPart L = L` is nontrivial and `L` is degenerate (`¬ IsNondegenerate L`). -/
private theorem witness_neutral_line_kreinOrthogonal :
    let _ := ofProd ℂ ℂ
    let v : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 ((1 : ℂ), (1 : ℂ))
    let L : _root_.Submodule ℂ (WithLp 2 (ℂ × ℂ)) := _root_.Submodule.span ℂ {v}
    Submodule.kreinOrthogonal L = L ∧ Submodule.isotropicPart L = L ∧
      Submodule.isotropicPart L ≠ ⊥ ∧ ¬ IsNondegenerate L := by
  let _ := ofProd ℂ ℂ
  let v : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 ((1 : ℂ), (1 : ℂ))
  let L : _root_.Submodule ℂ (WithLp 2 (ℂ × ℂ)) := _root_.Submodule.span ℂ {v}
  have hv_ne : v ≠ 0 := fun hv ↦ one_ne_zero (congrArg WithLp.fst hv)
  have horth : Submodule.kreinOrthogonal L = L := by
    ext x; rw [Submodule.mem_kreinOrthogonal_iff, _root_.Submodule.mem_span_singleton]
    constructor
    · intro hx
      have hvx := hx v (_root_.Submodule.mem_span_singleton_self v)
      rw [ofProd_kreinInner] at hvx
      have heq : x.fst = x.snd := sub_eq_zero.mp (by simpa [v] using hvx)
      refine ⟨x.fst, WithLp.ofLp_injective 2 ?_⟩; ext <;> simp [v, heq]
    · rintro ⟨c, rfl⟩ y hy
      obtain ⟨d, rfl⟩ := _root_.Submodule.mem_span_singleton.mp hy
      rw [kreinInner_smul_left, kreinInner_smul_right, ofProd_kreinInner]
      change starRingEnd ℂ d * (c * (⟪(1 : ℂ), (1 : ℂ)⟫_ℂ - ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ)) = 0; ring
  have hiso : Submodule.isotropicPart L = L := by
    rw [Submodule.isotropicPart_def, horth, inf_idem]
  have hne : Submodule.isotropicPart L ≠ ⊥ := by
    rw [hiso]; intro hbot
    have hv0 : v ∈ (⊥ : _root_.Submodule ℂ (WithLp 2 (ℂ × ℂ))) :=
      hbot ▸ _root_.Submodule.mem_span_singleton_self v
    rw [_root_.Submodule.mem_bot] at hv0; exact hv_ne hv0
  exact ⟨horth, hiso, hne, fun hnd ↦ hne hnd⟩

private noncomputable def mat2CLM (a b c d : ℂ) :
    WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) :=
  let fst := WithLp.fstL 2 ℂ ℂ ℂ
  let snd := WithLp.sndL 2 ℂ ℂ ℂ
  (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ).symm.toContinuousLinearMap.comp
    ((a • fst + b • snd).prod (c • fst + d • snd))

private lemma mat2CLM_fst (a b c d : ℂ) (x : WithLp 2 (ℂ × ℂ)) :
    (mat2CLM a b c d x).fst = a * x.fst + b * x.snd := rfl

private lemma mat2CLM_snd (a b c d : ℂ) (x : WithLp 2 (ℂ × ℂ)) :
    (mat2CLM a b c d x).snd = c * x.fst + d * x.snd := rfl

private lemma withLp2_ext {x y : WithLp 2 (ℂ × ℂ)} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) :
    x = y := WithLp.ofLp_injective 2 (Prod.ext h1 h2)

private lemma complex_inner_eq (z w : ℂ) : ⟪z, w⟫_ℂ = w * starRingEnd ℂ z := rfl

/-- On `WithLp 2 (ℂ × ℂ)` (`KreinSpace.ofProd ℂ ℂ`), there exists an oblique Kreĭn projection
`P` (`IsKreinProj P`) that is NOT Hilbert self-adjoint (`¬ IsSelfAdjoint P`). -/
private theorem witness_isKreinProj_not_isSelfAdjoint :
    let _ := ofProd ℂ ℂ
    ∃ P : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ),
      ContinuousLinearMap.IsKreinProj P ∧ ¬ IsSelfAdjoint P := by
  let _ := ofProd ℂ ℂ
  let P := mat2CLM (4 / 3) (2 / 3) (-2 / 3) (-1 / 3)
  refine ⟨P, ⟨?_, ?_⟩, ?_⟩
  · change P.comp P = P; ext x
    refine withLp2_ext ?_ ?_ <;>
      simp only [_root_.ContinuousLinearMap.comp_apply, P, mat2CLM_fst, mat2CLM_snd] <;> ring
  · refine ContinuousLinearMap.isKreinSelfAdjoint_iff_kreinInner.mpr fun x y ↦ ?_
    rw [ofProd_kreinInner, ofProd_kreinInner, complex_inner_eq, complex_inner_eq,
      complex_inner_eq, complex_inner_eq]
    simp only [P, mat2CLM_fst, mat2CLM_snd, map_add, map_mul, map_div₀, map_neg,
      map_ofNat, map_one]; ring
  · intro hsa
    have hsym := hsa.isSymmetric (WithLp.toLp 2 (1, 0)) (WithLp.toLp 2 (0, 1))
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, complex_inner_eq, complex_inner_eq,
      complex_inner_eq, complex_inner_eq] at hsym
    have hre : ((0 : ℂ) * starRingEnd ℂ ((4 / 3 : ℂ) * 1 + (2 / 3 : ℂ) * 0) +
        (1 : ℂ) * starRingEnd ℂ ((-2 / 3 : ℂ) * 1 + (-1 / 3 : ℂ) * 0)).re =
        (((4 / 3 : ℂ) * 0 + (2 / 3 : ℂ) * 1) * starRingEnd ℂ 1 +
          ((-2 / 3 : ℂ) * 0 + (-1 / 3 : ℂ) * 1) * starRingEnd ℂ 0).re :=
      congrArg Complex.re hsym
    simp [map_ofNat] at hre; norm_num at hre

/-- On `WithLp 2 (ℂ × ℂ)` (`KreinSpace.ofProd ℂ ℂ`), the Hilbert orthogonal projection `Q` onto
the neutral line `span {(1, 1)}` is a Kreĭn-normal projection (`IsKreinNormalProj Q`) with
`(kreinAdjoint Q).comp Q = 0`, and is NOT Kreĭn self-adjoint (`¬ IsKreinSelfAdjoint Q`). -/
private theorem witness_isKreinNormalProj_not_isKreinSelfAdjoint :
    let _ := ofProd ℂ ℂ
    ∃ Q : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ),
      ContinuousLinearMap.IsKreinNormalProj Q ∧ ¬ ContinuousLinearMap.IsKreinSelfAdjoint Q ∧
      (ContinuousLinearMap.kreinAdjoint Q).comp Q = 0 := by
  let _ := ofProd ℂ ℂ
  let Q := mat2CLM (1 / 2) (1 / 2) (1 / 2) (1 / 2)
  let Qsharp := mat2CLM (1 / 2) (-1 / 2) (-1 / 2) (1 / 2)
  have hQadj : ContinuousLinearMap.kreinAdjoint Q = Qsharp :=
    ContinuousLinearMap.kreinAdjoint_eq_iff.mpr fun x y ↦ by
      rw [ofProd_kreinInner, ofProd_kreinInner, complex_inner_eq, complex_inner_eq,
        complex_inner_eq, complex_inner_eq]
      simp only [Q, Qsharp, mat2CLM_fst, mat2CLM_snd, map_add, map_mul, map_div₀,
        map_ofNat, map_one]; ring
  have hQidem : IsIdempotentElem Q := by
    change Q.comp Q = Q; ext x; refine withLp2_ext ?_ ?_ <;>
      simp only [_root_.ContinuousLinearMap.comp_apply, Q, mat2CLM_fst, mat2CLM_snd] <;> ring
  have hQsharpQ : (ContinuousLinearMap.kreinAdjoint Q).comp Q = 0 := by
    rw [hQadj]; ext x; refine withLp2_ext ?_ ?_
    · change (Qsharp (Q x)).fst = 0; simp only [Q, Qsharp, mat2CLM_fst, mat2CLM_snd]; ring
    · change (Qsharp (Q x)).snd = 0; simp only [Q, Qsharp, mat2CLM_fst, mat2CLM_snd]; ring
  have hQQsharp : Q.comp (ContinuousLinearMap.kreinAdjoint Q) = 0 := by
    rw [hQadj]; ext x; refine withLp2_ext ?_ ?_
    · change (Q (Qsharp x)).fst = 0; simp only [Q, Qsharp, mat2CLM_fst, mat2CLM_snd]; ring
    · change (Q (Qsharp x)).snd = 0; simp only [Q, Qsharp, mat2CLM_fst, mat2CLM_snd]; ring
  have hQnorm : ContinuousLinearMap.IsKreinNormal Q := by
    rw [ContinuousLinearMap.isKreinNormal_iff, hQsharpQ, hQQsharp]
  have hnotSA : ¬ ContinuousLinearMap.IsKreinSelfAdjoint Q := by
    rw [ContinuousLinearMap.isKreinSelfAdjoint_iff, hQadj]; intro heq
    have h1 := congrArg (fun z : WithLp 2 (ℂ × ℂ) ↦ (z.fst).re)
      (DFunLike.congr_fun heq (WithLp.toLp 2 (1, 1)))
    simp only [Q, Qsharp, mat2CLM_fst] at h1; norm_num at h1
  exact ⟨Q, ⟨hQidem, hQnorm⟩, hnotSA, hQsharpQ⟩

end Witnesses

end KreinSpace

end PaperLib
