module

public import PaperLib.RepresentationTheory.Quiver.AuxiliaryQuiver
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.RepresentationTheory.Quiver.FiniteRepType.Correspondence
public import TauCeti.RepresentationTheory.Quiver.FiniteRepType.Gabriel
public import TauCeti.RepresentationTheory.Quiver.Preprojective.ADE.A2.Basic
import TauCeti.RepresentationTheory.Quiver.Acyclic.PathAlgebra

/-!
# Gabriel's Theorem for Left and Right Path Algebra Modules

This module defines Dynkin quivers (`RepresentationTheory.Quiver.IsDynkinQuiver`) and transports
Gabriel's correspondence from quiver representations
(`TauCeti.gabrielIndecomposableEquivPositiveRoot`)
to both finite-dimensional left and right modules over the path algebra `TauCeti.pathAlgebra k Q`
over an arbitrary field `k`.

For right modules (`ModuleCat (pathAlgebra k Q)ᵐᵒᵖ`), scalars are restricted along the canonical
`k`-algebra isomorphism `TauCeti.PathAlgebra.opAlgEquiv` from `pathAlgebra k Qᵒᵖ` to
`(pathAlgebra k Q)ᵐᵒᵖ`, and invariance of the Tits form under arrow reversal
(`RepresentationTheory.titsForm_opposite_eq`) identifies positive roots of `Qᵒᵖ` directly with
positive roots of `Q`.

## Main declarations

* `RepresentationTheory.Quiver.IsDynkinQuiver`: finite connected simply-laced Dynkin quivers, with
  `RepresentationTheory.isDynkinQuiver_def`,
  `RepresentationTheory.isDynkinQuiver_iff_connected_and_posDef`,
  `RepresentationTheory.Quiver.IsDynkinQuiver.posDef_titsForm`,
  `RepresentationTheory.Quiver.IsDynkinQuiver.opposite`,
  `RepresentationTheory.Quiver.IsDynkinQuiver.finite_totalPath`, and
  `RepresentationTheory.Quiver.IsDynkinQuiver.finiteDimensional_pathAlgebra`.
* `RepresentationTheory.titsForm_opposite_eq`, `RepresentationTheory.posDef_titsForm_opposite`:
  invariance of `titsForm` and its positive definiteness under passage to `Qᵒᵖ`.
* `RepresentationTheory.pathAlgebraModDimVector`,
  `RepresentationTheory.pathAlgebraRightModDimVector`:
  dimension vectors of left and right `pathAlgebra k Q`-modules.
* `RepresentationTheory.gabrielModuleEquivPositiveRoot`,
  `RepresentationTheory.gabrielRightModuleEquivPositiveRoot`: Gabriel's bijection between
  isomorphism classes of finite-dimensional indecomposable left (resp. right)
  `pathAlgebra k Q`-modules and positive roots `{ d : Q → ℤ // 0 ≤ d ∧ titsForm Q d = 1 }`.
* `RepresentationTheory.nonempty_iso_of_pathAlgebraModDimVector_eq`,
  `RepresentationTheory.nonempty_iso_of_pathAlgebraRightModDimVector_eq`: finite-dimensional
  indecomposable left (resp. right) `pathAlgebra k Q`-modules over a Dynkin quiver are uniquely
  determined up to isomorphism by their dimension vectors.
* `RepresentationTheory.isDynkinQuiver_preprojectiveA2Quiver`,
  `RepresentationTheory.not_isDynkinQuiver_of_loop`,
  `RepresentationTheory.not_isDynkinQuiver_loopQuiver`: positive and negative witnesses.
-/

public section

namespace RepresentationTheory

open CategoryTheory TauCeti
open scoped ModuleCat Pointwise

universe u v w t

/-! ### Opposite quiver instances and Tits form invariance -/

/-- Finiteness of vertices transfers to the opposite type `Qᵒᵖ`. -/
noncomputable scoped instance instFintypeOpposite (Q : Type v) [Fintype Q] : Fintype Qᵒᵖ :=
  Fintype.ofEquiv Q Opposite.equivToOpposite

/-- Finiteness of arrows between any two vertices transfers to the opposite quiver `Qᵒᵖ`. -/
noncomputable scoped instance instFintypeHomOpposite {Q : Type v} [_root_.Quiver.{w} Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (a b : Qᵒᵖ) : Fintype (a ⟶ b) :=
  Fintype.ofEquiv (b.unop ⟶ a.unop) (_root_.Quiver.Hom.opEquiv (V := Q))

section OppositeTitsForm

variable {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]

/-- Reversing all arrows of a finite quiver preserves its Tits form. -/
theorem titsForm_opposite_eq (d : Q → ℤ) :
    titsForm Qᵒᵖ (fun v ↦ d v.unop) = titsForm Q d := by
  rw [titsForm_def, titsForm_def, eulerForm_eq_sum_card, eulerForm_eq_sum_card]
  have hdiag : (∑ v : Qᵒᵖ, d v.unop * d v.unop) = ∑ v : Q, d v * d v :=
    Fintype.sum_equiv Opposite.equivToOpposite.symm _ _ fun _ ↦ rfl
  have h1 :
      (∑ a : Qᵒᵖ, ∑ b : Qᵒᵖ, (Fintype.card (a ⟶ b) : ℤ) * (d a.unop * d b.unop)) =
        ∑ a : Q, ∑ b : Q, (Fintype.card (b ⟶ a) : ℤ) * (d a * d b) := by
    refine Fintype.sum_equiv Opposite.equivToOpposite.symm _ _ fun a ↦
      Fintype.sum_equiv Opposite.equivToOpposite.symm _ _ fun b ↦ ?_
    have hcard : Fintype.card (a ⟶ b) = Fintype.card (b.unop ⟶ a.unop) :=
      Fintype.card_congr (_root_.Quiver.Hom.opEquiv (V := Q)).symm
    change (Fintype.card (a ⟶ b) : ℤ) * (d a.unop * d b.unop) =
      (Fintype.card (b.unop ⟶ a.unop) : ℤ) * (d a.unop * d b.unop)
    rw [hcard]
  rw [hdiag, h1, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Positive definiteness of the Tits form is invariant under passing to `Qᵒᵖ`. -/
theorem posDef_titsForm_opposite (hpd : (titsForm Q).PosDef) :
    (titsForm Qᵒᵖ).PosDef := by
  intro d hd
  let d' : Q → ℤ := fun v ↦ d (Opposite.op v)
  have hd' : d' ≠ 0 := fun h ↦ hd (funext fun v ↦ by simpa [d'] using congrFun h v.unop)
  have heq : (fun v : Qᵒᵖ ↦ d' v.unop) = d := funext fun v ↦ by simp [d']
  rw [← heq, titsForm_opposite_eq]
  exact hpd d' hd'

end OppositeTitsForm

/-- The underlying simple graph of `Qᵒᵖ` is isomorphic to that of `Q`. -/
def Quiver.underlyingGraphOppositeIso (Q : Type v) [_root_.Quiver.{w} Q] :
    Quiver.underlyingGraph Qᵒᵖ ≃g Quiver.underlyingGraph Q where
  toEquiv := Opposite.equivToOpposite.symm
  map_rel_iff' {a b} := by
    simp only [Quiver.underlyingGraph_adj, Opposite.equivToOpposite_symm_coe]
    refine and_congr (by constructor <;> intro h heq <;> exact h (by
      first | exact Opposite.unop_injective heq | exact congrArg Opposite.unop heq)) ?_
    exact ⟨fun h ↦ h.elim (fun e ↦ Or.inr (e.map _root_.Quiver.Hom.op))
        (fun e ↦ Or.inl (e.map _root_.Quiver.Hom.op)),
      fun h ↦ h.elim (fun e ↦ Or.inr (e.map _root_.Quiver.Hom.unop))
        (fun e ↦ Or.inl (e.map _root_.Quiver.Hom.unop))⟩

/-! ### Dynkin quivers -/

/-- A finite quiver `Q` is a **Dynkin quiver** if its underlying graph is connected, there is at
most one arrow between any two vertices counted across both directions (in particular no loops),
and its underlying graph is isomorphic to a valid simply-laced Dynkin diagram (`A`, `D`, or `E`). -/
def Quiver.IsDynkinQuiver (Q : Type v) [_root_.Quiver.{w} Q]
    [∀ a b : Q, Fintype (a ⟶ b)] : Prop :=
  (Quiver.underlyingGraph Q).Connected ∧
    (∀ a b : Q, Fintype.card (a ⟶ b) + Fintype.card (b ⟶ a) ≤ 1) ∧
    ∃ t : DynkinType, t.Valid ∧ t.IsSimplyLaced ∧
      Nonempty (Quiver.underlyingGraph Q ≃g diagramGraph t.cartanMatrix)

section IsDynkinQuiver

variable {Q : Type v} [_root_.Quiver.{w} Q] [∀ a b : Q, Fintype (a ⟶ b)]

/-- Definitional unfolding of `RepresentationTheory.Quiver.IsDynkinQuiver`. -/
theorem isDynkinQuiver_def :
    Quiver.IsDynkinQuiver Q ↔
      (Quiver.underlyingGraph Q).Connected ∧
        (∀ a b : Q, Fintype.card (a ⟶ b) + Fintype.card (b ⟶ a) ≤ 1) ∧
        ∃ t : DynkinType, t.Valid ∧ t.IsSimplyLaced ∧
          Nonempty (Quiver.underlyingGraph Q ≃g diagramGraph t.cartanMatrix) :=
  Iff.rfl

variable [Fintype Q]

/-- Characterization of `RepresentationTheory.Quiver.IsDynkinQuiver` via connectivity and
positive definiteness of the Tits form. -/
@[simp, grind =]
theorem isDynkinQuiver_iff_connected_and_posDef :
    Quiver.IsDynkinQuiver Q ↔
      (Quiver.underlyingGraph Q).Connected ∧ (titsForm Q).PosDef := by
  rw [isDynkinQuiver_def]
  exact ⟨fun ⟨hconn, hcard, hdyn⟩ ↦ ⟨hconn,
      (titsForm_posDef_iff_card_hom_add_card_hom_le_one_and_exists_dynkinType_iso hconn).mpr
        ⟨hcard, hdyn⟩⟩,
    fun ⟨hconn, hpd⟩ ↦
      have ⟨hcard, hdyn⟩ :=
        (titsForm_posDef_iff_card_hom_add_card_hom_le_one_and_exists_dynkinType_iso hconn).mp hpd
      ⟨hconn, hcard, hdyn⟩⟩

/-- The Tits form of a Dynkin quiver is positive definite. -/
theorem Quiver.IsDynkinQuiver.posDef_titsForm (hQ : Quiver.IsDynkinQuiver Q) :
    (titsForm Q).PosDef :=
  (isDynkinQuiver_iff_connected_and_posDef.mp hQ).2

omit [Fintype Q] in
/-- The opposite of a Dynkin quiver is a Dynkin quiver. -/
theorem Quiver.IsDynkinQuiver.opposite [Finite Q] (hQ : Quiver.IsDynkinQuiver Q) :
    Quiver.IsDynkinQuiver Qᵒᵖ := by
  let _ := Fintype.ofFinite Q
  rw [isDynkinQuiver_iff_connected_and_posDef] at hQ ⊢
  exact ⟨(Quiver.underlyingGraphOppositeIso Q).connected_iff.mpr hQ.1,
    posDef_titsForm_opposite hQ.2⟩

omit [Fintype Q] in
/-- A Dynkin quiver is acyclic and therefore has only finitely many paths. -/
theorem Quiver.IsDynkinQuiver.finite_totalPath [Finite Q] (hQ : Quiver.IsDynkinQuiver Q) :
    Finite (Quiver.TotalPath Q) := by
  let _ := Fintype.ofFinite Q
  exact finite_paths_of_isAcyclic (isAcyclic_of_titsForm_posDef hQ.posDef_titsForm)

omit [Fintype Q] in
/-- The path algebra of a Dynkin quiver over a division ring is finite-dimensional. -/
theorem Quiver.IsDynkinQuiver.finiteDimensional_pathAlgebra [Finite Q]
    (k : Type u) [DivisionRing k] (hQ : Quiver.IsDynkinQuiver Q) :
    FiniteDimensional k (pathAlgebra k Q) := by
  let _ := Fintype.ofFinite Q
  exact finiteDimensional_pathAlgebra_of_isAcyclic k Q
    (isAcyclic_of_titsForm_posDef hQ.posDef_titsForm)

end IsDynkinQuiver

/-! ### Dimension vectors of left and right path-algebra modules -/

private def restrictScalarsLinearEquiv {k : Type u} [Field k] {A B : Type*} [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) (M : ModuleCat.{t} B) :
    (ModuleCat.restrictScalars e.toRingHom).obj M ≃ₗ[k] M where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    change algebraMap k A r • (show (ModuleCat.restrictScalars e.toRingHom).obj M from x) =
      algebraMap k B r • x
    rw [ModuleCat.restrictScalars.smul_def]
    exact congrArg (· • show M from x) (e.commutes r)

section ModuleDimVector

variable {k : Type u} {Q : Type v} [Field k] [_root_.Quiver.{w} Q] [Finite Q]

/-- The dimension vector of a left `pathAlgebra k Q`-module `M`, given by the dimension vector of
the associated quiver representation `(quiverRepFunctor k Q).obj M`. -/
noncomputable def pathAlgebraModDimVector (M : ModuleCat.{t} (pathAlgebra k Q)) : Q → ℕ :=
  dimVector ((quiverRepFunctor k Q).obj M)

/-- Definitional formula for `RepresentationTheory.pathAlgebraModDimVector`. -/
theorem pathAlgebraModDimVector_def (M : ModuleCat.{t} (pathAlgebra k Q)) :
    pathAlgebraModDimVector M = dimVector ((quiverRepFunctor k Q).obj M) := (rfl)

/-- The `i`-th coordinate of `RepresentationTheory.pathAlgebraModDimVector M` is
`Module.finrank k (e_i M)`. -/
@[simp, grind =]
theorem pathAlgebraModDimVector_apply (M : ModuleCat.{t} (pathAlgebra k Q)) (i : Q) :
    pathAlgebraModDimVector M i = Module.finrank k (vertexComponent k M i) :=
  dimVector_quiverRepOfModule k Q M i

/-- Isomorphic left `pathAlgebra k Q`-modules have equal dimension vectors. -/
theorem pathAlgebraModDimVector_of_iso {M N : ModuleCat.{t} (pathAlgebra k Q)} (e : M ≅ N) :
    pathAlgebraModDimVector M = pathAlgebraModDimVector N :=
  dimVector_eq_of_iso ((quiverRepFunctor k Q).mapIso e)

/-- The dimension vector of a right `pathAlgebra k Q`-module `M` (modeled as a left
`(pathAlgebra k Q)ᵐᵒᵖ`-module), obtained by restricting scalars along
`TauCeti.PathAlgebra.opAlgEquiv k Q` and reading the representation of `Qᵒᵖ` at `Opposite.op i`. -/
noncomputable def pathAlgebraRightModDimVector
    (M : ModuleCat.{t} (pathAlgebra k Q)ᵐᵒᵖ) : Q → ℕ :=
  fun i ↦ dimVector ((quiverRepFunctor k Qᵒᵖ).obj
    ((ModuleCat.restrictScalars (PathAlgebra.opAlgEquiv k Q).toRingHom).obj M)) (Opposite.op i)

/-- Definitional formula for `RepresentationTheory.pathAlgebraRightModDimVector`. -/
theorem pathAlgebraRightModDimVector_def (M : ModuleCat.{t} (pathAlgebra k Q)ᵐᵒᵖ) :
    pathAlgebraRightModDimVector M = fun i ↦ dimVector ((quiverRepFunctor k Qᵒᵖ).obj
      ((ModuleCat.restrictScalars (PathAlgebra.opAlgEquiv k Q).toRingHom).obj M))
      (Opposite.op i) := (rfl)

/-- The `i`-th coordinate of `RepresentationTheory.pathAlgebraRightModDimVector M` is the
`k`-dimension of the `Opposite.op i` vertex component of `M` restricted along
`PathAlgebra.opAlgEquiv k Q`. -/
@[simp, grind =]
theorem pathAlgebraRightModDimVector_apply (M : ModuleCat.{t} (pathAlgebra k Q)ᵐᵒᵖ) (i : Q) :
    pathAlgebraRightModDimVector M i = Module.finrank k (vertexComponent k
      ((ModuleCat.restrictScalars (PathAlgebra.opAlgEquiv k Q).toRingHom).obj M)
      (Opposite.op i)) :=
  dimVector_quiverRepOfModule k Qᵒᵖ _ (Opposite.op i)

/-- The `i`-th coordinate of `RepresentationTheory.pathAlgebraRightModDimVector M` agrees with
`Module.finrank k (op e_i • ⊤)` directly inside the right `pathAlgebra k Q`-module `M`. -/
theorem pathAlgebraRightModDimVector_eq_finrank_op_vertexIdempotent
    (M : ModuleCat.{t} (pathAlgebra k Q)ᵐᵒᵖ) (i : Q) :
    pathAlgebraRightModDimVector M i =
      Module.finrank k
        ↥(MulOpposite.op (PathAlgebra.vertexIdempotent k i) • (⊤ : Submodule k M)) := by
  let e := PathAlgebra.opAlgEquiv k Q
  let M' := (ModuleCat.restrictScalars e.toRingHom).obj M
  let φ := restrictScalarsLinearEquiv e M
  have hmem : ∀ x : M', x ∈ vertexComponent k M' (Opposite.op i) ↔
      φ x ∈ MulOpposite.op (PathAlgebra.vertexIdempotent k i) • (⊤ : Submodule k M) := fun x ↦ by
    rw [mem_vertexComponent_iff_smul_eq_self,
      IsIdempotentElem.mem_smul_top_iff_smul_eq_self
        (show MulOpposite.op (PathAlgebra.vertexIdempotent k i) *
            MulOpposite.op (PathAlgebra.vertexIdempotent k i) = _ by
          rw [← MulOpposite.op_mul, PathAlgebra.vertexIdempotent_mul_self])]
    change e (PathAlgebra.vertexIdempotent k (Opposite.op i)) • (show M from x) = x ↔ _
    rw [PathAlgebra.opAlgEquiv_vertexIdempotent]; rfl
  let ψ : vertexComponent k M' (Opposite.op i) ≃ₗ[k]
      (MulOpposite.op (PathAlgebra.vertexIdempotent k i) • (⊤ : Submodule k M) : Submodule k M) :=
    { toFun := fun x ↦ ⟨φ x.1, (hmem x.1).mp x.2⟩
      invFun := fun x ↦
        ⟨φ.symm x.1, (hmem (φ.symm x.1)).mpr (by rw [φ.apply_symm_apply]; exact x.2)⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl,
      map_add' := fun _ _ ↦ Subtype.ext rfl, map_smul' := fun r x ↦ Subtype.ext (φ.map_smul r x.1) }
  exact (pathAlgebraRightModDimVector_apply M i).trans ψ.finrank_eq

/-- Isomorphic right `pathAlgebra k Q`-modules have equal dimension vectors. -/
theorem pathAlgebraRightModDimVector_of_iso {M N : ModuleCat.{t} (pathAlgebra k Q)ᵐᵒᵖ}
    (e : M ≅ N) :
    pathAlgebraRightModDimVector M = pathAlgebraRightModDimVector N :=
  funext fun i ↦ congrFun (dimVector_eq_of_iso ((quiverRepFunctor k Qᵒᵖ).mapIso
    ((ModuleCat.restrictScalars (PathAlgebra.opAlgEquiv k Q).toRingHom).mapIso e))) (Opposite.op i)

end ModuleDimVector

/-! ### Gabriel's theorem for left and right `pathAlgebra k Q`-modules -/

private noncomputable def uliftQuiverRepFunctor (k : Type u) (Q : Type v) [Field k]
    [_root_.Quiver.{w} Q] :
    QuiverRep.{u, v, w, u} k Q ⥤ QuiverRep.{u, v, w, max u v w} k Q :=
  (Functor.whiskeringRight (Paths Q) _ _).obj (ModuleCat.uliftFunctor.{max v w, u} k)

section GabrielModules

variable {k : Type u} {Q : Type v} [Field k] [_root_.Quiver.{w} Q]

private noncomputable def uliftQuiverRepFunctor_fullyFaithful :
    (uliftQuiverRepFunctor.{u, v, w} k Q).FullyFaithful :=
  (ModuleCat.fullyFaithfulUliftFunctor.{u, u, max v w} k).whiskeringRight (Paths Q)

private theorem dimVector_uliftQuiverRepFunctor_obj (M : QuiverRep.{u, v, w, u} k Q) :
    dimVector ((uliftQuiverRepFunctor.{u, v, w} k Q).obj M) = dimVector M :=
  funext fun i ↦ by
    simp only [dimVector_apply, uliftQuiverRepFunctor, Functor.whiskeringRight_obj_obj,
      Functor.comp_obj]
    exact ULift.moduleEquiv.finrank_eq

private theorem isFinDim_uliftQuiverRepFunctor_obj_iff (M : QuiverRep.{u, v, w, u} k Q) :
    IsFinDim k Q ((uliftQuiverRepFunctor.{u, v, w} k Q).obj M) ↔ IsFinDim k Q M := by
  simp only [isFinDim_iff, uliftQuiverRepFunctor, Functor.whiskeringRight_obj_obj,
    Functor.comp_obj]
  refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · have : FiniteDimensional k (ULift.{max v w, u} (M.obj v)) := h v
    exact ULift.moduleEquiv.finiteDimensional
  · have := h v
    exact ULift.moduleEquiv.symm.finiteDimensional

private theorem indecomposable_quiverRepFunctor_iff [Finite Q]
    (M : ModuleCat.{t} (pathAlgebra k Q)) :
    Indecomposable M ↔ Indecomposable ((quiverRepFunctor k Q).obj M) := by
  let E := quiverRepEquivalence.{u, v, w, t} k Q
  rw [← quiverRepEquivalence_inverse]
  exact ⟨fun hM ↦ E.inverse.indecomposable_obj_of_map_bijective hM
      (E.fullyFaithfulInverse.map_bijective _ _),
    fun hM ↦ (E.functor.indecomposable_obj_of_map_bijective hM
      (E.fullyFaithfulFunctor.map_bijective _ _)).of_iso (E.counitIso.app M)⟩

private theorem finiteDimensional_restrictScalars_algEquiv_iff
    {A B : Type*} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    (e : A ≃ₐ[k] B) (M : ModuleCat.{t} B) :
    FiniteDimensional k ((ModuleCat.restrictScalars e.toRingHom).obj M) ↔
      FiniteDimensional k M :=
  ⟨fun _ ↦ (restrictScalarsLinearEquiv e M).finiteDimensional,
   fun _ ↦ (restrictScalarsLinearEquiv e M).symm.finiteDimensional⟩

variable [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]

private theorem titsForm_pathAlgebraModDimVector_eq_one (hQ : Quiver.IsDynkinQuiver Q)
    (M : ModuleCat.{u} (pathAlgebra k Q)) (hfd : FiniteDimensional k M) (hI : Indecomposable M) :
    titsForm Q (fun i ↦ (pathAlgebraModDimVector M i : ℤ)) = 1 := by
  let L := uliftQuiverRepFunctor.{u, v, w} k Q
  have hL : L.FullyFaithful := uliftQuiverRepFunctor_fullyFaithful
  let R := L.obj ((quiverRepFunctor k Q).obj M)
  have hRfd := (isFinDim_uliftQuiverRepFunctor_obj_iff _).mpr
    (isFinDim_quiverRepFunctor_obj k Q M hfd)
  have hRI := L.indecomposable_obj_of_map_bijective
    ((indecomposable_quiverRepFunctor_iff M).mp hI) (hL.map_bijective _ _)
  have hvec : (fun i ↦ (pathAlgebraModDimVector M i : ℤ)) =
      isoClassDimVector.{u, v, w, u} (toSkeleton ⟨R, hRfd, hRI⟩) := by
    rw [isoClassDimVector_toSkeleton R (isFinDim_iff.mp hRfd) hRI,
      dimVector_uliftQuiverRepFunctor_obj]; rfl
  rw [hvec]
  exact titsForm_isoClassDimVector_eq_one hQ.posDef_titsForm _

omit [Fintype Q] in
/-- Two finite-dimensional indecomposable left `pathAlgebra k Q`-modules over a Dynkin quiver `Q`
with the same dimension vector are isomorphic. -/
theorem nonempty_iso_of_pathAlgebraModDimVector_eq [Finite Q] (hQ : Quiver.IsDynkinQuiver Q)
    {M N : ModuleCat.{u} (pathAlgebra k Q)}
    (hM : FiniteDimensional k M) (hN : FiniteDimensional k N)
    (hIM : Indecomposable M) (hIN : Indecomposable N)
    (hdim : pathAlgebraModDimVector M = pathAlgebraModDimVector N) :
    Nonempty (M ≅ N) := by
  let _ := Fintype.ofFinite Q
  let L := uliftQuiverRepFunctor.{u, v, w} k Q
  have hL : L.FullyFaithful := uliftQuiverRepFunctor_fullyFaithful
  have hRfdM := (isFinDim_uliftQuiverRepFunctor_obj_iff _).mpr
    (isFinDim_quiverRepFunctor_obj k Q M hM)
  have hRfdN := (isFinDim_uliftQuiverRepFunctor_obj_iff _).mpr
    (isFinDim_quiverRepFunctor_obj k Q N hN)
  have hRIM := L.indecomposable_obj_of_map_bijective
    ((indecomposable_quiverRepFunctor_iff M).mp hIM) (hL.map_bijective _ _)
  have hRIN := L.indecomposable_obj_of_map_bijective
    ((indecomposable_quiverRepFunctor_iff N).mp hIN) (hL.map_bijective _ _)
  have hdim' : dimVector (L.obj ((quiverRepFunctor k Q).obj M)) =
      dimVector (L.obj ((quiverRepFunctor k Q).obj N)) := by
    rw [dimVector_uliftQuiverRepFunctor_obj, dimVector_uliftQuiverRepFunctor_obj]; exact hdim
  obtain ⟨e⟩ := nonempty_iso_of_dimVector_eq_of_indecomposable.{u, v, w, u}
    hQ.posDef_titsForm _ _ hRIM hRIN hRfdM hRfdN hdim'
  exact ⟨(quiverRepFunctorFullyFaithful k Q).preimageIso (hL.preimageIso e)⟩

private theorem exists_finDim_indecomposable_pathAlgebraMod (hQ : Quiver.IsDynkinQuiver Q)
    {d : Q → ℤ} (hd : 0 ≤ d) (hroot : titsForm Q d = 1) :
    ∃ (M : ModuleCat.{u} (pathAlgebra k Q)),
      FiniteDimensional k M ∧ Indecomposable M ∧
        (fun i ↦ (pathAlgebraModDimVector M i : ℤ)) = d := by
  obtain ⟨R, hRI, hRfd, hRdim⟩ := exists_indecomposable_dimVector_eq.{u, v, w, u}
    k Q hQ.posDef_titsForm hd hroot
  have hsmall : ∀ v : Paths Q, Small.{u} (R.obj v) := fun v ↦
    have := (isFinDim_iff.mp hRfd) v
    small_of_injective (Module.finBasis k (R.obj v)).repr.injective
  let R' : QuiverRep.{u, v, w, u} k Q :=
    { obj v := ModuleCat.of k (Shrink.{u} (R.obj v))
      map {a b} p := ModuleCat.ofHom <|
        (Shrink.linearEquiv k (R.obj b)).symm.toLinearMap.comp
          ((R.map p).hom.comp (Shrink.linearEquiv k (R.obj a)).toLinearMap)
      map_id v := by apply ModuleCat.hom_ext; ext x; simp
      map_comp f g := by apply ModuleCat.hom_ext; ext x; simp }
  let L := uliftQuiverRepFunctor.{u, v, w} k Q
  have hL : L.FullyFaithful := uliftQuiverRepFunctor_fullyFaithful
  have hiso : L.obj R' ≅ R :=
    NatIso.ofComponents
      (fun v ↦ (ULift.moduleEquiv.trans (Shrink.linearEquiv k (R.obj v))).toModuleIso)
      (fun {a b} p ↦ by
        apply ModuleCat.hom_ext; ext x
        change (Shrink.linearEquiv k (R.obj b))
            ((Shrink.linearEquiv k (R.obj b)).symm
              ((R.map p).hom ((Shrink.linearEquiv k (R.obj a)) x.down))) = _
        exact (Shrink.linearEquiv k (R.obj b)).apply_symm_apply _)
  have hR'fd := (isFinDim_uliftQuiverRepFunctor_obj_iff R').mp (hRfd.of_iso hiso.symm)
  have hR'I : Indecomposable R' := by
    have hLR' := hRI.of_iso hiso.symm
    have hzero : L.map (0 : R' ⟶ R') = 0 := by
      obtain ⟨g, hg⟩ := (hL.map_bijective R' R').2 0
      rw [← Limits.comp_zero (f := g), L.map_comp, hg, Limits.zero_comp]
    refine indecomposable_of_idempotent_eq_zero_or_id (fun hz ↦ hLR'.1 ?_) fun e he ↦ ?_
    · rw [Limits.IsZero.iff_id_eq_zero] at hz ⊢; rw [← L.map_id, hz, hzero]
    · rcases idempotent_eq_zero_or_id_of_indecomposable hLR'
          (by rw [← L.map_comp, he]) with h | h
      · exact Or.inl ((hL.map_bijective R' R').1 (h.trans hzero.symm))
      · exact Or.inr ((hL.map_bijective R' R').1 (h.trans (L.map_id R').symm))
  let E := quiverRepEquivalence.{u, v, w, u} k Q
  let M : ModuleCat.{u} (pathAlgebra k Q) := E.functor.obj R'
  refine ⟨M, module_finite_quiverRepEquivalenceFunctorObj_of_isFinDim k Q R' hR'fd,
    E.functor.indecomposable_obj_of_map_bijective hR'I
      (E.fullyFaithfulFunctor.map_bijective _ _), ?_⟩
  have hisoM : (quiverRepFunctor k Q).obj M ≅ R' := by
    rw [← quiverRepEquivalence_inverse]; exact (E.unitIso.app R').symm
  have hdimM : pathAlgebraModDimVector M = dimVector R :=
    (dimVector_eq_of_iso hisoM).trans <|
      (dimVector_uliftQuiverRepFunctor_obj R').symm.trans (dimVector_eq_of_iso hiso)
  simpa only [hdimM] using hRdim

/-- **Gabriel's theorem for finite-dimensional left `pathAlgebra k Q`-modules** over any field `k`:
for a Dynkin quiver `Q`, the dimension vector `RepresentationTheory.pathAlgebraModDimVector`
induces a bijection between isomorphism classes of finite-dimensional indecomposable left
`pathAlgebra k Q`-modules and the positive roots `{ d : Q → ℤ // 0 ≤ d ∧ titsForm Q d = 1 }`. -/
noncomputable def gabrielModuleEquivPositiveRoot (hQ : Quiver.IsDynkinQuiver Q) :
    Skeleton (ObjectProperty.FullSubcategory
        (fun M : ModuleCat.{u} (pathAlgebra k Q) ↦ FiniteDimensional k M ∧ Indecomposable M)) ≃
      { d : Q → ℤ // 0 ≤ d ∧ titsForm Q d = 1 } :=
  let P : ObjectProperty (ModuleCat.{u} (pathAlgebra k Q)) :=
    fun M ↦ FiniteDimensional k M ∧ Indecomposable M
  Equiv.ofBijective
    (fun X ↦ ⟨fun i ↦ (pathAlgebraModDimVector ((fromSkeleton _).obj X).obj i : ℤ),
      fun _ ↦ Int.natCast_nonneg _,
      titsForm_pathAlgebraModDimVector_eq_one hQ _
        ((fromSkeleton _).obj X).property.1 ((fromSkeleton _).obj X).property.2⟩)
    ⟨fun X Y hXY ↦ by
        have hd : pathAlgebraModDimVector ((fromSkeleton _).obj X).obj =
            pathAlgebraModDimVector ((fromSkeleton _).obj Y).obj :=
          funext fun i ↦ Int.ofNat.inj (congrFun (Subtype.ext_iff.mp hXY) i)
        have hcls := (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso P
          ((fromSkeleton _).obj X).property ((fromSkeleton _).obj Y).property).mpr
          (nonempty_iso_of_pathAlgebraModDimVector_eq hQ
            ((fromSkeleton _).obj X).property.1 ((fromSkeleton _).obj Y).property.1
            ((fromSkeleton _).obj X).property.2 ((fromSkeleton _).obj Y).property.2 hd)
        rwa [toSkeleton_fromSkeleton_obj, toSkeleton_fromSkeleton_obj] at hcls,
      fun ⟨d, hd, hroot⟩ ↦ by
        obtain ⟨M, hfd, hI, hdim⟩ :=
          exists_finDim_indecomposable_pathAlgebraMod (k := k) hQ hd hroot
        refine ⟨toSkeleton (⟨M, hfd, hI⟩ : P.FullSubcategory), Subtype.ext ?_⟩
        have heq : pathAlgebraModDimVector
            ((fromSkeleton P.FullSubcategory).obj (toSkeleton ⟨M, hfd, hI⟩)).obj =
              pathAlgebraModDimVector M :=
          pathAlgebraModDimVector_of_iso
            (P.ι.mapIso (fromSkeletonToSkeletonIso (⟨M, hfd, hI⟩ : P.FullSubcategory)))
        change (fun i ↦ (pathAlgebraModDimVector _ i : ℤ)) = d; rwa [heq]⟩

/-- On the skeleton class of a finite-dimensional indecomposable left `pathAlgebra k Q`-module `M`,
`RepresentationTheory.gabrielModuleEquivPositiveRoot` evaluates to
`RepresentationTheory.pathAlgebraModDimVector M`. -/
@[simp]
theorem coe_gabrielModuleEquivPositiveRoot_toSkeleton (hQ : Quiver.IsDynkinQuiver Q)
    (M : ModuleCat.{u} (pathAlgebra k Q)) (hfd : FiniteDimensional k M) (hI : Indecomposable M) :
    ((gabrielModuleEquivPositiveRoot.{u, v, w} (k := k) hQ
        (toSkeleton ⟨M, hfd, hI⟩) : { d : Q → ℤ // 0 ≤ d ∧ titsForm Q d = 1 }) : Q → ℤ) =
      fun i ↦ (pathAlgebraModDimVector M i : ℤ) := by
  let P : ObjectProperty (ModuleCat.{u} (pathAlgebra k Q)) :=
    fun N ↦ FiniteDimensional k N ∧ Indecomposable N
  have heq : pathAlgebraModDimVector
      ((fromSkeleton P.FullSubcategory).obj (toSkeleton ⟨M, hfd, hI⟩)).obj =
        pathAlgebraModDimVector M :=
    pathAlgebraModDimVector_of_iso
      (P.ι.mapIso (fromSkeletonToSkeletonIso (⟨M, hfd, hI⟩ : P.FullSubcategory)))
  change (fun i ↦ (pathAlgebraModDimVector _ i : ℤ)) = _; rw [heq]

omit [Fintype Q] in
/-- Two finite-dimensional indecomposable right `pathAlgebra k Q`-modules over a Dynkin quiver `Q`
with the same dimension vector are isomorphic. -/
theorem nonempty_iso_of_pathAlgebraRightModDimVector_eq [Finite Q] (hQ : Quiver.IsDynkinQuiver Q)
    {M N : ModuleCat.{u} (pathAlgebra k Q)ᵐᵒᵖ}
    (hM : FiniteDimensional k M) (hN : FiniteDimensional k N)
    (hIM : Indecomposable M) (hIN : Indecomposable N)
    (hdim : pathAlgebraRightModDimVector M = pathAlgebraRightModDimVector N) :
    Nonempty (M ≅ N) := by
  let _ := Fintype.ofFinite Q
  let E := ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{_, _, u}
    (PathAlgebra.opAlgEquiv k Q).toRingEquiv
  obtain ⟨e⟩ := nonempty_iso_of_pathAlgebraModDimVector_eq hQ.opposite
    ((finiteDimensional_restrictScalars_algEquiv_iff (PathAlgebra.opAlgEquiv k Q) M).mpr hM)
    ((finiteDimensional_restrictScalars_algEquiv_iff (PathAlgebra.opAlgEquiv k Q) N).mpr hN)
    (E.functor.indecomposable_obj_of_map_bijective hIM (E.fullyFaithfulFunctor.map_bijective _ _))
    (E.functor.indecomposable_obj_of_map_bijective hIN (E.fullyFaithfulFunctor.map_bijective _ _))
    (funext fun v ↦ congrFun hdim v.unop)
  exact ⟨E.fullyFaithfulFunctor.preimageIso e⟩

/-- **Gabriel's theorem for finite-dimensional right `pathAlgebra k Q`-modules** over any field `k`:
for a Dynkin quiver `Q`, the dimension vector `RepresentationTheory.pathAlgebraRightModDimVector`
induces a bijection between isomorphism classes of finite-dimensional indecomposable right
`pathAlgebra k Q`-modules (`ModuleCat (pathAlgebra k Q)ᵐᵒᵖ`) and the positive roots
`{ d : Q → ℤ // 0 ≤ d ∧ titsForm Q d = 1 }`. -/
noncomputable def gabrielRightModuleEquivPositiveRoot (hQ : Quiver.IsDynkinQuiver Q) :
    Skeleton (ObjectProperty.FullSubcategory
        (fun M : ModuleCat.{u} (pathAlgebra k Q)ᵐᵒᵖ ↦
          FiniteDimensional k M ∧ Indecomposable M)) ≃
      { d : Q → ℤ // 0 ≤ d ∧ titsForm Q d = 1 } :=
  let E := ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{_, _, u}
    (PathAlgebra.opAlgEquiv k Q).toRingEquiv
  let P : ObjectProperty (ModuleCat.{u} (pathAlgebra k Q)ᵐᵒᵖ) :=
    fun M ↦ FiniteDimensional k M ∧ Indecomposable M
  Equiv.ofBijective
    (fun X ↦ ⟨fun i ↦ (pathAlgebraRightModDimVector ((fromSkeleton _).obj X).obj i : ℤ),
      fun _ ↦ Int.natCast_nonneg _, by
        rw [← titsForm_opposite_eq]
        exact titsForm_pathAlgebraModDimVector_eq_one hQ.opposite
          (E.functor.obj ((fromSkeleton _).obj X).obj)
          ((finiteDimensional_restrictScalars_algEquiv_iff (PathAlgebra.opAlgEquiv k Q) _).mpr
            ((fromSkeleton _).obj X).property.1)
          (E.functor.indecomposable_obj_of_map_bijective ((fromSkeleton _).obj X).property.2
            (E.fullyFaithfulFunctor.map_bijective _ _))⟩)
    ⟨fun X Y hXY ↦ by
        have hd : pathAlgebraRightModDimVector ((fromSkeleton _).obj X).obj =
            pathAlgebraRightModDimVector ((fromSkeleton _).obj Y).obj :=
          funext fun i ↦ Int.ofNat.inj (congrFun (Subtype.ext_iff.mp hXY) i)
        have hcls := (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso P
          ((fromSkeleton _).obj X).property ((fromSkeleton _).obj Y).property).mpr
          (nonempty_iso_of_pathAlgebraRightModDimVector_eq hQ
            ((fromSkeleton _).obj X).property.1 ((fromSkeleton _).obj Y).property.1
            ((fromSkeleton _).obj X).property.2 ((fromSkeleton _).obj Y).property.2 hd)
        rwa [toSkeleton_fromSkeleton_obj, toSkeleton_fromSkeleton_obj] at hcls,
      fun ⟨d, hd, hroot⟩ ↦ by
        obtain ⟨M', hfd', hI', hdim'⟩ := exists_finDim_indecomposable_pathAlgebraMod
          (k := k) hQ.opposite (fun v ↦ hd v.unop) (by rw [titsForm_opposite_eq, hroot])
        let M := E.inverse.obj M'
        have hfd := (finiteDimensional_restrictScalars_algEquiv_iff
          (PathAlgebra.opAlgEquiv k Q).symm M').mpr hfd'
        have hI := E.inverse.indecomposable_obj_of_map_bijective hI'
          (E.fullyFaithfulInverse.map_bijective _ _)
        refine ⟨toSkeleton (⟨M, hfd, hI⟩ : P.FullSubcategory), Subtype.ext ?_⟩
        have heq : pathAlgebraRightModDimVector
            ((fromSkeleton P.FullSubcategory).obj (toSkeleton ⟨M, hfd, hI⟩)).obj =
              pathAlgebraRightModDimVector M :=
          pathAlgebraRightModDimVector_of_iso
            (P.ι.mapIso (fromSkeletonToSkeletonIso (⟨M, hfd, hI⟩ : P.FullSubcategory)))
        change (fun i ↦ (pathAlgebraRightModDimVector _ i : ℤ)) = d
        rw [heq]; funext i
        have hdimM :
            pathAlgebraRightModDimVector M i = pathAlgebraModDimVector M' (Opposite.op i) :=
          congrFun (pathAlgebraModDimVector_of_iso (E.counitIso.app M')) (Opposite.op i)
        rw [hdimM]; exact congrFun hdim' (Opposite.op i)⟩

/-- On the skeleton class of a finite-dimensional indecomposable right `pathAlgebra k Q`-module `M`,
`RepresentationTheory.gabrielRightModuleEquivPositiveRoot` evaluates to
`RepresentationTheory.pathAlgebraRightModDimVector M`. -/
@[simp]
theorem coe_gabrielRightModuleEquivPositiveRoot_toSkeleton (hQ : Quiver.IsDynkinQuiver Q)
    (M : ModuleCat.{u} (pathAlgebra k Q)ᵐᵒᵖ) (hfd : FiniteDimensional k M)
    (hI : Indecomposable M) :
    ((gabrielRightModuleEquivPositiveRoot.{u, v, w} (k := k) hQ
        (toSkeleton ⟨M, hfd, hI⟩) : { d : Q → ℤ // 0 ≤ d ∧ titsForm Q d = 1 }) : Q → ℤ) =
      fun i ↦ (pathAlgebraRightModDimVector M i : ℤ) := by
  let P : ObjectProperty (ModuleCat.{u} (pathAlgebra k Q)ᵐᵒᵖ) :=
    fun N ↦ FiniteDimensional k N ∧ Indecomposable N
  have heq : pathAlgebraRightModDimVector
      ((fromSkeleton P.FullSubcategory).obj (toSkeleton ⟨M, hfd, hI⟩)).obj =
        pathAlgebraRightModDimVector M :=
    pathAlgebraRightModDimVector_of_iso
      (P.ι.mapIso (fromSkeletonToSkeletonIso (⟨M, hfd, hI⟩ : P.FullSubcategory)))
  change (fun i ↦ (pathAlgebraRightModDimVector _ i : ℤ)) = _; rw [heq]

end GabrielModules

/-! ### Concrete positive and negative witnesses -/

section Witnesses

/-- The oriented `A₂` quiver `TauCeti.preprojectiveA2Quiver` is a Dynkin quiver. -/
theorem isDynkinQuiver_preprojectiveA2Quiver :
    Quiver.IsDynkinQuiver preprojectiveA2Quiver := by
  let o := DoubledQuiver.Orientation.ofLinearOrder zigzagA2Graph
  let eV := DoubledQuiver.OrientedQuiver.vertexEquiv zigzagA2Graph o
  have hv (a : preprojectiveA2Quiver) :
      a = DoubledQuiver.OrientedQuiver.vertex zigzagA2Graph o (eV.symm a) := by
    rw [← DoubledQuiver.OrientedQuiver.vertexEquiv_apply]; exact (eV.apply_symm_apply a).symm
  have hgraph : Quiver.underlyingGraph preprojectiveA2Quiver ≃g zigzagA2Graph :=
    { toEquiv := eV.symm
      map_rel_iff' := fun {a b} ↦ by
        set i := eV.symm a; set j := eV.symm b
        rw [hv a, hv b, Quiver.underlyingGraph_adj]
        change zigzagA2Graph.Adj i j ↔
          DoubledQuiver.OrientedQuiver.vertex zigzagA2Graph o i ≠
            DoubledQuiver.OrientedQuiver.vertex zigzagA2Graph o j ∧
          (Nonempty (DoubledQuiver.OrientedQuiver.vertex zigzagA2Graph o i ⟶
              DoubledQuiver.OrientedQuiver.vertex zigzagA2Graph o j) ∨
            Nonempty (DoubledQuiver.OrientedQuiver.vertex zigzagA2Graph o j ⟶
              DoubledQuiver.OrientedQuiver.vertex zigzagA2Graph o i))
        refine ⟨fun hadj ↦ ⟨fun h ↦ hadj.ne (eV.injective (by
            rw [DoubledQuiver.OrientedQuiver.vertexEquiv_apply,
              DoubledQuiver.OrientedQuiver.vertexEquiv_apply]; exact h)), ?_⟩,
          fun ⟨_, h⟩ ↦ h.elim
            (fun e ↦ e.elim fun a ↦ (DoubledQuiver.OrientedQuiver.homEquiv zigzagA2Graph o i j a).1)
            (fun e ↦ e.elim fun a ↦
              (DoubledQuiver.OrientedQuiver.homEquiv zigzagA2Graph o j i a).1.symm)⟩
        by_cases ho : (⟨(i, j), hadj⟩ : zigzagA2Graph.Dart) ∈ o
        · exact Or.inl ⟨DoubledQuiver.OrientedQuiver.arrow zigzagA2Graph o hadj ho⟩
        · exact Or.inr ⟨DoubledQuiver.OrientedQuiver.arrow zigzagA2Graph o hadj.symm
            ((o.symm_mem_iff_notMem _).mpr ho)⟩ }
  have hdiag : zigzagA2Graph ≃g diagramGraph (DynkinType.A 2).cartanMatrix :=
    { toEquiv := Equiv.refl (Fin 2)
      map_rel_iff' := fun {i j} ↦ by
        change (diagramGraph (DynkinType.A 2).cartanMatrix).Adj i j ↔ zigzagA2Graph.Adj i j
        have h : (diagramGraph (DynkinType.A 2).cartanMatrix).Adj i j ↔
            (diagramGraph (CartanMatrix.A 2)).Adj i j := by
          rw [DynkinType.cartanMatrix_A]; exact Iff.rfl
        rw [h, diagramGraph_adj, zigzagA2Graph_adj]
        fin_cases i <;> fin_cases j <;> decide }
  rw [isDynkinQuiver_def]
  refine ⟨hgraph.connected_iff.mpr connected_zigzagA2Graph, fun a b ↦ ?_, DynkinType.A 2,
    by simp, by simp, ⟨hgraph.trans hdiag⟩⟩
  rw [hv a, hv b, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card,
    DoubledQuiver.OrientedQuiver.card_hom_add_card_hom zigzagA2Graph o]
  split_ifs <;> decide

/-- Any finite quiver with a loop fails to be a Dynkin quiver. -/
theorem not_isDynkinQuiver_of_loop {Q : Type v} [_root_.Quiver.{w} Q]
    [∀ a b : Q, Fintype (a ⟶ b)] {v : Q} (e : v ⟶ v) :
    ¬ Quiver.IsDynkinQuiver Q := by
  intro hQ
  have hcard := (isDynkinQuiver_def.mp hQ).2.1 v v
  have hpos : 0 < Fintype.card (v ⟶ v) := Fintype.card_pos_iff.mpr ⟨e⟩
  omega

/-- The one-loop quiver `TauCeti.Quiver.OneLoop` is not a Dynkin quiver, as its loop violates
`Fintype.card (v ⟶ v) + Fintype.card (v ⟶ v) ≤ 1`. -/
theorem not_isDynkinQuiver_loopQuiver :
    let : ∀ a b : Quiver.OneLoop, Fintype (a ⟶ b) := fun _ _ ↦ inferInstanceAs (Fintype PUnit)
    ¬ Quiver.IsDynkinQuiver Quiver.OneLoop := by
  let : ∀ a b : Quiver.OneLoop, Fintype (a ⟶ b) := fun _ _ ↦ inferInstanceAs (Fintype PUnit)
  exact not_isDynkinQuiver_of_loop Quiver.OneLoop.loop

end Witnesses

end RepresentationTheory
