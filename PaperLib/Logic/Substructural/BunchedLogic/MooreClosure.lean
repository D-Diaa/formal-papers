module

public import PaperLib.Logic.Substructural.BunchedLogic.BIAlgebra
import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Order.Closure

/-!
# Moore Collections, Strong Closure Operators, and Lifted BI / BIS4 Algebras

This module develops the order-theoretic and algebraic lifting theory for Moore collections and
closure operators on powersets `Set M`, yielding BI algebras and BIS4 algebras on the complete
lattice `c.Closeds` of closed subsets:

1. **Moore collections and closure operators (`MooreCollection`)**: families of subsets closed
   under arbitrary intersections, together with the canonical equivalence
   `mooreCollectionEquivClosureOperator` between `MooreCollection M` and
   `ClosureOperator (Set M)`, as well as predicative basis-generated closure operators
   `closureOfBasis` and `closureOfIndexedBasis`.
2. **Complete lattice of closed sets and Heyting implication**: the adjunction rule `cl_adj`,
   the scoped complete lattice `instCompleteLatticeCloseds` on `c.Closeds` with underlying-set
   simp API, the closed-subset supremum `mooreInt`, the characterization `impl_from_int` of
   Heyting implication on `c.Closeds`, and the constructors `closedsHeytingAlgebra` and
   `closedsHeytingAlgebraOfHImpClosed`.
3. **Strong closure operators and lifted BI algebras (`IsStrongClosure`)**: closure operators
   satisfying `pcmSep (c X) Y ⊆ c (pcmSep X Y)` on a partial commutative monoid `M`, the lifted
   operations `closedEmp`, `closedSep`, `closedWand`, the residuation adjunction `wand_adjunction`,
   the commutative monoid `closedsSepCommMonoid`, the lifted BI algebra constructors
   `liftMooreBIAlgebra` and `closedsBIAlgebra`, and the exponential-ideal characterization
   `isStrongClosure_iff_wand_closed`.
4. **Lifted S4 interior modality (`closedBox`, `closedsBIS4Algebra`)**: lifting an operation
   `boxOp : M → M` on the underlying PCM to an intuitionistic S4 necessity modality
   `closedBox c boxOp X = c (boxOp '' X.1)` on `c.Closeds`.

All theorems are proved under standard Lean axioms.

## Main declarations

* `PaperLib.BunchedLogic.MooreCollection`,
  `PaperLib.BunchedLogic.MooreCollection.toClosureOperator`,
  `PaperLib.BunchedLogic.MooreCollection.ofClosureOperator`,
  `PaperLib.BunchedLogic.mooreCollectionEquivClosureOperator`.
* `PaperLib.BunchedLogic.closureOfBasis`, `PaperLib.BunchedLogic.closureOfIndexedBasis`.
* `PaperLib.BunchedLogic.cl_adj`, `PaperLib.BunchedLogic.instCompleteLatticeCloseds`,
  `PaperLib.BunchedLogic.mooreInt`, `PaperLib.BunchedLogic.impl_from_int`,
  `PaperLib.BunchedLogic.closedsHeytingAlgebra`,
  `PaperLib.BunchedLogic.closedsHeytingAlgebraOfHImpClosed`.
* `PaperLib.BunchedLogic.IsStrongClosure`, `PaperLib.BunchedLogic.closedEmp`,
  `PaperLib.BunchedLogic.closedSep`, `PaperLib.BunchedLogic.closedWand`,
  `PaperLib.BunchedLogic.wand_adjunction`, `PaperLib.BunchedLogic.closedsSepCommMonoid`,
  `PaperLib.BunchedLogic.liftMooreBIAlgebra`, `PaperLib.BunchedLogic.closedsBIAlgebra`,
  `PaperLib.BunchedLogic.isStrongClosure_iff_wand_closed`.
* `PaperLib.BunchedLogic.closedBox`, `PaperLib.BunchedLogic.closedsBIS4Algebra`.

## References

* Everett, *Closure Operators and Galois Theory in Lattices*, Trans. Amer. Math. Soc.
  55:514–525, 1944.
* O'Hearn and Pym, *The Logic of Bunched Implications*, Bull. Symb. Log. 5(2):215–244, 1999.
* Pym, *The Semantics and Proof Theory of the Logic of Bunched Implications*, Applied Logic Series
  26, Springer, 2002.
* Galatos and Jipsen, *Distributive Residuated Binars*, Algebra Universalis 78:213–228, 2017.
* Frumin, *Semantic Cut Elimination for the Logic of Bunched Implications, Formalized in Coq*,
  CPP 2022, ACM, pp. 291–306, 2022.
-/

public section

namespace PaperLib.BunchedLogic

open Set

/-! ### 1. Moore Collections and Closure Operators on `Set M` -/

/-- A Moore collection on `M` is a family of subsets `sets : Set (Set M)` closed under arbitrary
intersections. -/
@[ext]
structure MooreCollection (M : Type*) where
  /-- The family of closed subsets of `M`. -/
  sets : Set (Set M)
  /-- Closure under arbitrary set intersections `⋂₀ S`. -/
  sInter_mem' : ∀ S ⊆ sets, ⋂₀ S ∈ sets

namespace MooreCollection

variable {M : Type*} (C : MooreCollection M)

/-- A Moore collection is closed under arbitrary intersections of subfamilies. -/
theorem sInter_mem {S : Set (Set M)} (hS : S ⊆ C.sets) : ⋂₀ S ∈ C.sets :=
  C.sInter_mem' S hS

/-- A Moore collection is closed under indexed intersections `⋂ i, A i`. -/
theorem iInter_mem {ι : Sort*} {A : ι → Set M} (hA : ∀ i, A i ∈ C.sets) :
    (⋂ i, A i) ∈ C.sets := by
  rw [← sInter_range]
  refine C.sInter_mem ?_
  rintro _ ⟨i, rfl⟩
  exact hA i

/-- The universal set `Set.univ` belongs to any Moore collection (as the empty intersection). -/
@[simp]
theorem univ_mem : (Set.univ : Set M) ∈ C.sets := by
  rw [← sInter_empty]
  exact C.sInter_mem (empty_subset _)

/-- A Moore collection is closed under binary intersections. -/
theorem inter_mem {X Y : Set M} (hX : X ∈ C.sets) (hY : Y ∈ C.sets) :
    X ∩ Y ∈ C.sets := by
  rw [inter_eq_iInter]
  refine C.iInter_mem fun b ↦ ?_
  cases b <;> assumption

/-- The closure operator on `Set M` associated to a Moore collection `C`, sending
`X ↦ ⋂₀ {Y ∈ C.sets | X ⊆ Y}` with closed sets `X ∈ C.sets`. -/
@[expose]
def toClosureOperator (C : MooreCollection M) : ClosureOperator (Set M) :=
  ClosureOperator.ofPred
    (fun X ↦ ⋂₀ {Y ∈ C.sets | X ⊆ Y})
    (fun X ↦ X ∈ C.sets)
    (fun _ _ hx _ hY ↦ hY.2 hx)
    (fun _ ↦ C.sInter_mem fun _ hY ↦ hY.1)
    (fun _ _ hXY hY ↦ sInter_subset_of_mem ⟨hY, hXY⟩)

/-- Applying `C.toClosureOperator` to `X` takes the intersection of all sets in `C`
containing `X`. -/
@[simp]
theorem toClosureOperator_apply (X : Set M) :
    C.toClosureOperator X = ⋂₀ {Y ∈ C.sets | X ⊆ Y} := rfl

/-- Closedness under `C.toClosureOperator` coincides with membership in `C.sets`. -/
@[simp]
theorem toClosureOperator_isClosed_iff (X : Set M) :
    C.toClosureOperator.IsClosed X ↔ X ∈ C.sets := Iff.rfl

/-- The Moore collection of closed sets `{X | c.IsClosed X}` associated to a closure operator
`c : ClosureOperator (Set M)`. -/
@[expose]
def ofClosureOperator (c : ClosureOperator (Set M)) : MooreCollection M where
  sets := {X | c.IsClosed X}
  sInter_mem' _ hS := c.sInf_isClosed hS

/-- Membership in `(MooreCollection.ofClosureOperator c).sets` is `c.IsClosed`. -/
@[simp]
theorem mem_ofClosureOperator_sets (c : ClosureOperator (Set M)) (X : Set M) :
    X ∈ (ofClosureOperator c).sets ↔ c.IsClosed X := Iff.rfl

/-- Converting a `MooreCollection M` to a `ClosureOperator (Set M)` and back is the identity. -/
@[simp]
theorem ofClosureOperator_toClosureOperator :
    ofClosureOperator C.toClosureOperator = C := by
  ext X
  rfl

/-- Converting a `ClosureOperator (Set M)` to a `MooreCollection M` and back is the identity. -/
@[simp]
theorem toClosureOperator_ofClosureOperator (c : ClosureOperator (Set M)) :
    (ofClosureOperator c).toClosureOperator = c :=
  ClosureOperator.ext_isClosed _ _ fun _ ↦ Iff.rfl

end MooreCollection

/-- Canonical equivalence between `MooreCollection M` and `ClosureOperator (Set M)`. -/
@[expose]
def mooreCollectionEquivClosureOperator (M : Type*) :
    MooreCollection M ≃ ClosureOperator (Set M) where
  toFun := MooreCollection.toClosureOperator
  invFun := MooreCollection.ofClosureOperator
  left_inv := MooreCollection.ofClosureOperator_toClosureOperator
  right_inv := MooreCollection.toClosureOperator_ofClosureOperator

/-! ### 2. Basis-Generated Closure Operators -/

section BasisClosure

variable {M : Type*}

/-- The closure operator on `Set M` generated by an arbitrary basis family `B : Set (Set M)`,
defined predicatively by `cl(X) = ⋂₀ {Y ∈ B | X ⊆ Y}`. -/
@[expose]
def closureOfBasis (B : Set (Set M)) : ClosureOperator (Set M) :=
  ClosureOperator.mk₂
    (fun X ↦ ⋂₀ {Y ∈ B | X ⊆ Y})
    (fun _ _ hx _ hY ↦ hY.2 hx)
    (fun _ _ hXZ _ hx Y ⟨hYB, hZY⟩ ↦
      hx Y ⟨hYB, fun _ hw ↦ hXZ hw Y ⟨hYB, hZY⟩⟩)

/-- Evaluation of `closureOfBasis B` on a subset `X`. -/
@[simp]
theorem closureOfBasis_apply (B : Set (Set M)) (X : Set M) :
    closureOfBasis B X = ⋂₀ {Y ∈ B | X ⊆ Y} := rfl

/-- Membership in `closureOfBasis B X`: `x ∈ cl(X) ↔ ∀ Y ∈ B, X ⊆ Y → x ∈ Y`. -/
theorem mem_closureOfBasis_iff {B : Set (Set M)} {X : Set M} {x : M} :
    x ∈ closureOfBasis B X ↔ ∀ Y ∈ B, X ⊆ Y → x ∈ Y := by
  simp only [closureOfBasis_apply, mem_sInter, mem_ofPred_eq, and_imp]

/-- If `Y ∈ B` and `X ⊆ Y`, then `closureOfBasis B X ⊆ Y`. -/
theorem closureOfBasis_le_of_mem {B : Set (Set M)} {X Y : Set M}
    (hY : Y ∈ B) (hXY : X ⊆ Y) :
    closureOfBasis B X ⊆ Y :=
  sInter_subset_of_mem ⟨hY, hXY⟩

/-- Every basis element `Y ∈ B` is closed under `closureOfBasis B`. -/
theorem isClosed_of_mem_basis {B : Set (Set M)} {Y : Set M} (hY : Y ∈ B) :
    (closureOfBasis B).IsClosed Y :=
  ClosureOperator.isClosed_iff_closure_le.mpr (closureOfBasis_le_of_mem hY Subset.rfl)

/-- The closure operator on `Set M` generated by an indexed basis `F : ι → Set M`, sending
`X ↦ ⋂₀ {Y ∈ Set.range F | X ⊆ Y}`. -/
@[expose]
def closureOfIndexedBasis {ι : Type*} (F : ι → Set M) : ClosureOperator (Set M) :=
  closureOfBasis (Set.range F)

/-- Definitional equation for `closureOfIndexedBasis`. -/
theorem closureOfIndexedBasis_def {ι : Type*} (F : ι → Set M) :
    closureOfIndexedBasis F = closureOfBasis (Set.range F) := rfl

/-- Membership in `closureOfIndexedBasis F X`: `x ∈ cl(X) ↔ ∀ i, X ⊆ F i → x ∈ F i`. -/
theorem mem_closureOfIndexedBasis_iff {ι : Type*} {F : ι → Set M} {X : Set M} {x : M} :
    x ∈ closureOfIndexedBasis F X ↔ ∀ i, X ⊆ F i → x ∈ F i := by
  rw [closureOfIndexedBasis_def, mem_closureOfBasis_iff]
  simp only [mem_range, forall_exists_index, forall_apply_eq_imp_iff]

/-- Every indexed basis set `F i` is closed under `closureOfIndexedBasis F`. -/
theorem isClosed_of_indexedBasis {ι : Type*} (F : ι → Set M) (i : ι) :
    (closureOfIndexedBasis F).IsClosed (F i) :=
  isClosed_of_mem_basis (mem_range_self i)

/-- If `X ⊆ F i`, then `closureOfIndexedBasis F X ⊆ F i`. -/
theorem closureOfIndexedBasis_le {ι : Type*} (F : ι → Set M) {X : Set M} (i : ι)
    (hX : X ⊆ F i) :
    closureOfIndexedBasis F X ⊆ F i :=
  closureOfBasis_le_of_mem (mem_range_self i) hX

end BasisClosure

/-! ### 3. Adjunction Rule, Complete Lattice of Closed Sets, and Interior Implication -/

section ClosedsLattice

variable {M : Type*} (c : ClosureOperator (Set M))

/-- The closure operator adjunction rule: for a closed set `Y`, `c X ⊆ Y ↔ X ⊆ Y`. -/
theorem cl_adj {X Y : Set M} (hY : c.IsClosed Y) : c X ⊆ Y ↔ X ⊆ Y :=
  hY.closure_le_iff

/-- The closed elements `c.Closeds` of a closure operator `c : ClosureOperator (Set M)` form a
complete lattice lifted along the Galois insertion `c.gi`. -/
scoped instance instCompleteLatticeCloseds : CompleteLattice c.Closeds :=
  c.gi.liftCompleteLattice

/-- Underlying set of `c.toCloseds X` is `c X`. -/
@[scoped simp]
theorem coe_toCloseds (X : Set M) : (c.toCloseds X : Set M) = c X := rfl

/-- Applying `c.toCloseds` to the underlying set of a closed element `X` returns `X`. -/
@[scoped simp]
theorem toCloseds_coe (X : c.Closeds) : c.toCloseds X.1 = X :=
  Subtype.ext X.2.closure_eq

/-- The bottom element of `c.Closeds` has underlying set `c ∅`. -/
@[scoped simp]
theorem coe_bot_closeds : ((⊥ : c.Closeds) : Set M) = c ∅ := rfl

/-- The top element of `c.Closeds` has underlying set `Set.univ`. -/
@[scoped simp]
theorem coe_top_closeds : ((⊤ : c.Closeds) : Set M) = Set.univ := rfl

/-- Binary meet in `c.Closeds` is set intersection `X.1 ∩ Y.1`. -/
@[scoped simp]
theorem coe_inf_closeds (X Y : c.Closeds) : ((X ⊓ Y : c.Closeds) : Set M) = X.1 ∩ Y.1 := rfl

/-- Binary join in `c.Closeds` is the closure of the set union `c (X.1 ∪ Y.1)`. -/
@[scoped simp]
theorem coe_sup_closeds (X Y : c.Closeds) :
    ((X ⊔ Y : c.Closeds) : Set M) = c (X.1 ∪ Y.1) := rfl

/-- Supremum of a set `S : Set c.Closeds` has underlying set `c (⋃ X ∈ S, X.1)`. -/
@[scoped simp]
theorem coe_sSup_closeds (S : Set c.Closeds) :
    ((sSup S : c.Closeds) : Set M) = c (⋃ X ∈ S, X.1) := by
  change c (sSup (Subtype.val '' S)) = _
  rw [sSup_eq_sUnion, sUnion_image]

/-- Infimum of a set `S : Set c.Closeds` has underlying set `⋂ X ∈ S, X.1`. -/
@[scoped simp]
theorem coe_sInf_closeds (S : Set c.Closeds) :
    ((sInf S : c.Closeds) : Set M) = ⋂ X ∈ S, X.1 := by
  change sInf (Subtype.val '' S) = _
  rw [sInf_eq_sInter, sInter_image]

/-- Indexed supremum in `c.Closeds` is the closure of the indexed union `c (⋃ i, (X i).1)`. -/
@[scoped simp]
theorem coe_iSup_closeds {ι : Sort*} (X : ι → c.Closeds) :
    ((⨆ i, X i : c.Closeds) : Set M) = c (⋃ i, (X i).1) := by
  rw [iSup, coe_sSup_closeds, biUnion_range]

/-- Indexed infimum in `c.Closeds` is the indexed intersection `⋂ i, (X i).1`. -/
@[scoped simp]
theorem coe_iInf_closeds {ι : Sort*} (X : ι → c.Closeds) :
    ((⨅ i, X i : c.Closeds) : Set M) = ⋂ i, (X i).1 := by
  rw [iInf, coe_sInf_closeds, biInter_range]

/-- The interior `mooreInt c X` of a subset `X : Set M` with respect to `c` is the largest closed
set contained in `X`, defined as `sSup {Y : c.Closeds | Y.1 ⊆ X}`. -/
@[expose]
def mooreInt (X : Set M) : c.Closeds :=
  sSup {Y : c.Closeds | Y.1 ⊆ X}

/-- Definitional equation for `mooreInt`. -/
theorem mooreInt_def (X : Set M) : mooreInt c X = sSup {Y : c.Closeds | Y.1 ⊆ X} := rfl

/-- Underlying set of `mooreInt c X` as `c (⋃₀ {Y : Set M | c.IsClosed Y ∧ Y ⊆ X})`. -/
theorem coe_mooreInt (X : Set M) :
    (mooreInt c X).1 = c (⋃₀ {Y : Set M | c.IsClosed Y ∧ Y ⊆ X}) := by
  rw [mooreInt_def, coe_sSup_closeds]
  congr 1
  ext x
  simp only [mem_iUnion, mem_ofPred_eq, Subtype.exists, exists_prop, mem_sUnion]
  constructor
  · rintro ⟨Y, hY, hYX, hx⟩
    exact ⟨Y, ⟨hY, hYX⟩, hx⟩
  · rintro ⟨Y, ⟨hY, hYX⟩, hx⟩
    exact ⟨Y, hY, hYX, hx⟩

/-- Every closed set `Z` contained in `X` is `≤ mooreInt c X`. -/
theorem le_mooreInt_of_subset {Z : c.Closeds} {X : Set M} (h : Z.1 ⊆ X) :
    Z ≤ mooreInt c X :=
  le_sSup h

/-- If `X` is already closed, then `mooreInt c X = ⟨X, hX⟩`. -/
theorem mooreInt_eq_of_isClosed {X : Set M} (hX : c.IsClosed X) :
    mooreInt c X = ⟨X, hX⟩ := by
  apply le_antisymm
  · exact sSup_le fun Y hY ↦ mem_ofPred_eq.mp hY
  · exact le_sSup (mem_ofPred_eq.mpr Subset.rfl)

/-- If `c.Closeds` admits a Heyting implication operation `himp` satisfying the adjunction
`Z ≤ himp X Y ↔ Z ⊓ X ≤ Y`, then `himp X Y = mooreInt c (X.1 ⇨ Y.1)` where `X.1 ⇨ Y.1` is Heyting
implication in `Set M`. -/
theorem impl_from_int (himp : c.Closeds → c.Closeds → c.Closeds)
    (h_adj : ∀ Z X Y : c.Closeds, Z ≤ himp X Y ↔ Z ⊓ X ≤ Y) (X Y : c.Closeds) :
    himp X Y = mooreInt c (X.1 ⇨ Y.1) := by
  have h_set : {Z : c.Closeds | Z.1 ⊆ X.1 ⇨ Y.1} = {Z : c.Closeds | Z ≤ himp X Y} := by
    ext Z
    simp only [mem_ofPred_eq, le_himp_iff, h_adj]
    rfl
  rw [mooreInt_def, h_set]
  apply le_antisymm
  · exact le_sSup (mem_ofPred_eq.mpr le_rfl)
  · exact sSup_le fun _ hZ ↦ mem_ofPred_eq.mp hZ

/-- Construct a `HeytingAlgebra` on `c.Closeds` from an implication operation
`imp : Set M → Set M → Set M` that produces closed sets on closed inputs and is right adjoint to
intersection on closed sets. -/
@[expose, instance_reducible]
def closedsHeytingAlgebra (imp : Set M → Set M → Set M)
    (h_closed : ∀ X Y : c.Closeds, c.IsClosed (imp X.1 Y.1))
    (h_adj : ∀ Z X Y : c.Closeds, Z.1 ∩ X.1 ⊆ Y.1 ↔ Z.1 ⊆ imp X.1 Y.1) :
    HeytingAlgebra c.Closeds :=
  { instCompleteLatticeCloseds c with
    himp := fun X Y ↦ ⟨imp X.1 Y.1, h_closed X Y⟩
    compl := fun X ↦ ⟨imp X.1 (⊥ : c.Closeds).1, h_closed X ⊥⟩
    le_himp_iff := fun Z X Y ↦ (h_adj Z X Y).symm
    himp_bot := fun _ ↦ rfl }

/-- When `c.Closeds` is endowed with `closedsHeytingAlgebra c imp h_closed h_adj`, the Heyting
implication of `X` and `Y` equals `⟨imp X.1 Y.1, h_closed X Y⟩`. -/
theorem closedsHeytingAlgebra_himp_eq (imp : Set M → Set M → Set M)
    (h_closed : ∀ X Y : c.Closeds, c.IsClosed (imp X.1 Y.1))
    (h_adj : ∀ Z X Y : c.Closeds, Z.1 ∩ X.1 ⊆ Y.1 ↔ Z.1 ⊆ imp X.1 Y.1)
    (X Y : c.Closeds) :
    @HImp.himp c.Closeds (closedsHeytingAlgebra c imp h_closed h_adj).toHImp X Y =
      ⟨imp X.1 Y.1, h_closed X Y⟩ :=
  rfl

/-- If `X.1 ⇨ Y.1` is closed whenever `X` and `Y` are closed, then `c.Closeds` is a
`HeytingAlgebra` with `(X ⇨ Y).1 = X.1 ⇨ Y.1`. -/
@[expose, instance_reducible]
def closedsHeytingAlgebraOfHImpClosed
    (h_closed : ∀ X Y : c.Closeds, c.IsClosed (X.1 ⇨ Y.1)) :
    HeytingAlgebra c.Closeds :=
  closedsHeytingAlgebra c (· ⇨ ·) h_closed (fun _ _ _ ↦ le_himp_iff.symm)

end ClosedsLattice

/-! ### 4. Strong Closure Operators and Lifted BI Algebra on `c.Closeds` -/

section StrongClosure

variable {M : Type*} [PCM M]

/-- A closure operator `c : ClosureOperator (Set M)` on a PCM powerset is *strong* if
`pcmSep (c X) Y ⊆ c (pcmSep X Y)` for all subsets `X, Y : Set M`. -/
@[expose]
def IsStrongClosure (c : ClosureOperator (Set M)) : Prop :=
  ∀ X Y : Set M, pcmSep (c X) Y ⊆ c (pcmSep X Y)

/-- Definitional characterization of `IsStrongClosure`. -/
theorem isStrongClosure_iff {c : ClosureOperator (Set M)} :
    IsStrongClosure c ↔ ∀ X Y : Set M, pcmSep (c X) Y ⊆ c (pcmSep X Y) :=
  Iff.rfl

namespace IsStrongClosure

variable {c : ClosureOperator (Set M)} (hc : IsStrongClosure c)

include hc

/-- Left strength inequality: `pcmSep (c X) Y ⊆ c (pcmSep X Y)`. -/
theorem pcmSep_closure_left (X Y : Set M) : pcmSep (c X) Y ⊆ c (pcmSep X Y) :=
  hc X Y

/-- Right strength inequality: `pcmSep X (c Y) ⊆ c (pcmSep X Y)`. -/
theorem pcmSep_closure_right (X Y : Set M) : pcmSep X (c Y) ⊆ c (pcmSep X Y) := by
  rw [pcmSep_comm X (c Y), pcmSep_comm X Y]
  exact hc Y X

/-- Absorption of left closure inside `c (pcmSep · ·)`. -/
@[simp]
theorem closure_pcmSep_closure_left (X Y : Set M) :
    c (pcmSep (c X) Y) = c (pcmSep X Y) := by
  apply le_antisymm
  · rw [← ClosureOperator.le_closure_iff]
    exact hc X Y
  · exact c.monotone (pcmSep_mono (c.le_closure X) Subset.rfl)

/-- Absorption of right closure inside `c (pcmSep · ·)`. -/
@[simp]
theorem closure_pcmSep_closure_right (X Y : Set M) :
    c (pcmSep X (c Y)) = c (pcmSep X Y) := by
  rw [pcmSep_comm X (c Y), hc.closure_pcmSep_closure_left, pcmSep_comm]

/-- Absorption of both closures inside `c (pcmSep · ·)`. -/
theorem closure_pcmSep_closure (X Y : Set M) :
    c (pcmSep (c X) (c Y)) = c (pcmSep X Y) := by
  rw [hc.closure_pcmSep_closure_left, hc.closure_pcmSep_closure_right]

end IsStrongClosure

/-- The lifted multiplicative unit `emp = c(pcmEmp)` in `c.Closeds`. -/
@[expose]
def closedEmp (c : ClosureOperator (Set M)) : c.Closeds :=
  ⟨c pcmEmp, c.isClosed_closure _⟩

/-- The lifted separating conjunction `X * Y = c(pcmSep X Y)` in `c.Closeds`. -/
@[expose]
def closedSep (c : ClosureOperator (Set M)) (X Y : c.Closeds) : c.Closeds :=
  ⟨c (pcmSep X.1 Y.1), c.isClosed_closure _⟩

/-- The lifted magic wand `X -* Y = c(pcmWand X Y)` in `c.Closeds`. -/
@[expose]
def closedWand (c : ClosureOperator (Set M)) (X Y : c.Closeds) : c.Closeds :=
  ⟨c (pcmWand X.1 Y.1), c.isClosed_closure _⟩

/-- Underlying set of `closedEmp c` is `c pcmEmp`. -/
@[simp]
theorem coe_closedEmp (c : ClosureOperator (Set M)) :
    (closedEmp c : Set M) = c pcmEmp := rfl

/-- Underlying set of `closedSep c X Y` is `c (pcmSep X.1 Y.1)`. -/
@[simp]
theorem coe_closedSep (c : ClosureOperator (Set M)) (X Y : c.Closeds) :
    (closedSep c X Y : Set M) = c (pcmSep X.1 Y.1) := rfl

/-- Underlying set of `closedWand c X Y` is `c (pcmWand X.1 Y.1)`. -/
@[simp]
theorem coe_closedWand (c : ClosureOperator (Set M)) (X Y : c.Closeds) :
    (closedWand c X Y : Set M) = c (pcmWand X.1 Y.1) := rfl

/-- `closedSep c` is monotone in both arguments. -/
theorem closedSep_mono (c : ClosureOperator (Set M)) {X₁ X₂ Y₁ Y₂ : c.Closeds}
    (hX : X₁ ≤ X₂) (hY : Y₁ ≤ Y₂) :
    closedSep c X₁ Y₁ ≤ closedSep c X₂ Y₂ :=
  c.monotone (pcmSep_mono hX hY)

/-- `closedSep c` is commutative on `c.Closeds`. -/
theorem closedSep_comm (c : ClosureOperator (Set M)) (X Y : c.Closeds) :
    closedSep c X Y = closedSep c Y X := by
  apply Subtype.ext
  change c (pcmSep X.1 Y.1) = c (pcmSep Y.1 X.1)
  rw [pcmSep_comm]

/-- For a strong closure operator `c`, `closedSep c` and `closedWand c` form an adjoint pair on
`c.Closeds`: `closedSep c X Y ≤ Z ↔ X ≤ closedWand c Y Z`. -/
theorem wand_adjunction {c : ClosureOperator (Set M)} (hc : IsStrongClosure c)
    (X Y Z : c.Closeds) :
    closedSep c X Y ≤ Z ↔ X ≤ closedWand c Y Z := by
  change c (pcmSep X.1 Y.1) ⊆ Z.1 ↔ X.1 ⊆ c (pcmWand Y.1 Z.1)
  rw [cl_adj c Z.2, pcmSep_subset_iff_subset_pcmWand]
  constructor
  · intro h
    exact h.trans (c.le_closure _)
  · intro h
    rw [← pcmSep_subset_iff_subset_pcmWand]
    calc
      pcmSep X.1 Y.1 ⊆ pcmSep (c (pcmWand Y.1 Z.1)) Y.1 := pcmSep_mono h Subset.rfl
      _ ⊆ c (pcmSep (pcmWand Y.1 Z.1) Y.1) := hc (pcmWand Y.1 Z.1) Y.1
      _ ⊆ c Z.1 := c.monotone (pcmSep_pcmWand_subset Y.1 Z.1)
      _ = Z.1 := Z.2.closure_eq

/-- For a strong closure operator `c`, `closedSep c` is associative on `c.Closeds`. -/
theorem closedSep_assoc {c : ClosureOperator (Set M)} (hc : IsStrongClosure c)
    (X Y Z : c.Closeds) :
    closedSep c (closedSep c X Y) Z = closedSep c X (closedSep c Y Z) := by
  apply Subtype.ext
  change c (pcmSep (c (pcmSep X.1 Y.1)) Z.1) = c (pcmSep X.1 (c (pcmSep Y.1 Z.1)))
  rw [hc.closure_pcmSep_closure_left, hc.closure_pcmSep_closure_right, pcmSep_assoc]

/-- Left unit law for `closedEmp c` and `closedSep c` when `c` is a strong closure operator. -/
@[simp]
theorem closedEmp_closedSep {c : ClosureOperator (Set M)} (hc : IsStrongClosure c)
    (X : c.Closeds) :
    closedSep c (closedEmp c) X = X := by
  apply Subtype.ext
  change c (pcmSep (c pcmEmp) X.1) = X.1
  rw [hc.closure_pcmSep_closure_left, pcmEmp_pcmSep, X.2.closure_eq]

/-- Right unit law for `closedSep c` and `closedEmp c` when `c` is a strong closure operator. -/
@[simp]
theorem closedSep_closedEmp {c : ClosureOperator (Set M)} (hc : IsStrongClosure c)
    (X : c.Closeds) :
    closedSep c X (closedEmp c) = X := by
  rw [closedSep_comm, closedEmp_closedSep hc]

/-- For a strong closure operator `c`, the closed elements `c.Closeds` form a `CommMonoid` under
`closedSep c` and `closedEmp c`. -/
@[expose, instance_reducible]
def closedsSepCommMonoid {c : ClosureOperator (Set M)} (hc : IsStrongClosure c) :
    CommMonoid c.Closeds where
  mul := closedSep c
  one := closedEmp c
  mul_assoc := closedSep_assoc hc
  one_mul := closedEmp_closedSep hc
  mul_one := closedSep_closedEmp hc
  mul_comm := closedSep_comm c

/-- If `c` is a strong closure operator on `Set M` and `c.Closeds` is equipped with a
`HeytingAlgebra` structure sharing the standard subtype partial order, then `c.Closeds` is a
`BIAlgebra` with `emp = closedEmp c`, `sep = closedSep c`, and `wand = closedWand c`. -/
@[expose, instance_reducible]
def liftMooreBIAlgebra (c : ClosureOperator (Set M)) (hc : IsStrongClosure c)
    (hH : HeytingAlgebra c.Closeds)
    (h_le : ∀ X Y : c.Closeds, @LE.le c.Closeds hH.toLE X Y ↔ X.1 ⊆ Y.1) :
    @BIAlgebra c.Closeds hH :=
  { emp := closedEmp c
    sep := closedSep c
    wand := closedWand c
    sep_mono := fun {X₁ X₂ Y₁ Y₂} hX hY ↦
      (h_le _ _).mpr (closedSep_mono c ((h_le _ _).mp hX) ((h_le _ _).mp hY))
    sep_comm := closedSep_comm c
    sep_assoc := closedSep_assoc hc
    emp_sep := closedEmp_closedSep hc
    sep_le_iff_le_wand := fun X Y Z ↦ by
      rw [h_le, h_le]
      exact wand_adjunction hc X Y Z }

/-- Combined constructor producing a `BIAlgebra c.Closeds` from a strong closure operator
`c : ClosureOperator (Set M)` and a closed Heyting implication `imp : Set M → Set M → Set M`. -/
@[expose, instance_reducible]
def closedsBIAlgebra (c : ClosureOperator (Set M)) (hc : IsStrongClosure c)
    (imp : Set M → Set M → Set M)
    (h_closed : ∀ X Y : c.Closeds, c.IsClosed (imp X.1 Y.1))
    (h_adj : ∀ Z X Y : c.Closeds, Z.1 ∩ X.1 ⊆ Y.1 ↔ Z.1 ⊆ imp X.1 Y.1) :
    @BIAlgebra c.Closeds (closedsHeytingAlgebra c imp h_closed h_adj) :=
  liftMooreBIAlgebra c hc (closedsHeytingAlgebra c imp h_closed h_adj) (fun _ _ ↦ Iff.rfl)

/-- Underlying set of `BIAlgebra.emp` for `closedsBIAlgebra`. -/
theorem coe_emp_closedsBIAlgebra (c : ClosureOperator (Set M)) (hc : IsStrongClosure c)
    (imp : Set M → Set M → Set M)
    (h_closed : ∀ X Y : c.Closeds, c.IsClosed (imp X.1 Y.1))
    (h_adj : ∀ Z X Y : c.Closeds, Z.1 ∩ X.1 ⊆ Y.1 ↔ Z.1 ⊆ imp X.1 Y.1) :
    (@BIAlgebra.emp c.Closeds (closedsHeytingAlgebra c imp h_closed h_adj)
      (closedsBIAlgebra c hc imp h_closed h_adj) : Set M) = c pcmEmp :=
  rfl

/-- Underlying set of `BIAlgebra.sep` for `closedsBIAlgebra`. -/
theorem coe_sep_closedsBIAlgebra (c : ClosureOperator (Set M)) (hc : IsStrongClosure c)
    (imp : Set M → Set M → Set M)
    (h_closed : ∀ X Y : c.Closeds, c.IsClosed (imp X.1 Y.1))
    (h_adj : ∀ Z X Y : c.Closeds, Z.1 ∩ X.1 ⊆ Y.1 ↔ Z.1 ⊆ imp X.1 Y.1)
    (X Y : c.Closeds) :
    (@BIAlgebra.sep c.Closeds (closedsHeytingAlgebra c imp h_closed h_adj)
      (closedsBIAlgebra c hc imp h_closed h_adj) X Y : Set M) =
      c (pcmSep X.1 Y.1) :=
  rfl

/-- Underlying set of `BIAlgebra.wand` for `closedsBIAlgebra`. -/
theorem coe_wand_closedsBIAlgebra (c : ClosureOperator (Set M)) (hc : IsStrongClosure c)
    (imp : Set M → Set M → Set M)
    (h_closed : ∀ X Y : c.Closeds, c.IsClosed (imp X.1 Y.1))
    (h_adj : ∀ Z X Y : c.Closeds, Z.1 ∩ X.1 ⊆ Y.1 ↔ Z.1 ⊆ imp X.1 Y.1)
    (X Y : c.Closeds) :
    (@BIAlgebra.wand c.Closeds (closedsHeytingAlgebra c imp h_closed h_adj)
      (closedsBIAlgebra c hc imp h_closed h_adj) X Y : Set M) =
      c (pcmWand X.1 Y.1) :=
  rfl

/-- A closure operator `c : ClosureOperator (Set M)` is strong if and only if `pcmWand X Y` is
closed whenever `Y` is closed (i.e., `c.Closeds` forms an exponential ideal with respect to
`pcmWand`). -/
theorem isStrongClosure_iff_wand_closed (c : ClosureOperator (Set M)) :
    IsStrongClosure c ↔ ∀ X Y : Set M, c.IsClosed Y → c.IsClosed (pcmWand X Y) := by
  constructor
  · intro hc X Y hY
    rw [ClosureOperator.isClosed_iff_closure_le]
    change c (pcmWand X Y) ⊆ pcmWand X Y
    rw [← pcmSep_subset_iff_subset_pcmWand]
    calc
      pcmSep (c (pcmWand X Y)) X ⊆ c (pcmSep (pcmWand X Y) X) := hc (pcmWand X Y) X
      _ ⊆ c Y := c.monotone (pcmSep_pcmWand_subset X Y)
      _ = Y := hY.closure_eq
  · intro h_ideal X Y
    rw [pcmSep_subset_iff_subset_pcmWand]
    have h_cl : c.IsClosed (pcmWand Y (c (pcmSep X Y))) :=
      h_ideal Y (c (pcmSep X Y)) (c.isClosed_closure _)
    rw [cl_adj c h_cl, ← pcmSep_subset_iff_subset_pcmWand]
    exact c.le_closure (pcmSep X Y)

/-- When `c` is a strong closure operator, `pcmWand X.1 Y.1` is already closed for any
`X Y : c.Closeds`, so `(closedWand c X Y).1 = pcmWand X.1 Y.1`. -/
theorem coe_closedWand_of_isStrongClosure {c : ClosureOperator (Set M)}
    (hc : IsStrongClosure c) (X Y : c.Closeds) :
    (closedWand c X Y).1 = pcmWand X.1 Y.1 :=
  ((isStrongClosure_iff_wand_closed c).mp hc X.1 Y.1 Y.2).closure_eq

/-- When `c` is a strong closure operator, `pcmWand X Y` is closed for every `X : Set M` and
closed `Y : Set M`. -/
theorem isClosed_pcmWand_of_isStrongClosure {c : ClosureOperator (Set M)}
    (hc : IsStrongClosure c) (X : Set M) {Y : Set M} (hY : c.IsClosed Y) :
    c.IsClosed (pcmWand X Y) :=
  (isStrongClosure_iff_wand_closed c).mp hc X Y hY

end StrongClosure

/-! ### 5. Lifted S4 Modality on Moore-Closed Sets -/

section ClosedBox

variable {M : Type*} (c : ClosureOperator (Set M)) (boxOp : M → M)

/-- The lifted interior modality `closedBox c boxOp X = c (boxOp '' X.1)` on `c.Closeds` induced
by an operation `boxOp : M → M` on `M`. -/
@[expose]
def closedBox (X : c.Closeds) : c.Closeds :=
  ⟨c (boxOp '' X.1), c.isClosed_closure _⟩

/-- Underlying set of `closedBox c boxOp X` is `c (boxOp '' X.1)`. -/
@[simp]
theorem coe_closedBox (X : c.Closeds) :
    (closedBox c boxOp X : Set M) = c (boxOp '' X.1) := rfl

/-- `closedBox c boxOp` is monotone on `c.Closeds`. -/
theorem closedBox_mono {X Y : c.Closeds} (h : X ≤ Y) :
    closedBox c boxOp X ≤ closedBox c boxOp Y :=
  c.monotone (image_mono h)

/-- If every closed set `X` is stable under `boxOp` (`∀ x ∈ X, boxOp x ∈ X`), then
`closedBox c boxOp X ≤ X`. -/
theorem closedBox_le (h_nec : ∀ X : c.Closeds, ∀ x ∈ X.1, boxOp x ∈ X.1) (X : c.Closeds) :
    closedBox c boxOp X ≤ X := by
  change c (boxOp '' X.1) ⊆ X.1
  rw [cl_adj c X.2, image_subset_iff]
  intro x hx
  exact h_nec X x hx

/-- If membership in every closed set `Z` satisfies `boxOp (boxOp x) ∈ Z → boxOp x ∈ Z`, then
`closedBox c boxOp X ≤ closedBox c boxOp (closedBox c boxOp X)`. -/
theorem closedBox_idem
    (h_idem : ∀ Z : c.Closeds, ∀ x : M, boxOp (boxOp x) ∈ Z.1 → boxOp x ∈ Z.1)
    (X : c.Closeds) :
    closedBox c boxOp X ≤ closedBox c boxOp (closedBox c boxOp X) := by
  let Y := closedBox c boxOp (closedBox c boxOp X)
  change c (boxOp '' X.1) ⊆ Y.1
  rw [cl_adj c Y.2]
  rintro _ ⟨x, hx, rfl⟩
  apply h_idem Y x
  apply c.le_closure (boxOp '' (closedBox c boxOp X).1)
  refine ⟨boxOp x, ?_, rfl⟩
  apply c.le_closure (boxOp '' X.1)
  exact ⟨x, hx, rfl⟩

/-- If every closed set containing `boxOp x` for all `x` is `⊤`, then `⊤ = closedBox c boxOp ⊤`. -/
theorem top_eq_closedBox_top
    (h_top : ∀ Z : c.Closeds, (∀ x, boxOp x ∈ Z.1) → Z = ⊤) :
    (⊤ : c.Closeds) = closedBox c boxOp ⊤ := by
  symm
  apply h_top
  intro x
  apply c.le_closure (boxOp '' (Set.univ : Set M))
  exact ⟨x, mem_univ x, rfl⟩

variable [PCM M]

/-- If `boxOp PCM.unit = PCM.unit` and every closed set is stable under `boxOp`, then
`closedEmp c = closedBox c boxOp (closedEmp c)`. -/
theorem emp_eq_closedBox_emp
    (h_nec : ∀ Z : c.Closeds, ∀ x ∈ Z.1, boxOp x ∈ Z.1)
    (h_unit : boxOp PCM.unit = PCM.unit) :
    closedEmp c = closedBox c boxOp (closedEmp c) := by
  apply le_antisymm
  · change c pcmEmp ⊆ c (boxOp '' c pcmEmp)
    rw [cl_adj c (c.isClosed_closure _)]
    rintro x (rfl : x = PCM.unit)
    rw [← h_unit]
    apply c.le_closure (boxOp '' c pcmEmp)
    exact ⟨PCM.unit, c.le_closure pcmEmp rfl, rfl⟩
  · exact closedBox_le c boxOp h_nec (closedEmp c)

/-- If `c` is a strong closure operator and `boxOp` distributes over `PCM.mul`, then
`closedSep c (closedBox c boxOp X) (closedBox c boxOp Y) ≤ closedBox c boxOp (closedSep c X Y)`. -/
theorem closedBox_sep_le {c : ClosureOperator (Set M)} (hc : IsStrongClosure c)
    (h_mul : ∀ x y z : M,
      PCM.mul (boxOp x) (boxOp y) = some z → ∃ w, PCM.mul x y = some w ∧ z = boxOp w)
    (X Y : c.Closeds) :
    closedSep c (closedBox c boxOp X) (closedBox c boxOp Y) ≤
      closedBox c boxOp (closedSep c X Y) := by
  change c (pcmSep (c (boxOp '' X.1)) (c (boxOp '' Y.1))) ⊆
    (closedBox c boxOp (closedSep c X Y)).1
  rw [hc.closure_pcmSep_closure, cl_adj c (closedBox c boxOp (closedSep c X Y)).2]
  rintro z ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hmul⟩
  obtain ⟨w, hw, rfl⟩ := h_mul x y z hmul
  apply c.le_closure (boxOp '' (closedSep c X Y).1)
  refine ⟨w, ?_, rfl⟩
  apply c.le_closure (pcmSep X.1 Y.1)
  exact ⟨x, hx, y, hy, hw⟩

/-- Construct a `BIS4Algebra` structure on `c.Closeds` from a strong closure operator `c`, a closed
Heyting implication `imp`, and a modality operation `boxOp : M → M` satisfying the closed-set and
monoidal compatibility laws. -/
@[expose, instance_reducible]
def closedsBIS4Algebra {c : ClosureOperator (Set M)} (hc : IsStrongClosure c)
    (imp : Set M → Set M → Set M)
    (h_closed : ∀ X Y : c.Closeds, c.IsClosed (imp X.1 Y.1))
    (h_adj : ∀ Z X Y : c.Closeds, Z.1 ∩ X.1 ⊆ Y.1 ↔ Z.1 ⊆ imp X.1 Y.1)
    (h_nec : ∀ Z : c.Closeds, ∀ x ∈ Z.1, boxOp x ∈ Z.1)
    (h_idem : ∀ Z : c.Closeds, ∀ x : M, boxOp (boxOp x) ∈ Z.1 → boxOp x ∈ Z.1)
    (h_top : (⊤ : c.Closeds) ≤ closedBox c boxOp ⊤)
    (h_unit : boxOp PCM.unit = PCM.unit)
    (h_inf : ∀ X Y : c.Closeds,
      closedBox c boxOp X ⊓ closedBox c boxOp Y ≤ closedBox c boxOp (X ⊓ Y))
    (h_mul : ∀ x y z : M,
      PCM.mul (boxOp x) (boxOp y) = some z → ∃ w, PCM.mul x y = some w ∧ z = boxOp w) :
    @BIS4Algebra c.Closeds (closedsHeytingAlgebra c imp h_closed h_adj) :=
  @BIS4Algebra.mk c.Closeds (closedsHeytingAlgebra c imp h_closed h_adj)
    (closedsBIAlgebra c hc imp h_closed h_adj)
    (closedBox c boxOp)
    (fun h ↦ closedBox_mono c boxOp h)
    (closedBox_le c boxOp h_nec)
    (closedBox_idem c boxOp h_idem)
    (le_antisymm h_top le_top)
    (emp_eq_closedBox_emp c boxOp h_nec h_unit)
    h_inf
    (closedBox_sep_le boxOp hc h_mul)

/-- Underlying set of `BIS4Algebra.box` for `closedsBIS4Algebra`. -/
theorem coe_box_closedsBIS4Algebra {c : ClosureOperator (Set M)} (hc : IsStrongClosure c)
    (imp : Set M → Set M → Set M)
    (h_closed : ∀ X Y : c.Closeds, c.IsClosed (imp X.1 Y.1))
    (h_adj : ∀ Z X Y : c.Closeds, Z.1 ∩ X.1 ⊆ Y.1 ↔ Z.1 ⊆ imp X.1 Y.1)
    (h_nec : ∀ Z : c.Closeds, ∀ x ∈ Z.1, boxOp x ∈ Z.1)
    (h_idem : ∀ Z : c.Closeds, ∀ x : M, boxOp (boxOp x) ∈ Z.1 → boxOp x ∈ Z.1)
    (h_top : (⊤ : c.Closeds) ≤ closedBox c boxOp ⊤)
    (h_unit : boxOp PCM.unit = PCM.unit)
    (h_inf : ∀ X Y : c.Closeds,
      closedBox c boxOp X ⊓ closedBox c boxOp Y ≤ closedBox c boxOp (X ⊓ Y))
    (h_mul : ∀ x y z : M,
      PCM.mul (boxOp x) (boxOp y) = some z → ∃ w, PCM.mul x y = some w ∧ z = boxOp w)
    (X : c.Closeds) :
    (@BIS4Algebra.box c.Closeds (closedsHeytingAlgebra c imp h_closed h_adj)
      (closedsBIS4Algebra boxOp hc imp h_closed h_adj h_nec h_idem h_top h_unit h_inf h_mul)
      X : Set M) = c (boxOp '' X.1) :=
  rfl

end ClosedBox

end PaperLib.BunchedLogic
