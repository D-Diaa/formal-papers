module

public import PaperLib.Computability.EffectiveAlgebra.Presentation
public import PaperLib.GroupTheory.Semigroup.Presentation
public import Mathlib.Algebra.FreeMonoid.FreeSemigroup
public import Mathlib.LinearAlgebra.Matrix.Defs

import TauCeti.Computability.Primrec.Bitwise

/-!
# Effective Encodings, Free Subsemigroup Generation, and Post Correspondence Foundations

Foundational infrastructure for the Post Correspondence Problem (PCP) and algorithmic freeness of
finitely generated subsemigroups:
1. Canonical `Primcodable` encodings and primitive recursive / computable operations on
   `FreeSemigroup α` (including `IsComputableMul` and
   `PaperLib.FreeSemigroup.primrec_toFreeMonoid` for Mathlib's `FreeSemigroup.toFreeMonoid`),
   `Finset α` (via strictly `Encodable.encode`-sorted lists without `[DecidableEq α]`), and
   `Matrix (Fin m) (Fin n) α`.
2. Subsemigroup freeness over a generating set (`PaperLib.Subsemigroup.IsFreeOver`,
   `PaperLib.Subsemigroup.liftToClosure`, invariance, indecomposability characterization, and
   positive/separating witnesses).
3. Post Correspondence Problem over `FreeMonoid A × FreeMonoid A`
   (`PaperLib.Computability.PostCorrespondence.IsSolution`,
   `PaperLib.Computability.PostCorrespondence.HasSolution`,
   `PaperLib.Computability.PostCorrespondence.IsNontrivial`,
   `PaperLib.Computability.PostCorrespondence.IsSymmetric`,
   `PaperLib.Computability.PostCorrespondence.coordSet`,
   `PaperLib.Computability.PostCorrespondence.diagExt`,
   `PaperLib.Computability.PostCorrespondence.HasDiagAugmentedSolution`), list and
   closure-diagonal characterizations, homomorphism invariance, and concrete witnesses.
4. Canonical free-monoid and free-group embeddings (`PaperLib.FreeMonoid.bitStringOfNat`,
   `PaperLib.FreeMonoid.fixedLengthBinaryCode`, `PaperLib.FreeMonoid.fixedLengthBinaryHom`,
   `PaperLib.FreeMonoid.finTwoToAlphaHom`, `PaperLib.FreeMonoid.finFourToFinTwoHom`,
   `PaperLib.FreeMonoid.toFreeGroupHom`).

## Main declarations

- `PaperLib.FreeSemigroup.equivProdList`, `PaperLib.FreeSemigroup.instPrimcodable`,
  `PaperLib.FreeSemigroup.primrec_of`, `PaperLib.FreeSemigroup.primrec_head`,
  `PaperLib.FreeSemigroup.primrec_tail`, `PaperLib.FreeSemigroup.primrec_toList`,
  `PaperLib.FreeSemigroup.primrec₂_mul`, `PaperLib.FreeSemigroup.instIsComputableMul`,
  `PaperLib.FreeSemigroup.primrec_toFreeMonoid`,
  `PaperLib.FreeSemigroup.lift_eq_prod_toList_map`.
- `PaperLib.Finset.IsEncodeSorted`, `PaperLib.Finset.primrecPred_isEncodeSorted`,
  `PaperLib.Finset.toEncodeSortedList`, `PaperLib.Finset.equivEncodeSortedList`,
  `PaperLib.Finset.instPrimcodable`, `PaperLib.Finset.primrec_toEncodeSortedList`,
  `PaperLib.Finset.primrec_list_toFinset`, `PaperLib.Finset.computable_list_toFinset`,
  `PaperLib.Finset.primrec_card`, `PaperLib.Finset.primrecPred_mem`,
  `PaperLib.Finset.primrecPred_nonempty`, `PaperLib.Finset.primrec_image`,
  `PaperLib.Finset.computable_image`, `PaperLib.Finset.primrec₂_union`,
  `PaperLib.Finset.computable₂_union`, `PaperLib.Finset.primrec₂_insert`,
  `PaperLib.Finset.computable₂_insert`, `PaperLib.Finset.primrecPred_forall_mem`,
  `PaperLib.Finset.computablePred_forall_mem`, `PaperLib.Finset.primrecPred_exists_mem`,
  `PaperLib.Finset.computablePred_exists_mem`.
- `PaperLib.Matrix.instPrimcodable`, `PaperLib.Matrix.primrec_of`,
  `PaperLib.Matrix.primrec_entry`, `PaperLib.Matrix.primrec_of_entries`.
- `PaperLib.Subsemigroup.IsFreeOver`,
  `PaperLib.Subsemigroup.isFreeOver_iff_no_nontrivial_relation`,
  `PaperLib.Subsemigroup.liftToClosure`,
  `PaperLib.Subsemigroup.isFreeOver_iff_bijective_liftToClosure`,
  `PaperLib.Subsemigroup.isFreeOver_empty`, `PaperLib.Subsemigroup.isFreeOver_mono`,
  `PaperLib.Subsemigroup.isFreeOver_image_of_injective`,
  `PaperLib.Subsemigroup.isFreeOver_iff_of_mulEquiv_closure`,
  `PaperLib.Subsemigroup.IsFreeOver.nonempty_mulEquiv_closure`,
  `PaperLib.Subsemigroup.isFreeOver_of_mulEquiv_freeSemigroup_of_indecomposable`,
  `PaperLib.Subsemigroup.isFreeOver_freeMonoid_range_of`,
  `PaperLib.Subsemigroup.nonempty_mulEquiv_freeSemigroup_and_not_isFreeOver`.
- `PaperLib.Computability.PostCorrespondence.IsSolution`,
  `PaperLib.Computability.PostCorrespondence.HasSolution`,
  `PaperLib.Computability.PostCorrespondence.IsNontrivial`,
  `PaperLib.Computability.PostCorrespondence.IsSymmetric`,
  `PaperLib.Computability.PostCorrespondence.coordSet`,
  `PaperLib.Computability.PostCorrespondence.diagExt`,
  `PaperLib.Computability.PostCorrespondence.HasDiagAugmentedSolution`,
  `PaperLib.Computability.PostCorrespondence.hasSolution_iff_exists_list`,
  `PaperLib.Computability.PostCorrespondence.hasSolution_iff_closure_inter_diagonal`,
  `PaperLib.Computability.PostCorrespondence.hasSolution_of_subset`,
  `PaperLib.Computability.PostCorrespondence.HasSolution.hasDiagAugmentedSolution`,
  `PaperLib.Computability.PostCorrespondence.IsSymmetric.swap_solution`,
  `PaperLib.Computability.PostCorrespondence.hasSolution_image_map_iff`,
  `PaperLib.Computability.PostCorrespondence.hasDiagAugmentedSolution_image_map_iff`,
  `PaperLib.Computability.PostCorrespondence.isNontrivial_image_map_iff`,
  `PaperLib.Computability.PostCorrespondence.isSymmetric_image_map_iff`,
  `PaperLib.Computability.PostCorrespondence.exists_nontrivial_hasSolution_finTwo`,
  `PaperLib.Computability.PostCorrespondence.exists_nonempty_not_hasSolution_finTwo`.
- `PaperLib.FreeMonoid.primrec_lift`, `PaperLib.FreeMonoid.lift_injective_of_fixed_length`,
  `PaperLib.FreeMonoid.bitStringOfNat`, `PaperLib.FreeMonoid.primrec₂_bitStringOfNat`,
  `PaperLib.FreeMonoid.fixedLengthBinaryCode`, `PaperLib.FreeMonoid.fixedLengthBinaryHom`,
  `PaperLib.FreeMonoid.fixedLengthBinaryHom_injective`,
  `PaperLib.FreeMonoid.primrec_fixedLengthBinaryHom`, `PaperLib.FreeMonoid.finTwoToAlphaHom`,
  `PaperLib.FreeMonoid.finTwoToAlphaHom_injective`,
  `PaperLib.FreeMonoid.primrec_finTwoToAlphaHom`, `PaperLib.FreeMonoid.finFourToFinTwoCode`,
  `PaperLib.FreeMonoid.finFourToFinTwoHom`, `PaperLib.FreeMonoid.finFourToFinTwoHom_injective`,
  `PaperLib.FreeMonoid.primrec_finFourToFinTwoHom`, `PaperLib.FreeMonoid.toFreeGroupHom`,
  `PaperLib.FreeMonoid.toFreeGroupHom_injective`, `PaperLib.FreeMonoid.primrec_toFreeGroupHom`.
-/

public section

open Encodable

/-! ### 1. Effective Encodings for `FreeSemigroup`, `Finset`, and `Matrix` -/

namespace PaperLib.FreeSemigroup

section WordHelpers
variable {α β M : Type*}

/-- Mapping a function over a `FreeSemigroup` commutes with `FreeSemigroup.toList`. -/
theorem toList_map (f : α → β) (w : FreeSemigroup α) :
    (FreeSemigroup.map f w).toList = w.toList.map f := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => simp [FreeSemigroup.map_of, FreeSemigroup.toList_of]
  | ih2 a y _ ihy =>
    simp [map_mul, FreeSemigroup.map_of, FreeSemigroup.toList_mul, FreeSemigroup.toList_of, ihy]

/-- `FreeSemigroup.map f` is injective whenever `f` is injective. -/
theorem map_injective {f : α → β} (hf : Function.Injective f) :
    Function.Injective (FreeSemigroup.map f) := fun u v h ↦
  FreeSemigroup.toList_injective <| (List.map_injective_iff.mpr hf) <| by
    simpa [toList_map] using congrArg FreeSemigroup.toList h

/-- Evaluating `FreeSemigroup.lift f w` in a monoid agrees with `(w.toList.map f).prod`. -/
theorem lift_eq_prod_toList_map [Monoid M] (f : α → M) (w : FreeSemigroup α) :
    FreeSemigroup.lift f w = (w.toList.map f).prod := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => simp [FreeSemigroup.toList_of]
  | ih2 a y _ ihy => simp [map_mul, FreeSemigroup.toList_mul, FreeSemigroup.toList_of, ihy]
end WordHelpers

/-- Canonical equivalence `FreeSemigroup α ≃ α × List α` sending `w` to `(w.head, w.tail)`. -/
def equivProdList (α : Type*) : FreeSemigroup α ≃ α × List α :=
  ⟨fun w ↦ (w.head, w.tail), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem equivProdList_def (α : Type*) :
    equivProdList α = ⟨fun w ↦ (w.head, w.tail), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :=
  (rfl)

@[simp, grind =] theorem equivProdList_apply {α : Type*} (w : FreeSemigroup α) :
    equivProdList α w = (w.head, w.tail) := (rfl)

@[simp, grind =] theorem equivProdList_symm_apply {α : Type*} (p : α × List α) :
    (equivProdList α).symm p = ⟨p.1, p.2⟩ := (rfl)

section Effective
variable {α : Type*} [Primcodable α]

/-- Canonical `Primcodable` instance on `FreeSemigroup α` transported from `α × List α`. -/
scoped instance instPrimcodable : Primcodable (FreeSemigroup α) :=
  Primcodable.ofEquiv (α × List α) (equivProdList α)

/-- `FreeSemigroup.of : α → FreeSemigroup α` is primitive recursive. -/
theorem primrec_of : Primrec (FreeSemigroup.of : α → FreeSemigroup α) :=
  ((Primrec.of_equiv_symm (e := equivProdList α)).comp
    (Primrec.id.pair (Primrec.const ([] : List α)))).of_eq fun _ ↦ rfl

/-- `FreeSemigroup.head : FreeSemigroup α → α` is primitive recursive. -/
theorem primrec_head : Primrec (FreeSemigroup.head : FreeSemigroup α → α) :=
  (Primrec.fst.comp (Primrec.of_equiv (e := equivProdList α))).of_eq fun _ ↦ rfl

/-- `FreeSemigroup.tail : FreeSemigroup α → List α` is primitive recursive. -/
theorem primrec_tail : Primrec (FreeSemigroup.tail : FreeSemigroup α → List α) :=
  (Primrec.snd.comp (Primrec.of_equiv (e := equivProdList α))).of_eq fun _ ↦ rfl

/-- `FreeSemigroup.toList : FreeSemigroup α → List α` is primitive recursive. -/
theorem primrec_toList : Primrec (FreeSemigroup.toList : FreeSemigroup α → List α) :=
  (Primrec.list_cons.comp primrec_head primrec_tail).of_eq fun w ↦
    (FreeSemigroup.toList_def w).symm

/-- Word concatenation on `FreeSemigroup α` is primitive recursive. -/
theorem primrec₂_mul :
    Primrec₂ ((· * ·) : FreeSemigroup α → FreeSemigroup α → FreeSemigroup α) :=
  Primrec₂.mk <| ((Primrec.of_equiv_symm (e := equivProdList α)).comp
    ((primrec_head.comp Primrec.fst).pair (Primrec.list_append.comp (primrec_tail.comp Primrec.fst)
      (Primrec.list_cons.comp (primrec_head.comp Primrec.snd)
        (primrec_tail.comp Primrec.snd))))).of_eq fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl

/-- The free semigroup on any `Primcodable` alphabet is a computable multiplicative carrier. -/
scoped instance instIsComputableMul : IsComputableMul (FreeSemigroup α) := ⟨primrec₂_mul.to_comp⟩

/-- Mathlib's canonical embedding `FreeSemigroup.toFreeMonoid` is primitive recursive. -/
theorem primrec_toFreeMonoid :
    Primrec (FreeSemigroup.toFreeMonoid : FreeSemigroup α → FreeMonoid α) :=
  (FreeMonoid.primrec_ofList.comp primrec_toList).of_eq fun ⟨x, xs⟩ ↦ by
    rw [FreeSemigroup.toFreeMonoid_mk_eq_cons, FreeSemigroup.toList_def]
end Effective
end PaperLib.FreeSemigroup

namespace PaperLib.Finset

section EncodeSorted
variable {α : Type*} [Encodable α]

/-- A list `l : List α` is strictly sorted with respect to `Encodable.encode`. -/
def IsEncodeSorted (l : List α) : Prop := l.Pairwise fun a b ↦ encode a < encode b

theorem isEncodeSorted_def (l : List α) :
    IsEncodeSorted l = l.Pairwise (fun a b ↦ encode a < encode b) := (rfl)

theorem isEncodeSorted_iff {l : List α} :
    IsEncodeSorted l ↔ l.Pairwise (fun a b ↦ encode a < encode b) := Iff.rfl

@[simp, grind .] theorem isEncodeSorted_nil : IsEncodeSorted ([] : List α) := List.Pairwise.nil

@[simp, grind =] theorem isEncodeSorted_cons {a : α} {l : List α} :
    IsEncodeSorted (a :: l) ↔ (∀ b ∈ l, encode a < encode b) ∧ IsEncodeSorted l :=
  List.pairwise_cons

@[grind .] theorem isEncodeSorted_singleton (a : α) : IsEncodeSorted [a] :=
  List.pairwise_singleton _ _

/-- Adjacent-pair characterization of `PaperLib.Finset.IsEncodeSorted` on lists of length at least
two. -/
theorem isEncodeSorted_cons_cons {a b : α} {l : List α} :
    IsEncodeSorted (a :: b :: l) ↔ encode a < encode b ∧ IsEncodeSorted (b :: l) := by
  rw [isEncodeSorted_cons, isEncodeSorted_cons]
  refine ⟨fun ⟨h, hb, hl⟩ ↦ ⟨h b List.mem_cons_self, hb, hl⟩, fun ⟨hab, hb, hl⟩ ↦ ⟨?_, hb, hl⟩⟩
  intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
  · exact hab
  · exact hab.trans (hb c hc')

/-- Every strictly `encode`-sorted list has no duplicate elements. -/
theorem IsEncodeSorted.nodup {l : List α} (hl : IsEncodeSorted l) : l.Nodup :=
  hl.imp fun hab h ↦ (ne_of_lt hab) (congrArg encode h)

/-- Constructive decidability of `PaperLib.Finset.IsEncodeSorted`. -/
instance instDecidablePredIsEncodeSorted : DecidablePred (IsEncodeSorted (α := α)) := fun l ↦ by
  rw [isEncodeSorted_def]; infer_instance

private def encodeLe (a b : α) : Prop := encode a ≤ encode b

private instance : DecidableRel (encodeLe (α := α)) := fun a b ↦ Nat.decLe (encode a) (encode b)

private instance : IsTrans α (encodeLe (α := α)) := ⟨fun _ _ _ ↦ le_trans⟩

private instance : Std.Antisymm (encodeLe (α := α)) :=
  ⟨fun _ _ h₁ h₂ ↦ encode_injective (le_antisymm h₁ h₂)⟩

private instance : Std.Total (encodeLe (α := α)) := ⟨fun a b ↦ le_total (encode a) (encode b)⟩

/-- Canonical strictly `Encodable.encode`-sorted list of elements of `s : Finset α`, requiring
only `[Encodable α]`. -/
def toEncodeSortedList (s : Finset α) : List α := s.sort (encodeLe (α := α))

theorem toEncodeSortedList_def (s : Finset α) :
    toEncodeSortedList s =
      @Finset.sort α s (fun a b : α ↦ encode a ≤ encode b) (fun _ _ ↦ inferInstance)
        ⟨fun _ _ _ ↦ le_trans⟩ ⟨fun _ _ h₁ h₂ ↦ encode_injective (le_antisymm h₁ h₂)⟩
        ⟨fun a b ↦ le_total (encode a) (encode b)⟩ := (rfl)

@[simp, grind =] theorem mem_toEncodeSortedList {a : α} {s : Finset α} :
    a ∈ toEncodeSortedList s ↔ a ∈ s := Finset.mem_sort (encodeLe (α := α))

@[simp, grind =] theorem length_toEncodeSortedList (s : Finset α) :
    (toEncodeSortedList s).length = s.card := Finset.length_sort (encodeLe (α := α))

@[simp, grind .] theorem nodup_toEncodeSortedList (s : Finset α) : (toEncodeSortedList s).Nodup :=
  Finset.sort_nodup s (encodeLe (α := α))

/-- `toEncodeSortedList s` is strictly `encode`-sorted. -/
theorem isEncodeSorted_toEncodeSortedList (s : Finset α) : IsEncodeSorted (toEncodeSortedList s) :=
  ((Finset.pairwise_sort s (encodeLe (α := α))).and (nodup_toEncodeSortedList s)).imp
    fun ⟨h₁, h₂⟩ ↦ lt_of_le_of_ne h₁ (encode_injective.ne h₂)

@[simp, grind =] theorem toEncodeSortedList_empty : toEncodeSortedList (∅ : Finset α) = [] :=
  Finset.sort_empty (encodeLe (α := α))

@[simp, grind =] theorem toEncodeSortedList_toFinset [DecidableEq α] (s : Finset α) :
    (toEncodeSortedList s).toFinset = s := by ext a; simp

/-- A strictly `encode`-sorted list is uniquely recovered by `toEncodeSortedList`. -/
theorem toEncodeSortedList_mk_of_isEncodeSorted {l : List α} (hl : IsEncodeSorted l) :
    toEncodeSortedList (⟨(l : Multiset α), Multiset.coe_nodup.mpr hl.nodup⟩ : Finset α) =
      l := by
  let _ : DecidableEq α := Encodable.decidableEqOfEncodable α
  have hEq : (⟨(l : Multiset α), Multiset.coe_nodup.mpr hl.nodup⟩ : Finset α) = l.toFinset := by
    ext a; simp
  rw [hEq]
  exact (List.toFinset_sort (encodeLe (α := α)) hl.nodup).mpr (hl.imp fun h ↦ le_of_lt h)
end EncodeSorted

/-- Canonical equivalence `Finset α ≃ {l : List α // IsEncodeSorted l}`, requiring no
`[DecidableEq α]`. -/
def equivEncodeSortedList (α : Type*) [Encodable α] :
    Finset α ≃ {l : List α // IsEncodeSorted l} where
  toFun s := ⟨toEncodeSortedList s, isEncodeSorted_toEncodeSortedList s⟩
  invFun l := ⟨(l.1 : Multiset α), Multiset.coe_nodup.mpr l.2.nodup⟩
  left_inv s := by ext a; exact mem_toEncodeSortedList
  right_inv l := Subtype.ext (toEncodeSortedList_mk_of_isEncodeSorted l.2)

theorem equivEncodeSortedList_def (α : Type*) [Encodable α] :
    equivEncodeSortedList α =
      ⟨fun s ↦ ⟨toEncodeSortedList s, isEncodeSorted_toEncodeSortedList s⟩,
        fun l ↦ ⟨(l.1 : Multiset α), Multiset.coe_nodup.mpr l.2.nodup⟩,
        fun s ↦ by ext a; exact mem_toEncodeSortedList,
        fun l ↦ Subtype.ext (toEncodeSortedList_mk_of_isEncodeSorted l.2)⟩ := (rfl)

section EffectiveFinset
variable {α : Type*} [Encodable α]
theorem equivEncodeSortedList_apply (s : Finset α) :
    equivEncodeSortedList α s = ⟨toEncodeSortedList s, isEncodeSorted_toEncodeSortedList s⟩ :=
  (rfl)

@[simp, grind =] theorem coe_equivEncodeSortedList (s : Finset α) :
    ((equivEncodeSortedList α s) : List α) = toEncodeSortedList s := (rfl)

@[simp, grind =] theorem equivEncodeSortedList_symm_apply (l : {l : List α // IsEncodeSorted l}) :
    (equivEncodeSortedList α).symm l = ⟨(l.1 : Multiset α), Multiset.coe_nodup.mpr l.2.nodup⟩ :=
  (rfl)

theorem mem_equivEncodeSortedList_symm {a : α}
    {l : {l : List α // IsEncodeSorted l}} :
    a ∈ (equivEncodeSortedList α).symm l ↔ a ∈ l.1 := Iff.rfl
end EffectiveFinset

section PrimcodableFinset
variable {α : Type*} [Primcodable α]

private def encodeSortedFold (l : List α) : Option α × Bool :=
  l.foldr (fun a acc ↦ (some a, acc.2 && Option.casesOn (motive := fun _ ↦ Bool) acc.1 true
    (fun b ↦ decide (encode a < encode b)))) (none, true)

private lemma encodeSortedFold_spec (l : List α) :
    encodeSortedFold l = (l.head?, decide (IsEncodeSorted l)) := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [encodeSortedFold, List.foldr_cons] at ih ⊢; rw [ih]
    cases tl with
    | nil => simp
    | cons _ _ =>
      simp only [List.head?_cons, isEncodeSorted_cons_cons, Bool.decide_and, Bool.and_comm]

/-- Being strictly `Encodable.encode`-sorted is a primitive recursive predicate on `List α`. -/
theorem primrecPred_isEncodeSorted : PrimrecPred (IsEncodeSorted : List α → Prop) := by
  have hlt : Primrec fun q : (List α × (α × (Option α × Bool))) × α ↦
      decide (encode q.1.2.1 < encode q.2) :=
    (Primrec.nat_lt.comp (Primrec.encode.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.encode.comp Primrec.snd)).decide
  have hopt : Primrec fun q : List α × (α × (Option α × Bool)) ↦
      Option.casesOn (motive := fun _ ↦ Bool) q.2.2.1 true
        (fun b ↦ decide (encode q.2.1 < encode b)) :=
    Primrec.option_casesOn (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.const true) hlt.to₂
  have hstep : Primrec₂ fun (_ : List α) (p : α × (Option α × Bool)) ↦
      (some p.1, p.2.2 && Option.casesOn (motive := fun _ ↦ Bool) p.2.1 true
        (fun b ↦ decide (encode p.1 < encode b))) :=
    Primrec₂.mk <| (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd)).pair
      (Primrec.and.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) hopt)
  have hfold : Primrec (encodeSortedFold (α := α)) :=
    Primrec.list_foldr Primrec.id (Primrec.const (none, true)) hstep
  exact (Primrec.snd.comp hfold).of_eq (fun l ↦ by simp [encodeSortedFold_spec]) |>.primrecPred

/-- Canonical `Primcodable` instance on strictly `encode`-sorted lists. -/
instance instPrimcodableEncodeSortedList : Primcodable {l : List α // IsEncodeSorted l} :=
  Primcodable.subtype primrecPred_isEncodeSorted

/-- Canonical `Primcodable` encoding of `Finset α` via strictly `Encodable.encode`-sorted lists,
requiring no `[DecidableEq α]` instance. -/
scoped instance instPrimcodable : Primcodable (Finset α) :=
  Primcodable.ofEquiv {l : List α // IsEncodeSorted l} (equivEncodeSortedList α)

/-- Extracting the canonical `encode`-sorted list `PaperLib.Finset.toEncodeSortedList` is
primitive recursive. -/
theorem primrec_toEncodeSortedList : Primrec (toEncodeSortedList : Finset α → List α) :=
  (Primrec.subtype_val.comp (Primrec.of_equiv (e := equivEncodeSortedList α))).of_eq
    coe_equivEncodeSortedList

private def encodeInsert (a : α) : List α → List α
  | [] => [a]
  | b :: tl =>
    if encode a < encode b then a :: b :: tl
    else if encode a = encode b then b :: tl
    else b :: encodeInsert a tl

private lemma mem_encodeInsert {a x : α} {l : List α} :
    x ∈ encodeInsert a l ↔ x = a ∨ x ∈ l := by
  induction l with
  | nil => simp [encodeInsert]
  | cons b tl ih =>
    simp only [encodeInsert]; split_ifs with hlt heq
    · simp
    · cases encode_injective heq; simp
    · simp only [List.mem_cons, ih]; tauto

private lemma isEncodeSorted_encodeInsert {a : α} {l : List α} (hl : IsEncodeSorted l) :
    IsEncodeSorted (encodeInsert a l) := by
  induction l with
  | nil => simp [encodeInsert]
  | cons b tl ih =>
    simp only [encodeInsert]; split_ifs with hlt heq
    · exact isEncodeSorted_cons_cons.mpr ⟨hlt, hl⟩
    · exact hl
    · have hgt : encode b < encode a := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      rw [isEncodeSorted_cons] at hl ⊢
      refine ⟨fun c hc ↦ ?_, ih hl.2⟩
      rcases mem_encodeInsert.mp hc with rfl | hc'
      · exact hgt
      · exact hl.1 c hc'

private lemma primrec₂_encodeInsert : Primrec₂ (encodeInsert (α := α)) := by
  have hstep : Primrec₂ fun (a : α) (q : α × List α × List α) ↦
      if encode a < encode q.1 then a :: q.1 :: q.2.1
      else if encode a = encode q.1 then q.1 :: q.2.1
      else q.1 :: q.2.2 :=
    Primrec₂.mk <| Primrec.ite
      (Primrec.nat_lt.comp (Primrec.encode.comp Primrec.fst)
        (Primrec.encode.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.list_cons.comp Primrec.fst (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.ite (Primrec.eq.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  refine Primrec₂.mk <| (Primrec.list_rec Primrec.snd
    (Primrec.list_cons.comp Primrec.fst (Primrec.const []))
    (hstep.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq fun ⟨a, l⟩ ↦ ?_
  dsimp only; induction l with | nil => rfl | cons _ _ ih => dsimp only; rw [ih]; rfl

private def encodeSortDedup (l : List α) : List α := l.foldr encodeInsert []

private lemma isEncodeSorted_encodeSortDedup (l : List α) :
    IsEncodeSorted (encodeSortDedup l) := by
  induction l with
  | nil => exact isEncodeSorted_nil
  | cons _ _ ih => exact isEncodeSorted_encodeInsert ih

private lemma mem_encodeSortDedup {x : α} {l : List α} :
    x ∈ encodeSortDedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [encodeSortDedup]
  | cons a tl ih =>
    rw [encodeSortDedup, List.foldr_cons, mem_encodeInsert, ← encodeSortDedup, ih, List.mem_cons]

private lemma primrec_encodeSortDedup : Primrec (encodeSortDedup (α := α)) :=
  Primrec.list_foldr Primrec.id (Primrec.const [])
    (primrec₂_encodeInsert.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

/-- Converting a list to its finite set `List.toFinset : List α → Finset α` is primitive
recursive. -/
theorem primrec_list_toFinset [DecidableEq α] : Primrec (List.toFinset : List α → Finset α) :=
  ((Primrec.of_equiv_symm (e := equivEncodeSortedList α)).comp
    (Primrec.subtype_mk (h := isEncodeSorted_encodeSortDedup) primrec_encodeSortDedup)).of_eq
    fun l ↦ by ext a; simp [mem_encodeSortDedup]

/-- Converting a list to its finite set `List.toFinset : List α → Finset α` is computable. -/
theorem computable_list_toFinset [DecidableEq α] :
    Computable (List.toFinset : List α → Finset α) := primrec_list_toFinset.to_comp

/-- Cardinality `Finset.card : Finset α → ℕ` is primitive recursive. -/
theorem primrec_card : Primrec (Finset.card : Finset α → ℕ) :=
  (Primrec.list_length.comp primrec_toEncodeSortedList).of_eq length_toEncodeSortedList

/-- Membership `(a, s) ↦ a ∈ s` is a primitive recursive predicate on `α × Finset α`. -/
theorem primrecPred_mem : PrimrecPred fun p : α × Finset α ↦ p.1 ∈ p.2 :=
  (((Primrec.eq (α := α)).primrecRel.exists_mem_list).comp
    (primrec_toEncodeSortedList.comp Primrec.snd) Primrec.fst).of_eq fun ⟨_, _⟩ ↦ by simp

/-- Nonemptiness `s ↦ s.Nonempty` is a primitive recursive predicate on `Finset α`. -/
theorem primrecPred_nonempty : PrimrecPred fun s : Finset α ↦ s.Nonempty :=
  (Primrec.nat_lt.comp (Primrec.const 0) primrec_card).of_eq fun _ ↦ by simp [Finset.card_pos]

/-- Taking the image `s ↦ s.image f` under a primitive recursive map `f` is primitive recursive. -/
theorem primrec_image {β : Type*} [Primcodable β] [DecidableEq β]
    {f : α → β} (hf : Primrec f) : Primrec fun s : Finset α ↦ s.image f :=
  (primrec_list_toFinset.comp
    (Primrec.list_map primrec_toEncodeSortedList (hf.comp Primrec.snd).to₂)).of_eq fun _ ↦ by
      ext; simp

/-- Taking the image `s ↦ s.image f` under a computable map `f` is computable. -/
theorem computable_image {β : Type*} [Primcodable β] [DecidableEq β]
    {f : α → β} (hf : Computable f) : Computable fun s : Finset α ↦ s.image f :=
  (computable_list_toFinset.comp
    (Computable.list_map primrec_toEncodeSortedList.to_comp
      (hf.comp Computable.snd).to₂)).of_eq fun _ ↦ by ext; simp

/-- Binary union `(· ∪ ·) : Finset α → Finset α → Finset α` is primitive recursive. -/
theorem primrec₂_union [DecidableEq α] : Primrec₂ ((· ∪ ·) : Finset α → Finset α → Finset α) :=
  Primrec₂.mk <| (primrec_list_toFinset.comp
    (Primrec.list_append.comp (primrec_toEncodeSortedList.comp Primrec.fst)
      (primrec_toEncodeSortedList.comp Primrec.snd))).of_eq fun ⟨_, _⟩ ↦ by ext; simp

/-- Binary union `(· ∪ ·) : Finset α → Finset α → Finset α` is computable. -/
theorem computable₂_union [DecidableEq α] :
    Computable₂ ((· ∪ ·) : Finset α → Finset α → Finset α) := primrec₂_union.to_comp

/-- Element insertion `insert : α → Finset α → Finset α` is primitive recursive. -/
theorem primrec₂_insert [DecidableEq α] : Primrec₂ (insert : α → Finset α → Finset α) :=
  Primrec₂.mk <| (primrec_list_toFinset.comp
    (Primrec.list_cons.comp Primrec.fst (primrec_toEncodeSortedList.comp Primrec.snd))).of_eq
    fun ⟨_, _⟩ ↦ by ext; simp

/-- Element insertion `insert : α → Finset α → Finset α` is computable. -/
theorem computable₂_insert [DecidableEq α] : Computable₂ (insert : α → Finset α → Finset α) :=
  primrec₂_insert.to_comp

/-- Bounded universal quantification `s ↦ ∀ x ∈ s, p x` preserves `PrimrecPred`. -/
theorem primrecPred_forall_mem {p : α → Prop} (hp : PrimrecPred p) :
    PrimrecPred fun s : Finset α ↦ ∀ x ∈ s, p x :=
  (hp.forall_mem_list.comp primrec_toEncodeSortedList).of_eq fun _ ↦ by simp

/-- Bounded universal quantification `s ↦ ∀ x ∈ s, p x` preserves `ComputablePred`. -/
theorem computablePred_forall_mem {p : α → Prop} (hp : ComputablePred p) :
    ComputablePred fun s : Finset α ↦ ∀ x ∈ s, p x := by
  classical
  exact (ComputablePred.forall_mem_list primrec_toEncodeSortedList.to_comp
    (hp.decide.comp Computable.snd).computablePred).of_eq fun _ ↦ by simp

/-- Bounded existential quantification `s ↦ ∃ x ∈ s, p x` preserves `PrimrecPred`. -/
theorem primrecPred_exists_mem {p : α → Prop} (hp : PrimrecPred p) :
    PrimrecPred fun s : Finset α ↦ ∃ x ∈ s, p x :=
  (hp.exists_mem_list.comp primrec_toEncodeSortedList).of_eq fun _ ↦ by simp

/-- Bounded existential quantification `s ↦ ∃ x ∈ s, p x` preserves `ComputablePred`. -/
theorem computablePred_exists_mem {p : α → Prop} (hp : ComputablePred p) :
    ComputablePred fun s : Finset α ↦ ∃ x ∈ s, p x := by
  classical
  exact (ComputablePred.exists_mem_list primrec_toEncodeSortedList.to_comp
    (hp.decide.comp Computable.snd).computablePred).of_eq fun _ ↦ by simp
end PrimcodableFinset
end PaperLib.Finset

namespace PaperLib.Matrix
section Effective
variable {m n : ℕ} {α : Type*} [Primcodable α]

/-- Canonical `Primcodable` encoding of `Matrix (Fin m) (Fin n) α` via iterated `Fin`-arrows. -/
scoped instance instPrimcodable : Primcodable (Matrix (Fin m) (Fin n) α) :=
  Primcodable.ofEquiv (Fin m → Fin n → α) Matrix.of.symm

/-- Constructing a matrix via `Matrix.of` is primitive recursive. -/
theorem primrec_of : Primrec (Matrix.of : (Fin m → Fin n → α) → Matrix (Fin m) (Fin n) α) :=
  Primrec.of_equiv_symm (e := (Matrix.of : (Fin m → Fin n → α) ≃ Matrix (Fin m) (Fin n) α).symm)

/-- Extracting the `(i, j)`-entry of a matrix is primitive recursive. -/
theorem primrec_entry (i : Fin m) (j : Fin n) :
    Primrec fun M : Matrix (Fin m) (Fin n) α ↦ M i j :=
  Primrec.fin_app.comp (Primrec.fin_app.comp
    (Primrec.of_equiv (e := (Matrix.of : (Fin m → Fin n → α) ≃ Matrix (Fin m) (Fin n) α).symm))
    (Primrec.const i)) (Primrec.const j)

/-- A family of matrices `x ↦ Matrix.of (f x)` is primitive recursive whenever every entry
`x ↦ f x i j` is primitive recursive. -/
theorem primrec_of_entries {β : Type*} [Primcodable β] {f : β → Fin m → Fin n → α}
    (hf : ∀ i j, Primrec fun x ↦ f x i j) : Primrec fun x ↦ Matrix.of (f x) :=
  primrec_of.comp <| Primrec.fin_curry.mpr <|
    (Primrec.fin_curry₁.mpr fun i ↦ Primrec.fin_curry.mpr (Primrec.fin_curry₁.mpr (hf i)).swap).swap
end Effective
end PaperLib.Matrix

/-! ### 2. Subsemigroup Freeness Over a Generating Set -/

namespace PaperLib.Subsemigroup
section IsFreeOver
variable {M : Type*} [Semigroup M]

/-- A subset `S : Set M` is a **free generating set** if `FreeSemigroup.lift Subtype.val` is
injective. -/
def IsFreeOver (S : Set M) : Prop :=
  Function.Injective (FreeSemigroup.lift (Subtype.val : S → M))

theorem isFreeOver_def (S : Set M) :
    IsFreeOver S = Function.Injective (FreeSemigroup.lift (Subtype.val : S → M)) := (rfl)

theorem isFreeOver_iff {S : Set M} :
    IsFreeOver S ↔ Function.Injective (FreeSemigroup.lift (Subtype.val : S → M)) := Iff.rfl

/-- Injectivity of `FreeSemigroup.lift Subtype.val` on a free generating set. -/
theorem IsFreeOver.lift_injective {S : Set M} (hS : IsFreeOver S) :
    Function.Injective (FreeSemigroup.lift (Subtype.val : S → M)) := hS

/-- `S` is a free generating set iff no two distinct words in `FreeSemigroup S` evaluate equally.
-/
theorem isFreeOver_iff_no_nontrivial_relation {S : Set M} :
    IsFreeOver S ↔
      ¬ ∃ u v : FreeSemigroup S, u ≠ v ∧
        FreeSemigroup.lift (Subtype.val : S → M) u = FreeSemigroup.lift (Subtype.val : S → M) v :=
  ⟨fun hinj ⟨_, _, hne, heq⟩ ↦ hne (hinj heq),
    fun hno u v heq ↦ by_contra fun hne ↦ hno ⟨u, v, hne, heq⟩⟩

/-- Canonical surjective semigroup homomorphism `FreeSemigroup S →ₙ* Subsemigroup.closure S`. -/
def liftToClosure (S : Set M) : FreeSemigroup S →ₙ* Subsemigroup.closure S :=
  FreeSemigroup.lift fun s : S ↦ ⟨s.1, Subsemigroup.subset_closure s.2⟩

theorem liftToClosure_def (S : Set M) :
    liftToClosure S =
      FreeSemigroup.lift (fun s : S ↦ (⟨s.1, Subsemigroup.subset_closure s.2⟩ :
        Subsemigroup.closure S)) := (rfl)

@[simp, grind =] theorem liftToClosure_of {S : Set M} (s : S) :
    liftToClosure S (FreeSemigroup.of s) = ⟨s.1, Subsemigroup.subset_closure s.2⟩ := (rfl)

@[simp, grind =] theorem val_liftToClosure {S : Set M} (w : FreeSemigroup S) :
    (liftToClosure S w : M) = FreeSemigroup.lift (Subtype.val : S → M) w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => rfl
  | ih2 _ _ _ ihy => simp [map_mul, ihy]

/-- `PaperLib.Subsemigroup.liftToClosure S` is always surjective onto
`Subsemigroup.closure S`. -/
theorem surjective_liftToClosure (S : Set M) : Function.Surjective (liftToClosure S) := by
  rintro ⟨x, hx⟩
  induction hx using Subsemigroup.closure_induction with
  | mem y hy => exact ⟨FreeSemigroup.of ⟨y, hy⟩, rfl⟩
  | mul _ _ _ _ ihy ihz =>
    rcases ihy with ⟨u, hu⟩; rcases ihz with ⟨v, hv⟩
    exact ⟨u * v, by rw [map_mul, hu, hv]; rfl⟩

/-- `S` is a free generating set iff `PaperLib.Subsemigroup.liftToClosure S` is bijective. -/
theorem isFreeOver_iff_bijective_liftToClosure {S : Set M} :
    IsFreeOver S ↔ Function.Bijective (liftToClosure S) := by
  rw [isFreeOver_def]
  refine ⟨fun hinj ↦ ⟨fun u v h ↦ hinj ?_, surjective_liftToClosure S⟩,
    fun ⟨hinj, _⟩ u v h ↦ hinj (Subtype.ext ?_)⟩
  · simpa [val_liftToClosure] using congrArg Subtype.val h
  · simpa [val_liftToClosure] using h

/-- The empty subset of any semigroup is trivially a free generating set. -/
@[simp, grind .] theorem isFreeOver_empty : IsFreeOver (∅ : Set M) := fun u _ _ ↦
  (Set.notMem_empty u.head.1 u.head.2).elim

/-- Any subset of a free generating set is again a free generating set. -/
theorem isFreeOver_mono {T S : Set M} (hTS : T ⊆ S) (hS : IsFreeOver S) : IsFreeOver T := by
  rw [isFreeOver_def] at hS ⊢
  have hcomp : FreeSemigroup.lift (Subtype.val : T → M) =
      (FreeSemigroup.lift (Subtype.val : S → M)).comp (FreeSemigroup.map (Set.inclusion hTS)) :=
    FreeSemigroup.hom_ext rfl
  exact fun u v huv ↦ PaperLib.FreeSemigroup.map_injective (Set.inclusion_injective hTS)
    (hS (by simpa [hcomp] using huv))

/-- Pushing forward a generating set along an injective semigroup homomorphism preserves
`PaperLib.Subsemigroup.IsFreeOver`. -/
theorem isFreeOver_image_of_injective {N : Type*} [Semigroup N] {f : M →ₙ* N}
    (hf : Function.Injective f) (S : Set M) : IsFreeOver (f '' S) ↔ IsFreeOver S := by
  let e : S ≃ (f '' S) :=
    ⟨fun s ↦ ⟨f s.1, ⟨s.1, s.2, rfl⟩⟩, fun t ↦ ⟨t.2.choose, t.2.choose_spec.1⟩,
      fun s ↦ Subtype.ext (hf (⟨s.1, s.2, rfl⟩ : f s.1 ∈ f '' S).choose_spec.2),
      fun t ↦ Subtype.ext t.2.choose_spec.2⟩
  have hcomp : ∀ w : FreeSemigroup S,
      FreeSemigroup.lift (Subtype.val : (f '' S) → N) (FreeSemigroup.map e w) =
        f (FreeSemigroup.lift (Subtype.val : S → M) w) :=
    DFunLike.congr_fun (FreeSemigroup.hom_ext rfl :
      (FreeSemigroup.lift (Subtype.val : (f '' S) → N)).comp (FreeSemigroup.map e) =
        f.comp (FreeSemigroup.lift (Subtype.val : S → M)))
  have hmap_bij : Function.Bijective (FreeSemigroup.map e) :=
    ⟨PaperLib.FreeSemigroup.map_injective e.injective, fun w ↦ ⟨FreeSemigroup.map e.symm w,
      DFunLike.congr_fun (FreeSemigroup.hom_ext (funext fun x ↦ by simp [FreeSemigroup.map_of]) :
        (FreeSemigroup.map e).comp (FreeSemigroup.map e.symm) = MulHom.id _) w⟩⟩
  rw [isFreeOver_def, isFreeOver_def]
  refine ⟨fun hinj u v huv ↦ hmap_bij.1 (hinj (by rw [hcomp, hcomp, huv])), fun hinj u v huv ↦ ?_⟩
  rcases hmap_bij.2 u with ⟨u', rfl⟩; rcases hmap_bij.2 v with ⟨v', rfl⟩
  rw [hcomp, hcomp] at huv; rw [hinj (hf huv)]

private def closureValHom (S : Set M) : Subsemigroup.closure S →ₙ* M := ⟨Subtype.val, fun _ _ ↦ rfl⟩

/-- A semigroup isomorphism `Subsemigroup.closure S ≃* Subsemigroup.closure T` sending `S` onto
`T` preserves `PaperLib.Subsemigroup.IsFreeOver`. -/
theorem isFreeOver_iff_of_mulEquiv_closure {N : Type*} [Semigroup N] {S : Set M} {T : Set N}
    (e : Subsemigroup.closure S ≃* Subsemigroup.closure T)
    (he : ∀ x : Subsemigroup.closure S, (e x).1 ∈ T ↔ x.1 ∈ S) :
    IsFreeOver S ↔ IsFreeOver T := by
  let S' : Set (Subsemigroup.closure S) := {x | x.1 ∈ S}
  let T' : Set (Subsemigroup.closure T) := {y | y.1 ∈ T}
  have hS_img : closureValHom S '' S' = S := by
    ext x; exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨⟨x, Subsemigroup.subset_closure hx⟩, hx, rfl⟩⟩
  have hT_img : closureValHom T '' T' = T := by
    ext y; exact ⟨fun ⟨_, hz, h⟩ ↦ h ▸ hz, fun hy ↦ ⟨⟨y, Subsemigroup.subset_closure hy⟩, hy, rfl⟩⟩
  have he_img : e.toMulHom '' S' = T' := by
    ext y
    refine ⟨fun ⟨x, hx, h⟩ ↦ h ▸ (he x).mpr hx, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
    exact (he (e.symm y)).mp (by rw [e.apply_symm_apply]; exact hy)
  rw [← hS_img, isFreeOver_image_of_injective Subtype.val_injective S',
    ← hT_img, isFreeOver_image_of_injective Subtype.val_injective T',
    ← he_img, isFreeOver_image_of_injective e.injective S']

/-- If `S` is a free generating set, then `FreeSemigroup S ≃* Subsemigroup.closure S`. -/
theorem IsFreeOver.nonempty_mulEquiv_closure {S : Set M} (hS : IsFreeOver S) :
    Nonempty (FreeSemigroup S ≃* Subsemigroup.closure S) :=
  ⟨MulEquiv.ofBijective (liftToClosure S) (isFreeOver_iff_bijective_liftToClosure.mp hS)⟩

/-- Every element of a free generating set `S` is indecomposable in `Subsemigroup.closure S`. -/
theorem IsFreeOver.not_exists_mul_eq {S : Set M} (hS : IsFreeOver S) {s : M} (hs : s ∈ S) :
    ¬ ∃ a ∈ Subsemigroup.closure S, ∃ b ∈ Subsemigroup.closure S, a * b = s := by
  rintro ⟨a, ha, b, hb, hab⟩
  obtain ⟨u, hu⟩ := surjective_liftToClosure S ⟨a, ha⟩
  obtain ⟨v, hv⟩ := surjective_liftToClosure S ⟨b, hb⟩
  have hword : u * v = FreeSemigroup.of ⟨s, hs⟩ :=
    (isFreeOver_iff_bijective_liftToClosure.mp hS).1 <| Subtype.ext <| by
      rw [map_mul, hu, hv, liftToClosure_of]; exact hab
  have hlen := congrArg FreeSemigroup.length hword
  rw [FreeSemigroup.length_mul, FreeSemigroup.length_of] at hlen
  have hu1 : 1 ≤ u.length := Nat.succ_le_succ (Nat.zero_le _)
  have hv1 : 1 ≤ v.length := Nat.succ_le_succ (Nat.zero_le _)
  omega

private lemma isFreeOver_freeSemigroup_range_of (X : Type*) :
    IsFreeOver (Set.range (FreeSemigroup.of : X → FreeSemigroup X)) := by
  let R := Set.range (FreeSemigroup.of : X → FreeSemigroup X)
  let e : X ≃ R := Equiv.ofInjective (FreeSemigroup.of : X → FreeSemigroup X)
    (fun _ _ h ↦ (FreeSemigroup.ext_iff.mp h).1)
  have hcomp : ∀ w : FreeSemigroup X,
      FreeSemigroup.lift (Subtype.val : R → FreeSemigroup X) (FreeSemigroup.map e w) = w :=
    DFunLike.congr_fun (FreeSemigroup.hom_ext (funext fun _ ↦ rfl) :
      (FreeSemigroup.lift (Subtype.val : R → FreeSemigroup X)).comp (FreeSemigroup.map e) =
        MulHom.id _)
  have hsurj : Function.Surjective (FreeSemigroup.map e) := fun w ↦
    ⟨FreeSemigroup.map e.symm w, DFunLike.congr_fun
      (FreeSemigroup.hom_ext (funext fun r ↦ by simp [FreeSemigroup.map_of]) :
        (FreeSemigroup.map e).comp (FreeSemigroup.map e.symm) = MulHom.id _) w⟩
  rw [isFreeOver_def]; intro u v huv
  rcases hsurj u with ⟨u', rfl⟩; rcases hsurj v with ⟨v', rfl⟩
  rw [hcomp, hcomp] at huv; rw [huv]

private lemma freeSemigroup_not_exists_mul_iff {X : Type*} (w : FreeSemigroup X) :
    (¬ ∃ u v : FreeSemigroup X, u * v = w) ↔ ∃ x : X, w = FreeSemigroup.of x := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx⟩ ⟨u, v, huv⟩ ↦ ?_⟩
  · rcases w with ⟨a, _ | ⟨b, rest⟩⟩
    · exact ⟨a, rfl⟩
    · exact (h ⟨FreeSemigroup.of a, ⟨b, rest⟩, rfl⟩).elim
  · subst hx; have hlen := congrArg FreeSemigroup.length huv
    rw [FreeSemigroup.length_mul, FreeSemigroup.length_of] at hlen
    have hu1 : 1 ≤ u.length := Nat.succ_le_succ (Nat.zero_le _)
    have hv1 : 1 ≤ v.length := Nat.succ_le_succ (Nat.zero_le _)
    omega

private lemma mem_or_exists_mul_of_mem_closure {S : Set M} {x : M}
    (hx : x ∈ Subsemigroup.closure S) :
    x ∈ S ∨ ∃ a ∈ Subsemigroup.closure S, ∃ b ∈ Subsemigroup.closure S, a * b = x := by
  induction hx using Subsemigroup.closure_induction with
  | mem _ hy => exact Or.inl hy
  | mul a b ha hb _ _ => exact Or.inr ⟨a, ha, b, hb, rfl⟩

/-- If every element of `S` is indecomposable in `Subsemigroup.closure S` and
`Subsemigroup.closure S` is isomorphic to a free semigroup `FreeSemigroup X`, then `S` is a free
generating set (`PaperLib.Subsemigroup.IsFreeOver S`). -/
theorem isFreeOver_of_mulEquiv_freeSemigroup_of_indecomposable {X : Type*} {S : Set M}
    (hind : ∀ s ∈ S, ¬ ∃ a ∈ Subsemigroup.closure S, ∃ b ∈ Subsemigroup.closure S, a * b = s)
    (he : Nonempty (FreeSemigroup X ≃* Subsemigroup.closure S)) : IsFreeOver S := by
  rcases he with ⟨e⟩
  let G : Set (FreeSemigroup X) := Set.range (FreeSemigroup.of : X → FreeSemigroup X)
  let S' : Set (Subsemigroup.closure S) := {y | y.1 ∈ S}
  have he_img : e.toMulHom '' G = S' := by
    ext y; constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      rcases mem_or_exists_mul_of_mem_closure (e (FreeSemigroup.of x)).2 with hy | ⟨a, ha, b, hb, h⟩
      · exact hy
      · have hmul : e.symm ⟨a, ha⟩ * e.symm ⟨b, hb⟩ = FreeSemigroup.of x :=
          e.injective (by rw [map_mul, e.apply_symm_apply, e.apply_symm_apply]; exact Subtype.ext h)
        exact (((freeSemigroup_not_exists_mul_iff (FreeSemigroup.of x)).mpr ⟨x, rfl⟩)
          ⟨e.symm ⟨a, ha⟩, e.symm ⟨b, hb⟩, hmul⟩).elim
    · intro hy
      have hind_y : ¬ ∃ u v : FreeSemigroup X, u * v = e.symm y := fun ⟨u, v, huv⟩ ↦
        hind y.1 hy ⟨(e u).1, (e u).2, (e v).1, (e v).2, by
          simpa [map_mul, e.apply_symm_apply] using congrArg (fun z ↦ (e z).1) huv⟩
      obtain ⟨x, hx⟩ := (freeSemigroup_not_exists_mul_iff (e.symm y)).mp hind_y
      exact ⟨FreeSemigroup.of x, ⟨x, rfl⟩, by simp [← hx]⟩
  have hS_img : closureValHom S '' S' = S := by
    ext x; exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨⟨x, Subsemigroup.subset_closure hx⟩, hx, rfl⟩⟩
  rw [← hS_img, isFreeOver_image_of_injective Subtype.val_injective S',
    ← he_img, isFreeOver_image_of_injective e.injective G]
  exact isFreeOver_freeSemigroup_range_of X

/-- Positive witness: `{FreeMonoid.of 0, FreeMonoid.of 1}` in `FreeMonoid (Fin 2)` is free. -/
theorem isFreeOver_freeMonoid_range_of :
    IsFreeOver (Set.range (FreeMonoid.of : Fin 2 → FreeMonoid (Fin 2))) := by
  have himg :
      FreeSemigroup.toFreeMonoid '' Set.range (FreeSemigroup.of : Fin 2 → FreeSemigroup (Fin 2)) =
        Set.range (FreeMonoid.of : Fin 2 → FreeMonoid (Fin 2)) := by
    ext w; simp [FreeSemigroup.toFreeMonoid_of]
  rw [← himg, isFreeOver_image_of_injective FreeSemigroup.toFreeMonoid_injective]
  exact isFreeOver_freeSemigroup_range_of (Fin 2)

/-- Separating witness: `S = {of 0, of 0 * of 0} ⊆ FreeMonoid (Fin 2)` generates a subsemigroup
isomorphic to `FreeSemigroup Unit`, yet `¬ PaperLib.Subsemigroup.IsFreeOver S`. -/
theorem nonempty_mulEquiv_freeSemigroup_and_not_isFreeOver :
    Nonempty (FreeSemigroup Unit ≃* Subsemigroup.closure
      ({FreeMonoid.of (0 : Fin 2), FreeMonoid.of 0 * FreeMonoid.of 0} :
        Set (FreeMonoid (Fin 2)))) ∧
    ¬ IsFreeOver
      ({FreeMonoid.of (0 : Fin 2), FreeMonoid.of 0 * FreeMonoid.of 0} :
        Set (FreeMonoid (Fin 2))) := by
  let a : FreeMonoid (Fin 2) := FreeMonoid.of 0
  let S : Set (FreeMonoid (Fin 2)) := {a, a * a}
  constructor
  · have hcl : Subsemigroup.closure S = Subsemigroup.closure ({a} : Set (FreeMonoid (Fin 2))) :=
      le_antisymm (Subsemigroup.closure_le.mpr <| by
          rintro x (rfl | rfl)
          · exact Subsemigroup.subset_closure rfl
          · exact Subsemigroup.mul_mem _ (Subsemigroup.subset_closure rfl)
              (Subsemigroup.subset_closure rfl))
        (Subsemigroup.closure_mono fun _ hx ↦ Or.inl hx)
    have hfree_a : IsFreeOver ({a} : Set (FreeMonoid (Fin 2))) :=
      isFreeOver_mono (by rintro _ rfl; exact ⟨0, rfl⟩) isFreeOver_freeMonoid_range_of
    obtain ⟨e₁⟩ := hfree_a.nonempty_mulEquiv_closure
    let eU : Unit ≃ ({a} : Set (FreeMonoid (Fin 2))) :=
      ⟨fun _ ↦ ⟨a, rfl⟩, fun _ ↦ (), fun ⟨⟩ ↦ rfl, fun ⟨_, hx⟩ ↦ Subtype.ext hx.symm⟩
    let e₀ : FreeSemigroup Unit ≃* FreeSemigroup ({a} : Set (FreeMonoid (Fin 2))) :=
      MulEquiv.ofBijective (FreeSemigroup.map eU)
        ⟨PaperLib.FreeSemigroup.map_injective eU.injective,
        fun w ↦ ⟨FreeSemigroup.map eU.symm w, DFunLike.congr_fun
          (FreeSemigroup.hom_ext (funext fun r ↦ by simp [FreeSemigroup.map_of]) :
            (FreeSemigroup.map eU).comp (FreeSemigroup.map eU.symm) = MulHom.id _) w⟩⟩
    exact ⟨(e₀.trans e₁).trans (MulEquiv.subsemigroupCongr hcl.symm)⟩
  · intro hfree
    have hne : FreeSemigroup.of (⟨a, Or.inl rfl⟩ : S) * FreeSemigroup.of ⟨a, Or.inl rfl⟩ ≠
        FreeSemigroup.of ⟨a * a, Or.inr rfl⟩ := fun h ↦ by
      have := congrArg FreeSemigroup.length h
      simp [FreeSemigroup.length_mul, FreeSemigroup.length_of] at this
    exact hne (hfree (by simp [map_mul, FreeSemigroup.lift_of]))
end IsFreeOver
end PaperLib.Subsemigroup

/-! ### 3. Post Correspondence Problem -/

namespace PaperLib.Computability.PostCorrespondence

section Definitions
variable {A : Type*}

/-- A word `w : FreeSemigroup S` of pairs is a **PCP solution** for `S` if its first-coordinate
and second-coordinate concatenations agree in `FreeMonoid A`. -/
def IsSolution (S : Set (FreeMonoid A × FreeMonoid A)) (w : FreeSemigroup S) : Prop :=
  FreeSemigroup.lift (fun p : S ↦ p.1.1) w = FreeSemigroup.lift (fun p : S ↦ p.1.2) w

theorem isSolution_def (S : Set (FreeMonoid A × FreeMonoid A)) (w : FreeSemigroup S) :
    IsSolution S w =
      (FreeSemigroup.lift (fun p : S ↦ p.1.1) w = FreeSemigroup.lift (fun p : S ↦ p.1.2) w) :=
  (rfl)

theorem isSolution_iff {S : Set (FreeMonoid A × FreeMonoid A)} {w : FreeSemigroup S} :
    IsSolution S w ↔
      FreeSemigroup.lift (fun p : S ↦ p.1.1) w = FreeSemigroup.lift (fun p : S ↦ p.1.2) w :=
  Iff.rfl

@[simp, grind =] theorem isSolution_of_iff {S : Set (FreeMonoid A × FreeMonoid A)} (p : S) :
    IsSolution S (FreeSemigroup.of p) ↔ p.1.1 = p.1.2 := Iff.rfl

/-- An instance `S` of the Post Correspondence Problem **has a solution** if there exists a
nonempty word `w : FreeSemigroup S` with equal left and right concatenations. -/
def HasSolution (S : Set (FreeMonoid A × FreeMonoid A)) : Prop :=
  ∃ w : FreeSemigroup S, IsSolution S w

theorem hasSolution_def (S : Set (FreeMonoid A × FreeMonoid A)) :
    HasSolution S = ∃ w : FreeSemigroup S, IsSolution S w := (rfl)

theorem hasSolution_iff {S : Set (FreeMonoid A × FreeMonoid A)} :
    HasSolution S ↔ ∃ w : FreeSemigroup S, IsSolution S w := Iff.rfl

/-- A PCP instance `S` is **nontrivial** if no pair in `S` lies on the diagonal. -/
def IsNontrivial (S : Set (FreeMonoid A × FreeMonoid A)) : Prop := ∀ p ∈ S, p.1 ≠ p.2

theorem isNontrivial_def (S : Set (FreeMonoid A × FreeMonoid A)) :
    IsNontrivial S = ∀ p ∈ S, p.1 ≠ p.2 := (rfl)

theorem isNontrivial_iff {S : Set (FreeMonoid A × FreeMonoid A)} :
    IsNontrivial S ↔ ∀ p ∈ S, p.1 ≠ p.2 := Iff.rfl

/-- Pairs in a nontrivial PCP instance have distinct coordinates. -/
theorem IsNontrivial.ne_of_mem {S : Set (FreeMonoid A × FreeMonoid A)} (hN : IsNontrivial S)
    {p : FreeMonoid A × FreeMonoid A} (hp : p ∈ S) : p.1 ≠ p.2 := hN p hp

/-- A PCP instance `S` is **symmetric** if it is closed under swapping coordinates. -/
def IsSymmetric (S : Set (FreeMonoid A × FreeMonoid A)) : Prop := ∀ p ∈ S, (p.2, p.1) ∈ S

theorem isSymmetric_def (S : Set (FreeMonoid A × FreeMonoid A)) :
    IsSymmetric S = ∀ p ∈ S, (p.2, p.1) ∈ S := (rfl)

theorem isSymmetric_iff {S : Set (FreeMonoid A × FreeMonoid A)} :
    IsSymmetric S ↔ ∀ p ∈ S, (p.2, p.1) ∈ S := Iff.rfl

/-- Membership swap for a symmetric PCP instance. -/
theorem IsSymmetric.mem_swap {S : Set (FreeMonoid A × FreeMonoid A)} (hSym : IsSymmetric S)
    {p : FreeMonoid A × FreeMonoid A} (hp : p ∈ S) : (p.2, p.1) ∈ S := hSym p hp

/-- The set of all coordinate words appearing in pairs of `S`. -/
def coordSet (S : Set (FreeMonoid A × FreeMonoid A)) : Set (FreeMonoid A) :=
  {w | ∃ p ∈ S, w = p.1 ∨ w = p.2}

theorem coordSet_def (S : Set (FreeMonoid A × FreeMonoid A)) :
    coordSet S = {w | ∃ p ∈ S, w = p.1 ∨ w = p.2} := (rfl)

@[grind =] theorem mem_coordSet_iff {S : Set (FreeMonoid A × FreeMonoid A)}
    {w : FreeMonoid A} : w ∈ coordSet S ↔ ∃ p ∈ S, w = p.1 ∨ w = p.2 := Iff.rfl

/-- The **diagonal extension** of `S`, adjoining `(w, w)` for every `w ∈ coordSet S`. -/
def diagExt (S : Set (FreeMonoid A × FreeMonoid A)) : Set (FreeMonoid A × FreeMonoid A) :=
  S ∪ {p | p.1 = p.2 ∧ p.1 ∈ coordSet S}

theorem diagExt_def (S : Set (FreeMonoid A × FreeMonoid A)) :
    diagExt S = S ∪ {p | p.1 = p.2 ∧ p.1 ∈ coordSet S} := (rfl)

@[simp, grind =] theorem mem_diagExt_iff {S : Set (FreeMonoid A × FreeMonoid A)}
    {p : FreeMonoid A × FreeMonoid A} :
    p ∈ diagExt S ↔ p ∈ S ∨ (p.1 = p.2 ∧ p.1 ∈ coordSet S) := Iff.rfl

/-- `S` is contained in its diagonal extension `diagExt S`. -/
theorem subset_diagExt (S : Set (FreeMonoid A × FreeMonoid A)) : S ⊆ diagExt S :=
  Set.subset_union_left

/-- `S` has a **diagonally augmented solution** if `diagExt S` has a PCP solution using at least
one pair from `S`. -/
def HasDiagAugmentedSolution (S : Set (FreeMonoid A × FreeMonoid A)) : Prop :=
  ∃ w : FreeSemigroup (diagExt S), IsSolution (diagExt S) w ∧ ∃ p ∈ w.toList, p.1 ∈ S

theorem hasDiagAugmentedSolution_def (S : Set (FreeMonoid A × FreeMonoid A)) :
    HasDiagAugmentedSolution S =
      ∃ w : FreeSemigroup (diagExt S), IsSolution (diagExt S) w ∧ ∃ p ∈ w.toList, p.1 ∈ S :=
  (rfl)

theorem hasDiagAugmentedSolution_iff {S : Set (FreeMonoid A × FreeMonoid A)} :
    HasDiagAugmentedSolution S ↔
      ∃ w : FreeSemigroup (diagExt S), IsSolution (diagExt S) w ∧ ∃ p ∈ w.toList, p.1 ∈ S :=
  Iff.rfl
end Definitions

section BasicAPI
variable {A B : Type*}

/-- PCP solvability in terms of nonempty lists of pairs in `S`. -/
theorem hasSolution_iff_exists_list {S : Set (FreeMonoid A × FreeMonoid A)} :
    HasSolution S ↔
      ∃ l : List (FreeMonoid A × FreeMonoid A),
        l ≠ [] ∧ (∀ p ∈ l, p ∈ S) ∧ (l.map Prod.fst).prod = (l.map Prod.snd).prod := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w.toList.map Subtype.val, by simp [FreeSemigroup.toList_ne_nil], fun x hx ↦ ?_, ?_⟩
    · rcases List.mem_map.mp hx with ⟨p, _, rfl⟩; exact p.2
    · rw [List.map_map, List.map_map]
      rw [isSolution_def, PaperLib.FreeSemigroup.lift_eq_prod_toList_map,
        PaperLib.FreeSemigroup.lift_eq_prod_toList_map] at hw
      exact hw
  · rintro ⟨_ | ⟨hd, tl⟩, hne, hmem, hprod⟩
    · exact (hne rfl).elim
    · let w : FreeSemigroup S := ⟨⟨hd, hmem hd List.mem_cons_self⟩,
        tl.attach.map fun x ↦ ⟨x.1, hmem x.1 (List.mem_cons_of_mem hd x.2)⟩⟩
      refine ⟨w, ?_⟩
      have hlist : w.toList.map Subtype.val = hd :: tl := by
        simp only [w, FreeSemigroup.toList_def, List.map_cons, List.map_map]
        exact congrArg (hd :: ·) ((List.attach_map_val (f := id)).trans (List.map_id tl))
      rw [isSolution_def, PaperLib.FreeSemigroup.lift_eq_prod_toList_map,
        PaperLib.FreeSemigroup.lift_eq_prod_toList_map]
      have h1 : (w.toList.map fun p : S ↦ p.1.1) = (hd :: tl).map Prod.fst := by
        rw [← hlist, List.map_map]; rfl
      have h2 : (w.toList.map fun p : S ↦ p.1.2) = (hd :: tl).map Prod.snd := by
        rw [← hlist, List.map_map]; rfl
      rw [h1, h2]; exact hprod

private lemma lift_val_prod_coords {S : Set (FreeMonoid A × FreeMonoid A)} (w : FreeSemigroup S) :
    FreeSemigroup.lift (Subtype.val : S → FreeMonoid A × FreeMonoid A) w =
      (FreeSemigroup.lift (fun p : S ↦ p.1.1) w, FreeSemigroup.lift (fun p : S ↦ p.1.2) w) := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => rfl
  | ih2 _ _ _ ihy => simp [map_mul, ihy]; rfl

/-- `S` has a PCP solution iff `Subsemigroup.closure S` meets the diagonal `{p | p.1 = p.2}`. -/
theorem hasSolution_iff_closure_inter_diagonal {S : Set (FreeMonoid A × FreeMonoid A)} :
    HasSolution S ↔
      ((Subsemigroup.closure S : Set (FreeMonoid A × FreeMonoid A)) ∩ {p | p.1 = p.2}).Nonempty :=
by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨(PaperLib.Subsemigroup.liftToClosure S w).1,
      (PaperLib.Subsemigroup.liftToClosure S w).2, ?_⟩
    rw [PaperLib.Subsemigroup.val_liftToClosure, lift_val_prod_coords]; exact hw
  · rintro ⟨q, hq_cl, hq_diag⟩
    obtain ⟨w, hw⟩ := PaperLib.Subsemigroup.surjective_liftToClosure S ⟨q, hq_cl⟩
    refine ⟨w, ?_⟩
    have hval := congrArg Subtype.val hw
    rw [PaperLib.Subsemigroup.val_liftToClosure, lift_val_prod_coords] at hval
    exact (congrArg Prod.fst hval).trans (hq_diag.trans (congrArg Prod.snd hval).symm)

private lemma isSolution_map_inclusion {S T : Set (FreeMonoid A × FreeMonoid A)} (hST : S ⊆ T)
    {w : FreeSemigroup S} (hw : IsSolution S w) :
    IsSolution T (FreeSemigroup.map (Set.inclusion hST) w) := by
  rw [isSolution_def, PaperLib.FreeSemigroup.lift_eq_prod_toList_map,
    PaperLib.FreeSemigroup.lift_eq_prod_toList_map,
    PaperLib.FreeSemigroup.toList_map, List.map_map, List.map_map]
  rw [isSolution_def, PaperLib.FreeSemigroup.lift_eq_prod_toList_map,
    PaperLib.FreeSemigroup.lift_eq_prod_toList_map] at hw
  exact hw

/-- Monotonicity of PCP solvability under set inclusion. -/
theorem hasSolution_of_subset {S T : Set (FreeMonoid A × FreeMonoid A)} (hST : S ⊆ T)
    (hS : HasSolution S) : HasSolution T :=
  let ⟨w, hw⟩ := hS; ⟨FreeSemigroup.map (Set.inclusion hST) w, isSolution_map_inclusion hST hw⟩

/-- Every ordinary PCP solution for `S` yields a diagonally augmented solution for `S`. -/
theorem HasSolution.hasDiagAugmentedSolution {S : Set (FreeMonoid A × FreeMonoid A)}
    (hS : HasSolution S) : HasDiagAugmentedSolution S := by
  rcases hS with ⟨w, hw⟩
  refine ⟨FreeSemigroup.map (Set.inclusion (subset_diagExt S)) w,
    isSolution_map_inclusion (subset_diagExt S) hw,
    ⟨w.head.1, subset_diagExt S w.head.2⟩, ?_, w.head.2⟩
  rw [PaperLib.FreeSemigroup.toList_map]
  exact List.mem_map.mpr ⟨w.head, by rw [FreeSemigroup.toList_def]; exact List.mem_cons_self, rfl⟩

/-- In a symmetric PCP instance `S`, swapping every pair in a solution yields another solution. -/
theorem IsSymmetric.swap_solution {S : Set (FreeMonoid A × FreeMonoid A)} (hSym : IsSymmetric S)
    {w : FreeSemigroup S} (hw : IsSolution S w) :
    IsSolution S (FreeSemigroup.map (fun p : S ↦ (⟨(p.1.2, p.1.1), hSym.mem_swap p.2⟩ : S)) w) := by
  rw [isSolution_def, PaperLib.FreeSemigroup.lift_eq_prod_toList_map,
    PaperLib.FreeSemigroup.lift_eq_prod_toList_map,
    PaperLib.FreeSemigroup.toList_map, List.map_map, List.map_map]
  rw [isSolution_def, PaperLib.FreeSemigroup.lift_eq_prod_toList_map,
    PaperLib.FreeSemigroup.lift_eq_prod_toList_map] at hw
  exact hw.symm

@[simp, grind =] theorem coordSet_image_map (φ : FreeMonoid A →* FreeMonoid B)
    (S : Set (FreeMonoid A × FreeMonoid A)) : coordSet (Prod.map φ φ '' S) = φ '' coordSet S := by
  ext w; constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl | rfl⟩
    · exact ⟨p.1, ⟨p, hp, Or.inl rfl⟩, rfl⟩
    · exact ⟨p.2, ⟨p, hp, Or.inr rfl⟩, rfl⟩
  · rintro ⟨_, ⟨p, hp, rfl | rfl⟩, rfl⟩
    · exact ⟨(φ p.1, φ p.2), ⟨p, hp, rfl⟩, Or.inl rfl⟩
    · exact ⟨(φ p.1, φ p.2), ⟨p, hp, rfl⟩, Or.inr rfl⟩

@[simp, grind =] theorem diagExt_image_map (φ : FreeMonoid A →* FreeMonoid B)
    (S : Set (FreeMonoid A × FreeMonoid A)) :
    diagExt (Prod.map φ φ '' S) = Prod.map φ φ '' diagExt S := by
  ext ⟨u, v⟩; constructor
  · rintro (⟨p, hp, hpq⟩ | ⟨huv, hu⟩)
    · exact ⟨p, Or.inl hp, hpq⟩
    · rw [coordSet_image_map] at hu; rcases hu with ⟨w, hw, rfl⟩
      exact ⟨(w, w), Or.inr ⟨rfl, hw⟩, Prod.ext rfl huv⟩
  · rintro ⟨p, hp | ⟨hp12, hp1⟩, hpq⟩
    · exact Or.inl ⟨p, hp, hpq⟩
    · have h1 : φ p.1 = u := congrArg Prod.fst hpq
      have h2 : φ p.2 = v := congrArg Prod.snd hpq
      exact Or.inr ⟨h1.symm.trans ((congrArg φ hp12).trans h2),
        by rw [coordSet_image_map]; exact ⟨p.1, hp1, h1⟩⟩

private lemma lift_comp_map_hom {α β : Type*} (φ : FreeMonoid A →* FreeMonoid B)
    (cA : α → FreeMonoid A) (cB : β → FreeMonoid B) (f : α → β)
    (hf : ∀ a : α, cB (f a) = φ (cA a)) (w : FreeSemigroup α) :
    FreeSemigroup.lift cB (FreeSemigroup.map f w) = φ (FreeSemigroup.lift cA w) := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => simpa [FreeSemigroup.map_of, FreeSemigroup.lift_of] using hf a
  | ih2 a y _ ihy => simp [map_mul, FreeSemigroup.map_of, FreeSemigroup.lift_of, hf a, ihy]

private lemma map_lift_eq_of_hom {α β : Type*} (φ : FreeMonoid A →* FreeMonoid B)
    (cA : α → FreeMonoid A) (cB : β → FreeMonoid B) (g : β → α)
    (hg : ∀ b : β, φ (cA (g b)) = cB b) (w : FreeSemigroup β) :
    φ (FreeSemigroup.lift cA (FreeSemigroup.map g w)) = FreeSemigroup.lift cB w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 b => simpa [FreeSemigroup.map_of, FreeSemigroup.lift_of] using hg b
  | ih2 b y _ ihy => simp [map_mul, FreeSemigroup.map_of, FreeSemigroup.lift_of, hg b, ihy]

/-- PCP solvability is invariant under injective monoid homomorphisms applied coordinatewise. -/
theorem hasSolution_image_map_iff {φ : FreeMonoid A →* FreeMonoid B} (hφ : Function.Injective φ)
    (S : Set (FreeMonoid A × FreeMonoid A)) :
    HasSolution (Prod.map φ φ '' S) ↔ HasSolution S := by
  constructor
  · rintro ⟨w, hw⟩
    let g : (Prod.map φ φ '' S : Set (FreeMonoid B × FreeMonoid B)) → S :=
      fun q ↦ ⟨q.2.choose, q.2.choose_spec.1⟩
    refine ⟨FreeSemigroup.map g w, hφ ?_⟩
    rw [map_lift_eq_of_hom φ (fun p : S ↦ p.1.1)
        (fun q : (Prod.map φ φ '' S : Set _) ↦ q.1.1) g
        (fun q ↦ congrArg Prod.fst q.2.choose_spec.2) w,
      map_lift_eq_of_hom φ (fun p : S ↦ p.1.2)
        (fun q : (Prod.map φ φ '' S : Set _) ↦ q.1.2) g
        (fun q ↦ congrArg Prod.snd q.2.choose_spec.2) w]
    exact hw
  · rintro ⟨w, hw⟩
    let f : S → (Prod.map φ φ '' S : Set (FreeMonoid B × FreeMonoid B)) :=
      fun p ↦ ⟨Prod.map φ φ p.1, ⟨p.1, p.2, rfl⟩⟩
    refine ⟨FreeSemigroup.map f w, ?_⟩
    rw [isSolution_def, lift_comp_map_hom φ _ _ f (fun _ ↦ rfl),
      lift_comp_map_hom φ _ _ f (fun _ ↦ rfl), hw]

/-- Diagonally augmented PCP solvability is invariant under injective monoid homomorphisms applied
coordinatewise. -/
theorem hasDiagAugmentedSolution_image_map_iff {φ : FreeMonoid A →* FreeMonoid B}
    (hφ : Function.Injective φ) (S : Set (FreeMonoid A × FreeMonoid A)) :
    HasDiagAugmentedSolution (Prod.map φ φ '' S) ↔ HasDiagAugmentedSolution S := by
  have hprod_inj : Function.Injective (Prod.map φ φ) := hφ.prodMap hφ
  constructor
  · rintro ⟨w, hw, ⟨q, hq_mem, hq_S⟩⟩
    have hmem_img : ∀ r : diagExt (Prod.map φ φ '' S), r.1 ∈ Prod.map φ φ '' diagExt S := fun r ↦ by
      rw [← diagExt_image_map]; exact r.2
    let g : diagExt (Prod.map φ φ '' S) → diagExt S :=
      fun r ↦ ⟨(hmem_img r).choose, (hmem_img r).choose_spec.1⟩
    refine ⟨FreeSemigroup.map g w, hφ ?_,
      ⟨g q, (by rw [PaperLib.FreeSemigroup.toList_map]; exact List.mem_map_of_mem hq_mem), ?_⟩⟩
    · rw [map_lift_eq_of_hom φ (fun p : diagExt S ↦ p.1.1)
          (fun r : diagExt (Prod.map φ φ '' S) ↦ r.1.1) g
          (fun r ↦ congrArg Prod.fst (hmem_img r).choose_spec.2) w,
        map_lift_eq_of_hom φ (fun p : diagExt S ↦ p.1.2)
          (fun r : diagExt (Prod.map φ φ '' S) ↦ r.1.2) g
          (fun r ↦ congrArg Prod.snd (hmem_img r).choose_spec.2) w]
      exact hw
    · rcases hq_S with ⟨p, hpS, hpq⟩
      change (hmem_img q).choose ∈ S
      rw [hprod_inj ((hmem_img q).choose_spec.2.trans hpq.symm)]
      exact hpS
  · rintro ⟨w, hw, ⟨p, hp_mem, hp_S⟩⟩
    let f : diagExt S → diagExt (Prod.map φ φ '' S) :=
      fun r ↦ ⟨Prod.map φ φ r.1, by rw [diagExt_image_map]; exact ⟨r.1, r.2, rfl⟩⟩
    refine ⟨FreeSemigroup.map f w, ?_, ⟨f p, (by
      rw [PaperLib.FreeSemigroup.toList_map]; exact List.mem_map_of_mem hp_mem), ⟨p.1, hp_S, rfl⟩⟩⟩
    rw [isSolution_def, lift_comp_map_hom φ _ _ f (fun _ ↦ rfl),
      lift_comp_map_hom φ _ _ f (fun _ ↦ rfl), hw]

/-- Nontriviality is invariant under injective monoid homomorphisms applied coordinatewise. -/
theorem isNontrivial_image_map_iff {φ : FreeMonoid A →* FreeMonoid B} (hφ : Function.Injective φ)
    (S : Set (FreeMonoid A × FreeMonoid A)) :
    IsNontrivial (Prod.map φ φ '' S) ↔ IsNontrivial S := by
  refine ⟨fun h p hp h12 ↦ h (Prod.map φ φ p) ⟨p, hp, rfl⟩ (congrArg φ h12), ?_⟩
  rintro h _ ⟨p, hp, rfl⟩ h12; exact h p hp (hφ h12)

/-- Symmetry is invariant under injective monoid homomorphisms applied coordinatewise. -/
theorem isSymmetric_image_map_iff {φ : FreeMonoid A →* FreeMonoid B} (hφ : Function.Injective φ)
    (S : Set (FreeMonoid A × FreeMonoid A)) :
    IsSymmetric (Prod.map φ φ '' S) ↔ IsSymmetric S := by
  constructor
  · intro h p hp
    rcases h.mem_swap (⟨p, hp, rfl⟩ : Prod.map φ φ p ∈ Prod.map φ φ '' S) with ⟨q, hq, hqp⟩
    have h1 : φ q.1 = φ p.2 := congrArg Prod.fst hqp
    have h2 : φ q.2 = φ p.1 := congrArg Prod.snd hqp
    have hq_eq : q = (p.2, p.1) := Prod.ext (hφ h1) (hφ h2)
    exact hq_eq ▸ hq
  · rintro h _ ⟨p, hp, rfl⟩; exact ⟨(p.2, p.1), h.mem_swap hp, rfl⟩

/-- Positive witness: there exists a nontrivial finite PCP instance over `FreeMonoid (Fin 2)` that
admits a solution. -/
theorem exists_nontrivial_hasSolution_finTwo :
    ∃ S : Set (FreeMonoid (Fin 2) × FreeMonoid (Fin 2)), IsNontrivial S ∧ HasSolution S := by
  let a : FreeMonoid (Fin 2) := FreeMonoid.of 0
  let b : FreeMonoid (Fin 2) := FreeMonoid.of 1
  refine ⟨{(a, a * b), (b * a, a)}, ?_, ?_⟩
  · rintro p (rfl | rfl) h <;>
      have hlen := congrArg (fun w : FreeMonoid (Fin 2) ↦ w.toList.length) h <;> simp [a, b] at hlen
  · rw [hasSolution_iff_exists_list]
    refine ⟨[(a, a * b), (b * a, a)], List.cons_ne_nil _ _, fun p hp ↦ ?_, by simp [mul_assoc]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Negative witness: there exists a nonempty PCP instance over `FreeMonoid (Fin 2)` with neither
an ordinary solution nor a diagonally augmented solution. -/
theorem exists_nonempty_not_hasSolution_finTwo :
    ∃ S : Set (FreeMonoid (Fin 2) × FreeMonoid (Fin 2)),
      S.Nonempty ∧ ¬ HasSolution S ∧ ¬ HasDiagAugmentedSolution S := by
  let a : FreeMonoid (Fin 2) := FreeMonoid.of 0
  let b : FreeMonoid (Fin 2) := FreeMonoid.of 1
  let S : Set (FreeMonoid (Fin 2) × FreeMonoid (Fin 2)) := {(a, a * b), (b, b * a)}
  have hlt : ∀ p ∈ S, p.1.toList.length < p.2.toList.length := by
    rintro p (rfl | rfl) <;> simp [a, b]
  have hle_diag : ∀ p ∈ diagExt S, p.1.toList.length ≤ p.2.toList.length := by
    rintro p (hp | ⟨h12, _⟩)
    · exact le_of_lt (hlt p hp)
    · rw [h12]
  have hle_word : ∀ y : FreeSemigroup (diagExt S),
      (FreeSemigroup.lift (fun r : diagExt S ↦ r.1.1) y).toList.length ≤
        (FreeSemigroup.lift (fun r : diagExt S ↦ r.1.2) y).toList.length := fun y ↦ by
    induction y using FreeSemigroup.recOnMul with
    | ih1 r => exact hle_diag r.1 r.2
    | ih2 r _ _ ihz =>
      simp only [map_mul, FreeSemigroup.lift_of, FreeMonoid.toList_mul, List.length_append]
      exact Nat.add_le_add (hle_diag r.1 r.2) ihz
  have hstrict : ∀ w : FreeSemigroup (diagExt S), (∃ p ∈ w.toList, p.1 ∈ S) →
      (FreeSemigroup.lift (fun p : diagExt S ↦ p.1.1) w).toList.length <
        (FreeSemigroup.lift (fun p : diagExt S ↦ p.1.2) w).toList.length := fun w ↦ by
    induction w using FreeSemigroup.recOnMul with
    | ih1 p =>
      rintro ⟨q, hq, hqS⟩; rw [FreeSemigroup.toList_of, List.mem_singleton] at hq
      subst hq; exact hlt q.1 hqS
    | ih2 p y _ ihy =>
      rintro ⟨q, hq, hqS⟩
      rw [FreeSemigroup.toList_mul, FreeSemigroup.toList_of, List.singleton_append,
        List.mem_cons] at hq
      simp only [map_mul, FreeSemigroup.lift_of, FreeMonoid.toList_mul, List.length_append]
      rcases hq with rfl | hqy
      · exact Nat.add_lt_add_of_lt_of_le (hlt q.1 hqS) (hle_word y)
      · exact Nat.add_lt_add_of_le_of_lt (hle_diag p.1 p.2) (ihy ⟨q, hqy, hqS⟩)
  refine ⟨S, ⟨(a, a * b), Or.inl rfl⟩, ?_, ?_⟩
  · intro hsol; rcases hsol.hasDiagAugmentedSolution with ⟨w, hw, hwS⟩
    exact (ne_of_lt (hstrict w hwS)) (congrArg (fun u : FreeMonoid (Fin 2) ↦ u.toList.length) hw)
  · rintro ⟨w, hw, hwS⟩
    exact (ne_of_lt (hstrict w hwS)) (congrArg (fun u : FreeMonoid (Fin 2) ↦ u.toList.length) hw)
end BasicAPI
end PaperLib.Computability.PostCorrespondence

/-! ### 4. Canonical Free-Monoid and Free-Group Embeddings -/

namespace PaperLib.FreeMonoid

section GeneralLift
variable {A B : Type*}

private lemma toList_lift_eq_flatten (f : A → FreeMonoid B) (w : FreeMonoid A) :
    (FreeMonoid.lift f w).toList = (w.toList.map fun a ↦ (f a).toList).flatten := by
  rcases w with ⟨l⟩
  induction l with
  | nil => rfl
  | cons a tl ih =>
    rw [FreeMonoid.ofList_cons, map_mul, FreeMonoid.lift_eval_of, FreeMonoid.toList_mul, ih]
    rfl

/-- If `f : A → FreeMonoid B` is primitive recursive, then so is `FreeMonoid.lift f`. -/
theorem primrec_lift [Primcodable A] [Primcodable B] {f : A → FreeMonoid B} (hf : Primrec f) :
    Primrec (FreeMonoid.lift f) :=
  (FreeMonoid.primrec_ofList.comp (Primrec.list_flatten.comp
    (Primrec.list_map FreeMonoid.primrec_toList
      (FreeMonoid.primrec_toList.comp (hf.comp Primrec.snd)).to₂))).of_eq
    fun w ↦ by rw [← toList_lift_eq_flatten, FreeMonoid.ofList_toList]

/-- Any injective code `c : A → FreeMonoid B` of constant positive length `L` induces an injective
monoid homomorphism `FreeMonoid.lift c : FreeMonoid A →* FreeMonoid B`. -/
theorem lift_injective_of_fixed_length {c : A → FreeMonoid B} {L : ℕ} (hL : 0 < L)
    (hlen : ∀ a : A, (c a).toList.length = L) (hc : Function.Injective c) :
    Function.Injective (FreeMonoid.lift c) := by
  have hflat : ∀ l₁ l₂ : List A,
      (l₁.map fun a ↦ (c a).toList).flatten = (l₂.map fun a ↦ (c a).toList).flatten → l₁ = l₂ := by
    intro l₁; induction l₁ with
    | nil =>
      intro l₂ h; cases l₂ with
      | nil => rfl
      | cons b _ => have := congrArg List.length h; simp [hlen b] at this; omega
    | cons a t₁ ih =>
      intro l₂ h; cases l₂ with
      | nil => have := congrArg List.length h; simp [hlen a] at this; omega
      | cons b t₂ =>
        simp only [List.map_cons, List.flatten_cons] at h
        have hpref := List.append_inj h ((hlen a).trans (hlen b).symm)
        rw [hc (FreeMonoid.ext hpref.1), ih t₂ hpref.2]
  exact fun u v huv ↦ FreeMonoid.ext <| hflat u.toList v.toList <| by
    simpa [toList_lift_eq_flatten] using congrArg FreeMonoid.toList huv
end GeneralLift

section BinaryEncoding

/-- Exact `len`-bit binary word of `n : ℕ` in `FreeMonoid (Fin 2)` (LSB-first). -/
def bitStringOfNat : ℕ → ℕ → FreeMonoid (Fin 2)
  | 0, _ => 1
  | len + 1, n => FreeMonoid.of ⟨n % 2, Nat.mod_lt n (by decide)⟩ * bitStringOfNat len (n / 2)

@[simp, grind =] theorem bitStringOfNat_zero (n : ℕ) : bitStringOfNat 0 n = 1 := (rfl)

@[simp, grind =] theorem bitStringOfNat_succ (len n : ℕ) :
    bitStringOfNat (len + 1) n =
      FreeMonoid.of ⟨n % 2, Nat.mod_lt n (by decide)⟩ * bitStringOfNat len (n / 2) := (rfl)

/-- `bitStringOfNat len n` always has exact length `len`. -/
@[simp, grind =] theorem length_toList_bitStringOfNat (len n : ℕ) :
    (bitStringOfNat len n).toList.length = len := by
  induction len generalizing n with | zero => rfl | succ _ ih => simp [bitStringOfNat_succ, ih]

/-- `bitStringOfNat len` is injective on `{n : ℕ | n < 2 ^ len}`. -/
theorem bitStringOfNat_injOn {len m n : ℕ} (hm : m < 2 ^ len) (hn : n < 2 ^ len)
    (h : bitStringOfNat len m = bitStringOfNat len n) : m = n := by
  induction len generalizing m n with
  | zero => simp only [pow_zero] at hm hn; omega
  | succ len ih =>
    have hl := congrArg FreeMonoid.toList h
    simp only [bitStringOfNat_succ, FreeMonoid.toList_of_mul, List.cons.injEq,
      Fin.mk.injEq] at hl
    have hdiv : m / 2 = n / 2 :=
      ih (by rw [pow_succ] at hm; omega) (by rw [pow_succ] at hn; omega) (FreeMonoid.ext hl.2)
    omega

/-- `PaperLib.FreeMonoid.bitStringOfNat` is primitive recursive in both arguments. -/
theorem primrec₂_bitStringOfNat : Primrec₂ bitStringOfNat := by
  have hbit : Primrec₂ fun (p : ℕ × ℕ) (i : ℕ) ↦
      if (p.2 / 2 ^ i) % 2 = 0 then (0 : Fin 2) else (1 : Fin 2) :=
    Primrec₂.mk <| Primrec.ite (Primrec.eq.comp
      (Primrec.nat_mod.comp (Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.nat_pow.comp (Primrec.const 2) Primrec.snd)) (Primrec.const 2)) (Primrec.const 0))
      (Primrec.const (0 : Fin 2)) (Primrec.const (1 : Fin 2))
  refine Primrec₂.mk <| (FreeMonoid.primrec_ofList.comp
    (Primrec.list_map (Primrec.list_range.comp Primrec.fst) hbit)).of_eq fun ⟨len, n⟩ ↦ ?_
  induction len generalizing n with
  | zero => rfl
  | succ len ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, FreeMonoid.ofList_cons,
      bitStringOfNat_succ]
    congr 1
    · simp only [pow_zero, Nat.div_one]
      have hlt : n % 2 < 2 := Nat.mod_lt n (by decide)
      split_ifs with h0
      · exact congrArg FreeMonoid.of (Fin.ext h0.symm)
      · exact congrArg FreeMonoid.of (Fin.ext (show 1 = n % 2 by omega))
    · rw [← ih (n / 2)]; congr 1; apply List.map_congr_left; intro i _
      simp only [Function.comp_apply, pow_succ', Nat.div_div_eq_div_mul]

/-- Uniform-length binary code on a finite alphabet `A` of length
`max (Nat.clog 2 (Fintype.card A)) 1`. -/
def fixedLengthBinaryCode {A : Type*} [Fintype A] (e : A ≃ Fin (Fintype.card A)) (a : A) :
    FreeMonoid (Fin 2) :=
  bitStringOfNat (max (Nat.clog 2 (Fintype.card A)) 1) (e a).1

theorem fixedLengthBinaryCode_def {A : Type*} [Fintype A] (e : A ≃ Fin (Fintype.card A)) (a : A) :
    fixedLengthBinaryCode e a = bitStringOfNat (max (Nat.clog 2 (Fintype.card A)) 1) (e a).1 :=
  (rfl)

@[simp, grind =] theorem length_fixedLengthBinaryCode {A : Type*} [Fintype A]
    (e : A ≃ Fin (Fintype.card A)) (a : A) :
    (fixedLengthBinaryCode e a).toList.length = max (Nat.clog 2 (Fintype.card A)) 1 :=
  length_toList_bitStringOfNat _ _

/-- `PaperLib.FreeMonoid.fixedLengthBinaryCode e` is injective on `A`. -/
theorem fixedLengthBinaryCode_injective {A : Type*} [Fintype A] (e : A ≃ Fin (Fintype.card A)) :
    Function.Injective (fixedLengthBinaryCode e) := fun a b hab ↦ by
  have hle : Fintype.card A ≤ 2 ^ max (Nat.clog 2 (Fintype.card A)) 1 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (le_max_left _ _)
  exact e.injective (Fin.ext (bitStringOfNat_injOn ((e a).2.trans_le hle)
    ((e b).2.trans_le hle) hab))

/-- Monoid homomorphism `FreeMonoid A →* FreeMonoid (Fin 2)` induced by
`PaperLib.FreeMonoid.fixedLengthBinaryCode e`. -/
def fixedLengthBinaryHom {A : Type*} [Fintype A] (e : A ≃ Fin (Fintype.card A)) :
    FreeMonoid A →* FreeMonoid (Fin 2) := FreeMonoid.lift (fixedLengthBinaryCode e)

theorem fixedLengthBinaryHom_def {A : Type*} [Fintype A] (e : A ≃ Fin (Fintype.card A)) :
    fixedLengthBinaryHom e = FreeMonoid.lift (fixedLengthBinaryCode e) := (rfl)

@[simp, grind =] theorem fixedLengthBinaryHom_of {A : Type*} [Fintype A]
    (e : A ≃ Fin (Fintype.card A)) (a : A) :
    fixedLengthBinaryHom e (FreeMonoid.of a) = fixedLengthBinaryCode e a := (rfl)

/-- `PaperLib.FreeMonoid.fixedLengthBinaryHom e` is injective. -/
theorem fixedLengthBinaryHom_injective {A : Type*} [Fintype A] (e : A ≃ Fin (Fintype.card A)) :
    Function.Injective (fixedLengthBinaryHom e) :=
  lift_injective_of_fixed_length (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
    (length_fixedLengthBinaryCode e) (fixedLengthBinaryCode_injective e)

/-- `PaperLib.FreeMonoid.fixedLengthBinaryHom e` is primitive recursive whenever
`[Primcodable A]`. -/
theorem primrec_fixedLengthBinaryHom {A : Type*} [Fintype A] [Primcodable A]
    (e : A ≃ Fin (Fintype.card A)) : Primrec (fixedLengthBinaryHom e) :=
  primrec_lift (Primrec.dom_finite (fixedLengthBinaryCode e))

/-- Monoid homomorphism `FreeMonoid (Fin 2) →* FreeMonoid A` sending `0 ↦ of a₀` and `1 ↦ of a₁`.
-/
def finTwoToAlphaHom {A : Type*} (a₀ a₁ : A) : FreeMonoid (Fin 2) →* FreeMonoid A :=
  FreeMonoid.lift fun i : Fin 2 ↦ if i = 0 then FreeMonoid.of a₀ else FreeMonoid.of a₁

theorem finTwoToAlphaHom_def {A : Type*} (a₀ a₁ : A) :
    finTwoToAlphaHom a₀ a₁ =
      FreeMonoid.lift (fun i : Fin 2 ↦ if i = 0 then FreeMonoid.of a₀ else FreeMonoid.of a₁) :=
  (rfl)

@[simp, grind =] theorem finTwoToAlphaHom_of_zero {A : Type*} (a₀ a₁ : A) :
    finTwoToAlphaHom a₀ a₁ (FreeMonoid.of 0) = FreeMonoid.of a₀ := (rfl)

@[simp, grind =] theorem finTwoToAlphaHom_of_one {A : Type*} (a₀ a₁ : A) :
    finTwoToAlphaHom a₀ a₁ (FreeMonoid.of 1) = FreeMonoid.of a₁ := (rfl)

/-- `PaperLib.FreeMonoid.finTwoToAlphaHom a₀ a₁` is injective whenever `a₀ ≠ a₁`. -/
theorem finTwoToAlphaHom_injective {A : Type*} {a₀ a₁ : A} (h : a₀ ≠ a₁) :
    Function.Injective (finTwoToAlphaHom a₀ a₁) := by
  refine lift_injective_of_fixed_length (L := 1) Nat.zero_lt_one (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j
    · rfl
    · exact (h (FreeMonoid.of_injective hij)).elim
    · exact (h (FreeMonoid.of_injective hij).symm).elim
    · rfl

/-- `PaperLib.FreeMonoid.finTwoToAlphaHom a₀ a₁` is primitive recursive whenever
`[Primcodable A]`. -/
theorem primrec_finTwoToAlphaHom {A : Type*} [Primcodable A] (a₀ a₁ : A) :
    Primrec (finTwoToAlphaHom a₀ a₁) := primrec_lift (Primrec.dom_finite _)

/-- Two-bit binary code on `Fin 4` sending `0 ↦ 00`, `1 ↦ 01`, `2 ↦ 10`, `3 ↦ 11`. -/
def finFourToFinTwoCode (i : Fin 4) : FreeMonoid (Fin 2) :=
  match i.1 with
  | 0 => FreeMonoid.of 0 * FreeMonoid.of 0
  | 1 => FreeMonoid.of 0 * FreeMonoid.of 1
  | 2 => FreeMonoid.of 1 * FreeMonoid.of 0
  | _ => FreeMonoid.of 1 * FreeMonoid.of 1

theorem finFourToFinTwoCode_def (i : Fin 4) :
    finFourToFinTwoCode i =
      (match i.1 with
        | 0 => FreeMonoid.of 0 * FreeMonoid.of 0
        | 1 => FreeMonoid.of 0 * FreeMonoid.of 1
        | 2 => FreeMonoid.of 1 * FreeMonoid.of 0
        | _ => FreeMonoid.of 1 * FreeMonoid.of 1) := (rfl)

/-- Canonical monoid embedding `FreeMonoid (Fin 4) →* FreeMonoid (Fin 2)` sending
`0 ↦ 00`, `1 ↦ 01`, `2 ↦ 10`, `3 ↦ 11`. -/
def finFourToFinTwoHom : FreeMonoid (Fin 4) →* FreeMonoid (Fin 2) :=
  FreeMonoid.lift finFourToFinTwoCode

theorem finFourToFinTwoHom_def : finFourToFinTwoHom = FreeMonoid.lift finFourToFinTwoCode := (rfl)

@[simp, grind =] theorem finFourToFinTwoHom_of_zero :
    finFourToFinTwoHom (FreeMonoid.of 0) = FreeMonoid.of 0 * FreeMonoid.of 0 := (rfl)

@[simp, grind =] theorem finFourToFinTwoHom_of_one :
    finFourToFinTwoHom (FreeMonoid.of 1) = FreeMonoid.of 0 * FreeMonoid.of 1 := (rfl)

@[simp, grind =] theorem finFourToFinTwoHom_of_two :
    finFourToFinTwoHom (FreeMonoid.of 2) = FreeMonoid.of 1 * FreeMonoid.of 0 := (rfl)

@[simp, grind =] theorem finFourToFinTwoHom_of_three :
    finFourToFinTwoHom (FreeMonoid.of 3) = FreeMonoid.of 1 * FreeMonoid.of 1 := (rfl)

/-- `PaperLib.FreeMonoid.finFourToFinTwoHom` is injective. -/
theorem finFourToFinTwoHom_injective : Function.Injective finFourToFinTwoHom := by
  refine lift_injective_of_fixed_length (L := 2) (by decide) (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;>
      first | rfl | (have h := congrArg FreeMonoid.toList hij; simp [finFourToFinTwoCode] at h)

/-- `PaperLib.FreeMonoid.finFourToFinTwoHom` is primitive recursive. -/
theorem primrec_finFourToFinTwoHom : Primrec finFourToFinTwoHom :=
  primrec_lift (Primrec.dom_finite finFourToFinTwoCode)
end BinaryEncoding

section ToFreeGroup

/-- Canonical monoid embedding `FreeMonoid A →* FreeGroup A`. -/
def toFreeGroupHom (A : Type*) : FreeMonoid A →* FreeGroup A := FreeMonoid.lift FreeGroup.of

theorem toFreeGroupHom_def (A : Type*) :
    toFreeGroupHom A = FreeMonoid.lift (FreeGroup.of : A → FreeGroup A) := (rfl)

@[simp, grind =] theorem toFreeGroupHom_of {A : Type*} (a : A) :
    toFreeGroupHom A (FreeMonoid.of a) = FreeGroup.of a := (rfl)

/-- Explicit signed-word representation of `PaperLib.FreeMonoid.toFreeGroupHom`. -/
theorem toFreeGroupHom_eq_mk {A : Type*} (w : FreeMonoid A) :
    toFreeGroupHom A w = FreeGroup.mk (w.toList.map fun a ↦ (a, true)) := by
  rcases w with ⟨l⟩
  induction l with
  | nil => rfl
  | cons a tl ih =>
    rw [FreeMonoid.ofList_cons, map_mul, toFreeGroupHom_of, ih, FreeMonoid.toList_of_mul,
      FreeMonoid.toList_ofList, List.map_cons]
    rfl

private lemma isReduced_map_true {A : Type*} (l : List A) :
    FreeGroup.IsReduced (l.map fun a ↦ (a, true)) := by
  induction l with
  | nil => simp [FreeGroup.IsReduced]
  | cons a tl ih =>
    cases tl with
    | nil => simp [FreeGroup.IsReduced]
    | cons _ _ =>
      simp only [List.map_cons, FreeGroup.IsReduced] at ih ⊢
      exact List.IsChain.cons_cons (fun _ ↦ rfl) ih

/-- `PaperLib.FreeMonoid.toFreeGroupHom A : FreeMonoid A →* FreeGroup A` is injective for every
type `A`. -/
theorem toFreeGroupHom_injective (A : Type*) : Function.Injective (toFreeGroupHom A) := by
  classical
  intro u v huv
  rw [toFreeGroupHom_eq_mk, toFreeGroupHom_eq_mk] at huv
  have hred := congrArg FreeGroup.toWord huv
  rw [FreeGroup.toWord_mk, FreeGroup.toWord_mk,
    FreeGroup.isReduced_iff_reduce_eq.mp (isReduced_map_true u.toList),
    FreeGroup.isReduced_iff_reduce_eq.mp (isReduced_map_true v.toList)] at hred
  exact FreeMonoid.ext <| List.map_injective_iff.mpr (fun _ _ h ↦ (Prod.mk.inj h).1) hred

/-- `PaperLib.FreeMonoid.toFreeGroupHom A` is primitive recursive whenever `[Primcodable A]`. -/
theorem primrec_toFreeGroupHom (A : Type*) [Primcodable A] : Primrec (toFreeGroupHom A) :=
  (FreeGroup.primrec_mk.comp
    (Primrec.list_map FreeMonoid.primrec_toList
      (Primrec.snd.pair (Primrec.const true)).to₂)).of_eq
    fun w ↦ (toFreeGroupHom_eq_mk w).symm
end ToFreeGroup
end PaperLib.FreeMonoid
