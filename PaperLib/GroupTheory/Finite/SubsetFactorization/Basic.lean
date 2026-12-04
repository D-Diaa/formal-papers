module

public import PaperLib.GroupTheory.Factorization.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Data.List.OfFn

/-!
# Subset Factorizations of Groups: Core Predicates, Factor Algebra, and Coset Criteria

This module develops the foundational theory of multifold subset factorizations of groups without
unnecessary finiteness hypotheses, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Core predicates (`PaperLib.Group.listFactorProd`, `PaperLib.Set.IsSubsetFactorizationOn`,
   `PaperLib.Group.IsListFactorization`, `PaperLib.Group.HasShapeFactorization`,
   `PaperLib.Group.IsKFactorizable`, `PaperLib.Group.IsMultifoldFactorizable`)**: API
   characterizations (`_def`, `@[simp, grind =] _iff` / `@[grind =] _iff`), exact correspondence
   with `Subgroup.IsComplement` and `Subgroup.IsFactorization`, and basic splitting equivalences
   (`PaperLib.Group.appendFactorEquiv`, `PaperLib.Group.consFactorEquiv`).
2. **Multiplicative-equivalence invariance**: transport of all subset-factorization predicates along
   `e : G ≃* H`.
3. **Factor algebra, reversal, and coset injectivity criteria**: factor refinement
   (`refine_factor`), block coalescing (`coalesce`, `coalesce_pair`), telescoping normalization
   (`PaperLib.Set.IsSubsetFactorizationOn.exists_subset_one_mem`), subgroup-subset equivalence
   (`PaperLib.Group.subgroup_hasShapeFactorization_iff_isSubsetFactorizationOn`), inversion reversal
   (`reverse_inv`, `reverse`), and left- and right-coset injectivity criteria for prepending or
   appending a finite-index subgroup.

## Main definitions

- `PaperLib.Group.listFactorProd`, `PaperLib.Set.IsSubsetFactorizationOn`,
  `PaperLib.Group.IsListFactorization`, `PaperLib.Group.HasShapeFactorization`,
  `PaperLib.Group.IsKFactorizable`, `PaperLib.Group.IsMultifoldFactorizable`.
- `PaperLib.Group.appendFactorEquiv`, `PaperLib.Group.consFactorEquiv`,
  `PaperLib.Group.singletonFactorEquiv`.

## Main results

- `PaperLib.Group.isListFactorization_pair_iff`,
  `PaperLib.Group.isListFactorization_pair_subgroup_iff`,
  `PaperLib.Group.isListFactorization_pair_subgroup_iff_isFactorization_and_disjoint`.
- `PaperLib.MulEquiv.isSubsetFactorizationOn_iff`, `PaperLib.MulEquiv.isListFactorization_iff`,
  `PaperLib.MulEquiv.hasShapeFactorization_iff`, `PaperLib.MulEquiv.isKFactorizable_iff`,
  `PaperLib.MulEquiv.isMultifoldFactorizable_iff`.
- `PaperLib.Set.IsSubsetFactorizationOn.refine_factor`,
  `PaperLib.Group.IsListFactorization.refine_factor`,
  `PaperLib.Group.HasShapeFactorization.refine_factor`,
  `PaperLib.Group.IsListFactorization.coalesce`,
  `PaperLib.Group.HasShapeFactorization.coalesce`,
  `PaperLib.Group.HasShapeFactorization.coalesce_pair`,
  `PaperLib.Set.IsSubsetFactorizationOn.exists_subset_one_mem`,
  `PaperLib.Group.subgroup_hasShapeFactorization_iff_isSubsetFactorizationOn`,
  `PaperLib.Group.isListFactorization_append_subgroup_of_injective_quotient`,
  `PaperLib.Group.isListFactorization_cons_subgroup_of_injective_quotient`,
  `PaperLib.Group.IsListFactorization.reverse_inv`,
  `PaperLib.Group.HasShapeFactorization.reverse`,
  `PaperLib.Group.hasShapeFactorization_reverse_iff`.

## References

- S. Szabó and A. D. Sands, *Factoring Groups into Subsets*, Chapman and Hall/CRC, 2009,
  `doi:10.1201/9781420090475`.
- D. J. S. Robinson, *A Course in the Theory of Groups*, Springer, 1982,
  `doi:10.1007/978-1-4684-0128-8`.
-/

public section

open scoped Pointwise

namespace PaperLib

/-! ### 1. Core Definitions and Basic API -/

namespace Group

section Definitions

/-- Pointwise ordered product of a choice tuple across a list `L` of subsets of `G`. -/
@[expose]
def listFactorProd {G : Type*} [Group G] (L : List (Set G)) (f : (i : Fin L.length) → L[i]) : G :=
  (List.ofFn (fun i ↦ (f i : G))).prod

/-- Definitional unfolding of `PaperLib.Group.listFactorProd`. -/
theorem listFactorProd_def {G : Type*} [Group G] (L : List (Set G))
    (f : (i : Fin L.length) → L[i]) :
    listFactorProd L f = (List.ofFn (fun i ↦ (f i : G))).prod := rfl

@[simp, grind =]
theorem listFactorProd_nil {G : Type*} [Group G]
    (f : (i : Fin ([] : List (Set G)).length) → ([][i] : Set G)) :
    listFactorProd [] f = 1 := by
  rw [listFactorProd_def, List.ofFn_zero, List.prod_nil]

@[simp, grind =]
theorem listFactorProd_cons {G : Type*} [Group G] (A : Set G) (L : List (Set G))
    (f : (i : Fin (A :: L).length) → (A :: L)[i]) :
    listFactorProd (A :: L) f = (f 0 : G) * listFactorProd L (fun i ↦ f i.succ) := by
  rw [listFactorProd_def, listFactorProd_def, List.ofFn_succ, List.prod_cons]

theorem listFactorProd_singleton {G : Type*} [Group G] (A : Set G)
    (f : (i : Fin [A].length) → [A][i]) : listFactorProd [A] f = (f 0 : G) := by simp

theorem listFactorProd_pair {G : Type*} [Group G] (A B : Set G)
    (f : (i : Fin [A, B].length) → [A, B][i]) :
    listFactorProd [A, B] f = (f 0 : G) * (f 1 : G) := by simp

/-- Range of `PaperLib.Group.listFactorProd L` equals the pointwise list product `L.prod`. -/
@[simp, grind =]
theorem range_listFactorProd {G : Type*} [Group G] (L : List (Set G)) :
    _root_.Set.range (listFactorProd L) = L.prod := by
  ext g; simp only [_root_.Set.mem_range, listFactorProd_def]
  have hof : (List.ofFn (fun i : Fin L.length ↦ L[i.1])).prod = L.prod := by rw [List.ofFn_getElem]
  rw [← hof, _root_.Set.mem_prod_list_ofFn]
  rfl

/-- A list `L` of subsets of `G` forms a subset factorization of `G` if `listFactorProd L` is
bijective onto `G`. -/
@[expose]
def IsListFactorization (G : Type*) [Group G] (L : List (Set G)) : Prop :=
  Function.Bijective (listFactorProd L)

/-- Definitional unfolding of `PaperLib.Group.IsListFactorization`. -/
theorem isListFactorization_def {G : Type*} [Group G] (L : List (Set G)) :
    IsListFactorization G L = Function.Bijective (listFactorProd L) := rfl

/-- Characterization of `PaperLib.Group.IsListFactorization` by bijectivity of
`listFactorProd`. -/
@[simp, grind =]
theorem isListFactorization_iff {G : Type*} [Group G] {L : List (Set G)} :
    IsListFactorization G L ↔ Function.Bijective (listFactorProd L) := Iff.rfl

/-- Unique-factorization characterization of `PaperLib.Group.IsListFactorization`. -/
theorem isListFactorization_iff_existsUnique {G : Type*} [Group G] {L : List (Set G)} :
    IsListFactorization G L ↔ ∀ g : G, ∃! f, listFactorProd L f = g :=
  Function.bijective_iff_existsUnique _

/-- A group `G` admits a subset factorization of shape `m : List ℕ` if there exists a subset
factorization `L` of `G` whose factors are finite with cardinalities given entrywise by `m`. -/
@[expose]
def HasShapeFactorization (G : Type*) [Group G] (m : List ℕ) : Prop :=
  ∃ L : List (Set G),
    IsListFactorization G L ∧ List.Forall₂ (fun A k ↦ A.Finite ∧ A.ncard = k) L m

/-- Definitional unfolding of `PaperLib.Group.HasShapeFactorization`. -/
theorem hasShapeFactorization_def {G : Type*} [Group G] (m : List ℕ) :
    HasShapeFactorization G m =
      ∃ L : List (Set G),
        IsListFactorization G L ∧ List.Forall₂ (fun A k ↦ A.Finite ∧ A.ncard = k) L m := rfl

/-- Equivalence characterization of `PaperLib.Group.HasShapeFactorization`. -/
@[grind =]
theorem hasShapeFactorization_iff {G : Type*} [Group G] {m : List ℕ} :
    HasShapeFactorization G m ↔
      ∃ L : List (Set G),
        IsListFactorization G L ∧ List.Forall₂ (fun A k ↦ A.Finite ∧ A.ncard = k) L m := Iff.rfl

/-- A finite group `G` is `k`-factorizable if every length-`k` list `m` of integers `> 1` with
product `Nat.card G` is realized by a subset factorization of `G`. -/
@[expose]
def IsKFactorizable (G : Type*) [Group G] [Finite G] (k : ℕ) : Prop :=
  let _ := ‹Finite G›
  ∀ m : List ℕ, m.length = k → (∀ x ∈ m, 1 < x) → m.prod = Nat.card G → HasShapeFactorization G m

/-- Definitional unfolding of `PaperLib.Group.IsKFactorizable`. -/
theorem isKFactorizable_def {G : Type*} [Group G] [Finite G] (k : ℕ) :
    IsKFactorizable G k =
      (∀ m : List ℕ, m.length = k → (∀ x ∈ m, 1 < x) → m.prod = Nat.card G →
        HasShapeFactorization G m) := rfl

/-- Equivalence characterization of `PaperLib.Group.IsKFactorizable`. -/
@[grind =]
theorem isKFactorizable_iff {G : Type*} [Group G] [Finite G] {k : ℕ} :
    IsKFactorizable G k ↔
      ∀ m : List ℕ, m.length = k → (∀ x ∈ m, 1 < x) → m.prod = Nat.card G →
        HasShapeFactorization G m := Iff.rfl

/-- A finite group `G` is multifold-factorizable if it is `k`-factorizable for all `k ≥ 2`. -/
@[expose]
def IsMultifoldFactorizable (G : Type*) [Group G] [Finite G] : Prop :=
  ∀ k : ℕ, 2 ≤ k → IsKFactorizable G k

/-- Definitional unfolding of `PaperLib.Group.IsMultifoldFactorizable`. -/
theorem isMultifoldFactorizable_def {G : Type*} [Group G] [Finite G] :
    IsMultifoldFactorizable G = (∀ k : ℕ, 2 ≤ k → IsKFactorizable G k) := rfl

/-- Equivalence characterization of `PaperLib.Group.IsMultifoldFactorizable`. -/
@[grind =]
theorem isMultifoldFactorizable_iff {G : Type*} [Group G] [Finite G] :
    IsMultifoldFactorizable G ↔ ∀ k : ℕ, 2 ≤ k → IsKFactorizable G k := Iff.rfl

end Definitions

end Group

namespace Set

section FactorizationOn

variable {G : Type*} [Group G]

/-- A list `L` of subsets of `G` forms a subset factorization on `S : Set G` if
`PaperLib.Group.listFactorProd L` maps `_root_.Set.univ` bijectively onto `S`. -/
@[expose]
def IsSubsetFactorizationOn (S : Set G) (L : List (Set G)) : Prop :=
  _root_.Set.BijOn (Group.listFactorProd L) _root_.Set.univ S

/-- Definitional unfolding of `PaperLib.Set.IsSubsetFactorizationOn`. -/
theorem isSubsetFactorizationOn_def (S : Set G) (L : List (Set G)) :
    IsSubsetFactorizationOn S L = _root_.Set.BijOn (Group.listFactorProd L) _root_.Set.univ S :=
  rfl

/-- Equivalence characterization of `PaperLib.Set.IsSubsetFactorizationOn`. -/
@[simp, grind =]
theorem isSubsetFactorizationOn_iff {S : Set G} {L : List (Set G)} :
    IsSubsetFactorizationOn S L ↔ _root_.Set.BijOn (Group.listFactorProd L) _root_.Set.univ S :=
  Iff.rfl

/-- A subset factorization on `_root_.Set.univ` is equivalent to a global subset factorization of
`G`. -/
theorem isSubsetFactorizationOn_univ_iff {L : List (Set G)} :
    IsSubsetFactorizationOn (_root_.Set.univ : Set G) L ↔ Group.IsListFactorization G L :=
  _root_.Set.bijOn_univ

/-- A list `L` factorizes `S` on the nose if `listFactorProd L` is injective and its range equals
`S`. -/
theorem isSubsetFactorizationOn_iff_injective_and_range {S : Set G} {L : List (Set G)} :
    IsSubsetFactorizationOn S L ↔
      Function.Injective (Group.listFactorProd L) ∧
        _root_.Set.range (Group.listFactorProd L) = S := by
  rw [isSubsetFactorizationOn_iff, _root_.Set.BijOn, _root_.Set.mapsTo_univ_iff,
    _root_.Set.injOn_univ, _root_.Set.SurjOn]
  refine ⟨fun ⟨hm, hi, hs⟩ ↦
      ⟨hi, _root_.Set.Subset.antisymm (_root_.Set.range_subset_iff.mpr hm) ?_⟩,
    fun ⟨hi, hr⟩ ↦
      ⟨fun f ↦ hr ▸ _root_.Set.mem_range_self f, hi, by simp [_root_.Set.image_univ, hr]⟩⟩
  simpa [_root_.Set.image_univ] using hs

/-- Alternative pointwise-product characterization of `PaperLib.Set.IsSubsetFactorizationOn`. -/
theorem isSubsetFactorizationOn_iff_injective_and_prod_eq {S : Set G} {L : List (Set G)} :
    IsSubsetFactorizationOn S L ↔ Function.Injective (Group.listFactorProd L) ∧ L.prod = S := by
  rw [isSubsetFactorizationOn_iff_injective_and_range, Group.range_listFactorProd]

/-- If `S.IsSubsetFactorizationOn L`, then `L.prod = S`. -/
theorem IsSubsetFactorizationOn.listProd_eq {S : Set G} {L : List (Set G)}
    (h : IsSubsetFactorizationOn S L) : L.prod = S :=
  (isSubsetFactorizationOn_iff_injective_and_prod_eq.mp h).2

/-- If `S.IsSubsetFactorizationOn L`, then `PaperLib.Group.listFactorProd L` is injective. -/
theorem IsSubsetFactorizationOn.injective {S : Set G} {L : List (Set G)}
    (h : IsSubsetFactorizationOn S L) : Function.Injective (Group.listFactorProd L) :=
  (isSubsetFactorizationOn_iff_injective_and_prod_eq.mp h).1

/-- Every factor in a subset factorization of a nonempty set `S` is nonempty. -/
theorem IsSubsetFactorizationOn.nonempty_of_mem {S : Set G} {L : List (Set G)}
    (h : IsSubsetFactorizationOn S L) (hS : S.Nonempty) {A : Set G} (hA : A ∈ L) :
    A.Nonempty := by
  obtain ⟨s, hs⟩ := hS; obtain ⟨f, -, _⟩ := h.surjOn hs
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hA
  exact ⟨(f ⟨i, hi⟩ : G), (f ⟨i, hi⟩).2⟩

end FactorizationOn

end Set

namespace Group

section BasicAPI

variable {G : Type*} [Group G]

/-- Canonical equivalence identifying choice tuples on `[A]` with `A`. -/
@[expose]
def singletonFactorEquiv (A : Set G) : ((i : Fin [A].length) → [A][i]) ≃ A where
  toFun f := f 0
  invFun a _ := ⟨a.1, by simp [a.2]⟩
  left_inv f := funext fun i ↦ by fin_cases i; rfl
  right_inv _ := rfl

/-- Evaluation of `PaperLib.Group.listFactorProd` on `(singletonFactorEquiv A).symm a`. -/
theorem listFactorProd_singletonFactorEquiv_symm (A : Set G) (a : A) :
    listFactorProd [A] ((singletonFactorEquiv A).symm a) = (a : G) := by
  rw [listFactorProd_singleton]; rfl

/-- Canonical equivalence identifying choice tuples on `A :: L` with
`A × ((i : Fin L.length) → L[i])`. -/
@[expose]
def consFactorEquiv (A : Set G) (L : List (Set G)) :
    ((i : Fin (A :: L).length) → (A :: L)[i]) ≃ A × ((i : Fin L.length) → L[i]) where
  toFun f := (f 0, fun i ↦ f i.succ)
  invFun p i := Fin.cases p.1 p.2 i
  left_inv _ := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
  right_inv _ := rfl

/-- Evaluation of `PaperLib.Group.listFactorProd` on `(consFactorEquiv A L).symm p`. -/
theorem listFactorProd_consFactorEquiv_symm (A : Set G) (L : List (Set G))
    (p : A × ((i : Fin L.length) → L[i])) :
    listFactorProd (A :: L) ((consFactorEquiv A L).symm p) = (p.1 : G) * listFactorProd L p.2 := by
  rw [listFactorProd_cons]; rfl

private lemma listFactorProd_append_aux (L₁ L₂ : List (Set G))
    (f : (i : Fin (L₁ ++ L₂).length) → (L₁ ++ L₂)[i]) :
    listFactorProd (L₁ ++ L₂) f =
      listFactorProd L₁ (fun i ↦ ⟨(f ⟨i.1, by rw [List.length_append]; omega⟩ : G), by
        have hm := (f ⟨i.1, by rw [List.length_append]; omega⟩).2
        change _ ∈ (L₁ ++ L₂)[i.1] at hm
        rwa [List.getElem_append_left i.2] at hm⟩) *
      listFactorProd L₂ (fun j ↦ ⟨(f ⟨L₁.length + j.1, by rw [List.length_append]; omega⟩ : G), by
        have hm := (f ⟨L₁.length + j.1, by rw [List.length_append]; omega⟩).2
        change _ ∈ (L₁ ++ L₂)[L₁.length + j.1] at hm
        rw [List.getElem_append_right (Nat.le_add_right _ _)] at hm
        convert hm using 2; simp⟩) := by
  induction L₁ with
  | nil =>
    simp only [List.nil_append, List.length_nil, listFactorProd_nil, one_mul]
    congr 1; funext j
    exact Subtype.ext (congrArg (fun k : Fin L₂.length ↦ (f k : G)) (Fin.ext (by simp)))
  | cons A L₁ ih =>
    simp only [List.cons_append, List.length_cons, listFactorProd_cons, mul_assoc]
    rw [ih (fun i ↦ f i.succ)]
    congr 1
    exact congrArg₂ (· * ·)
      (congrArg (listFactorProd L₁) (funext fun i ↦ Subtype.ext rfl))
      (congrArg (listFactorProd L₂) (funext fun j ↦ Subtype.ext
        (congrArg (fun k : Fin ((A :: L₁) ++ L₂).length ↦ (f k : G))
          (Fin.ext (by simp; omega)))))

/-- Canonical equivalence splitting choice tuples on `L₁ ++ L₂` into pairs of choice tuples on `L₁`
and `L₂`. -/
@[expose]
noncomputable def appendFactorEquiv (L₁ L₂ : List (Set G)) :
    ((i : Fin (L₁ ++ L₂).length) → (L₁ ++ L₂)[i]) ≃
      ((i : Fin L₁.length) → L₁[i]) × ((j : Fin L₂.length) → L₂[j]) where
  toFun f :=
    (fun i ↦ ⟨(f ⟨i.1, by rw [List.length_append]; omega⟩ : G), by
        have hm := (f ⟨i.1, by rw [List.length_append]; omega⟩).2
        change _ ∈ (L₁ ++ L₂)[i.1] at hm
        rwa [List.getElem_append_left i.2] at hm⟩,
     fun j ↦ ⟨(f ⟨L₁.length + j.1, by rw [List.length_append]; omega⟩ : G), by
        have hm := (f ⟨L₁.length + j.1, by rw [List.length_append]; omega⟩).2
        change _ ∈ (L₁ ++ L₂)[L₁.length + j.1] at hm
        rw [List.getElem_append_right (Nat.le_add_right _ _)] at hm
        convert hm using 2; simp⟩)
  invFun p i :=
    if h : i.1 < L₁.length then
      ⟨(p.1 ⟨i.1, h⟩ : G), by
        change _ ∈ (L₁ ++ L₂)[i.1]; rw [List.getElem_append_left h]; exact (p.1 ⟨i.1, h⟩).2⟩
    else
      ⟨(p.2 ⟨i.1 - L₁.length, by
          have hi : i.1 < L₁.length + L₂.length := by simpa [List.length_append] using i.2
          omega⟩ : G), by
        have hi : i.1 < L₁.length + L₂.length := by simpa [List.length_append] using i.2
        change _ ∈ (L₁ ++ L₂)[i.1]; rw [List.getElem_append_right (Nat.not_lt.mp h)]
        exact (p.2 ⟨i.1 - L₁.length, by omega⟩).2⟩
  left_inv f := funext fun i ↦ Subtype.ext <| by
    by_cases h : i.1 < L₁.length
    · simp [h]
    · simp only [h, ↓reduceDIte]
      exact congrArg (fun k : Fin (L₁ ++ L₂).length ↦ (f k : G))
        (Fin.ext (by simp [Nat.add_sub_of_le (Nat.not_lt.mp h)]))
  right_inv p := Prod.ext (funext fun i ↦ Subtype.ext (by simp [i.2]))
    (funext fun j ↦ Subtype.ext (by
      dsimp only; split_ifs with h
      · exact absurd h (by omega)
      · exact congrArg (fun k : Fin L₂.length ↦ (p.2 k : G)) (Fin.ext (by simp))))

@[simp, grind =]
theorem listFactorProd_appendFactorEquiv_symm (L₁ L₂ : List (Set G))
    (p : ((i : Fin L₁.length) → L₁[i]) × ((j : Fin L₂.length) → L₂[j])) :
    listFactorProd (L₁ ++ L₂) ((appendFactorEquiv L₁ L₂).symm p) =
      listFactorProd L₁ p.1 * listFactorProd L₂ p.2 := by
  rw [listFactorProd_append_aux]
  congr 1
  · apply congrArg (listFactorProd L₁); funext i
    exact Subtype.ext (by
      dsimp only [appendFactorEquiv, Equiv.symm_mk, Equiv.coe_fn_mk]
      split_ifs with h
      · rfl
      · exact absurd i.2 h)
  · apply congrArg (listFactorProd L₂); funext j
    exact Subtype.ext (by
      dsimp only [appendFactorEquiv, Equiv.symm_mk, Equiv.coe_fn_mk]; split_ifs with h
      · exact absurd h (by omega)
      · exact congrArg (fun k : Fin L₂.length ↦ (p.2 k : G)) (Fin.ext (by simp)))

/-- Every factor in a global subset factorization `IsListFactorization G L` is nonempty. -/
theorem IsListFactorization.nonempty_of_mem {L : List (Set G)}
    (h : IsListFactorization G L) {A : Set G} (hA : A ∈ L) : A.Nonempty :=
  (Set.isSubsetFactorizationOn_univ_iff.mpr h).nonempty_of_mem ⟨1, trivial⟩ hA

/-- Product of the factors in a global subset factorization covers `G`. -/
theorem IsListFactorization.listProd_eq_univ {L : List (Set G)}
    (h : IsListFactorization G L) : L.prod = _root_.Set.univ :=
  (Set.isSubsetFactorizationOn_univ_iff.mpr h).listProd_eq

/-- A two-element list `[A, B]` is a subset factorization of `G` if and only if
`Subgroup.IsComplement A B`. -/
theorem isListFactorization_pair_iff {A B : Set G} :
    IsListFactorization G [A, B] ↔ Subgroup.IsComplement A B := by
  let e : ((i : Fin ([A, B] : List (Set G)).length) → [A, B][i]) ≃ A × B :=
    { toFun := fun f ↦ (f 0, f 1)
      invFun := fun p i ↦ match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
      left_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hcomp : (fun x : A × B ↦ (x.1 : G) * x.2) ∘ e = listFactorProd [A, B] := by
    ext f; dsimp [e]; rw [listFactorProd_pair]
  rw [isListFactorization_iff, Subgroup.IsComplement, ← hcomp, Equiv.bijective_comp]

/-- A pair of subgroups `[(A : Set G), (B : Set G)]` forms a subset factorization of `G` if and
only if `A.IsComplement' B`. -/
theorem isListFactorization_pair_subgroup_iff {A B : Subgroup G} :
    IsListFactorization G [(A : Set G), (B : Set G)] ↔ A.IsComplement' B :=
  isListFactorization_pair_iff

/-- A pair of subgroups `[(A : Set G), (B : Set G)]` forms a subset factorization of `G` if and
only if `A.IsFactorization B ∧ Disjoint A B`. -/
theorem isListFactorization_pair_subgroup_iff_isFactorization_and_disjoint {A B : Subgroup G} :
    IsListFactorization G [(A : Set G), (B : Set G)] ↔
      A.IsFactorization B ∧ Disjoint A B :=
  isListFactorization_pair_subgroup_iff.trans
    Subgroup.isComplement'_iff_isFactorization_and_disjoint

/-- Singleton `[_root_.Set.univ]` is always a subset factorization of `G`. -/
theorem isListFactorization_singleton_univ :
    IsListFactorization G [(_root_.Set.univ : Set G)] := by
  let e : ((i : Fin ([_root_.Set.univ] : List (Set G)).length) →
      ([_root_.Set.univ] : List (Set G))[i]) ≃ G :=
    (singletonFactorEquiv _root_.Set.univ).trans (Equiv.Set.univ G)
  have hcomp : listFactorProd [(_root_.Set.univ : Set G)] = e := by
    ext f; change listFactorProd [_root_.Set.univ] f = (f 0 : G); simp
  rw [isListFactorization_iff, hcomp]; exact e.bijective

/-- If `[Finite G]`, then `HasShapeFactorization G [Nat.card G]` holds unconditionally. -/
theorem hasShapeFactorization_singleton_card [Finite G] :
    HasShapeFactorization G [Nat.card G] :=
  ⟨[_root_.Set.univ], isListFactorization_singleton_univ,
    List.Forall₂.cons ⟨_root_.Set.finite_univ, by simp⟩ List.Forall₂.nil⟩

/-- In a trivial (`Subsingleton`) group, the empty shape `[]` has a subset factorization. -/
theorem hasShapeFactorization_nil [Subsingleton G] :
    HasShapeFactorization G [] :=
  ⟨[], ⟨fun _ _ _ ↦ funext fun i ↦ Fin.elim0 i,
    fun _ ↦ ⟨fun i ↦ Fin.elim0 i, Subsingleton.elim _ _⟩⟩, List.Forall₂.nil⟩

/-- In a finite group, every factor of a subset factorization is finite and the product of factor
cardinalities equals `Nat.card G`. -/
theorem IsListFactorization.finite_and_prod_ncard [Finite G] {L : List (Set G)}
    (h : IsListFactorization G L) :
    (∀ A ∈ L, A.Finite) ∧ (L.map _root_.Set.ncard).prod = Nat.card G := by
  have hfin_dom : Finite ((i : Fin L.length) → L[i]) :=
    Finite.of_equiv G (Equiv.ofBijective _ h).symm
  have hfin_i : ∀ i : Fin L.length, (L[i]).Finite := fun i ↦ by
    have hne : ∀ j : Fin L.length, (L[j]).Nonempty := fun j ↦
      h.nonempty_of_mem (List.getElem_mem j.2)
    choose g hg using hne
    exact _root_.Set.finite_coe_iff.mp (Finite.of_injective
      (fun x : L[i] ↦ Function.update (fun j : Fin L.length ↦ (⟨g j, hg j⟩ : L[j])) i x)
      fun x y hxy ↦ by simpa using congrFun hxy i)
  refine ⟨fun A hA ↦ ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hA; exact hfin_i ⟨i, hi⟩
  · have hcard : Nat.card ((i : Fin L.length) → L[i]) = Nat.card G :=
      Nat.card_congr (Equiv.ofBijective _ h)
    rw [Nat.card_pi] at hcard
    have hmap : (L.map _root_.Set.ncard).prod = ∏ i : Fin L.length, Nat.card (L[i]) := by
      rw [← List.prod_ofFn]; congr 1
      apply List.ext_getElem (by simp); intro i _ _; simp [_root_.Set.ncard_def]
    rw [hmap, hcard]

/-- Any subset factorization `L` of a finite group `G` realizes shape
`L.map _root_.Set.ncard`. -/
theorem IsListFactorization.hasShapeFactorization [Finite G] {L : List (Set G)}
    (h : IsListFactorization G L) : HasShapeFactorization G (L.map _root_.Set.ncard) := by
  obtain ⟨hfin, -⟩ := h.finite_and_prod_ncard
  refine ⟨L, h, ?_⟩
  rw [List.forall₂_map_right_iff]
  exact List.forall₂_same.mpr fun A hA ↦ ⟨hfin A hA, rfl⟩

/-- Any list `m` with `HasShapeFactorization G m` in a finite group has `m.prod = Nat.card G`. -/
theorem HasShapeFactorization.prod_eq_card [Finite G] {m : List ℕ}
    (h : HasShapeFactorization G m) : m.prod = Nat.card G := by
  obtain ⟨L, hL, hrel⟩ := h
  have hmap : L.map _root_.Set.ncard = m := by
    clear hL; induction hrel with | nil => rfl | cons h1 _ ih => simp [h1.2, ih]
  rw [← hmap]; exact hL.finite_and_prod_ncard.2

end BasicAPI

end Group

/-! ### 2. Multiplicative-Equivalence Invariance -/

namespace MulEquiv

open _root_.PaperLib.Group

variable {G H : Type*} [Group G] [Group H]

private lemma listFactorProd_image (e : G ≃* H) (L : List (Set G))
    (f : (i : Fin (L.map (fun A ↦ (e '' A))).length) → (L.map (fun A ↦ (e '' A)))[i]) :
    listFactorProd (L.map (fun A ↦ (e '' A))) f =
      e (listFactorProd L (fun i ↦ ⟨e.symm (f ⟨i.1, by simp⟩), by
        have hm := (f ⟨i.1, by simp⟩).2
        change _ ∈ (L.map (fun A ↦ (e '' A)))[i.1]'(by simp) at hm
        rw [List.getElem_map] at hm
        rcases hm with ⟨x, hx, hfx⟩; simp [← hfx, hx]⟩)) := by
  rw [listFactorProd_def, listFactorProd_def, map_list_prod]
  congr 1
  apply List.ext_getElem (by simp)
  intro k hk1 _
  simp only [List.getElem_map, List.getElem_ofFn, e.apply_symm_apply]

/-- Group isomorphisms transport `PaperLib.Set.IsSubsetFactorizationOn`. -/
theorem isSubsetFactorizationOn_iff (e : G ≃* H) (S : Set G) (L : List (Set G)) :
    Set.IsSubsetFactorizationOn (e '' S) (L.map (fun A ↦ (e '' A))) ↔
      Set.IsSubsetFactorizationOn S L := by
  let φ : ((i : Fin L.length) → L[i]) ≃
      ((i : Fin (L.map (fun A ↦ (e '' A))).length) → (L.map (fun A ↦ (e '' A)))[i]) :=
    { toFun := fun f i ↦ ⟨e (f ⟨i.1, by simpa using i.2⟩), by
        have hi : i.1 < L.length := by simpa using i.2
        change _ ∈ (L.map (fun A ↦ (e '' A)))[i.1]
        rw [List.getElem_map]; exact ⟨_, (f ⟨i.1, hi⟩).2, rfl⟩⟩
      invFun := fun g i ↦ ⟨e.symm (g ⟨i.1, by simp⟩), by
        have hm : (g ⟨i.1, by simp⟩ : H) ∈ e '' L[i.1] := by
          have := (g ⟨i.1, by simp⟩).2
          change _ ∈ (L.map (fun A ↦ (e '' A)))[i.1] at this
          rwa [List.getElem_map] at this
        rcases hm with ⟨x, hx, hfx⟩; simp [← hfx, hx]⟩
      left_inv := fun _ ↦ funext fun _ ↦ Subtype.ext (e.symm_apply_apply _)
      right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext (e.apply_symm_apply _) }
  have hcomp : listFactorProd (L.map (fun A ↦ (e '' A))) ∘ φ = e ∘ listFactorProd L := by
    ext f; rw [Function.comp_apply, listFactorProd_image]
    congr 1; congr 1; funext i; exact Subtype.ext (e.symm_apply_apply _)
  rw [Set.isSubsetFactorizationOn_iff_injective_and_range,
    Set.isSubsetFactorizationOn_iff_injective_and_range]
  have hinj : Function.Injective (listFactorProd (L.map (fun A ↦ (e '' A)))) ↔
      Function.Injective (listFactorProd L) := by
    rw [← Equiv.injective_comp φ, hcomp, EquivLike.comp_injective]
  have hrange : _root_.Set.range (listFactorProd (L.map (fun A ↦ (e '' A)))) = e '' S ↔
      _root_.Set.range (listFactorProd L) = S := by
    rw [← φ.surjective.range_comp, hcomp, _root_.Set.range_comp,
      _root_.Set.image_eq_image e.injective]
  exact and_congr hinj hrange

/-- Group isomorphisms transport `PaperLib.Group.IsListFactorization`. -/
theorem isListFactorization_iff (e : G ≃* H) (L : List (Set G)) :
    IsListFactorization H (L.map (fun A ↦ (e '' A))) ↔ IsListFactorization G L := by
  rw [← Set.isSubsetFactorizationOn_univ_iff, ← Set.isSubsetFactorizationOn_univ_iff,
    ← _root_.Set.image_univ_of_surjective e.surjective]
  exact isSubsetFactorizationOn_iff e _root_.Set.univ L

/-- Group isomorphisms preserve and reflect `PaperLib.Group.HasShapeFactorization`. -/
theorem hasShapeFactorization_iff (e : G ≃* H) (m : List ℕ) :
    HasShapeFactorization G m ↔ HasShapeFactorization H m := by
  refine ⟨?_, ?_⟩
  · rintro ⟨L, hL, hm⟩
    refine ⟨L.map (fun A ↦ (e '' A)), (isListFactorization_iff e L).mpr hL, ?_⟩
    rw [List.forall₂_map_left_iff]
    exact hm.imp fun A k ⟨hfin, hnc⟩ ↦
      ⟨hfin.image e, by rwa [_root_.Set.InjOn.ncard_image e.injective.injOn]⟩
  · rintro ⟨L, hL, hm⟩
    refine ⟨L.map (fun A ↦ (e.symm '' A)), (isListFactorization_iff e.symm L).mpr hL, ?_⟩
    rw [List.forall₂_map_left_iff]
    exact hm.imp fun A k ⟨hfin, hnc⟩ ↦
      ⟨hfin.image e.symm, by rwa [_root_.Set.InjOn.ncard_image e.symm.injective.injOn]⟩

/-- Group isomorphisms preserve and reflect `PaperLib.Group.IsKFactorizable`. -/
theorem isKFactorizable_iff [Finite G] [Finite H] (e : G ≃* H) (k : ℕ) :
    IsKFactorizable G k ↔ IsKFactorizable H k := by
  have hcard : Nat.card G = Nat.card H := Nat.card_congr e.toEquiv
  simp only [Group.isKFactorizable_iff, hcard, hasShapeFactorization_iff e]

/-- Group isomorphisms preserve and reflect `PaperLib.Group.IsMultifoldFactorizable`. -/
theorem isMultifoldFactorizable_iff [Finite G] [Finite H] (e : G ≃* H) :
    IsMultifoldFactorizable G ↔ IsMultifoldFactorizable H := by
  simp only [Group.isMultifoldFactorizable_iff, isKFactorizable_iff e]

end MulEquiv

/-! ### 3. Factor Algebra, Reversal, and Coset Injectivity Criteria -/

section FactorAlgebraHelpers

open _root_.PaperLib.Group

variable {G : Type*} [Group G]

private lemma set_isSubsetFactorizationOn_transport {S : Set G} {L L' : List (Set G)}
    (Φ : ((i : Fin L'.length) → L'[i]) ≃ ((i : Fin L.length) → L[i]))
    (hΦ : listFactorProd L' = listFactorProd L ∘ Φ) :
    Set.IsSubsetFactorizationOn S L → Set.IsSubsetFactorizationOn S L' := by
  rw [Set.isSubsetFactorizationOn_iff_injective_and_range,
    Set.isSubsetFactorizationOn_iff_injective_and_range, hΦ,
    Equiv.injective_comp, Φ.surjective.range_comp]
  exact id

private lemma listFactorProd_split_at (L : List (Set G))
    (f : (i : Fin L.length) → L[i]) (i : Fin L.length) :
    listFactorProd L f =
      (List.ofFn (fun j : Fin i.1 ↦ (f (Fin.castLE i.2.le j) : G))).prod * (f i : G) *
      (List.ofFn (fun j : Fin (L.length - (i.1 + 1)) ↦
        (f ⟨i.1 + 1 + j.1, by omega⟩ : G))).prod := by
  have hlist : List.ofFn (fun j : Fin L.length ↦ (f j : G)) =
      (List.ofFn (fun j : Fin i.1 ↦ (f (Fin.castLE i.2.le j) : G))) ++
        (f i : G) :: List.ofFn (fun j : Fin (L.length - (i.1 + 1)) ↦
          (f ⟨i.1 + 1 + j.1, by omega⟩ : G)) := by
    apply List.ext_getElem (by simp; omega); intro k hk1 _
    have hk' : k < L.length := by simpa using hk1
    simp only [List.getElem_ofFn]
    by_cases h1 : k < i.1
    · rw [List.getElem_append_left (by simp [h1]), List.getElem_ofFn]; rfl
    · by_cases h2 : k = i.1
      · subst h2
        have hsub0 : i.1 - (List.ofFn (fun j : Fin i.1 ↦
            (f (Fin.castLE i.2.le j) : G))).length = 0 := by rw [List.length_ofFn, Nat.sub_self]
        rw [List.getElem_append_right (by rw [List.length_ofFn])]
        simp_rw [hsub0]
        rfl
      · have hgt : i.1 < k := Nat.lt_of_le_of_ne (Nat.not_lt.mp h1) (Ne.symm h2)
        have hlen_i : (List.ofFn (fun j : Fin i.1 ↦
            (f (Fin.castLE i.2.le j) : G))).length = i.1 := List.length_ofFn
        have hsub : k - (List.ofFn (fun j : Fin i.1 ↦
            (f (Fin.castLE i.2.le j) : G))).length = (k - i.1 - 1) + 1 := by rw [hlen_i]; omega
        rw [List.getElem_append_right (by rw [hlen_i]; omega)]
        simp_rw [hsub, List.getElem_cons_succ, List.getElem_ofFn]
        refine congrArg (fun x : Fin L.length ↦ (f x : G)) (Fin.ext ?_).symm
        calc i.1 + 1 + (k - i.1 - 1) = (i.1 + 1) + (k - (i.1 + 1)) := by rw [Nat.sub_sub]
          _ = k := Nat.add_sub_of_le hgt
  rw [listFactorProd_def, hlist, List.prod_append, List.prod_cons, mul_assoc]

private lemma listFactorProd_update_telescoping (L : List (Set G))
    (a : (i : Fin L.length) → L[i]) (ha : listFactorProd L a = 1) :
    ∃ (p : Fin (L.length + 1) → G), p 0 = 1 ∧ p (Fin.last L.length) = 1 ∧
      ∀ (x : (i : Fin L.length) → L[i]),
        (∀ i : Fin L.length,
          p i.castSucc * (x i : G) * (p i.succ)⁻¹ =
            listFactorProd L (Function.update a i (x i))) ∧
        (List.ofFn (fun i : Fin L.length ↦ p i.castSucc * (x i : G) * (p i.succ)⁻¹)).prod =
          listFactorProd L x := by
  let p : Fin (L.length + 1) → G := fun k ↦
    (List.ofFn (fun j : Fin k.1 ↦ (a ⟨j.1, by omega⟩ : G))).prod
  refine ⟨p, by simp [p], by simpa [p, listFactorProd_def] using ha, fun x ↦ ⟨fun i ↦ ?_, ?_⟩⟩
  · have hpref_succ : p i.succ = p i.castSucc * (a i : G) := by
      simp only [p, Fin.val_succ, Fin.val_castSucc]
      rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]; rfl
    have ha_split := listFactorProd_split_at L a i
    have hp_eq : (List.ofFn (fun j : Fin i.1 ↦ (a ⟨j.1, by omega⟩ : G))) =
        List.ofFn (fun j : Fin i.1 ↦ (a (Fin.castLE i.2.le j) : G)) := rfl
    rw [ha, show (List.ofFn (fun j : Fin i.1 ↦ (a (Fin.castLE i.2.le j) : G))).prod * (a i : G) =
      p i.succ from by rw [← hp_eq]; exact hpref_succ.symm] at ha_split
    have hinv : (p i.succ)⁻¹ = (List.ofFn (fun j : Fin (L.length - (i.1 + 1)) ↦
        (a ⟨i.1 + 1 + j.1, by omega⟩ : G))).prod := inv_eq_of_mul_eq_one_right ha_split.symm
    have hx_split := listFactorProd_split_at L (Function.update a i (x i)) i
    have hpref_eq : List.ofFn (fun j : Fin i.1 ↦
        ((Function.update a i (x i) (Fin.castLE i.2.le j) : L[Fin.castLE i.2.le j]) : G)) =
        List.ofFn (fun j : Fin i.1 ↦ (a (Fin.castLE i.2.le j) : G)) := by
      apply List.ext_getElem (by simp); intro k hk1 _
      have hk' : k < i.1 := by simpa using hk1
      have hne : Fin.castLE i.2.le ⟨k, hk'⟩ ≠ i := Fin.ne_of_val_ne (by simpa using hk'.ne)
      simp only [List.getElem_ofFn]
      exact congrArg Subtype.val (Function.update_of_ne hne (x i) a)
    have hsuf_eq : List.ofFn (fun j : Fin (L.length - (i.1 + 1)) ↦
        ((Function.update a i (x i) ⟨i.1 + 1 + j.1, by omega⟩ :
          L[i.1 + 1 + j.1]) : G)) =
        List.ofFn (fun j : Fin (L.length - (i.1 + 1)) ↦ (a ⟨i.1 + 1 + j.1, by omega⟩ : G)) := by
      apply List.ext_getElem (by simp); intro k hk1 _
      have hk' : k < L.length - (i.1 + 1) := by simpa using hk1
      have hlt : i.1 + 1 + k < L.length := by rwa [Nat.lt_sub_iff_add_lt'] at hk'
      have hne : (⟨i.1 + 1 + k, hlt⟩ : Fin L.length) ≠ i := Fin.ne_of_val_ne <|
        Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self i.1) (Nat.le_add_right _ _))
      simp only [List.getElem_ofFn]
      exact congrArg Subtype.val (Function.update_of_ne hne (x i) a)
    rw [hx_split, hpref_eq, hsuf_eq, Function.update_self, ← hinv, ← hp_eq]
    simp [p, Fin.val_castSucc]
  · have htelescope : ∀ n : ℕ, ∀ (q : Fin (n + 1) → G) (y : Fin n → G),
        (List.ofFn (fun i : Fin n ↦ q i.castSucc * y i * (q i.succ)⁻¹)).prod =
          q 0 * (List.ofFn y).prod * (q (Fin.last n))⁻¹ := by
      intro n; induction n with
      | zero => intro q y; simp
      | succ n ihn =>
        intro q y; rw [List.ofFn_succ, List.prod_cons]
        have ihn' := ihn (fun k ↦ q k.succ) (fun i ↦ y i.succ)
        simp only [Fin.succ_castSucc, Fin.succ_zero_eq_one, Fin.succ_last] at ihn'
        rw [ihn']
        conv_rhs => rw [List.ofFn_succ, List.prod_cons]
        simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one]
        rw [show Fin.last n.succ = Fin.last (n + 1) from rfl,
          ← mul_assoc (q 0 * y 0 * (q 1)⁻¹), mul_assoc (q 0 * y 0),
          ← mul_assoc (q 1)⁻¹ (q 1), inv_mul_cancel, one_mul]
        simp only [mul_assoc]
    rw [htelescope L.length p (fun i ↦ (x i : G)), show p 0 = 1 from by simp [p],
      show p (Fin.last L.length) = 1 from by simpa [p, listFactorProd_def] using ha]
    simp [listFactorProd_def]

end FactorAlgebraHelpers

namespace Set

section FactorAlgebra

open _root_.PaperLib.Group

variable {G : Type*} [Group G]

/-- Factor refinement on `PaperLib.Set.IsSubsetFactorizationOn`: replacing a single factor `A` by
a list `R` that factorizes `A` produces a subset factorization of `S`. -/
theorem IsSubsetFactorizationOn.refine_factor {S : Set G} {L₁ L₂ : List (Set G)}
    {A : Set G} {R : List (Set G)} (hL : IsSubsetFactorizationOn S (L₁ ++ A :: L₂))
    (hR : IsSubsetFactorizationOn A R) :
    IsSubsetFactorizationOn S (L₁ ++ R ++ L₂) := by
  let e1 := (appendFactorEquiv L₁ (A :: L₂)).trans
    (Equiv.prodCongr (Equiv.refl _) (appendFactorEquiv [A] L₂))
  let eR : ((i : Fin R.length) → R[i]) ≃ A :=
    { toFun := fun f ↦ ⟨listFactorProd R f, hR.mapsTo (_root_.Set.mem_univ f)⟩
      invFun := fun a ↦ Classical.choose (hR.surjOn a.2)
      left_inv := fun f ↦
        hR.injOn trivial trivial
          (Classical.choose_spec (hR.surjOn (hR.mapsTo (_root_.Set.mem_univ f)))).2
      right_inv := fun a ↦ Subtype.ext (Classical.choose_spec (hR.surjOn a.2)).2 }
  let e2 := (appendFactorEquiv (L₁ ++ R) L₂).trans
    (Equiv.prodCongr (appendFactorEquiv L₁ R) (Equiv.refl _))
  let Φ := e2.trans <| (Equiv.mk (fun p ↦ (p.1.1, ((singletonFactorEquiv A).symm (eR p.1.2), p.2)))
    (fun q ↦ ((q.1, eR.symm (singletonFactorEquiv A q.2.1)), q.2.2))
    (fun ⟨⟨_, _⟩, _⟩ ↦ by simp) (fun ⟨_, ⟨_, _⟩⟩ ↦ by simp)).trans e1.symm
  refine set_isSubsetFactorizationOn_transport Φ ?_ hL
  ext f
  have h1 : f = e2.symm (e2 f) := (e2.symm_apply_apply f).symm
  conv_lhs => rw [h1]
  change listFactorProd (L₁ ++ R ++ L₂) ((appendFactorEquiv (L₁ ++ R) L₂).symm
    ((appendFactorEquiv L₁ R).symm (e2 f).1, (e2 f).2)) =
    listFactorProd (L₁ ++ A :: L₂) ((appendFactorEquiv L₁ (A :: L₂)).symm ((e2 f).1.1,
      (appendFactorEquiv [A] L₂).symm ((singletonFactorEquiv A).symm (eR (e2 f).1.2), (e2 f).2)))
  rw [listFactorProd_appendFactorEquiv_symm]
  dsimp only
  rw [listFactorProd_appendFactorEquiv_symm, listFactorProd_appendFactorEquiv_symm]
  dsimp only
  change listFactorProd L₁ (e2 f).1.1 * listFactorProd R (e2 f).1.2 * listFactorProd L₂ (e2 f).2 =
    listFactorProd L₁ (e2 f).1.1 * listFactorProd ([A] ++ L₂)
      ((appendFactorEquiv [A] L₂).symm ((singletonFactorEquiv A).symm (eR (e2 f).1.2), (e2 f).2))
  rw [listFactorProd_appendFactorEquiv_symm]
  dsimp only
  rw [listFactorProd_singletonFactorEquiv_symm, mul_assoc]
  rfl

/-- Normalization of a subset factorization of a set `S` containing `1`: every factor `L[i]` can
be shifted by left and right multipliers into a subset of `S` containing `1`. -/
theorem IsSubsetFactorizationOn.exists_subset_one_mem {S : Set G} {L : List (Set G)}
    (hL : IsSubsetFactorizationOn S L) (h1 : (1 : G) ∈ S) :
    ∃ L' : List (Set G),
      IsSubsetFactorizationOn S L' ∧
      (∀ A ∈ L', A ⊆ S ∧ (1 : G) ∈ A) ∧
      List.Forall₂ (fun A B ↦ ∃ l r : G, B = (fun x ↦ l * x * r) '' A) L L' := by
  obtain ⟨a, -, ha⟩ := hL.surjOn h1
  obtain ⟨p, -, -, htel⟩ := listFactorProd_update_telescoping L a ha
  let shift : (i : Fin L.length) → G → G := fun i x ↦ p i.castSucc * x * (p i.succ)⁻¹
  let L' : List (Set G) := List.ofFn (fun i : Fin L.length ↦ shift i '' L[i])
  refine ⟨L', ?_, ?_, ?_⟩
  · let φ : ((i : Fin L'.length) → L'[i]) ≃ ((i : Fin L.length) → L[i]) :=
      { toFun := fun g i ↦ ⟨(p i.castSucc)⁻¹ * (g ⟨i.1, by simp [L']⟩ : G) * p i.succ, by
          have hm : (g ⟨i.1, by simp [L']⟩ : G) ∈ shift i '' L[i] := by
            have := (g ⟨i.1, by simp [L']⟩).2
            change _ ∈ L'[i.1]'(by simp [L']) at this
            rwa [List.getElem_ofFn] at this
          rcases hm with ⟨x, hx, hgx⟩; simpa [shift, mul_assoc, ← hgx] using hx⟩
        invFun := fun f i ↦ ⟨shift ⟨i.1, by simpa [L'] using i.2⟩
            (f ⟨i.1, by simpa [L'] using i.2⟩), by
          have hi : i.1 < L.length := by simpa [L'] using i.2
          change _ ∈ L'[i.1]; rw [List.getElem_ofFn]
          exact ⟨(f ⟨i.1, hi⟩ : G), (f ⟨i.1, hi⟩).2, rfl⟩⟩
        left_inv := fun g ↦ funext fun i ↦ Subtype.ext (by simp [shift, mul_assoc])
        right_inv := fun f ↦ funext fun i ↦ Subtype.ext (by simp [shift, mul_assoc]) }
    refine set_isSubsetFactorizationOn_transport φ ?_ hL
    ext g; rw [Function.comp_apply, ← (htel (φ g)).2, listFactorProd_def]; congr 1
    apply List.ext_getElem (by simp [L']); intro k _ _; simp [φ, shift, mul_assoc]
  · intro B hB; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hB
    simp only [L', List.getElem_ofFn]; have hi' : i < L.length := by simpa [L'] using hi
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      have hupd := (htel (Function.update a ⟨i, hi'⟩ ⟨x, hx⟩)).1 ⟨i, hi'⟩
      simp only [Function.update_self] at hupd
      dsimp only [shift]; rw [hupd]; exact hL.mapsTo (_root_.Set.mem_univ _)
    · refine ⟨a ⟨i, hi'⟩, (a _).2, ?_⟩
      have h1a : shift ⟨i, hi'⟩ (a _) =
          listFactorProd L (Function.update a ⟨i, hi'⟩ (a _)) := (htel _).1 _
      simpa [Function.update_eq_self, ha] using h1a
  · rw [List.forall₂_iff_get]; refine ⟨by simp [L'], fun i hi1 hi2 ↦ ?_⟩
    simp only [L', List.get_eq_getElem, List.getElem_ofFn]
    exact ⟨p ⟨i, by omega⟩, (p ⟨i + 1, by omega⟩)⁻¹, rfl⟩

end FactorAlgebra

end Set

namespace Group

section FactorAlgebra

variable {G : Type*} [Group G]

/-- Factor refinement on `PaperLib.Group.IsListFactorization`: replacing a factor `A` by a list `R`
that factorizes `A` yields a global subset factorization of `G`. -/
theorem IsListFactorization.refine_factor {L₁ L₂ : List (Set G)} {A : Set G} {R : List (Set G)}
    (hL : IsListFactorization G (L₁ ++ A :: L₂)) (hR : Set.IsSubsetFactorizationOn A R) :
    IsListFactorization G (L₁ ++ R ++ L₂) :=
  Set.isSubsetFactorizationOn_univ_iff.mp
    ((Set.isSubsetFactorizationOn_univ_iff.mpr hL).refine_factor hR)

/-- Factor refinement on `PaperLib.Group.HasShapeFactorization`: replacing a factor `A` by a
finite factorization `R` of `A` yields the refined shape factorization of `G`. -/
theorem HasShapeFactorization.refine_factor {L₁ L₂ : List (Set G)} {A : Set G}
    (hL : IsListFactorization G (L₁ ++ A :: L₂))
    (hL₁ : ∀ B ∈ L₁, B.Finite) (hL₂ : ∀ B ∈ L₂, B.Finite)
    {R : List (Set G)} (hR : Set.IsSubsetFactorizationOn A R) (hRfin : ∀ B ∈ R, B.Finite) :
    HasShapeFactorization G
      ((L₁.map _root_.Set.ncard) ++ (R.map _root_.Set.ncard) ++ (L₂.map _root_.Set.ncard)) := by
  refine ⟨L₁ ++ R ++ L₂, hL.refine_factor hR, ?_⟩
  rw [← List.map_append, ← List.map_append, List.forall₂_map_right_iff]
  refine List.forall₂_same.mpr fun B hB ↦ ⟨?_, rfl⟩
  rcases List.mem_append.mp hB with h12 | h3
  · rcases List.mem_append.mp h12 with h1' | h2'
    · exact hL₁ _ h1'
    · exact hRfin _ h2'
  · exact hL₂ _ h3

private lemma listFactorProd_split_injective {L₁ R L₂ : List (Set G)}
    (hL : IsListFactorization G (L₁ ++ R ++ L₂)) :
    Function.Injective (listFactorProd R) := by
  have hne1 : ∀ i : Fin L₁.length, (L₁[i]).Nonempty := fun i ↦
    hL.nonempty_of_mem (List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem i.2)))
  have hne2 : ∀ k : Fin L₂.length, (L₂[k]).Nonempty := fun k ↦
    hL.nonempty_of_mem (List.mem_append_right _ (List.getElem_mem k.2))
  choose x₁ hx₁ using hne1; choose x₂ hx₂ using hne2
  intro g₁ g₂ heq
  let p₁ := (appendFactorEquiv (L₁ ++ R) L₂).symm
    ((appendFactorEquiv L₁ R).symm (fun i ↦ ⟨x₁ i, hx₁ i⟩, g₁), fun k ↦ ⟨x₂ k, hx₂ k⟩)
  let p₂ := (appendFactorEquiv (L₁ ++ R) L₂).symm
    ((appendFactorEquiv L₁ R).symm (fun i ↦ ⟨x₁ i, hx₁ i⟩, g₂), fun k ↦ ⟨x₂ k, hx₂ k⟩)
  have hp : p₁ = p₂ := hL.1 (by simp only [p₁, p₂, listFactorProd_appendFactorEquiv_symm, heq])
  simpa [p₁, p₂] using
    congrArg (fun p ↦ ((appendFactorEquiv L₁ R) ((appendFactorEquiv (L₁ ++ R) L₂) p).1).2) hp

/-- Coalescing a contiguous block `R` in a global subset factorization into `R.prod` preserves the
global subset factorization property. -/
theorem IsListFactorization.coalesce {L₁ R L₂ : List (Set G)}
    (hL : IsListFactorization G (L₁ ++ R ++ L₂)) :
    IsListFactorization G (L₁ ++ R.prod :: L₂) := by
  have hRinj := listFactorProd_split_injective hL
  let eR : ((i : Fin R.length) → R[i]) ≃ (R.prod : Set G) :=
    { toFun := fun f ↦ ⟨listFactorProd R f, (range_listFactorProd R) ▸ _root_.Set.mem_range_self f⟩
      invFun := fun x ↦
        Classical.choose (show x.1 ∈ _root_.Set.range (listFactorProd R) from
          (range_listFactorProd R).symm ▸ x.2)
      left_inv := fun f ↦ hRinj (Classical.choose_spec
        (show listFactorProd R f ∈ _root_.Set.range (listFactorProd R) from
          _root_.Set.mem_range_self f))
      right_inv := fun x ↦ Subtype.ext (Classical.choose_spec
        (show x.1 ∈ _root_.Set.range (listFactorProd R) from
          (range_listFactorProd R).symm ▸ x.2)) }
  let e1 := (appendFactorEquiv (L₁ ++ R) L₂).trans
    (Equiv.prodCongr (appendFactorEquiv L₁ R) (Equiv.refl _))
  let e2 := (appendFactorEquiv L₁ (R.prod :: L₂)).trans
    (Equiv.prodCongr (Equiv.refl _) (appendFactorEquiv [R.prod] L₂))
  let Φ := e2.trans <| (Equiv.mk
    (fun q ↦ ((q.1, eR.symm (singletonFactorEquiv R.prod q.2.1)), q.2.2))
    (fun p ↦ (p.1.1, ((singletonFactorEquiv R.prod).symm (eR p.1.2), p.2)))
    (fun ⟨_, ⟨_, _⟩⟩ ↦ by simp) (fun ⟨⟨_, _⟩, _⟩ ↦ by simp)).trans e1.symm
  rw [← Set.isSubsetFactorizationOn_univ_iff] at hL ⊢
  refine set_isSubsetFactorizationOn_transport Φ ?_ hL
  ext f
  have h1 : f = e2.symm (e2 f) := (e2.symm_apply_apply f).symm
  conv_lhs => rw [h1]
  change listFactorProd (L₁ ++ R.prod :: L₂) ((appendFactorEquiv L₁ (R.prod :: L₂)).symm
    ((e2 f).1, (appendFactorEquiv [R.prod] L₂).symm (e2 f).2)) =
    listFactorProd (L₁ ++ R ++ L₂) ((appendFactorEquiv (L₁ ++ R) L₂).symm
      ((appendFactorEquiv L₁ R).symm ((e2 f).1, eR.symm (singletonFactorEquiv R.prod (e2 f).2.1)),
        (e2 f).2.2))
  rw [listFactorProd_appendFactorEquiv_symm]
  dsimp only
  change listFactorProd L₁ (e2 f).1 * listFactorProd ([R.prod] ++ L₂)
      ((appendFactorEquiv [R.prod] L₂).symm (e2 f).2) =
    listFactorProd (L₁ ++ R ++ L₂) ((appendFactorEquiv (L₁ ++ R) L₂).symm
      ((appendFactorEquiv L₁ R).symm ((e2 f).1, eR.symm (singletonFactorEquiv R.prod (e2 f).2.1)),
        (e2 f).2.2))
  rw [listFactorProd_appendFactorEquiv_symm, listFactorProd_singleton,
    listFactorProd_appendFactorEquiv_symm]
  dsimp only
  rw [listFactorProd_appendFactorEquiv_symm, mul_assoc]
  congr 1; congr 1
  exact (congrArg Subtype.val (eR.apply_symm_apply (singletonFactorEquiv R.prod (e2 f).2.1))).symm

private lemma coalesce_at {m₁ R m₂ : List ℕ}
    (h : HasShapeFactorization G (m₁ ++ R ++ m₂)) :
    HasShapeFactorization G (m₁ ++ R.prod :: m₂) := by
  obtain ⟨L, hL, hrel⟩ := h
  let L₁ := L.take m₁.length; let rest := L.drop m₁.length
  let LR := rest.take R.length; let L₂ := rest.drop R.length
  have hL_eq : L = L₁ ++ LR ++ L₂ := by
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  have hL1_rel : List.Forall₂ (fun A k ↦ A.Finite ∧ A.ncard = k) L₁ m₁ :=
    List.forall₂_take_append L m₁ (R ++ m₂) (by simpa [List.append_assoc] using hrel)
  have hLR_rel : List.Forall₂ (fun A k ↦ A.Finite ∧ A.ncard = k) LR R :=
    List.forall₂_take_append (L.drop m₁.length) R m₂
      (List.forall₂_drop_append L m₁ (R ++ m₂) (by simpa [List.append_assoc] using hrel))
  have hL2_rel : List.Forall₂ (fun A k ↦ A.Finite ∧ A.ncard = k) L₂ m₂ := by
    simpa [L₂, rest, List.drop_drop, Nat.add_comm] using
      List.forall₂_drop_append L (m₁ ++ R) m₂ hrel
  have _ : Finite ((i : Fin LR.length) → LR[i]) :=
    @Pi.finite _ _ _ (fun i ↦ _root_.Set.finite_coe_iff.mp
      (((List.forall₂_iff_get.mp hLR_rel).2 i i.2 (by
        have := (List.forall₂_iff_get.mp hLR_rel).1; omega)).1))
  have hRinj := listFactorProd_split_injective (hL_eq ▸ hL)
  refine ⟨L₁ ++ LR.prod :: L₂, (hL_eq ▸ hL).coalesce, ?_⟩
  refine List.rel_append hL1_rel (List.Forall₂.cons ⟨?_, ?_⟩ hL2_rel)
  · rw [← range_listFactorProd]; exact _root_.Set.finite_range _
  · rw [← range_listFactorProd, _root_.Set.ncard_range_of_injective hRinj, Nat.card_pi]
    have hlen : LR.length = R.length := (List.forall₂_iff_get.mp hLR_rel).1
    rw [← List.prod_ofFn]; congr 1
    apply List.ext_getElem (by simp [hlen]); intro i hi1 hi2
    have hri := (List.forall₂_iff_get.mp hLR_rel).2 i (by simpa using hi1) (by simpa using hi2)
    simpa [_root_.Set.ncard_def] using hri.2

/-- Coalescing a partition `blocks : List (List ℕ)` in a shape factorization produces a
factorization of shape `blocks.map List.prod`. -/
theorem HasShapeFactorization.coalesce {blocks : List (List ℕ)}
    (h : HasShapeFactorization G blocks.flatten) :
    HasShapeFactorization G (blocks.map List.prod) := by
  suffices ∀ (pref : List ℕ) (bs : List (List ℕ)),
      HasShapeFactorization G (pref ++ bs.flatten) →
      HasShapeFactorization G (pref ++ bs.map List.prod) from
    by simpa using this [] blocks (by simpa using h)
  intro pref bs
  induction bs generalizing pref with
  | nil => simp
  | cons b bs ih =>
    intro h0; simp only [List.flatten_cons, ← List.append_assoc] at h0
    have h1 := ih (pref ++ b) h0
    have h2 : HasShapeFactorization G (pref ++ b ++ bs.map List.prod) := by
      simpa only [List.append_assoc] using h1
    simpa only [List.map_cons, List.append_assoc] using coalesce_at h2

/-- Coalescing two adjacent entries `a, b` in a shape factorization gives a factorization of shape
`m₁ ++ (a * b) :: m₂`. -/
theorem HasShapeFactorization.coalesce_pair {m₁ m₂ : List ℕ} {a b : ℕ}
    (h : HasShapeFactorization G (m₁ ++ a :: b :: m₂)) :
    HasShapeFactorization G (m₁ ++ (a * b) :: m₂) := by
  have hflat_id : ∀ l : List ℕ, (l.map fun x ↦ [x]).flatten = l := fun l ↦ by
    induction l <;> simp [*]
  have hprod_id : ∀ l : List ℕ, (l.map fun x ↦ [x]).map List.prod = l := fun l ↦ by
    induction l <;> simp [*]
  let blocks : List (List ℕ) := (m₁.map fun x ↦ [x]) ++ [[a, b]] ++ (m₂.map fun x ↦ [x])
  have hflat : blocks.flatten = m₁ ++ a :: b :: m₂ := by
    simp [blocks, List.flatten_append, hflat_id]
  have hprod : blocks.map List.prod = m₁ ++ (a * b) :: m₂ := by
    simp [blocks, List.map_append, hprod_id]
  exact hprod ▸ HasShapeFactorization.coalesce (hflat ▸ h)

/-- A subgroup `H ≤ G` has a shape factorization of shape `m` if and only if `(H : Set G)` admits a
subset factorization on `G` of shape `m`. -/
theorem subgroup_hasShapeFactorization_iff_isSubsetFactorizationOn {H : Subgroup G} {m : List ℕ} :
    HasShapeFactorization H m ↔
      ∃ R : List (Set G),
        Set.IsSubsetFactorizationOn (H : Set G) R ∧
        List.Forall₂ (fun A k ↦ A.Finite ∧ A.ncard = k) R m := by
  refine ⟨?_, ?_⟩
  · rintro ⟨L, hL, hrel⟩
    let R : List (Set G) := L.map (fun A ↦ H.subtype '' A)
    let φ : ((i : Fin L.length) → L[i]) ≃ ((i : Fin R.length) → R[i]) :=
      { toFun := fun f i ↦ ⟨H.subtype (f ⟨i.1, by simpa [R] using i.2⟩), by
          have hi : i.1 < L.length := by simpa [R] using i.2
          change _ ∈ R[i.1]; rw [List.getElem_map]; exact ⟨_, (f ⟨i.1, hi⟩).2, rfl⟩⟩
        invFun := fun g i ↦ ⟨⟨(g ⟨i.1, by simp [R]⟩ : G), by
          have hm : (g ⟨i.1, by simp [R]⟩ : G) ∈ H.subtype '' L[i.1] := by
            have := (g ⟨i.1, by simp [R]⟩).2
            change _ ∈ R[i.1]'(by simp [R]) at this; rwa [List.getElem_map] at this
          rcases hm with ⟨x, _, hgx⟩; exact hgx ▸ x.2⟩, by
          have hm : (g ⟨i.1, by simp [R]⟩ : G) ∈ H.subtype '' L[i.1] := by
            have := (g ⟨i.1, by simp [R]⟩).2
            change _ ∈ R[i.1]'(by simp [R]) at this; rwa [List.getElem_map] at this
          rcases hm with ⟨x, hx, hgx⟩
          exact (show (⟨(g ⟨i.1, by simp [R]⟩ : G), _⟩ : H) = x from Subtype.ext hgx.symm) ▸ hx⟩
        left_inv := fun _ ↦ funext fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext rfl }
    have hcomp : listFactorProd R ∘ φ = H.subtype ∘ listFactorProd L := by
      ext f; simp only [Function.comp_apply, listFactorProd_def, map_list_prod]
      congr 1; apply List.ext_getElem (by simp [R]); intro k _ _; simp [φ]
    refine ⟨R, ?_, ?_⟩
    · rw [Set.isSubsetFactorizationOn_iff_injective_and_range, ← Equiv.injective_comp φ,
        ← φ.surjective.range_comp, hcomp, _root_.Set.range_comp, hL.2.range_eq]
      exact ⟨H.subtype_injective.comp hL.1, by simp⟩
    · rw [List.forall₂_map_left_iff]
      exact hrel.imp fun A k ⟨hfin, hnc⟩ ↦
        ⟨hfin.image _, by rwa [_root_.Set.InjOn.ncard_image H.subtype_injective.injOn]⟩
  · rintro ⟨R, hR, hrel⟩
    obtain ⟨L', hL', hsub, hshift⟩ := hR.exists_subset_one_mem H.one_mem
    let L : List (Set H) := L'.map (fun A ↦ (H.subtype ⁻¹' A))
    have hL'_rel : List.Forall₂ (fun A k ↦ A.Finite ∧ A.ncard = k) L' m := by
      rw [List.forall₂_iff_get]
      have hsg := List.forall₂_iff_get.mp hshift; have hrg := List.forall₂_iff_get.mp hrel
      simp only [List.get_eq_getElem] at hsg hrg ⊢
      refine ⟨hsg.1.symm.trans hrg.1, fun i hi1 hi2 ↦ ?_⟩
      obtain ⟨l, r, hB⟩ := hsg.2 i (by omega) hi1
      have hinj : Function.Injective (fun x : G ↦ l * x * r) := fun x y hxy ↦
        mul_left_cancel (mul_right_cancel hxy)
      obtain ⟨hAfin, hAnc⟩ := hrg.2 i (by omega) hi2
      rw [hB]
      exact ⟨hAfin.image _, by rw [← hAnc, _root_.Set.InjOn.ncard_image hinj.injOn]⟩
    refine ⟨L, ?_, ?_⟩
    · let ψ : ((i : Fin L'.length) → L'[i]) ≃ ((i : Fin L.length) → L[i]) :=
        { toFun := fun g i ↦ ⟨⟨(g ⟨i.1, by simpa [L] using i.2⟩ : G),
            (hsub _ (List.getElem_mem (by simpa [L] using i.2))).1
              (g ⟨i.1, by simpa [L] using i.2⟩).2⟩, by
            have hi : i.1 < L'.length := by simpa [L] using i.2
            change _ ∈ L[i.1]; rw [List.getElem_map]
            exact (g ⟨i.1, hi⟩).2⟩
          invFun := fun f i ↦ ⟨(f ⟨i.1, by simp [L]⟩ : H), by
            have := (f ⟨i.1, by simp [L]⟩).2
            change _ ∈ L[i.1]'(by simp [L]) at this; rwa [List.getElem_map] at this⟩
          left_inv := fun _ ↦ funext fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext (Subtype.ext rfl) }
      have hcomp : H.subtype ∘ listFactorProd L ∘ ψ = listFactorProd L' := by
        ext g; simp only [Function.comp_apply, listFactorProd_def, map_list_prod]
        congr 1; apply List.ext_getElem (by simp [L]); intro k _ _; simp [ψ]
      rw [Set.isSubsetFactorizationOn_iff_injective_and_range] at hL'
      rw [isListFactorization_iff, ← Equiv.bijective_comp ψ]
      refine ⟨fun f₁ f₂ hfeq ↦ hL'.1 ?_, fun h ↦ ?_⟩
      · have h1 := congrArg H.subtype hfeq
        change (H.subtype ∘ listFactorProd L ∘ ψ) f₁ = (H.subtype ∘ listFactorProd L ∘ ψ) f₂ at h1
        rwa [hcomp] at h1
      · have hmem : (h : G) ∈ _root_.Set.range (listFactorProd L') := hL'.2.symm ▸ h.2
        obtain ⟨g, hg⟩ := hmem; refine ⟨g, H.subtype_injective ?_⟩
        change (H.subtype ∘ listFactorProd L ∘ ψ) g = (h : G); rw [hcomp, hg]
    · rw [List.forall₂_map_left_iff]; rw [List.forall₂_iff_get] at hL'_rel ⊢
      refine ⟨hL'_rel.1, fun i hi1 hi2 ↦ ?_⟩
      have hAs := (hsub _ (List.getElem_mem hi1)).1
      obtain ⟨hfin, hnc⟩ := hL'_rel.2 i hi1 hi2
      rw [List.get_eq_getElem] at hfin hnc ⊢
      have himg : H.subtype '' (H.subtype ⁻¹' L'[i]) = L'[i] := by
        ext x; simp only [_root_.Set.mem_image, _root_.Set.mem_preimage, Subgroup.coe_subtype,
          Subtype.exists]
        exact ⟨fun ⟨_, _, hx, rfl⟩ ↦ hx, fun hx ↦ ⟨x, hAs hx, hx, rfl⟩⟩
      refine ⟨hfin.preimage H.subtype_injective.injOn, ?_⟩
      rw [← _root_.Set.InjOn.ncard_image H.subtype_injective.injOn, himg, hnc]

private lemma isListFactorization_of_injective_card [Finite G] {L : List (Set G)}
    (hcard : (L.map _root_.Set.ncard).prod = Nat.card G)
    (hinj : Function.Injective (listFactorProd L)) :
    IsListFactorization G L := by
  have hdom : Nat.card ((i : Fin L.length) → L[i]) = Nat.card G := by
    rw [Nat.card_pi, ← hcard, ← List.prod_ofFn]
    congr 1; apply List.ext_getElem (by simp); intro i _ _; simp [_root_.Set.ncard_def]
  exact (Nat.bijective_iff_injective_and_card (listFactorProd L)).mpr ⟨hinj, hdom⟩

/-- **Right-coset injectivity criterion**: if `H ≤ G` has `Nat.card H * (L.map Set.ncard).prod =
Nat.card G` and `f ↦ (listFactorProd L f : G ⧸ H)` is injective, then `L ++ [(H : Set G)]` is a
subset factorization of `G`. -/
theorem isListFactorization_append_subgroup_of_injective_quotient [Finite G] (H : Subgroup G)
    {L : List (Set G)} (_hfin : ∀ i : Fin L.length, (L[i]).Finite)
    (hcard : Nat.card H * (L.map _root_.Set.ncard).prod = Nat.card G)
    (hinj : Function.Injective
      (fun f : (i : Fin L.length) → L[i] ↦ ((listFactorProd L f : G) : G ⧸ H))) :
    IsListFactorization G (L ++ [(H : Set G)]) := by
  have hcard_app : ((L ++ [(H : Set G)]).map _root_.Set.ncard).prod = Nat.card G := by
    rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
      ← Nat.card_coe_set_eq, mul_comm]
    exact hcard
  refine isListFactorization_of_injective_card hcard_app ?_
  rw [← Equiv.injective_comp (appendFactorEquiv L [(H : Set G)]).symm]
  rintro ⟨f₁, h₁⟩ ⟨f₂, h₂⟩ heq
  simp only [Function.comp_apply, listFactorProd_appendFactorEquiv_symm,
    listFactorProd_singleton] at heq
  have hmem : (listFactorProd L f₂)⁻¹ * (listFactorProd L f₁) ∈ H := by
    have : (listFactorProd L f₂)⁻¹ * (listFactorProd L f₁) = (h₂ 0 : G) * (h₁ 0 : G)⁻¹ := by
      calc (listFactorProd L f₂)⁻¹ * (listFactorProd L f₁)
          = (listFactorProd L f₂)⁻¹ * (listFactorProd L f₁ * (h₁ 0 : G)) * (h₁ 0 : G)⁻¹ := by
            simp [mul_assoc]
        _ = (listFactorProd L f₂)⁻¹ * (listFactorProd L f₂ * (h₂ 0 : G)) * (h₁ 0 : G)⁻¹ := by
            rw [heq]
        _ = (h₂ 0 : G) * (h₁ 0 : G)⁻¹ := by simp
    exact this ▸ H.mul_mem (h₂ 0).2 (H.inv_mem (h₁ 0).2)
  have hf : f₁ = f₂ := hinj (QuotientGroup.eq.mpr hmem).symm
  subst hf
  exact Prod.ext rfl (funext fun i ↦ by fin_cases i; exact Subtype.ext (mul_left_cancel heq))

/-- **Left-coset injectivity criterion**: if `H ≤ G` has `Nat.card H * (L.map Set.ncard).prod =
Nat.card G` and `f ↦ ((listFactorProd L f)⁻¹ : G ⧸ H)` is injective, then `(H : Set G) :: L` is a
subset factorization of `G`. -/
theorem isListFactorization_cons_subgroup_of_injective_quotient [Finite G] (H : Subgroup G)
    {L : List (Set G)} (_hfin : ∀ i : Fin L.length, (L[i]).Finite)
    (hcard : Nat.card H * (L.map _root_.Set.ncard).prod = Nat.card G)
    (hinj : Function.Injective
      (fun f : (i : Fin L.length) → L[i] ↦ (((listFactorProd L f : G)⁻¹ : G) : G ⧸ H))) :
    IsListFactorization G ((H : Set G) :: L) := by
  have hcard_cons : (((H : Set G) :: L).map _root_.Set.ncard).prod = Nat.card G := by
    simpa [← Nat.card_coe_set_eq] using hcard
  refine isListFactorization_of_injective_card hcard_cons ?_
  rw [← Equiv.injective_comp (consFactorEquiv (H : Set G) L).symm]
  rintro ⟨h₁, f₁⟩ ⟨h₂, f₂⟩ heq
  simp only [Function.comp_apply, listFactorProd_consFactorEquiv_symm] at heq
  have hmem : ((listFactorProd L f₁)⁻¹)⁻¹ * (listFactorProd L f₂)⁻¹ ∈ H := by
    rw [inv_inv]
    have : listFactorProd L f₁ * (listFactorProd L f₂)⁻¹ = (h₁ : G)⁻¹ * (h₂ : G) := by
      calc listFactorProd L f₁ * (listFactorProd L f₂)⁻¹
          = (h₁ : G)⁻¹ * ((h₁ : G) * listFactorProd L f₁) * (listFactorProd L f₂)⁻¹ := by
            rw [inv_mul_cancel_left]
        _ = (h₁ : G)⁻¹ * ((h₂ : G) * listFactorProd L f₂) * (listFactorProd L f₂)⁻¹ := by
            rw [heq]
        _ = (h₁ : G)⁻¹ * (h₂ : G) := by rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
    exact this ▸ H.mul_mem (H.inv_mem h₁.2) h₂.2
  have hf : f₁ = f₂ := hinj (QuotientGroup.eq.mpr hmem)
  subst hf
  exact Prod.ext (Subtype.ext (mul_right_cancel heq)) rfl

private lemma list_prod_map_inv_reverse {l : List G} :
    (l.reverse.map Inv.inv).prod = l.prod⁻¹ := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append, ih, List.map_singleton,
      List.prod_singleton, List.prod_cons, mul_inv_rev]

/-- Reversing the factor list and inverting each factor preserves global subset factorizations. -/
theorem IsListFactorization.reverse_inv {L : List (Set G)} (hL : IsListFactorization G L) :
    IsListFactorization G (L.reverse.map (fun A ↦ A⁻¹)) := by
  let L' := L.reverse.map (fun A ↦ A⁻¹)
  have hlen : L'.length = L.length := by simp [L']
  let r1 : Fin L.length → Fin L'.length := fun j ↦ Fin.cast hlen.symm j.rev
  let r2 : Fin L'.length → Fin L.length := fun i ↦ (Fin.cast hlen i).rev
  have hr12 : ∀ i, r1 (r2 i) = i := fun i ↦ by ext; simp [r1, r2]
  have hr21 : ∀ j, r2 (r1 j) = j := fun j ↦ by ext; simp [r1, r2]
  have hget1 : ∀ j, L'[r1 j] = (L[j])⁻¹ := fun j ↦ by
    change (L.reverse.map (fun A ↦ A⁻¹))[(r1 j).1] = (L[j])⁻¹
    rw [List.getElem_map, List.getElem_reverse]
    congr 2; simp [r1]; omega
  have hget2 : ∀ i, L[r2 i] = (L'[i])⁻¹ := fun i ↦ by
    have h1 := hget1 (r2 i)
    have h2 : L'[r1 (r2 i)] = L'[i] := congrArg (fun x ↦ L'[x]) (hr12 i)
    rw [h2] at h1; rw [h1, inv_inv]
  let φ : ((i : Fin L'.length) → L'[i]) ≃ ((i : Fin L.length) → L[i]) :=
    { toFun := fun g j ↦
        ⟨(g (r1 j) : G)⁻¹, by rw [← _root_.Set.mem_inv, ← hget1 j]; exact (g _).2⟩
      invFun := fun f i ↦
        ⟨(f (r2 i) : G)⁻¹, by rw [← _root_.Set.mem_inv, ← hget2 i]; exact (f _).2⟩
      left_inv := fun g ↦ funext fun i ↦ Subtype.ext (by
        dsimp only; rw [inv_inv]; exact congrArg (fun x ↦ (g x : G)) (hr12 i))
      right_inv := fun f ↦ funext fun j ↦ Subtype.ext (by
        dsimp only; rw [inv_inv]; exact congrArg (fun x ↦ (f x : G)) (hr21 j)) }
  have hcomp : listFactorProd L' = Inv.inv ∘ listFactorProd L ∘ φ := by
    ext g; simp only [Function.comp_apply, listFactorProd_def]
    have hrev : List.ofFn (fun i : Fin L'.length ↦ (g i : G)) =
        (List.ofFn (fun i : Fin L.length ↦ (φ g i : G))).reverse.map Inv.inv := by
      apply List.ext_getElem (by simp [L'])
      intro k hk1 _
      have hk' : k < L.length := by rw [← hlen]; simpa using hk1
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_reverse, List.length_ofFn, φ]
      have hidx : r1 ⟨L.length - 1 - k, by omega⟩ = ⟨k, by rw [hlen]; exact hk'⟩ := by
        ext; simp only [r1, Fin.val_cast, Fin.val_rev]; omega
      have hinv := congrArg (fun x : Fin L'.length ↦ (g x : G)) hidx
      change (g ⟨k, by rw [hlen]; exact hk'⟩ : G) = ((g (r1 ⟨L.length - 1 - k, by omega⟩) : G)⁻¹)⁻¹
      rw [inv_inv, hinv]
    rw [hrev, list_prod_map_inv_reverse]
  rw [isListFactorization_iff, hcomp]
  exact (Equiv.inv G).bijective.comp (hL.comp φ.bijective)

/-- Reversing the shape list preserves `PaperLib.Group.HasShapeFactorization`. -/
theorem HasShapeFactorization.reverse {m : List ℕ} (h : HasShapeFactorization G m) :
    HasShapeFactorization G m.reverse := by
  obtain ⟨L, hL, hrel⟩ := h
  refine ⟨L.reverse.map (fun A ↦ A⁻¹), hL.reverse_inv, ?_⟩
  rw [List.forall₂_map_left_iff]
  refine (List.forall₂_reverse_iff.mpr hrel).imp fun A k ⟨hfin, hnc⟩ ↦ ?_
  rw [← _root_.Set.image_inv_eq_inv]
  exact ⟨hfin.image _, by rwa [_root_.Set.InjOn.ncard_image inv_injective.injOn]⟩

/-- A group `G` admits a shape factorization of shape `m.reverse` iff it admits one of shape `m`. -/
theorem hasShapeFactorization_reverse_iff {m : List ℕ} :
    HasShapeFactorization G m.reverse ↔ HasShapeFactorization G m :=
  ⟨fun h ↦ by simpa using h.reverse, HasShapeFactorization.reverse⟩

end FactorAlgebra

end Group

end PaperLib
