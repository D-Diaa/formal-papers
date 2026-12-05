/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.SudokuStackStructure
public import Mathlib.Algebra.Ring.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.StructuralDecomposition.SudokuPureOrbits

/-!
# Weighted Key Trees, Sorted-Key Orbit Coverings, and Mixed-Mixed Sudoku Decomposition

This module develops (under standard Lean axioms) general polymorphic infrastructure for strictly
sorted key lists (`strictSortedBy`, `boundaryLt`), lexicographic base-`B` triple keys,
boolean-and-additive fold combinators (`combBoolAdd`, `foldBoolAdd`, `foldFin4`, `foldFin6`),
indexed finite-group orbit coverings (`card_orbit_eq_of_stab_mul`,
`sum_eq_of_indexed_orbit_cover`), association-list canonicalization (`lookupCanon`), and weighted
key trees (`WeightedKeyTree`) supporting chunked insertion and merge proofs over any
`NonAssocSemiring`.

Specializing to $9 \times 9$ Sudoku enumeration, `Sudoku.sum_mixedMixed_orbits` covers all
Mixed-Mixed ordered stacks (166 `Matrix.FullStab`-orbits of 15,120 ordered stacks, reduced via 42
swap symmetries to 124 unique representatives), and `Sudoku.sudokuTensorSum_eq_orbits` combines
them with `Matrix.sum_purePure_orbits` and `Matrix.sum_pureMixed_orbits` into the master orbit
decomposition of `Matrix.sudokuTensorSum`.

## Main definitions

* `strictSortedBy`, `boundaryLt`, `baseLex3Key`, `finLex3Key`
* `combBoolAdd`, `foldBoolAdd`, `foldFin4`, `foldFin6`, `lookupCanon`
* `WeightedKeyTree`, `WeightedKeyTree.eval`, `WeightedKeyTree.insertBy`,
  `WeightedKeyTree.isZeroBy`, `WeightedKeyTree.sameKeysBy`, `WeightedKeyTree.zipAdd`,
  `WeightedKeyTree.zipAddList`, `WeightedKeyTree.insertListBy`

## Main results

* `strictSortedBy_append`, `strictSortedBy_flatten`, `strictSortedBy_pairwise`,
  `strictSortedBy_map_nodup`, `strictSortedBy_natKey_nodup`
* `baseLex3Key_inj`, `finLex3Key_inj`, `foldBoolAdd_spec`, `foldFin4_spec`, `foldFin6_spec`,
  `card_orbit_eq_of_stab_mul`, `sum_eq_of_indexed_orbit_cover`, `eval_lookupCanon`
* `WeightedKeyTree.eval_insertBy`, `WeightedKeyTree.eval_of_isZeroBy`,
  `WeightedKeyTree.eval_zipAdd`, `WeightedKeyTree.eval_zipAddList`,
  `WeightedKeyTree.eval_insertListBy`, `WeightedKeyTree.sum_flatten_eq_of_merge`
* `Sudoku.sum_mixedMixed_orbits`, `Sudoku.sudokuTensorSum_eq_orbits`

## References

* Richard P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 1997,
  DOI: 10.1017/cbo9780511805967.
* László Lovász, *Combinatorial Problems and Exercises*, Elsevier, 1993,
  DOI: 10.1016/c2009-0-09109-0.
* R. A. Bailey, Peter J. Cameron, and Robert Connelly, "Sudoku, Gerechte Designs, Resolutions,
  Affine Space, Spreads, Reguli, and Hamming Codes", *The American Mathematical Monthly*, Vol. 115,
  No. 5 (2008), pp. 383–404, DOI: 10.1080/00029890.2008.11920542.
* Gary McGuire, Bastian Tugemann, and Gilles Civario, "There Is No 16-Clue Sudoku: Solving the
  Sudoku Minimum Number of Clues Problem via Hitting Set Enumeration", *Experimental
  Mathematics*, Vol. 23, No. 2 (2014), pp. 190–217, DOI: 10.1080/10586458.2013.870056.
-/

public section

namespace PaperLib.Combinatorics.StructuralDecomposition

section SortedLists

/-- Predicate checking whether a list is strictly sorted according to a boolean comparator `lt`. -/
@[expose] def strictSortedBy {α : Type*} (lt : α → α → Bool) : List α → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => lt a b && strictSortedBy lt (b :: rest)

@[simp] theorem strictSortedBy_nil {α : Type*} (lt : α → α → Bool) :
    strictSortedBy lt [] = true := rfl

@[simp] theorem strictSortedBy_singleton {α : Type*} (lt : α → α → Bool) (a : α) :
    strictSortedBy lt [a] = true := rfl

@[simp] theorem strictSortedBy_cons_cons {α : Type*} (lt : α → α → Bool)
    (a b : α) (rest : List α) :
    strictSortedBy lt (a :: b :: rest) = (lt a b && strictSortedBy lt (b :: rest)) := rfl

/-- Boundary comparison `lt` between optional endpoints of adjacent list chunks, defaulting to
`true` when either endpoint is `none`. -/
@[expose] def boundaryLt {α : Type*} (lt : α → α → Bool) : Option α → Option α → Bool
  | some a, some b => lt a b
  | _, _ => true

@[simp] theorem boundaryLt_none_left {α : Type*} (lt : α → α → Bool) (y : Option α) :
    boundaryLt lt none y = true := rfl

@[simp] theorem boundaryLt_none_right {α : Type*} (lt : α → α → Bool) (x : Option α) :
    boundaryLt lt x none = true := by cases x <;> rfl

@[simp] theorem boundaryLt_some_some {α : Type*} (lt : α → α → Bool) (a b : α) :
    boundaryLt lt (some a) (some b) = lt a b := rfl

/-- Appending two `strictSortedBy lt` lists preserves `strictSortedBy lt` when the boundary
between `L₁.getLast?` and `L₂.head?` satisfies `boundaryLt lt`. -/
theorem strictSortedBy_append {α : Type*} (lt : α → α → Bool) (L₁ L₂ : List α)
    (h1 : strictSortedBy lt L₁ = true) (h2 : strictSortedBy lt L₂ = true)
    (hb : boundaryLt lt L₁.getLast? L₂.head? = true) :
    strictSortedBy lt (L₁ ++ L₂) = true := by
  induction L₁ with
  | nil => exact h2
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases L₂ with
      | nil => exact h1
      | cons b rest₂ =>
        simp only [List.getLast?_singleton, List.head?_cons, boundaryLt_some_some] at hb
        simp only [List.singleton_append, strictSortedBy_cons_cons, Bool.and_eq_true]
        exact ⟨hb, h2⟩
    | cons c rest' =>
      simp only [strictSortedBy_cons_cons, Bool.and_eq_true] at h1
      simp only [List.getLast?_cons_cons] at hb
      simp only [List.cons_append, strictSortedBy_cons_cons, Bool.and_eq_true]
      exact ⟨h1.1, ih h1.2 hb⟩

private lemma head?_flatten_cons {α : Type*} (c : List α) (rest : List (List α))
    (hc : !c.isEmpty = true) : (c :: rest).flatten.head? = c.head? := by
  cases c with | nil => simp at hc | cons x xs => simp

/-- Flattening a list of non-empty `strictSortedBy lt` chunks whose adjacent chunk boundaries
satisfy `boundaryLt lt c₁.getLast? c₂.head?` produces a `strictSortedBy lt` list. -/
theorem strictSortedBy_flatten {α : Type*} (lt : α → α → Bool) (L : List (List α))
    (hchunks : L.all (fun ch ↦ !ch.isEmpty && strictSortedBy lt ch) = true)
    (hadj : strictSortedBy (fun c₁ c₂ ↦ boundaryLt lt c₁.getLast? c₂.head?) L = true) :
    strictSortedBy lt L.flatten = true := by
  induction L with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hchunks
    rcases hchunks with ⟨⟨_, hcs⟩, hrest⟩
    cases rest with
    | nil => simpa using hcs
    | cons d rest' =>
      simp only [strictSortedBy_cons_cons, Bool.and_eq_true] at hadj
      have hflat := ih hrest hadj.2
      simp only [List.all_cons, Bool.and_eq_true] at hrest
      have hhead : (d :: rest').flatten.head? = d.head? := head?_flatten_cons d rest' hrest.1.1
      rw [List.flatten_cons]
      exact strictSortedBy_append lt c (d :: rest').flatten hcs hflat (hhead ▸ hadj.1)

/-- A `strictSortedBy lt` list is `List.Pairwise` for `(lt · · = true)` when `lt` is
transitive. -/
theorem strictSortedBy_pairwise {α : Type*} (lt : α → α → Bool)
    (htrans : ∀ {a b c : α}, lt a b = true → lt b c = true → lt a c = true)
    (L : List α) (h : strictSortedBy lt L = true) :
    L.Pairwise (fun a b ↦ lt a b = true) := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    cases rest with
    | nil => exact List.pairwise_singleton _ _
    | cons b rest' =>
      simp only [strictSortedBy_cons_cons, Bool.and_eq_true] at h
      have hih := ih h.2
      rw [List.pairwise_cons]
      refine ⟨fun x hx ↦ ?_, hih⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h.1
      · exact htrans h.1 ((List.pairwise_cons.mp hih).1 x hx')

/-- Mapping a key function `key` over a `strictSortedBy lt` list yields a `Nodup` list when
`lt` is transitive and separates `key` values. -/
theorem strictSortedBy_map_nodup {α β : Type*} (lt : α → α → Bool) (key : α → β)
    (htrans : ∀ {a b c : α}, lt a b = true → lt b c = true → lt a c = true)
    (hne : ∀ {a b : α}, lt a b = true → key a ≠ key b)
    (L : List α) (h : strictSortedBy lt L = true) : (L.map key).Nodup :=
  List.pairwise_map.mpr ((strictSortedBy_pairwise lt htrans L h).imp fun hlt ↦ hne hlt)

/-- A list sorted strictly by a natural-number key `key : α → ℕ` has `Nodup` mapped keys. -/
theorem strictSortedBy_natKey_nodup {α : Type*} (key : α → ℕ) (L : List α)
    (h : strictSortedBy (fun a b ↦ Nat.blt (key a) (key b)) L = true) :
    (L.map key).Nodup :=
  strictSortedBy_map_nodup (fun a b ↦ Nat.blt (key a) (key b)) key
    (fun hab hbc ↦ by simp only [Nat.blt_eq] at hab hbc ⊢; exact lt_trans hab hbc)
    (fun hab ↦ by simp only [Nat.blt_eq] at hab; exact Nat.ne_of_lt hab) L h

end SortedLists

section KeyAndFoldHelpers

/-- Lexicographic base-`B` natural-number key for an ordered triple `(a, b, c)`. -/
@[expose] def baseLex3Key (B a b c : ℕ) : ℕ := B * B * a + B * b + c

/-- Lexicographic base-`B` natural-number key for a triple in `Fin B × Fin B × Fin B`. -/
@[expose] def finLex3Key {B : ℕ} (s : Fin B × Fin B × Fin B) : ℕ :=
  baseLex3Key B s.1.val s.2.1.val s.2.2.val

/-- Injectivity of `baseLex3Key B` on triples whose last two coordinates are strictly below `B`. -/
theorem baseLex3Key_inj {B a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (hb₁ : b₁ < B) (hc₁ : c₁ < B) (hb₂ : b₂ < B) (hc₂ : c₂ < B)
    (h : baseLex3Key B a₁ b₁ c₁ = baseLex3Key B a₂ b₂ c₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have hB : 0 < B := Nat.zero_lt_of_lt hc₁
  have h' : B * (B * a₁ + b₁) + c₁ = B * (B * a₂ + b₂) + c₂ := by
    simp only [baseLex3Key] at h; ring_nf at h ⊢; exact h
  have hc : c₁ = c₂ := by
    have hm := congrArg (· % B) h'
    simpa [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hc₁, Nat.mod_eq_of_lt hc₂] using hm
  have h12 : B * a₁ + b₁ = B * a₂ + b₂ := by
    have hd := congrArg (· / B) h'
    simpa [Nat.mul_add_div hB, Nat.div_eq_of_lt hc₁, Nat.div_eq_of_lt hc₂] using hd
  have hb : b₁ = b₂ := by
    have hm := congrArg (· % B) h12
    simpa [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hb₁, Nat.mod_eq_of_lt hb₂] using hm
  have ha : a₁ = a₂ := by
    have hd := congrArg (· / B) h12
    simpa [Nat.mul_add_div hB, Nat.div_eq_of_lt hb₁, Nat.div_eq_of_lt hb₂] using hd
  exact ⟨ha, hb, hc⟩

/-- Injectivity of `finLex3Key` on `Fin B × Fin B × Fin B`. -/
theorem finLex3Key_inj {B : ℕ} : Function.Injective (finLex3Key (B := B)) := by
  intro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
  obtain ⟨ha, hb, hc⟩ := baseLex3Key_inj b₁.isLt c₁.isLt b₂.isLt c₂.isLt h
  exact Prod.ext (Fin.ext ha) (Prod.ext (Fin.ext hb) (Fin.ext hc))

/-- Combine two `(ok, count)` pairs by boolean conjunction and additive accumulation. -/
@[expose] def combBoolAdd {M : Type*} [Add M] (p q : Bool × M) : Bool × M :=
  (p.1 && q.1, p.2 + q.2)

@[simp] theorem combBoolAdd_fst {M : Type*} [Add M] (p q : Bool × M) :
    (combBoolAdd p q).1 = (p.1 && q.1) := rfl

@[simp] theorem combBoolAdd_snd {M : Type*} [Add M] (p q : Bool × M) :
    (combBoolAdd p q).2 = p.2 + q.2 := rfl

/-- Fold a list of `(ok, weight)` pairs by boolean conjunction and additive accumulation. -/
@[expose] def foldBoolAdd {M : Type*} [AddCommMonoid M] : List (Bool × M) → Bool × M
  | [] => (true, 0)
  | p :: rest => combBoolAdd p (foldBoolAdd rest)

@[simp] theorem foldBoolAdd_nil {M : Type*} [AddCommMonoid M] :
    foldBoolAdd ([] : List (Bool × M)) = (true, 0) := rfl

@[simp] theorem foldBoolAdd_cons {M : Type*} [AddCommMonoid M]
    (p : Bool × M) (rest : List (Bool × M)) :
    foldBoolAdd (p :: rest) = combBoolAdd p (foldBoolAdd rest) := rfl

/-- `foldBoolAdd L` tracks universal satisfaction of `.1` and the sum of `.2`. -/
theorem foldBoolAdd_spec {M : Type*} [AddCommMonoid M] (L : List (Bool × M)) :
    ((foldBoolAdd L).1 = true ↔ ∀ p ∈ L, p.1 = true) ∧
      (foldBoolAdd L).2 = (L.map Prod.snd).sum := by
  induction L with
  | nil => simp
  | cons p rest ih =>
    simp only [foldBoolAdd_cons, combBoolAdd_fst, combBoolAdd_snd, Bool.and_eq_true,
      List.mem_cons, forall_eq_or_imp, List.map_cons, List.sum_cons, ih, and_self]

/-- Balanced `Fin 4` fold of `(ok, weight)` pairs via `combBoolAdd`. -/
@[expose] def foldFin4 {M : Type*} [Add M] (f : Fin 4 → Bool × M) : Bool × M :=
  combBoolAdd (combBoolAdd (f 0) (f 1)) (combBoolAdd (f 2) (f 3))

/-- `foldFin4 f` tracks `∀ i : Fin 4, (f i).1 = true` and `∑ i : Fin 4, (f i).2`. -/
theorem foldFin4_spec {M : Type*} [AddCommMonoid M] (f : Fin 4 → Bool × M) :
    ((foldFin4 f).1 = true ↔ ∀ i : Fin 4, (f i).1 = true) ∧
      (foldFin4 f).2 = ∑ i : Fin 4, (f i).2 := by
  constructor
  · simp only [foldFin4, combBoolAdd, Bool.and_eq_true]
    refine ⟨fun h i ↦ ?_, fun h ↦ ⟨⟨h 0, h 1⟩, ⟨h 2, h 3⟩⟩⟩
    fin_cases i
    · exact h.1.1
    · exact h.1.2
    · exact h.2.1
    · exact h.2.2
  · simp only [foldFin4, combBoolAdd, Fin.sum_univ_four, add_assoc]

/-- Balanced `Fin 6` fold of `(ok, weight)` pairs via `combBoolAdd`. -/
@[expose] def foldFin6 {M : Type*} [Add M] (f : Fin 6 → Bool × M) : Bool × M :=
  combBoolAdd (combBoolAdd (f 0) (f 1))
    (combBoolAdd (combBoolAdd (f 2) (f 3)) (combBoolAdd (f 4) (f 5)))

/-- `foldFin6 f` tracks `∀ i : Fin 6, (f i).1 = true` and `∑ i : Fin 6, (f i).2`. -/
theorem foldFin6_spec {M : Type*} [AddCommMonoid M] (f : Fin 6 → Bool × M) :
    ((foldFin6 f).1 = true ↔ ∀ i : Fin 6, (f i).1 = true) ∧
      (foldFin6 f).2 = ∑ i : Fin 6, (f i).2 := by
  constructor
  · simp only [foldFin6, combBoolAdd, Bool.and_eq_true]
    refine ⟨fun h i ↦ ?_, fun h ↦ ⟨⟨h 0, h 1⟩, ⟨⟨h 2, h 3⟩, ⟨h 4, h 5⟩⟩⟩⟩
    fin_cases i
    · exact h.1.1
    · exact h.1.2
    · exact h.2.1.1
    · exact h.2.1.2
    · exact h.2.2.1
    · exact h.2.2.2
  · simp only [foldFin6, combBoolAdd, Fin.sum_univ_six, add_assoc]

/-- Finite-group orbit cardinality deduced from a stabilizer cardinality and product identity
`stabCard * orbCard = Fintype.card G`. -/
theorem card_orbit_eq_of_stab_mul {G α : Type*} [Group G] [Fintype G] [DecidableEq α]
    (act : G → α → α) (hone : ∀ x, act 1 x = x)
    (hmul : ∀ g₁ g₂ x, act (g₁ * g₂) x = act g₁ (act g₂ x))
    (x : α) {stabCard orbCard : ℕ}
    (hstab : (Finset.univ.filter fun g : G ↦ act g x = x).card = stabCard)
    (hmul_eq : stabCard * orbCard = Fintype.card G) :
    (Finset.univ.image fun g : G ↦ act g x).card = orbCard := by
  have hos := Matrix.card_orbit_mul_card_stab act hone hmul x
  rw [hstab] at hos
  have hpos : 0 < stabCard := by
    rw [← hstab]
    exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, hone x⟩⟩
  exact Nat.eq_of_mul_eq_mul_right hpos (hos.trans (by rw [mul_comm, hmul_eq]))

/-- Orbit covering identity for a finite group action parameterized by a finite bijection
`enum : ι → G` and a list of certificate items sorted strictly by `itemKey`. -/
theorem sum_eq_of_indexed_orbit_cover {G α ι γ : Type*}
    [Group G] [Fintype G] [DecidableEq α] [Fintype ι]
    (act : G → α → α) (enum : ι → G) (key : α → ℕ)
    (Target : Finset α) (F : α → ℕ)
    (hone : ∀ x, act 1 x = x) (hmul : ∀ g₁ g₂ x, act (g₁ * g₂) x = act g₁ (act g₂ x))
    (hclosed : ∀ g x, x ∈ Target → act g x ∈ Target)
    (hinv : ∀ g x, F (act g x) = F x) (henum : Function.Bijective enum)
    (items : List γ) (rep : γ → α) (itemKey stabCard orbCard : γ → ℕ)
    (hsorted : strictSortedBy (fun a b ↦ Nat.blt (itemKey a) (itemKey b)) items = true)
    (hgood : ∀ c ∈ items, rep c ∈ Target ∧ key (rep c) = itemKey c ∧
      (∀ i : ι, key (rep c) ≤ key (act (enum i) (rep c))) ∧
      (Finset.univ.filter fun i : ι ↦ act (enum i) (rep c) = rep c).card = stabCard c ∧
      stabCard c * orbCard c = Fintype.card G)
    (hsum : (items.map orbCard).sum = Target.card) :
    (∑ x ∈ Target, F x) = (items.map fun c ↦ orbCard c * F (rep c)).sum := by
  let L : List (α × ℕ) := items.map fun c ↦ (rep c, orbCard c)
  have hndKey : (items.map itemKey).Nodup := strictSortedBy_natKey_nodup itemKey items hsorted
  have hnd : (L.map fun p ↦ key p.1).Nodup := by
    have hmap : (L.map fun p ↦ key p.1) = items.map itemKey := by
      simp only [L, List.map_map, Function.comp_def]
      exact List.map_congr_left fun c hc ↦ (hgood c hc).2.1
    rw [hmap]; exact hndKey
  have hLgood : ∀ p ∈ L, p.1 ∈ Target ∧ (∀ g : G, key p.1 ≤ key (act g p.1)) ∧
      (Finset.univ.image fun g : G ↦ act g p.1).card = p.2 := by
    intro p hp; rcases List.mem_map.mp hp with ⟨c, hc, rfl⟩
    obtain ⟨hmem, _, hmin, hstab, hmul_c⟩ := hgood c hc
    have hminG : ∀ g : G, key (rep c) ≤ key (act g (rep c)) := fun g ↦ by
      obtain ⟨i, rfl⟩ := henum.2 g; exact hmin i
    have hstabG : (Finset.univ.filter fun g : G ↦ act g (rep c) = rep c).card = stabCard c := by
      rw [← hstab, Finset.card_filter, Finset.card_filter]
      exact (Fintype.sum_equiv (Equiv.ofBijective enum henum) _ _ fun _ ↦ rfl).symm
    exact ⟨hmem, hminG, card_orbit_eq_of_stab_mul act hone hmul (rep c) hstabG hmul_c⟩
  have hLsum : (L.map Prod.snd).sum = Target.card := by
    simpa [L, List.map_map, Function.comp_def] using hsum
  have hcov := Matrix.sum_eq_of_orbit_cover act key Target F hone hmul hclosed hinv L hnd
    hLgood hLsum
  simpa [L, List.map_map, Function.comp_def] using hcov

end KeyAndFoldHelpers

section AssociationCanon

/-- Look up the first canonical target `dst b` matching `beq k (src b) = true` in `wits`,
defaulting to `k`. -/
@[expose] def lookupCanon {κ β : Type*} (beq : κ → κ → Bool) (src dst : β → κ) (k : κ) :
    List β → κ
  | [] => k
  | b :: rest => if beq k (src b) then dst b else lookupCanon beq src dst k rest

@[simp] theorem lookupCanon_nil {κ β : Type*} (beq : κ → κ → Bool) (src dst : β → κ) (k : κ) :
    lookupCanon beq src dst k [] = k := rfl

@[simp] theorem lookupCanon_cons {κ β : Type*} (beq : κ → κ → Bool) (src dst : β → κ) (k : κ)
    (b : β) (rest : List β) :
    lookupCanon beq src dst k (b :: rest) =
      if beq k (src b) then dst b else lookupCanon beq src dst k rest := rfl

/-- Any function `F` invariant on all replacement rules `b ∈ wits` is invariant under
`lookupCanon`. -/
theorem eval_lookupCanon {κ β : Type*} {M : Sort*} (beq : κ → κ → Bool) (src dst : β → κ)
    (F : κ → M) (hbeq : ∀ {x y : κ}, beq x y = true → x = y) (wits : List β)
    (hw : ∀ b ∈ wits, F (dst b) = F (src b)) (k : κ) :
    F (lookupCanon beq src dst k wits) = F k := by
  induction wits with
  | nil => rfl
  | cons b rest ih =>
    simp only [lookupCanon_cons]
    split_ifs with h
    · rw [hbeq h]; exact hw b (List.mem_cons_self ..)
    · exact ih fun q hq ↦ hw q (List.mem_cons_of_mem _ hq)

end AssociationCanon

section WeightedKeyTrees

universe u v

/-- Binary tree indexed by keys `κ` with weights in `R`. -/
inductive WeightedKeyTree (κ : Type u) (R : Type v) : Type (max u v)
  | empty
  | node (key : κ) (weight : R) (left right : WeightedKeyTree κ R)
  deriving DecidableEq, Repr

namespace WeightedKeyTree

/-- Evaluate a `WeightedKeyTree` against `F : κ → R` as the sum of `weight * F key`. -/
@[expose] def eval {κ : Type u} {R : Type v} [Add R] [Mul R] [Zero R] (F : κ → R) :
    WeightedKeyTree κ R → R
  | .empty => 0
  | .node k c l r => eval F l + c * F k + eval F r

@[simp] theorem eval_empty {κ : Type u} {R : Type v} [Add R] [Mul R] [Zero R] (F : κ → R) :
    eval F (.empty : WeightedKeyTree κ R) = 0 := rfl

@[simp] theorem eval_node {κ : Type u} {R : Type v} [Add R] [Mul R] [Zero R] (F : κ → R)
    (k : κ) (c : R) (l r : WeightedKeyTree κ R) :
    eval F (.node k c l r) = eval F l + c * F k + eval F r := rfl

/-- Insert `(k, c)` into a `WeightedKeyTree` using `lt` and `beq`, adding `c` on key match. -/
@[expose] def insertBy {κ : Type u} {R : Type v} [Add R] (lt beq : κ → κ → Bool)
    (k : κ) (c : R) : WeightedKeyTree κ R → WeightedKeyTree κ R
  | .empty => .node k c .empty .empty
  | .node k' d l r =>
      if lt k k' then .node k' d (insertBy lt beq k c l) r
      else if lt k' k then .node k' d l (insertBy lt beq k c r)
      else if beq k k' then .node k' (d + c) l r
      else .node k' d l (insertBy lt beq k c r)

/-- Evaluating `insertBy lt beq k c t` adds `c * F k` to `eval F t` over any `NonAssocSemiring`. -/
theorem eval_insertBy {κ : Type u} {R : Type v} [NonAssocSemiring R]
    (lt beq : κ → κ → Bool) (hbeq : ∀ {x y : κ}, beq x y = true → x = y)
    (F : κ → R) (k : κ) (c : R) (t : WeightedKeyTree κ R) :
    eval F (insertBy lt beq k c t) = eval F t + c * F k := by
  induction t with
  | empty => simp [insertBy]
  | node k' d l r ihl ihr =>
    simp only [insertBy]
    split_ifs with h1 h2 h3
    · simp only [eval_node, ihl]
      rw [add_right_comm (eval F l) (c * F k) (d * F k'),
        add_right_comm (eval F l + d * F k') (c * F k) (eval F r)]
    · simp only [eval_node, ihr, add_assoc]
    · obtain rfl : k = k' := hbeq h3
      simp only [eval_node, add_mul]
      rw [add_assoc, add_assoc, add_comm (c * F k) (eval F r), ← add_assoc, ← add_assoc]
    · simp only [eval_node, ihr, add_assoc]

/-- Boolean check whether every node weight in a `WeightedKeyTree` satisfies `isZ`. -/
@[expose] def isZeroBy {κ : Type u} {R : Type v} (isZ : R → Bool) :
    WeightedKeyTree κ R → Bool
  | .empty => true
  | .node _ c l r => isZ c && isZeroBy isZ l && isZeroBy isZ r

@[simp] theorem isZeroBy_empty {κ : Type u} {R : Type v} (isZ : R → Bool) :
    isZeroBy isZ (.empty : WeightedKeyTree κ R) = true := rfl

@[simp] theorem isZeroBy_node {κ : Type u} {R : Type v} (isZ : R → Bool)
    (k : κ) (c : R) (l r : WeightedKeyTree κ R) :
    isZeroBy isZ (.node k c l r) = (isZ c && isZeroBy isZ l && isZeroBy isZ r) := rfl

/-- Any tree satisfying `isZeroBy isZ = true` evaluates to `0` when `isZ c = true → c = 0`. -/
theorem eval_of_isZeroBy {κ : Type u} {R : Type v} [NonAssocSemiring R]
    (isZ : R → Bool) (hisZ : ∀ {c : R}, isZ c = true → c = 0)
    (F : κ → R) (t : WeightedKeyTree κ R) (ht : isZeroBy isZ t = true) : eval F t = 0 := by
  induction t with
  | empty => rfl
  | node k c l r ihl ihr =>
    simp only [isZeroBy_node, Bool.and_eq_true] at ht
    simp only [eval_node, hisZ ht.1.1, zero_mul, ihl ht.1.2, ihr ht.2, add_zero]

/-- Structural key-shape equality between two `WeightedKeyTree`s modulo `beq`. -/
@[expose] def sameKeysBy {κ : Type u} {R : Type v} (beq : κ → κ → Bool) :
    WeightedKeyTree κ R → WeightedKeyTree κ R → Bool
  | .empty, .empty => true
  | .node k₁ _ l₁ r₁, .node k₂ _ l₂ r₂ =>
      beq k₁ k₂ && sameKeysBy beq l₁ l₂ && sameKeysBy beq r₁ r₂
  | _, _ => false

@[simp] theorem sameKeysBy_empty_empty {κ : Type u} {R : Type v} (beq : κ → κ → Bool) :
    sameKeysBy beq (.empty : WeightedKeyTree κ R) .empty = true := rfl

@[simp] theorem sameKeysBy_empty_node {κ : Type u} {R : Type v} (beq : κ → κ → Bool)
    (k : κ) (c : R) (l r : WeightedKeyTree κ R) :
    sameKeysBy beq .empty (.node k c l r) = false := rfl

@[simp] theorem sameKeysBy_node_empty {κ : Type u} {R : Type v} (beq : κ → κ → Bool)
    (k : κ) (c : R) (l r : WeightedKeyTree κ R) :
    sameKeysBy beq (.node k c l r) .empty = false := rfl

@[simp] theorem sameKeysBy_node_node {κ : Type u} {R : Type v} (beq : κ → κ → Bool)
    (k₁ k₂ : κ) (c₁ c₂ : R) (l₁ r₁ l₂ r₂ : WeightedKeyTree κ R) :
    sameKeysBy beq (.node k₁ c₁ l₁ r₁) (.node k₂ c₂ l₂ r₂) =
      (beq k₁ k₂ && sameKeysBy beq l₁ l₂ && sameKeysBy beq r₁ r₂) := rfl

/-- Symmetry of `sameKeysBy beq` when `beq` is symmetric. -/
theorem sameKeysBy_symm {κ : Type u} {R : Type v} (beq : κ → κ → Bool)
    (hbeq : ∀ {x y : κ}, beq x y = true → beq y x = true)
    (a b : WeightedKeyTree κ R) (h : sameKeysBy beq a b = true) :
    sameKeysBy beq b a = true := by
  induction a generalizing b with
  | empty => cases b with | empty => rfl | node => simp at h
  | node k₁ c₁ l₁ r₁ ihl ihr =>
    cases b with
    | empty => simp at h
    | node k₂ c₂ l₂ r₂ =>
      simp only [sameKeysBy_node_node, Bool.and_eq_true] at h ⊢
      exact ⟨⟨hbeq h.1.1, ihl l₂ h.1.2⟩, ihr r₂ h.2⟩

/-- Transitivity of `sameKeysBy beq` when `beq` is transitive. -/
theorem sameKeysBy_trans {κ : Type u} {R : Type v} (beq : κ → κ → Bool)
    (hbeq : ∀ {x y z : κ}, beq x y = true → beq y z = true → beq x z = true)
    (a b c : WeightedKeyTree κ R)
    (hab : sameKeysBy beq a b = true) (hbc : sameKeysBy beq b c = true) :
    sameKeysBy beq a c = true := by
  induction a generalizing b c with
  | empty => cases b with | empty => exact hbc | node => simp at hab
  | node k₁ c₁ l₁ r₁ ihl ihr =>
    cases b with
    | empty => simp at hab
    | node k₂ c₂ l₂ r₂ =>
      cases c with
      | empty => simp at hbc
      | node k₃ c₃ l₃ r₃ =>
        simp only [sameKeysBy_node_node, Bool.and_eq_true] at hab hbc ⊢
        exact ⟨⟨hbeq hab.1.1 hbc.1.1, ihl l₂ l₃ hab.1.2 hbc.1.2⟩, ihr r₂ r₃ hab.2 hbc.2⟩

private lemma sameKeysBy_refl {κ : Type u} {R : Type v} (beq : κ → κ → Bool)
    (hbeq : ∀ x : κ, beq x x = true) (t : WeightedKeyTree κ R) :
    sameKeysBy beq t t = true := by
  induction t with
  | empty => rfl
  | node k c l r ihl ihr =>
    simp only [sameKeysBy_node_node, Bool.and_eq_true]; exact ⟨⟨hbeq k, ihl⟩, ihr⟩

/-- Pointwise addition of weights on two structurally matching `WeightedKeyTree`s. -/
@[expose] def zipAdd {κ : Type u} {R : Type v} [Add R] :
    WeightedKeyTree κ R → WeightedKeyTree κ R → WeightedKeyTree κ R
  | .node k₁ c₁ l₁ r₁, .node _ c₂ l₂ r₂ => .node k₁ (c₁ + c₂) (zipAdd l₁ l₂) (zipAdd r₁ r₂)
  | t₁, _ => t₁

@[simp] theorem zipAdd_empty_left {κ : Type u} {R : Type v} [Add R] (t : WeightedKeyTree κ R) :
    zipAdd .empty t = .empty := by cases t <;> rfl

@[simp] theorem zipAdd_empty_right {κ : Type u} {R : Type v} [Add R] (t : WeightedKeyTree κ R) :
    zipAdd t .empty = t := by cases t <;> rfl

@[simp] theorem zipAdd_node_node {κ : Type u} {R : Type v} [Add R]
    (k₁ k₂ : κ) (c₁ c₂ : R) (l₁ r₁ l₂ r₂ : WeightedKeyTree κ R) :
    zipAdd (.node k₁ c₁ l₁ r₁) (.node k₂ c₂ l₂ r₂) =
      .node k₁ (c₁ + c₂) (zipAdd l₁ l₂) (zipAdd r₁ r₂) := rfl

/-- `eval` distributes over `zipAdd` whenever the two trees have `sameKeysBy beq = true`. -/
theorem eval_zipAdd {κ : Type u} {R : Type v} [NonAssocSemiring R]
    (beq : κ → κ → Bool) (hbeq : ∀ {x y : κ}, beq x y = true → x = y)
    (F : κ → R) (t₁ t₂ : WeightedKeyTree κ R) (h : sameKeysBy beq t₁ t₂ = true) :
    eval F (zipAdd t₁ t₂) = eval F t₁ + eval F t₂ := by
  induction t₁ generalizing t₂ with
  | empty => cases t₂ with | empty => simp | node => simp at h
  | node k₁ c₁ l₁ r₁ ihl ihr =>
    cases t₂ with
    | empty => simp at h
    | node k₂ c₂ l₂ r₂ =>
      simp only [sameKeysBy_node_node, Bool.and_eq_true] at h
      obtain rfl : k₁ = k₂ := hbeq h.1.1
      simp only [zipAdd_node_node, eval_node, ihl l₂ h.1.2, ihr r₂ h.2, add_mul]
      calc
        eval F l₁ + eval F l₂ + (c₁ * F k₁ + c₂ * F k₁) + (eval F r₁ + eval F r₂)
          = eval F l₁ + (eval F l₂ + (c₁ * F k₁ + c₂ * F k₁)) + (eval F r₁ + eval F r₂) := by
              rw [add_assoc (eval F l₁)]
        _ = eval F l₁ + (c₁ * F k₁ + (eval F l₂ + c₂ * F k₁)) + (eval F r₁ + eval F r₂) := by
              rw [← add_assoc (eval F l₂), add_comm (eval F l₂) (c₁ * F k₁), add_assoc (c₁ * F k₁)]
        _ = eval F l₁ + c₁ * F k₁ + (eval F r₁ + (eval F l₂ + c₂ * F k₁)) + eval F r₂ := by
              rw [← add_assoc (eval F l₁), ← add_assoc, add_assoc (eval F l₁ + c₁ * F k₁),
                add_comm (eval F l₂ + c₂ * F k₁) (eval F r₁)]
        _ = eval F l₁ + c₁ * F k₁ + eval F r₁ + (eval F l₂ + c₂ * F k₁ + eval F r₂) := by
              simp only [add_assoc]

/-- `zipAdd` preserves `sameKeysBy beq · c` when both operands match `c`. -/
theorem sameKeysBy_zipAdd_left {κ : Type u} {R : Type v} [Add R]
    (beq : κ → κ → Bool) (a b c : WeightedKeyTree κ R)
    (hac : sameKeysBy beq a c = true) (hbc : sameKeysBy beq b c = true) :
    sameKeysBy beq (zipAdd a b) c = true := by
  induction a generalizing b c with
  | empty => simpa using hac
  | node k₁ c₁ l₁ r₁ ihl ihr =>
    cases b with
    | empty => simpa using hac
    | node k₂ c₂ l₂ r₂ =>
      cases c with
      | empty => simp at hac
      | node k₃ c₃ l₃ r₃ =>
        simp only [sameKeysBy_node_node, Bool.and_eq_true] at hac hbc
        simp only [zipAdd_node_node, sameKeysBy_node_node, Bool.and_eq_true]
        exact ⟨⟨hac.1.1, ihl l₂ l₃ hac.1.2 hbc.1.2⟩, ihr r₂ r₃ hac.2 hbc.2⟩

/-- Left-fold `zipAdd` over a list of `WeightedKeyTree`s starting from accumulator `acc`. -/
@[expose] def zipAddList {κ : Type u} {R : Type v} [Add R] :
    WeightedKeyTree κ R → List (WeightedKeyTree κ R) → WeightedKeyTree κ R
  | acc, [] => acc
  | acc, t :: ts => zipAddList (zipAdd acc t) ts

@[simp] theorem zipAddList_nil {κ : Type u} {R : Type v} [Add R] (acc : WeightedKeyTree κ R) :
    zipAddList acc [] = acc := rfl

@[simp] theorem zipAddList_cons {κ : Type u} {R : Type v} [Add R]
    (acc t : WeightedKeyTree κ R) (ts : List (WeightedKeyTree κ R)) :
    zipAddList acc (t :: ts) = zipAddList (zipAdd acc t) ts := rfl

/-- `zipAddList` preserves `sameKeysBy beq · z` when `acc` and every tree in `ts` match `z`. -/
theorem sameKeysBy_zipAddList {κ : Type u} {R : Type v} [Add R]
    (beq : κ → κ → Bool) (z acc : WeightedKeyTree κ R) (ts : List (WeightedKeyTree κ R))
    (hacc : sameKeysBy beq acc z = true) (hts : ∀ t ∈ ts, sameKeysBy beq t z = true) :
    sameKeysBy beq (zipAddList acc ts) z = true := by
  induction ts generalizing acc with
  | nil => exact hacc
  | cons t rest ih =>
    exact ih (zipAdd acc t)
      (sameKeysBy_zipAdd_left beq acc t z hacc (hts t (List.mem_cons_self ..)))
      fun u hu ↦ hts u (List.mem_cons_of_mem _ hu)

/-- `eval` of `zipAddList acc ts` equals `eval F acc + (ts.map (eval F)).sum`. -/
theorem eval_zipAddList {κ : Type u} {R : Type v} [NonAssocSemiring R]
    (beq : κ → κ → Bool) (hbeq : ∀ {x y : κ}, beq x y = true → x = y)
    (F : κ → R) (z acc : WeightedKeyTree κ R) (ts : List (WeightedKeyTree κ R))
    (hacc : sameKeysBy beq acc z = true) (hts : ∀ t ∈ ts, sameKeysBy beq t z = true) :
    eval F (zipAddList acc ts) = eval F acc + (ts.map (eval F)).sum := by
  induction ts generalizing acc with
  | nil => simp
  | cons t rest ih =>
    have htz : sameKeysBy beq t z = true := hts t (List.mem_cons_self ..)
    have hacct : sameKeysBy beq acc t = true :=
      sameKeysBy_trans beq (fun h1 h2 ↦ by cases hbeq h1; exact h2) acc z t hacc
        (sameKeysBy_symm beq (fun h ↦ by cases hbeq h; exact h) t z htz)
    have hnext : sameKeysBy beq (zipAdd acc t) z = true :=
      sameKeysBy_zipAdd_left beq acc t z hacc htz
    rw [zipAddList_cons, ih (zipAdd acc t) hnext fun u hu ↦ hts u (List.mem_cons_of_mem _ hu),
      eval_zipAdd beq hbeq F acc t hacct, List.map_cons, List.sum_cons, add_assoc]

/-- Insert all items of a list into a `WeightedKeyTree` via `insertBy`. -/
@[expose] def insertListBy {κ : Type u} {R : Type v} {α : Type*} [Add R]
    (lt beq : κ → κ → Bool) (targetKey : α → κ) (wt : α → R) :
    List α → WeightedKeyTree κ R → WeightedKeyTree κ R
  | [], t => t
  | a :: rest, t => insertListBy lt beq targetKey wt rest (insertBy lt beq (targetKey a) (wt a) t)

@[simp] theorem insertListBy_nil {κ : Type u} {R : Type v} {α : Type*} [Add R]
    (lt beq : κ → κ → Bool) (targetKey : α → κ) (wt : α → R) (t : WeightedKeyTree κ R) :
    insertListBy lt beq targetKey wt [] t = t := rfl

@[simp] theorem insertListBy_cons {κ : Type u} {R : Type v} {α : Type*} [Add R]
    (lt beq : κ → κ → Bool) (targetKey : α → κ) (wt : α → R)
    (a : α) (rest : List α) (t : WeightedKeyTree κ R) :
    insertListBy lt beq targetKey wt (a :: rest) t =
      insertListBy lt beq targetKey wt rest (insertBy lt beq (targetKey a) (wt a) t) := rfl

/-- Evaluating `insertListBy` adds the weighted sum of `F (targetKey a)` over `L` to `eval F t`. -/
theorem eval_insertListBy {κ : Type u} {R : Type v} {α : Type*} [NonAssocSemiring R]
    (lt beq : κ → κ → Bool) (hbeq : ∀ {x y : κ}, beq x y = true → x = y)
    (targetKey : α → κ) (wt : α → R) (F : κ → R) (L : List α) (t : WeightedKeyTree κ R) :
    eval F (insertListBy lt beq targetKey wt L t) =
      eval F t + (L.map fun a ↦ wt a * F (targetKey a)).sum := by
  induction L generalizing t with
  | nil => simp
  | cons a rest ih =>
    simp only [insertListBy_cons, ih, eval_insertBy lt beq hbeq, List.map_cons, List.sum_cons,
      add_assoc]

/-- Two chunked item lists `L` and `M` have equal weighted sums against `F` whenever inserting
each chunk into a zero tree `z` and merging with `zipAddList` yields identical key-trees. -/
theorem sum_flatten_eq_of_merge {κ : Type u} {R : Type v} {α β : Type*} [NonAssocSemiring R]
    (lt beq : κ → κ → Bool) (isZ : R → Bool)
    (hbeq : ∀ {x y : κ}, beq x y = true ↔ x = y)
    (hisZ : ∀ {c : R}, isZ c = true → c = 0)
    (F : κ → R) (srcKey targetKey : α → κ) (wt₁ : α → R) (redKey : β → κ) (wt₂ : β → R)
    (hinv : ∀ a : α, F (targetKey a) = F (srcKey a))
    (z : WeightedKeyTree κ R) (L : List (List α)) (M : List (List β))
    (hz : z.isZeroBy isZ = true)
    (hL : ∀ ch ∈ L, sameKeysBy beq (insertListBy lt beq targetKey wt₁ ch z) z = true)
    (hM : ∀ ch ∈ M, sameKeysBy beq (insertListBy lt beq redKey wt₂ ch z) z = true)
    (hmerge :
      zipAddList z (L.map fun ch ↦ insertListBy lt beq targetKey wt₁ ch z) =
        zipAddList z (M.map fun ch ↦ insertListBy lt beq redKey wt₂ ch z)) :
    (L.flatten.map fun a ↦ wt₁ a * F (srcKey a)).sum =
      (M.flatten.map fun b ↦ wt₂ b * F (redKey b)).sum := by
  have hfz : eval F z = 0 := eval_of_isZeroBy isZ hisZ F z hz
  have hzz : sameKeysBy beq z z = true := sameKeysBy_refl beq (fun x ↦ hbeq.mpr rfl) z
  have hbeqm : ∀ {x y : κ}, beq x y = true → x = y := fun h ↦ hbeq.mp h
  have hl := eval_zipAddList beq hbeqm F z z
    (L.map fun ch ↦ insertListBy lt beq targetKey wt₁ ch z) hzz fun t ht ↦ by
      rcases List.mem_map.mp ht with ⟨ch, hch, rfl⟩; exact hL ch hch
  have hr := eval_zipAddList beq hbeqm F z z
    (M.map fun ch ↦ insertListBy lt beq redKey wt₂ ch z) hzz fun t ht ↦ by
      rcases List.mem_map.mp ht with ⟨ch, hch, rfl⟩; exact hM ch hch
  rw [hfz, zero_add, List.map_map] at hl hr
  have hl_sum : (L.map (eval F ∘ fun ch ↦ insertListBy lt beq targetKey wt₁ ch z)).sum =
      (L.flatten.map fun a ↦ wt₁ a * F (srcKey a)).sum := by
    have hch : L.map (eval F ∘ fun ch ↦ insertListBy lt beq targetKey wt₁ ch z) =
        L.map (fun ch ↦ (ch.map fun a ↦ wt₁ a * F (srcKey a)).sum) := by
      refine List.map_congr_left fun ch _ ↦ ?_
      simp only [Function.comp_def, eval_insertListBy lt beq hbeqm, hfz, zero_add]
      congr 1; exact List.map_congr_left fun a _ ↦ by rw [hinv a]
    rw [hch, List.map_flatten, List.sum_flatten, List.map_map]; rfl
  have hr_sum : (M.map (eval F ∘ fun ch ↦ insertListBy lt beq redKey wt₂ ch z)).sum =
      (M.flatten.map fun b ↦ wt₂ b * F (redKey b)).sum := by
    have hch : M.map (eval F ∘ fun ch ↦ insertListBy lt beq redKey wt₂ ch z) =
        M.map (fun ch ↦ (ch.map fun b ↦ wt₂ b * F (redKey b)).sum) := by
      refine List.map_congr_left fun ch _ ↦ ?_
      simp only [Function.comp_def, eval_insertListBy lt beq hbeqm, hfz, zero_add]
    rw [hch, List.map_flatten, List.sum_flatten, List.map_map]; rfl
  rw [← hl_sum, ← hl, hmerge, hr, hr_sum]

end WeightedKeyTree

end WeightedKeyTrees

namespace Sudoku

open Matrix

section MixedOrbitHelpers

private def triKey (a b c : ℕ) : ℕ := 78400 * a + 280 * b + c

private lemma htriKey (u v w : ℕ) : baseLex3Key 280 u v w = triKey u v w := by
  simp only [baseLex3Key, triKey]

private def finTriKey (s : Fin 280 × Fin 280 × Fin 280) : ℕ := finLex3Key (B := 280) s

private def mkTriFin (a x y : ℕ) : Fin 280 × Fin 280 × Fin 280 :=
  (Fin.ofNat 280 a, Fin.ofNat 280 x, Fin.ofNat 280 y)

private lemma mkTriFin_vals {a x y : ℕ} (ha : a < 280) (hx : x < 280) (hy : y < 280) :
    (mkTriFin a x y).1.val = a ∧ (mkTriFin a x y).2.1.val = x ∧
      (mkTriFin a x y).2.2.val = y := by
  simp only [mkTriFin, Fin.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy, and_self]

private lemma mkTriFin_mem_mixed {a x y t : ℕ} (ha : a < 280) (hx : x < 280) (hy : y < 280)
    (ht : t < 54) (hmx : actPartFast (permOfIdxCode a) (mix0P1 t) = x)
    (hmy : actPartFast (permOfIdxCode a) (mix0P2 t) = y) :
    mkTriFin a x y ∈ mixedOrderedFinset := by
  have hrv := mkTriFin_vals ha hx hy
  rw [mem_mixedOrderedFinset_iff, stackMult_eq_six_iff]
  refine ⟨⟨t, ht⟩, ?_, ?_⟩
  · rw [permOfIdx_eq_perm9OfCode]
    exact (actPart_perm9OfCode_eq (validPerm9Code_permOfIdxCode (mkTriFin a x y).1)
      (by simpa [hrv.1, hrv.2.1, mix0Pair_fst_val] using hmx)).symm
  · rw [permOfIdx_eq_perm9OfCode]
    exact (actPart_perm9OfCode_eq (validPerm9Code_permOfIdxCode (mkTriFin a x y).1)
      (by simpa [hrv.1, hrv.2.2, mix0Pair_snd_val] using hmy)).symm

end MixedOrbitHelpers

section MixedMixedCovering

private def scanMM (a x y : ℕ) : Bool × ℕ :=
  let k0 := triKey a x y
  foldFin6 fun i6 ↦ foldFin4 fun i4 ↦ foldFin6 fun ih ↦
    let r := fullActFast i6 i4 ih a x y
    (Nat.ble k0 (triKey r.1 r.2.1 r.2.2),
      if Nat.beq r.1 a && Nat.beq r.2.1 x && Nat.beq r.2.2 y then 1 else 0)

private def checkMMItem (item : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (a, x, y, t, sz) := item
  let gc := permOfIdxCode a
  let sc := scanMM a x y
  Nat.blt a 280 && Nat.blt x 280 && Nat.blt y 280 && Nat.blt t 54 &&
    Nat.beq (actPartFast gc (mix0P1 t)) x && Nat.beq (actPartFast gc (mix0P2 t)) y &&
    sc.1 && Nat.beq (sc.2 * sz) 144

private def mmItemKey (p : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ := triKey p.1 p.2.1 p.2.2.1

private def mmItemLt (p q : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool := Nat.blt (mmItemKey p) (mmItemKey q)

private lemma checkMMItem_sound {item : ℕ × ℕ × ℕ × ℕ × ℕ} (hok : checkMMItem item = true) :
    mkTriFin item.1 item.2.1 item.2.2.1 ∈ mixedOrderedFinset ∧
      finTriKey (mkTriFin item.1 item.2.1 item.2.2.1) = mmItemKey item ∧
      (∀ i : Fin 6 × Fin 4 × Fin 6, finTriKey (mkTriFin item.1 item.2.1 item.2.2.1) ≤
        finTriKey (fullAct (fullStabOfIdx i) (mkTriFin item.1 item.2.1 item.2.2.1))) ∧
      (Finset.univ.filter fun i : Fin 6 × Fin 4 × Fin 6 ↦
        fullAct (fullStabOfIdx i) (mkTriFin item.1 item.2.1 item.2.2.1) =
          mkTriFin item.1 item.2.1 item.2.2.1).card =
        (scanMM item.1 item.2.1 item.2.2.1).2 ∧
      (scanMM item.1 item.2.1 item.2.2.1).2 * item.2.2.2.2 = Fintype.card FullStab := by
  rcases item with ⟨a, x, y, t, sz⟩
  simp only [checkMMItem, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨ha280, hx280⟩, hy280⟩, ht54⟩, hmx⟩, hmy⟩, hge⟩, hsz⟩ := hok
  let rep := mkTriFin a x y
  have hrv := mkTriFin_vals ha280 hx280 hy280
  have hmem : rep ∈ mixedOrderedFinset := mkTriFin_mem_mixed ha280 hx280 hy280 ht54 hmx hmy
  have hkey : finTriKey rep = mmItemKey (a, x, y, t, sz) := by
    dsimp only [rep, finTriKey, finLex3Key, mmItemKey]
    rw [hrv.1, hrv.2.1, hrv.2.2, htriKey]
  have hactVal : ∀ i : Fin 6 × Fin 4 × Fin 6, let r := fullAct (fullStabOfIdx i) rep
      let s := fullActFast i.1 i.2.1 i.2.2 a x y
      r.1.val = s.1 ∧ r.2.1.val = s.2.1 ∧ r.2.2.val = s.2.2 := fun i ↦ by
    have h0 := fullActFast_eq i rep
    rw [hrv.1, hrv.2.1, hrv.2.2] at h0
    have hproj : ∀ {u v w : ℕ} {t : ℕ × ℕ × ℕ},
        (u, v, w) = t → u = t.1 ∧ v = t.2.1 ∧ w = t.2.2 := by
      rintro u v w ⟨t1, t2, t3⟩ h; rcases Prod.mk.inj h with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
    exact hproj h0
  have hall : ∀ i : Fin 6 × Fin 4 × Fin 6,
      finTriKey rep ≤ finTriKey (fullAct (fullStabOfIdx i) rep) := fun ⟨i6, i4, ih⟩ ↦ by
    dsimp only [scanMM] at hge
    have h1 := ((foldFin6_spec _).1.mp hge) i6
    have h2 := ((foldFin4_spec _).1.mp h1) i4
    have h3 := ((foldFin6_spec _).1.mp h2) ih
    simp only [Nat.ble_eq] at h3
    obtain ⟨hv1, hv2, hv3⟩ := hactVal (i6, i4, ih)
    dsimp only [finTriKey, finLex3Key]
    rw [hrv.1, hrv.2.1, hrv.2.2, hv1, hv2, hv3, htriKey, htriKey]
    exact h3
  have hcnt : (Finset.univ.filter fun i : Fin 6 × Fin 4 × Fin 6 ↦
      fullAct (fullStabOfIdx i) rep = rep).card = (scanMM a x y).2 := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    have hf6 (f : Fin 6 → Bool × ℕ) := (foldFin6_spec f).2
    have hf4 (f : Fin 4 → Bool × ℕ) := (foldFin4_spec f).2
    dsimp only [scanMM]; simp only [hf6, hf4]
    refine Finset.sum_congr rfl fun i6 _ ↦ Finset.sum_congr rfl fun i4 _ ↦
      Finset.sum_congr rfl fun ih _ ↦ ?_
    obtain ⟨hv1, hv2, hv3⟩ := hactVal (i6, i4, ih)
    have hiff : (Nat.beq (fullActFast i6 i4 ih a x y).1 a &&
        Nat.beq (fullActFast i6 i4 ih a x y).2.1 x &&
        Nat.beq (fullActFast i6 i4 ih a x y).2.2 y) = true ↔
        fullAct (fullStabOfIdx (i6, i4, ih)) rep = rep := by
      simp only [Bool.and_eq_true, Nat.beq_eq, Prod.ext_iff, Fin.ext_iff, and_assoc]
      rw [← hv1, ← hv2, ← hv3]
      dsimp only [rep]
      rw [hrv.1, hrv.2.1, hrv.2.2]
    by_cases h : fullAct (fullStabOfIdx (i6, i4, ih)) rep = rep
    · simp [hiff.mpr h, h]
    · have hf : ¬ ((Nat.beq (fullActFast i6 i4 ih a x y).1 a &&
          Nat.beq (fullActFast i6 i4 ih a x y).2.1 x &&
          Nat.beq (fullActFast i6 i4 ih a x y).2.2 y) = true) := fun ht ↦ h (hiff.mp ht)
      simp [hf, h]
  exact ⟨hmem, hkey, hall, hcnt, hsz.trans card_fullStab.symm⟩

private def mmChunk0 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (0, 17, 64, 0, 1), (0, 18, 54, 1, 18), (0, 28, 51, 4, 36), (0, 40, 39, 9, 36),
  (0, 44, 19, 11, 18), (0, 64, 17, 17, 3), (0, 88, 111, 22, 24), (0, 100, 99, 27, 24),
  (1, 15, 65, 0, 12), (1, 16, 55, 1, 72), (1, 19, 34, 2, 72), (1, 26, 52, 4, 36),
  (1, 29, 31, 5, 72), (1, 30, 49, 9, 36), (1, 31, 29, 10, 72), (1, 34, 19, 11, 72),
  (1, 49, 30, 8, 36), (1, 52, 26, 13, 36), (1, 55, 16, 14, 72), (1, 65, 15, 17, 36),
  (1, 75, 125, 18, 72)]

private def mmChunk1 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (1, 76, 115, 19, 144), (1, 79, 94, 20, 144), (1, 86, 112, 22, 72), (1, 89, 91, 23, 144),
  (1, 90, 109, 27, 72), (1, 91, 89, 28, 144), (1, 94, 79, 29, 144), (1, 109, 90, 26, 72),
  (1, 112, 86, 31, 24), (1, 115, 76, 32, 144), (1, 125, 75, 35, 72), (3, 24, 53, 3, 72),
  (3, 27, 33, 5, 18), (3, 30, 69, 9, 36), (3, 33, 27, 10, 36), (3, 36, 17, 11, 36),
  (3, 43, 25, 13, 72), (3, 46, 15, 14, 72), (3, 67, 50, 6, 72), (3, 69, 30, 8, 36),
  (3, 74, 116, 18, 144)]

private def mmChunk2 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (3, 84, 113, 21, 144), (3, 87, 93, 23, 72), (3, 90, 129, 27, 72), (3, 93, 87, 28, 72),
  (3, 96, 77, 29, 72), (3, 100, 128, 30, 144), (3, 103, 85, 31, 144), (3, 106, 75, 32, 144),
  (3, 127, 110, 24, 144), (3, 129, 90, 26, 72), (7, 10, 69, 0, 3), (7, 21, 58, 9, 36),
  (7, 46, 32, 4, 36), (7, 69, 10, 17, 3), (7, 70, 129, 18, 18), (7, 73, 97, 19, 72),
  (7, 81, 118, 27, 72), (7, 87, 76, 29, 72), (7, 106, 92, 22, 72), (7, 129, 70, 35, 18),
  (11, 6, 58, 1, 72)]

private def mmChunk3 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (11, 9, 39, 2, 72), (11, 24, 31, 5, 72), (11, 31, 24, 10, 72), (11, 39, 9, 11, 72),
  (11, 44, 30, 8, 72), (11, 45, 50, 7, 72), (11, 50, 45, 12, 72), (11, 58, 6, 14, 72),
  (11, 60, 46, 15, 72), (11, 62, 28, 16, 72), (11, 68, 5, 17, 24), (11, 75, 175, 18, 144),
  (11, 76, 165, 19, 144), (11, 79, 144, 20, 144), (11, 82, 245, 37, 144), (11, 83, 235, 38, 144),
  (11, 101, 274, 39, 144), (11, 103, 234, 41, 144), (11, 135, 172, 21, 144),
  (11, 139, 141, 23, 144), (11, 144, 79, 29, 144)]

private def mmChunk4 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (11, 157, 170, 24, 144), (11, 158, 160, 25, 144), (11, 159, 140, 26, 48), (11, 165, 76, 32, 144),
  (11, 175, 75, 35, 144), (13, 26, 33, 5, 36), (13, 28, 43, 4, 72), (13, 43, 28, 13, 72),
  (13, 64, 30, 8, 36), (13, 74, 166, 18, 144), (13, 81, 236, 37, 144), (13, 121, 254, 39, 72),
  (13, 122, 234, 40, 144), (13, 134, 163, 21, 144), (13, 137, 143, 23, 72), (13, 156, 75, 32, 144),
  (13, 177, 160, 24, 144), (17, 21, 55, 9, 72), (17, 45, 22, 5, 72), (17, 64, 0, 17, 2),
  (17, 100, 246, 36, 48)]

private def mmChunk5 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (17, 156, 142, 22, 48), (18, 23, 46, 10, 72), (18, 46, 23, 5, 72), (18, 49, 53, 3, 18),
  (18, 72, 148, 19, 144), (18, 100, 236, 36, 144), (18, 120, 235, 39, 144), (18, 123, 184, 41, 72),
  (18, 138, 75, 29, 144), (18, 154, 163, 21, 72), (18, 155, 143, 22, 144), (18, 176, 141, 25, 144),
  (21, 72, 247, 37, 144), (21, 73, 237, 38, 144), (21, 85, 215, 18, 144), (21, 89, 184, 20, 72),
  (21, 104, 274, 39, 72), (21, 106, 234, 41, 144), (21, 135, 212, 21, 144), (21, 139, 181, 23, 144),
  (21, 154, 271, 42, 144)]

private def mmChunk6 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (21, 156, 231, 44, 144), (21, 197, 210, 24, 72), (21, 198, 200, 25, 144), (23, 71, 238, 37, 144),
  (23, 84, 206, 18, 144), (23, 125, 234, 40, 72), (23, 134, 203, 21, 72), (24, 82, 217, 18, 144),
  (24, 83, 207, 19, 72), (24, 89, 134, 20, 144), (24, 95, 175, 37, 144), (24, 100, 277, 39, 144),
  (24, 134, 89, 29, 144), (24, 164, 106, 46, 144), (24, 175, 95, 50, 144), (24, 189, 131, 23, 72),
  (24, 207, 83, 32, 144), (24, 217, 82, 35, 144), (28, 82, 188, 19, 72), (28, 85, 138, 20, 144)]

private def mmChunk7 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (28, 100, 238, 36, 144), (28, 126, 144, 41, 144), (28, 138, 85, 29, 144), (28, 144, 126, 46, 144),
  (28, 218, 131, 26, 144), (71, 84, 91, 5, 144), (71, 91, 84, 10, 144), (71, 105, 110, 7, 72),
  (71, 110, 105, 12, 144), (71, 134, 141, 23, 72), (71, 141, 134, 28, 144), (71, 160, 155, 30, 72),
  (71, 197, 230, 44, 144), (71, 230, 197, 45, 72), (81, 94, 74, 10, 72), (81, 138, 212, 21, 24),
  (81, 212, 138, 34, 24), (88, 131, 215, 27, 16), (88, 215, 131, 26, 24), (156, 261, 100, 26, 8)]

private def mmChunks : List (List (ℕ × ℕ × ℕ × ℕ × ℕ)) :=
  [mmChunk0, mmChunk1, mmChunk2, mmChunk3, mmChunk4, mmChunk5, mmChunk6, mmChunk7]

private def mmAll : List (ℕ × ℕ × ℕ × ℕ × ℕ) := mmChunks.flatten

private lemma mmChunk0_ok : mmChunk0.all checkMMItem = true := rfl

private lemma mmChunk1_ok : mmChunk1.all checkMMItem = true := rfl

private lemma mmChunk2_ok : mmChunk2.all checkMMItem = true := rfl

private lemma mmChunk3_ok : mmChunk3.all checkMMItem = true := rfl

private lemma mmChunk4_ok : mmChunk4.all checkMMItem = true := rfl

private lemma mmChunk5_ok : mmChunk5.all checkMMItem = true := rfl

private lemma mmChunk6_ok : mmChunk6.all checkMMItem = true := rfl

private lemma mmChunk7_ok : mmChunk7.all checkMMItem = true := rfl

private lemma mmChunks_sorted :
    mmChunks.all (fun ch ↦ !ch.isEmpty && strictSortedBy mmItemLt ch) = true := rfl

private lemma mmChunks_adj :
    strictSortedBy (fun c₁ c₂ ↦ boundaryLt mmItemLt c₁.getLast? c₂.head?) mmChunks = true := rfl

private lemma mmAll_sorted : strictSortedBy mmItemLt mmAll = true :=
  strictSortedBy_flatten mmItemLt mmChunks mmChunks_sorted mmChunks_adj

private lemma mmAll_sum : (mmAll.map fun p ↦ p.2.2.2.2).sum = 15120 := by
  simp only [mmAll, mmChunks, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.map_append, List.sum_append]; rfl

private lemma mmAll_ok : ∀ item ∈ mmAll, checkMMItem item = true := by
  intro item hmem; rcases List.mem_flatten.mp hmem with ⟨ch, hch, hin⟩
  simp only [mmChunks, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [List.all_eq_true.mp mmChunk0_ok item hin, List.all_eq_true.mp mmChunk1_ok item hin,
    List.all_eq_true.mp mmChunk2_ok item hin, List.all_eq_true.mp mmChunk3_ok item hin,
    List.all_eq_true.mp mmChunk4_ok item hin, List.all_eq_true.mp mmChunk5_ok item hin,
    List.all_eq_true.mp mmChunk6_ok item hin, List.all_eq_true.mp mmChunk7_ok item hin]

private def permTripleNat (pi : Fin 6) (u v w : ℕ) : ℕ × ℕ × ℕ :=
  match pi with
  | ⟨0, _⟩ => (u, v, w) | ⟨1, _⟩ => (u, w, v) | ⟨2, _⟩ => (v, u, w)
  | ⟨3, _⟩ => (w, u, v) | ⟨4, _⟩ => (v, w, u) | ⟨5, _⟩ => (w, v, u)

private def checkSwapWit (w : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Fin 6) : Bool :=
  let (ai, xi, yi, aj, xj, yj, gcode, pi) := w
  Nat.blt ai 280 && Nat.blt xi 280 && Nat.blt yi 280 &&
    Nat.blt aj 280 && Nat.blt xj 280 && Nat.blt yj 280 && validPerm9Code gcode &&
    let r1 := permTripleNat pi (actPartFast gcode ai) (actPartFast gcode xi)
      (actPartFast gcode yi)
    let r2 := permTripleNat pi (actPartFast gcode 0) (actPartFast gcode 17)
      (actPartFast gcode 64)
    Nat.beq r1.1 0 && Nat.beq r1.2.1 17 && Nat.beq r1.2.2 64 &&
    Nat.beq r2.1 aj && Nat.beq r2.2.1 xj && Nat.beq r2.2.2 yj

private lemma swap_innerSum_eq (ai xi yi aj xj yj gcode : ℕ) (pi : Fin 6)
    (h : checkSwapWit (ai, xi, yi, aj, xj, yj, gcode, pi) = true) :
    innerSum s0Star (mkTriFin ai xi yi) = innerSum s0Star (mkTriFin aj xj yj) := by
  simp only [checkSwapWit, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hai, hxi⟩, hyi⟩, haj⟩, hxj⟩, hyj⟩, hv⟩,
    ⟨⟨⟨⟨⟨h1a, h1x⟩, h1y⟩, h2a⟩, h2x⟩, h2y⟩⟩ := h
  have hvi := mkTriFin_vals hai hxi hyi
  have hvj := mkTriFin_vals haj hxj hyj
  let g := perm9OfCode gcode
  have hact : ∀ p : Fin 280, (actPart g p).val = actPartFast gcode p.val :=
    actPart_perm9OfCode_val hv
  have hpi : ∀ s : Fin 280 × Fin 280 × Fin 280,
      let r := permTriple (s3Perm pi) (actTriple g s)
      let t := permTripleNat pi (actPartFast gcode s.1.val) (actPartFast gcode s.2.1.val)
        (actPartFast gcode s.2.2.val)
      r.1.val = t.1 ∧ r.2.1.val = t.2.1 ∧ r.2.2.val = t.2.2 := fun s ↦ by
    dsimp only; rw [permTriple_s3Perm, actTriple_def]
    have h1 := hact s.1; have h2 := hact s.2.1; have h3 := hact s.2.2
    generalize actPart g s.1 = a1 at h1 ⊢; generalize actPart g s.2.1 = a2 at h2 ⊢
    generalize actPart g s.2.2 = a3 at h3 ⊢; generalize actPartFast gcode s.1.val = b1 at h1 ⊢
    generalize actPartFast gcode s.2.1.val = b2 at h2 ⊢
    generalize actPartFast gcode s.2.2.val = b3 at h3 ⊢
    fin_cases pi
    · exact ⟨h1, h2, h3⟩
    · exact ⟨h1, h3, h2⟩
    · exact ⟨h2, h1, h3⟩
    · exact ⟨h3, h1, h2⟩
    · exact ⟨h2, h3, h1⟩
    · exact ⟨h3, h2, h1⟩
  have hs1 : permTriple (s3Perm pi) (actTriple g (mkTriFin ai xi yi)) = s0Star := by
    obtain ⟨hp1, hp2, hp3⟩ := hpi (mkTriFin ai xi yi)
    rw [hvi.1, hvi.2.1, hvi.2.2] at hp1 hp2 hp3; rw [s0Star_eq]
    generalize permTriple (s3Perm pi) (actTriple g (mkTriFin ai xi yi)) = r at hp1 hp2 hp3 ⊢
    rcases r with ⟨r1, r2, r3⟩
    exact Prod.ext (Fin.ext (hp1.trans h1a))
      (Prod.ext (Fin.ext (hp2.trans h1x)) (Fin.ext (hp3.trans h1y)))
  have hs2 : permTriple (s3Perm pi) (actTriple g s0Star) = mkTriFin aj xj yj := by
    obtain ⟨hp1, hp2, hp3⟩ := hpi s0Star
    have h0v : s0Star.1.val = 0 ∧ s0Star.2.1.val = 17 ∧ s0Star.2.2.val = 64 := by
      rw [s0Star_eq]; exact ⟨rfl, rfl, rfl⟩
    rw [h0v.1, h0v.2.1, h0v.2.2] at hp1 hp2 hp3
    generalize permTriple (s3Perm pi) (actTriple g s0Star) = r at hp1 hp2 hp3 ⊢
    rcases r with ⟨r1, r2, r3⟩
    exact Prod.ext (Fin.ext (hp1.trans (h2a.trans hvj.1.symm)))
      (Prod.ext (Fin.ext (hp2.trans (h2x.trans hvj.2.1.symm)))
        (Fin.ext (hp3.trans (h2y.trans hvj.2.2.symm))))
  rw [← innerSum_swap s0Star (mkTriFin ai xi yi), ← innerSum_actTriple g,
    ← innerSum_permTriple (s3Perm pi), hs1, hs2]

private def mmSwapWits : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Fin 6) := [
  (3, 24, 53, 1, 29, 31, 31767872001, 0), (3, 43, 25, 1, 31, 29, 27741340161, 1),
  (3, 46, 15, 1, 34, 19, 27741401601, 1), (3, 74, 116, 1, 79, 94, 31767933216, 0),
  (3, 84, 113, 1, 89, 91, 31767871776, 0), (3, 103, 85, 1, 91, 89, 27741339936, 1),
  (3, 106, 75, 1, 94, 79, 27741401376, 1), (7, 21, 58, 1, 49, 30, 31734448641, 0),
  (7, 46, 32, 1, 30, 49, 27707855361, 1), (7, 73, 97, 3, 90, 129, 14621626656, 1),
  (7, 81, 118, 1, 109, 90, 18659832096, 1), (7, 87, 76, 3, 129, 90, 14621688096, 0),
  (7, 106, 92, 1, 90, 109, 22686425376, 0), (11, 60, 46, 11, 39, 9, 27735111681, 2),
  (11, 144, 79, 11, 83, 235, 10609759491, 2), (13, 28, 43, 11, 50, 45, 26448573441, 2),
  (13, 43, 28, 11, 24, 31, 18648020481, 2), (13, 81, 236, 11, 135, 172, 35823683121, 2),
  (13, 122, 234, 11, 139, 141, 18648008241, 2), (13, 134, 163, 11, 82, 245, 30742483971, 2),
  (13, 177, 160, 11, 165, 76, 30675376176, 2), (18, 23, 46, 11, 31, 24, 27735372801, 2),
  (18, 46, 23, 11, 45, 50, 19366622721, 2), (18, 72, 148, 11, 76, 165, 23727641136, 2),
  (18, 120, 235, 11, 101, 274, 27735360531, 2), (18, 123, 184, 13, 137, 143, 26935953201, 2),
  (18, 138, 75, 11, 103, 234, 10559689731, 2), (18, 155, 143, 11, 158, 160, 23660533296, 2),
  (18, 176, 141, 13, 156, 75, 23126612016, 2), (24, 95, 175, 21, 198, 200, 2199152421, 3),
  (24, 100, 277, 21, 154, 271, 338056056, 0), (24, 189, 131, 21, 89, 184, 22557430566, 4),
  (24, 217, 82, 21, 135, 212, 9669345591, 3), (28, 218, 131, 21, 85, 215, 35439186726, 4),
  (71, 84, 91, 23, 84, 206, 23746134816, 0), (71, 91, 84, 23, 71, 238, 12919915896, 0),
  (71, 105, 110, 24, 83, 207, 26308014981, 2), (71, 110, 105, 24, 207, 83, 32300426016, 1),
  (71, 134, 141, 21, 197, 210, 8641725831, 1), (71, 141, 134, 21, 73, 237, 8641725816, 0),
  (71, 160, 155, 23, 134, 203, 30871398021, 4), (81, 94, 74, 23, 125, 234, 17214879096, 0)]

private lemma mmSwapWits_ok : mmSwapWits.all checkSwapWit = true := rfl

private def triLt (k₁ k₂ : ℕ × ℕ × ℕ) : Bool :=
  Nat.blt (triKey k₁.1 k₁.2.1 k₁.2.2) (triKey k₂.1 k₂.2.1 k₂.2.2)

private def triBeq (k₁ k₂ : ℕ × ℕ × ℕ) : Bool :=
  Nat.beq k₁.1 k₂.1 && Nat.beq k₁.2.1 k₂.2.1 && Nat.beq k₁.2.2 k₂.2.2

private lemma triBeq_iff (k₁ k₂ : ℕ × ℕ × ℕ) : triBeq k₁ k₂ = true ↔ k₁ = k₂ := by
  simp only [triBeq, Bool.and_eq_true, Nat.beq_eq, Prod.ext_iff, and_assoc]

private def swapSrc (w : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Fin 6) : ℕ × ℕ × ℕ :=
  (w.1, w.2.1, w.2.2.1)

private def swapDst (w : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Fin 6) : ℕ × ℕ × ℕ :=
  (w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1)

private def mmCanon (k : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  lookupCanon triBeq swapSrc swapDst k mmSwapWits

private lemma mmCanon_innerSum_eq (k : ℕ × ℕ × ℕ) :
    innerSum s0Star (mkTriFin (mmCanon k).1 (mmCanon k).2.1 (mmCanon k).2.2) =
      innerSum s0Star (mkTriFin k.1 k.2.1 k.2.2) := by
  refine eval_lookupCanon triBeq swapSrc swapDst
    (fun p ↦ innerSum s0Star (mkTriFin p.1 p.2.1 p.2.2))
    (fun h ↦ (triBeq_iff _ _).mp h) mmSwapWits ?_ k
  intro w hw; rcases w with ⟨ai, xi, yi, aj, xj, yj, gcode, pi⟩
  exact (swap_innerSum_eq ai xi yi aj xj yj gcode pi (List.all_eq_true.mp mmSwapWits_ok _ hw)).symm

private def mmRed0 : List (ℕ × ℕ × ℕ × ℕ) := [
  (0, 17, 64, 1), (0, 18, 54, 18), (0, 28, 51, 36), (0, 40, 39, 36), (0, 44, 19, 18),
  (0, 64, 17, 3), (0, 88, 111, 24), (0, 100, 99, 24), (1, 15, 65, 12), (1, 16, 55, 72),
  (1, 19, 34, 72), (1, 26, 52, 36), (1, 29, 31, 144), (1, 30, 49, 72), (1, 31, 29, 144),
  (1, 34, 19, 144)]

private def mmRed1 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1, 49, 30, 72), (1, 52, 26, 36), (1, 55, 16, 72), (1, 65, 15, 36), (1, 75, 125, 72),
  (1, 76, 115, 144), (1, 79, 94, 288), (1, 86, 112, 72), (1, 89, 91, 288), (1, 90, 109, 144),
  (1, 91, 89, 288), (1, 94, 79, 288), (1, 109, 90, 144), (1, 112, 86, 24), (1, 115, 76, 144),
  (1, 125, 75, 72)]

private def mmRed2 : List (ℕ × ℕ × ℕ × ℕ) := [
  (3, 27, 33, 18), (3, 30, 69, 36), (3, 33, 27, 36), (3, 36, 17, 36), (3, 67, 50, 72),
  (3, 69, 30, 36), (3, 87, 93, 72), (3, 90, 129, 144), (3, 93, 87, 72), (3, 96, 77, 72),
  (3, 100, 128, 144), (3, 127, 110, 144), (3, 129, 90, 144), (7, 10, 69, 3), (7, 69, 10, 3),
  (7, 70, 129, 18)]

private def mmRed3 : List (ℕ × ℕ × ℕ × ℕ) := [
  (7, 129, 70, 18), (11, 6, 58, 72), (11, 9, 39, 72), (11, 24, 31, 144), (11, 31, 24, 144),
  (11, 39, 9, 144), (11, 44, 30, 72), (11, 45, 50, 144), (11, 50, 45, 144), (11, 58, 6, 72),
  (11, 62, 28, 72), (11, 68, 5, 24), (11, 75, 175, 144), (11, 76, 165, 288), (11, 79, 144, 144),
  (11, 82, 245, 288)]

private def mmRed4 : List (ℕ × ℕ × ℕ × ℕ) := [
  (11, 83, 235, 288), (11, 101, 274, 288), (11, 103, 234, 288), (11, 135, 172, 288),
  (11, 139, 141, 288), (11, 157, 170, 144), (11, 158, 160, 288), (11, 159, 140, 48),
  (11, 165, 76, 288), (11, 175, 75, 144), (13, 26, 33, 36), (13, 64, 30, 36), (13, 74, 166, 144),
  (13, 121, 254, 72), (13, 137, 143, 144)]

private def mmRed5 : List (ℕ × ℕ × ℕ × ℕ) := [
  (13, 156, 75, 288), (17, 21, 55, 72), (17, 45, 22, 72), (17, 64, 0, 2), (17, 100, 246, 48),
  (17, 156, 142, 48), (18, 49, 53, 18), (18, 100, 236, 144), (18, 154, 163, 72), (21, 72, 247, 144),
  (21, 73, 237, 288), (21, 85, 215, 288), (21, 89, 184, 144), (21, 104, 274, 72),
  (21, 106, 234, 144)]

private def mmRed6 : List (ℕ × ℕ × ℕ × ℕ) := [
  (21, 135, 212, 288), (21, 139, 181, 144), (21, 154, 271, 288), (21, 156, 231, 144),
  (21, 197, 210, 144), (21, 198, 200, 288), (23, 71, 238, 288), (23, 84, 206, 288),
  (23, 125, 234, 144), (23, 134, 203, 144), (24, 82, 217, 144), (24, 83, 207, 144),
  (24, 89, 134, 144), (24, 134, 89, 144), (24, 164, 106, 144)]

private def mmRed7 : List (ℕ × ℕ × ℕ × ℕ) := [
  (24, 175, 95, 144), (24, 207, 83, 288), (28, 82, 188, 72), (28, 85, 138, 144),
  (28, 100, 238, 144), (28, 126, 144, 144), (28, 138, 85, 144), (28, 144, 126, 144),
  (71, 197, 230, 144), (71, 230, 197, 72), (81, 138, 212, 24), (81, 212, 138, 24),
  (88, 131, 215, 16), (88, 215, 131, 24), (156, 261, 100, 8)]

private def mmReds : List (List (ℕ × ℕ × ℕ × ℕ)) :=
  [mmRed0, mmRed1, mmRed2, mmRed3, mmRed4, mmRed5, mmRed6, mmRed7]

private def sLeaf (a x y w : ℕ) : WeightedKeyTree (ℕ × ℕ × ℕ) ℕ :=
  .node (a, x, y) w .empty .empty

private def mmSt0 : WeightedKeyTree (ℕ × ℕ × ℕ) ℕ :=
  .node (0, 100, 99) 24
    (.node (0, 40, 39) 36 (.node (0, 18, 54) 18 (sLeaf 0 17 64 1) (sLeaf 0 28 51 36))
      (.node (0, 64, 17) 3 (sLeaf 0 44 19 18) (sLeaf 0 88 111 24)))
    (.node (1, 26, 52) 36 (.node (1, 16, 55) 72 (sLeaf 1 15 65 12) (sLeaf 1 19 34 72))
      (.node (1, 30, 49) 72 (sLeaf 1 29 31 144) (sLeaf 1 31 29 144)))

private def mmSt1 : WeightedKeyTree (ℕ × ℕ × ℕ) ℕ :=
  .node (1, 86, 112) 72
    (.node (1, 65, 15) 36 (.node (1, 52, 26) 36 (sLeaf 1 49 30 72) (sLeaf 1 55 16 72))
      (.node (1, 76, 115) 144 (sLeaf 1 75 125 72) (sLeaf 1 79 94 288)))
    (.node (1, 94, 79) 288 (.node (1, 90, 109) 144 (sLeaf 1 89 91 288) (sLeaf 1 91 89 288))
      (.node (1, 112, 86) 24 (sLeaf 1 109 90 144) (sLeaf 1 115 76 144)))

private def mmSt2 : WeightedKeyTree (ℕ × ℕ × ℕ) ℕ :=
  .node (3, 90, 129) 144
    (.node (3, 36, 17) 36 (.node (3, 30, 69) 36 (sLeaf 3 27 33 18) (sLeaf 3 33 27 36))
      (.node (3, 69, 30) 36 (sLeaf 3 67 50 72) (sLeaf 3 87 93 72)))
    (.node (3, 127, 110) 144 (.node (3, 96, 77) 72 (sLeaf 3 93 87 72) (sLeaf 3 100 128 144))
      (.node (7, 10, 69) 3 (sLeaf 3 129 90 144) (sLeaf 7 69 10 3)))

private def mmSt3 : WeightedKeyTree (ℕ × ℕ × ℕ) ℕ :=
  .node (11, 45, 50) 144
    (.node (11, 24, 31) 144 (.node (11, 6, 58) 72 (sLeaf 7 129 70 18) (sLeaf 11 9 39 72))
      (.node (11, 39, 9) 144 (sLeaf 11 31 24 144) (sLeaf 11 44 30 72)))
    (.node (11, 68, 5) 24 (.node (11, 58, 6) 72 (sLeaf 11 50 45 144) (sLeaf 11 62 28 72))
      (.node (11, 76, 165) 288 (sLeaf 11 75 175 144) .empty))

private def mmSt4 : WeightedKeyTree (ℕ × ℕ × ℕ) ℕ :=
  .node (11, 158, 160) 288
    (.node (11, 103, 234) 288 (.node (11, 83, 235) 288 (sLeaf 11 82 245 288) (sLeaf 11 101 274 288))
      (.node (11, 139, 141) 288 (sLeaf 11 135 172 288) (sLeaf 11 157 170 144)))
    (.node (13, 26, 33) 36 (.node (11, 165, 76) 288 (sLeaf 11 159 140 48) (sLeaf 11 175 75 144))
      (.node (13, 74, 166) 144 (sLeaf 13 64 30 36) (sLeaf 13 121 254 72)))

private def mmSt5 : WeightedKeyTree (ℕ × ℕ × ℕ) ℕ :=
  .node (18, 100, 236) 144
    (.node (17, 64, 0) 2 (.node (17, 21, 55) 72 (sLeaf 13 156 75 288) (sLeaf 17 45 22 72))
      (.node (17, 156, 142) 48 (sLeaf 17 100 246 48) (sLeaf 18 49 53 18)))
    (.node (21, 85, 215) 288 (.node (21, 72, 247) 144 (sLeaf 18 154 163 72) (sLeaf 21 73 237 288))
      (.node (21, 104, 274) 72 (sLeaf 21 89 184 144) .empty))

private def mmSt6 : WeightedKeyTree (ℕ × ℕ × ℕ) ℕ :=
  .node (23, 84, 206) 288
    (.node (21, 156, 231) 144
      (.node (21, 139, 181) 144 (sLeaf 21 135 212 288) (sLeaf 21 154 271 288))
      (.node (21, 198, 200) 288 (sLeaf 21 197 210 144) (sLeaf 23 71 238 288)))
    (.node (24, 83, 207) 144 (.node (23, 134, 203) 144 (sLeaf 23 125 234 144) (sLeaf 24 82 217 144))
      (.node (24, 134, 89) 144 (sLeaf 24 89 134 144) (sLeaf 24 164 106 144)))

private def mmSt7 : WeightedKeyTree (ℕ × ℕ × ℕ) ℕ :=
  .node (71, 197, 230) 144
    (.node (28, 100, 238) 144 (.node (28, 82, 188) 72 (sLeaf 24 207 83 288) (sLeaf 28 85 138 144))
      (.node (28, 138, 85) 144 (sLeaf 28 126 144 144) (sLeaf 28 144 126 144)))
    (.node (88, 131, 215) 16 (.node (81, 138, 212) 24 (sLeaf 71 230 197 72) (sLeaf 81 212 138 24))
      (.node (156, 261, 100) 8 (sLeaf 88 215 131 24) .empty))

private def mmSumTree : WeightedKeyTree (ℕ × ℕ × ℕ) ℕ :=
  .node (11, 79, 144) 144 (.node (1, 125, 75) 72 (.node (1, 34, 19) 144 mmSt0 mmSt1)
    (.node (7, 70, 129) 18 mmSt2 mmSt3))
    (.node (21, 106, 234) 144 (.node (13, 137, 143) 144 mmSt4 mmSt5)
    (.node (24, 175, 95) 144 mmSt6 mmSt7))

private def zeroWeights : WeightedKeyTree (ℕ × ℕ × ℕ) ℕ → WeightedKeyTree (ℕ × ℕ × ℕ) ℕ
  | .empty => .empty
  | .node k _ l r => .node k 0 (zeroWeights l) (zeroWeights r)

private def mmZeroTree : WeightedKeyTree (ℕ × ℕ × ℕ) ℕ := zeroWeights mmSumTree

private lemma isZero_mmZeroTree : mmZeroTree.isZeroBy (Nat.beq · 0) = true := rfl

private def mmSrcKey (item : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (item.1, item.2.1, item.2.2.1)

private def mmTargetKey (item : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := mmCanon (mmSrcKey item)

private def mmRedKey (item : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (item.1, item.2.1, item.2.2.1)

private def mkLc (L : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : WeightedKeyTree (ℕ × ℕ × ℕ) ℕ :=
  WeightedKeyTree.insertListBy triLt triBeq mmTargetKey (fun p ↦ p.2.2.2.2) L mmZeroTree

private def mkRc (L : List (ℕ × ℕ × ℕ × ℕ)) : WeightedKeyTree (ℕ × ℕ × ℕ) ℕ :=
  WeightedKeyTree.insertListBy triLt triBeq mmRedKey (fun p ↦ p.2.2.2) L mmZeroTree

private lemma sk_mmLc0 : WeightedKeyTree.sameKeysBy triBeq (mkLc mmChunk0) mmZeroTree = true := rfl

private lemma sk_mmLc1 : WeightedKeyTree.sameKeysBy triBeq (mkLc mmChunk1) mmZeroTree = true := rfl

private lemma sk_mmLc2 : WeightedKeyTree.sameKeysBy triBeq (mkLc mmChunk2) mmZeroTree = true := rfl

private lemma sk_mmLc3 : WeightedKeyTree.sameKeysBy triBeq (mkLc mmChunk3) mmZeroTree = true := rfl

private lemma sk_mmLc4 : WeightedKeyTree.sameKeysBy triBeq (mkLc mmChunk4) mmZeroTree = true := rfl

private lemma sk_mmLc5 : WeightedKeyTree.sameKeysBy triBeq (mkLc mmChunk5) mmZeroTree = true := rfl

private lemma sk_mmLc6 : WeightedKeyTree.sameKeysBy triBeq (mkLc mmChunk6) mmZeroTree = true := rfl

private lemma sk_mmLc7 : WeightedKeyTree.sameKeysBy triBeq (mkLc mmChunk7) mmZeroTree = true := rfl

private lemma sk_mmRc0 : WeightedKeyTree.sameKeysBy triBeq (mkRc mmRed0) mmZeroTree = true := rfl

private lemma sk_mmRc1 : WeightedKeyTree.sameKeysBy triBeq (mkRc mmRed1) mmZeroTree = true := rfl

private lemma sk_mmRc2 : WeightedKeyTree.sameKeysBy triBeq (mkRc mmRed2) mmZeroTree = true := rfl

private lemma sk_mmRc3 : WeightedKeyTree.sameKeysBy triBeq (mkRc mmRed3) mmZeroTree = true := rfl

private lemma sk_mmRc4 : WeightedKeyTree.sameKeysBy triBeq (mkRc mmRed4) mmZeroTree = true := rfl

private lemma sk_mmRc5 : WeightedKeyTree.sameKeysBy triBeq (mkRc mmRed5) mmZeroTree = true := rfl

private lemma sk_mmRc6 : WeightedKeyTree.sameKeysBy triBeq (mkRc mmRed6) mmZeroTree = true := rfl

private lemma sk_mmRc7 : WeightedKeyTree.sameKeysBy triBeq (mkRc mmRed7) mmZeroTree = true := rfl

private def lAllTree : WeightedKeyTree (ℕ × ℕ × ℕ) ℕ :=
  WeightedKeyTree.zipAddList mmZeroTree
    [mkLc mmChunk0, mkLc mmChunk1, mkLc mmChunk2, mkLc mmChunk3,
     mkLc mmChunk4, mkLc mmChunk5, mkLc mmChunk6, mkLc mmChunk7]

private def rAllTree : WeightedKeyTree (ℕ × ℕ × ℕ) ℕ :=
  WeightedKeyTree.zipAddList mmZeroTree
    [mkRc mmRed0, mkRc mmRed1, mkRc mmRed2, mkRc mmRed3,
     mkRc mmRed4, mkRc mmRed5, mkRc mmRed6, mkRc mmRed7]

private lemma lAllTree_eq_sum : lAllTree = mmSumTree := rfl

private lemma rAllTree_eq_sum : rAllTree = mmSumTree := rfl

private lemma lAllTree_eq_rAllTree : lAllTree = rAllTree :=
  lAllTree_eq_sum.trans rAllTree_eq_sum.symm


/-- Mixed-Mixed sum reduction: all 15,120 ordered mixed stacks collapse into 166
`Matrix.FullStab`-orbits and reduce via 42 swap symmetries to 124 unique representatives. -/
theorem sum_mixedMixed_orbits :
    (∑ s ∈ mixedOrderedFinset, innerSum s0Star s) =
      1 * innerSum s0Star (0, 17, 64) + 18 * innerSum s0Star (0, 18, 54) +
      36 * innerSum s0Star (0, 28, 51) + 36 * innerSum s0Star (0, 40, 39) +
      18 * innerSum s0Star (0, 44, 19) + 3 * innerSum s0Star (0, 64, 17) +
      24 * innerSum s0Star (0, 88, 111) + 24 * innerSum s0Star (0, 100, 99) +
      12 * innerSum s0Star (1, 15, 65) + 72 * innerSum s0Star (1, 16, 55) +
      72 * innerSum s0Star (1, 19, 34) + 36 * innerSum s0Star (1, 26, 52) +
      144 * innerSum s0Star (1, 29, 31) + 72 * innerSum s0Star (1, 30, 49) +
      144 * innerSum s0Star (1, 31, 29) + 144 * innerSum s0Star (1, 34, 19) +
      72 * innerSum s0Star (1, 49, 30) + 36 * innerSum s0Star (1, 52, 26) +
      72 * innerSum s0Star (1, 55, 16) + 36 * innerSum s0Star (1, 65, 15) +
      72 * innerSum s0Star (1, 75, 125) + 144 * innerSum s0Star (1, 76, 115) +
      288 * innerSum s0Star (1, 79, 94) + 72 * innerSum s0Star (1, 86, 112) +
      288 * innerSum s0Star (1, 89, 91) + 144 * innerSum s0Star (1, 90, 109) +
      288 * innerSum s0Star (1, 91, 89) + 288 * innerSum s0Star (1, 94, 79) +
      144 * innerSum s0Star (1, 109, 90) + 24 * innerSum s0Star (1, 112, 86) +
      144 * innerSum s0Star (1, 115, 76) + 72 * innerSum s0Star (1, 125, 75) +
      18 * innerSum s0Star (3, 27, 33) + 36 * innerSum s0Star (3, 30, 69) +
      36 * innerSum s0Star (3, 33, 27) + 36 * innerSum s0Star (3, 36, 17) +
      72 * innerSum s0Star (3, 67, 50) + 36 * innerSum s0Star (3, 69, 30) +
      72 * innerSum s0Star (3, 87, 93) + 144 * innerSum s0Star (3, 90, 129) +
      72 * innerSum s0Star (3, 93, 87) + 72 * innerSum s0Star (3, 96, 77) +
      144 * innerSum s0Star (3, 100, 128) + 144 * innerSum s0Star (3, 127, 110) +
      144 * innerSum s0Star (3, 129, 90) + 3 * innerSum s0Star (7, 10, 69) +
      3 * innerSum s0Star (7, 69, 10) + 18 * innerSum s0Star (7, 70, 129) +
      18 * innerSum s0Star (7, 129, 70) + 72 * innerSum s0Star (11, 6, 58) +
      72 * innerSum s0Star (11, 9, 39) + 144 * innerSum s0Star (11, 24, 31) +
      144 * innerSum s0Star (11, 31, 24) + 144 * innerSum s0Star (11, 39, 9) +
      72 * innerSum s0Star (11, 44, 30) + 144 * innerSum s0Star (11, 45, 50) +
      144 * innerSum s0Star (11, 50, 45) + 72 * innerSum s0Star (11, 58, 6) +
      72 * innerSum s0Star (11, 62, 28) + 24 * innerSum s0Star (11, 68, 5) +
      144 * innerSum s0Star (11, 75, 175) + 288 * innerSum s0Star (11, 76, 165) +
      144 * innerSum s0Star (11, 79, 144) + 288 * innerSum s0Star (11, 82, 245) +
      288 * innerSum s0Star (11, 83, 235) + 288 * innerSum s0Star (11, 101, 274) +
      288 * innerSum s0Star (11, 103, 234) + 288 * innerSum s0Star (11, 135, 172) +
      288 * innerSum s0Star (11, 139, 141) + 144 * innerSum s0Star (11, 157, 170) +
      288 * innerSum s0Star (11, 158, 160) + 48 * innerSum s0Star (11, 159, 140) +
      288 * innerSum s0Star (11, 165, 76) + 144 * innerSum s0Star (11, 175, 75) +
      36 * innerSum s0Star (13, 26, 33) + 36 * innerSum s0Star (13, 64, 30) +
      144 * innerSum s0Star (13, 74, 166) + 72 * innerSum s0Star (13, 121, 254) +
      144 * innerSum s0Star (13, 137, 143) + 288 * innerSum s0Star (13, 156, 75) +
      72 * innerSum s0Star (17, 21, 55) + 72 * innerSum s0Star (17, 45, 22) +
      2 * innerSum s0Star (17, 64, 0) + 48 * innerSum s0Star (17, 100, 246) +
      48 * innerSum s0Star (17, 156, 142) + 18 * innerSum s0Star (18, 49, 53) +
      144 * innerSum s0Star (18, 100, 236) + 72 * innerSum s0Star (18, 154, 163) +
      144 * innerSum s0Star (21, 72, 247) + 288 * innerSum s0Star (21, 73, 237) +
      288 * innerSum s0Star (21, 85, 215) + 144 * innerSum s0Star (21, 89, 184) +
      72 * innerSum s0Star (21, 104, 274) + 144 * innerSum s0Star (21, 106, 234) +
      288 * innerSum s0Star (21, 135, 212) + 144 * innerSum s0Star (21, 139, 181) +
      288 * innerSum s0Star (21, 154, 271) + 144 * innerSum s0Star (21, 156, 231) +
      144 * innerSum s0Star (21, 197, 210) + 288 * innerSum s0Star (21, 198, 200) +
      288 * innerSum s0Star (23, 71, 238) + 288 * innerSum s0Star (23, 84, 206) +
      144 * innerSum s0Star (23, 125, 234) + 144 * innerSum s0Star (23, 134, 203) +
      144 * innerSum s0Star (24, 82, 217) + 144 * innerSum s0Star (24, 83, 207) +
      144 * innerSum s0Star (24, 89, 134) + 144 * innerSum s0Star (24, 134, 89) +
      144 * innerSum s0Star (24, 164, 106) + 144 * innerSum s0Star (24, 175, 95) +
      288 * innerSum s0Star (24, 207, 83) + 72 * innerSum s0Star (28, 82, 188) +
      144 * innerSum s0Star (28, 85, 138) + 144 * innerSum s0Star (28, 100, 238) +
      144 * innerSum s0Star (28, 126, 144) + 144 * innerSum s0Star (28, 138, 85) +
      144 * innerSum s0Star (28, 144, 126) + 144 * innerSum s0Star (71, 197, 230) +
      72 * innerSum s0Star (71, 230, 197) + 24 * innerSum s0Star (81, 138, 212) +
      24 * innerSum s0Star (81, 212, 138) + 16 * innerSum s0Star (88, 131, 215) +
      24 * innerSum s0Star (88, 215, 131) + 8 * innerSum s0Star (156, 261, 100) := by
  have hcov := sum_eq_of_indexed_orbit_cover fullAct fullStabOfIdx finTriKey mixedOrderedFinset
    (innerSum s0Star) fullAct_one fullAct_mul (fun g _ hs ↦ fullAct_mem_mixedOrdered g hs)
    innerSum_fullAct fullStabOfIdx_bijective mmAll (fun item ↦ mkTriFin item.1 item.2.1 item.2.2.1)
    mmItemKey (fun item ↦ (scanMM item.1 item.2.1 item.2.2.1).2) (fun item ↦ item.2.2.2.2)
    mmAll_sorted (fun item hmem ↦ checkMMItem_sound (mmAll_ok item hmem))
    (mmAll_sum.trans card_mixedOrderedFinset.symm)
  rw [hcov]
  let F : Fin 280 × Fin 280 × Fin 280 → ℕ := innerSum s0Star
  have hmerge := WeightedKeyTree.sum_flatten_eq_of_merge triLt triBeq (Nat.beq · 0)
    (fun {x y} ↦ triBeq_iff x y) (fun {c} h ↦ Nat.beq_eq.mp h)
    (fun p ↦ F (mkTriFin p.1 p.2.1 p.2.2)) mmSrcKey mmTargetKey (fun p ↦ p.2.2.2.2)
    mmRedKey (fun p ↦ p.2.2.2) (fun item ↦ mmCanon_innerSum_eq (mmSrcKey item))
    mmZeroTree mmChunks mmReds isZero_mmZeroTree
    (fun ch hch ↦ by
      simp only [mmChunks, List.mem_cons, List.not_mem_nil, or_false] at hch
      rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [sk_mmLc0, sk_mmLc1, sk_mmLc2, sk_mmLc3, sk_mmLc4, sk_mmLc5, sk_mmLc6, sk_mmLc7])
    (fun ch hch ↦ by
      simp only [mmReds, List.mem_cons, List.not_mem_nil, or_false] at hch
      rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [sk_mmRc0, sk_mmRc1, sk_mmRc2, sk_mmRc3, sk_mmRc4, sk_mmRc5, sk_mmRc6, sk_mmRc7])
    lAllTree_eq_rAllTree
  change (mmChunks.flatten.map fun item ↦
      item.2.2.2.2 * F (mkTriFin (mmSrcKey item).1 (mmSrcKey item).2.1 (mmSrcKey item).2.2)).sum = _
  rw [hmerge]
  have hfold : ∀ (acc : ℕ) (L : List ℕ), acc + L.sum = L.foldl (· + ·) acc := by
    intro acc L; induction L generalizing acc with
    | nil => simp | cons x xs ih => rw [List.sum_cons, ← add_assoc, ih, List.foldl_cons]
  let rs (L : List (ℕ × ℕ × ℕ × ℕ)) : ℕ :=
    (L.map fun item ↦ item.2.2.2 * F (mkTriFin item.1 item.2.1 item.2.2.1)).sum
  have hrs : ∀ (acc : ℕ) (L₁ L₂ : List (ℕ × ℕ × ℕ × ℕ)), acc + (rs L₁ + rs L₂) =
      ((L₁ ++ L₂).map fun item ↦
        item.2.2.2 * F (mkTriFin item.1 item.2.1 item.2.2.1)).foldl (· + ·) acc := by
    intro acc L₁ L₂; simp only [rs, ← List.sum_append, ← List.map_append]; exact hfold acc _
  have hred01 : rs mmRed0 + rs mmRed1 =
      1 * F (0, 17, 64) + 18 * F (0, 18, 54) + 36 * F (0, 28, 51) + 36 * F (0, 40, 39) +
      18 * F (0, 44, 19) + 3 * F (0, 64, 17) + 24 * F (0, 88, 111) + 24 * F (0, 100, 99) +
      12 * F (1, 15, 65) + 72 * F (1, 16, 55) + 72 * F (1, 19, 34) + 36 * F (1, 26, 52) +
      144 * F (1, 29, 31) + 72 * F (1, 30, 49) + 144 * F (1, 31, 29) + 144 * F (1, 34, 19) +
      72 * F (1, 49, 30) + 36 * F (1, 52, 26) + 72 * F (1, 55, 16) + 36 * F (1, 65, 15) +
      72 * F (1, 75, 125) + 144 * F (1, 76, 115) + 288 * F (1, 79, 94) + 72 * F (1, 86, 112) +
      288 * F (1, 89, 91) + 144 * F (1, 90, 109) + 288 * F (1, 91, 89) + 288 * F (1, 94, 79) +
      144 * F (1, 109, 90) + 24 * F (1, 112, 86) + 144 * F (1, 115, 76) + 72 * F (1, 125, 75) := by
    simp only [rs, mmRed0, mmRed1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, ← add_assoc]; rfl
  have hred23 : ∀ acc, acc + (rs mmRed2 + rs mmRed3) =
        acc + 18 * F (3, 27, 33) + 36 * F (3, 30, 69) + 36 * F (3, 33, 27) + 36 * F (3, 36, 17) +
        72 * F (3, 67, 50) + 36 * F (3, 69, 30) + 72 * F (3, 87, 93) + 144 * F (3, 90, 129) +
        72 * F (3, 93, 87) + 72 * F (3, 96, 77) + 144 * F (3, 100, 128) + 144 * F (3, 127, 110) +
        144 * F (3, 129, 90) + 3 * F (7, 10, 69) + 3 * F (7, 69, 10) + 18 * F (7, 70, 129) +
        18 * F (7, 129, 70) + 72 * F (11, 6, 58) + 72 * F (11, 9, 39) + 144 * F (11, 24, 31) +
        144 * F (11, 31, 24) + 144 * F (11, 39, 9) + 72 * F (11, 44, 30) + 144 * F (11, 45, 50) +
        144 * F (11, 50, 45) + 72 * F (11, 58, 6) + 72 * F (11, 62, 28) + 24 * F (11, 68, 5) +
        144 * F (11, 75, 175) + 288 * F (11, 76, 165) + 144 * F (11, 79, 144) +
        288 * F (11, 82, 245) := fun acc ↦ by
    rw [hrs]; simp only [mmRed2, mmRed3, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.foldl_cons, List.foldl_nil]; rfl
  have hred45 : ∀ acc, acc + (rs mmRed4 + rs mmRed5) =
        acc + 288 * F (11, 83, 235) + 288 * F (11, 101, 274) + 288 * F (11, 103, 234) +
        288 * F (11, 135, 172) + 288 * F (11, 139, 141) + 144 * F (11, 157, 170) +
        288 * F (11, 158, 160) + 48 * F (11, 159, 140) + 288 * F (11, 165, 76) +
        144 * F (11, 175, 75) + 36 * F (13, 26, 33) + 36 * F (13, 64, 30) + 144 * F (13, 74, 166) +
        72 * F (13, 121, 254) + 144 * F (13, 137, 143) + 288 * F (13, 156, 75) +
        72 * F (17, 21, 55) + 72 * F (17, 45, 22) + 2 * F (17, 64, 0) + 48 * F (17, 100, 246) +
        48 * F (17, 156, 142) + 18 * F (18, 49, 53) + 144 * F (18, 100, 236) +
        72 * F (18, 154, 163) + 144 * F (21, 72, 247) + 288 * F (21, 73, 237) +
        288 * F (21, 85, 215) + 144 * F (21, 89, 184) + 72 * F (21, 104, 274) +
        144 * F (21, 106, 234) := fun acc ↦ by
    rw [hrs]; simp only [mmRed4, mmRed5, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.foldl_cons, List.foldl_nil]; rfl
  have hred67 : ∀ acc, acc + (rs mmRed6 + rs mmRed7) =
        acc + 288 * F (21, 135, 212) + 144 * F (21, 139, 181) + 288 * F (21, 154, 271) +
        144 * F (21, 156, 231) + 144 * F (21, 197, 210) + 288 * F (21, 198, 200) +
        288 * F (23, 71, 238) + 288 * F (23, 84, 206) + 144 * F (23, 125, 234) +
        144 * F (23, 134, 203) + 144 * F (24, 82, 217) + 144 * F (24, 83, 207) +
        144 * F (24, 89, 134) + 144 * F (24, 134, 89) + 144 * F (24, 164, 106) +
        144 * F (24, 175, 95) + 288 * F (24, 207, 83) + 72 * F (28, 82, 188) +
        144 * F (28, 85, 138) + 144 * F (28, 100, 238) + 144 * F (28, 126, 144) +
        144 * F (28, 138, 85) + 144 * F (28, 144, 126) + 144 * F (71, 197, 230) +
        72 * F (71, 230, 197) + 24 * F (81, 138, 212) + 24 * F (81, 212, 138) +
        16 * F (88, 131, 215) + 24 * F (88, 215, 131) + 8 * F (156, 261, 100) := fun acc ↦ by
    rw [hrs]; simp only [mmRed6, mmRed7, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.foldl_cons, List.foldl_nil]; rfl
  have hsplit : (mmReds.flatten.map fun item ↦
      item.2.2.2 * F (mkTriFin item.1 item.2.1 item.2.2.1)).sum =
      ((rs mmRed0 + rs mmRed1) + (rs mmRed2 + rs mmRed3)) +
        (rs mmRed4 + rs mmRed5) + (rs mmRed6 + rs mmRed7) := by
    simp only [mmReds, rs, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.map_append, List.sum_append, add_assoc]
  rw [show (mmReds.flatten.map fun item ↦
      item.2.2.2 * F (mkTriFin (mmRedKey item).1 (mmRedKey item).2.1 (mmRedKey item).2.2)).sum =
      (mmReds.flatten.map fun item ↦
      item.2.2.2 * F (mkTriFin item.1 item.2.1 item.2.2.1)).sum from rfl]
  rw [hsplit, hred01, hred23, hred45, hred67]

end MixedMixedCovering

section MasterOrbitDecomposition

/-- Master orbit decomposition of `Matrix.sudokuTensorSum` into 5 Pure-Pure, 10 Pure-Mixed, and
124 Mixed-Mixed `Matrix.innerSum` orbit representatives. -/
theorem sudokuTensorSum_eq_orbits :
    sudokuTensorSum =
      40320 * (1 * innerSum (0, 0, 0) (0, 0, 0) + 27 * innerSum (0, 0, 0) (1, 1, 1) +
        162 * innerSum (0, 0, 0) (11, 11, 11) + 54 * innerSum (0, 0, 0) (17, 17, 17) +
        36 * innerSum (0, 0, 0) (155, 155, 155)) +
      241920 * (27 * innerSum (0, 0, 0) (0, 17, 64) + 324 * innerSum (0, 0, 0) (1, 15, 65) +
        324 * innerSum (0, 0, 0) (1, 19, 34) + 27 * innerSum (0, 0, 0) (1, 30, 49) +
        54 * innerSum (0, 0, 0) (11, 24, 31) + 648 * innerSum (0, 0, 0) (11, 27, 52) +
        648 * innerSum (0, 0, 0) (11, 75, 175) + 216 * innerSum (0, 0, 0) (11, 102, 244) +
        216 * innerSum (0, 0, 0) (17, 100, 246) + 36 * innerSum (0, 0, 0) (155, 166, 175)) +
      544320 * (
        1 * innerSum s0Star (0, 17, 64) + 18 * innerSum s0Star (0, 18, 54) +
        36 * innerSum s0Star (0, 28, 51) + 36 * innerSum s0Star (0, 40, 39) +
        18 * innerSum s0Star (0, 44, 19) + 3 * innerSum s0Star (0, 64, 17) +
        24 * innerSum s0Star (0, 88, 111) + 24 * innerSum s0Star (0, 100, 99) +
        12 * innerSum s0Star (1, 15, 65) + 72 * innerSum s0Star (1, 16, 55) +
        72 * innerSum s0Star (1, 19, 34) + 36 * innerSum s0Star (1, 26, 52) +
        144 * innerSum s0Star (1, 29, 31) + 72 * innerSum s0Star (1, 30, 49) +
        144 * innerSum s0Star (1, 31, 29) + 144 * innerSum s0Star (1, 34, 19) +
        72 * innerSum s0Star (1, 49, 30) + 36 * innerSum s0Star (1, 52, 26) +
        72 * innerSum s0Star (1, 55, 16) + 36 * innerSum s0Star (1, 65, 15) +
        72 * innerSum s0Star (1, 75, 125) + 144 * innerSum s0Star (1, 76, 115) +
        288 * innerSum s0Star (1, 79, 94) + 72 * innerSum s0Star (1, 86, 112) +
        288 * innerSum s0Star (1, 89, 91) + 144 * innerSum s0Star (1, 90, 109) +
        288 * innerSum s0Star (1, 91, 89) + 288 * innerSum s0Star (1, 94, 79) +
        144 * innerSum s0Star (1, 109, 90) + 24 * innerSum s0Star (1, 112, 86) +
        144 * innerSum s0Star (1, 115, 76) + 72 * innerSum s0Star (1, 125, 75) +
        18 * innerSum s0Star (3, 27, 33) + 36 * innerSum s0Star (3, 30, 69) +
        36 * innerSum s0Star (3, 33, 27) + 36 * innerSum s0Star (3, 36, 17) +
        72 * innerSum s0Star (3, 67, 50) + 36 * innerSum s0Star (3, 69, 30) +
        72 * innerSum s0Star (3, 87, 93) + 144 * innerSum s0Star (3, 90, 129) +
        72 * innerSum s0Star (3, 93, 87) + 72 * innerSum s0Star (3, 96, 77) +
        144 * innerSum s0Star (3, 100, 128) + 144 * innerSum s0Star (3, 127, 110) +
        144 * innerSum s0Star (3, 129, 90) + 3 * innerSum s0Star (7, 10, 69) +
        3 * innerSum s0Star (7, 69, 10) + 18 * innerSum s0Star (7, 70, 129) +
        18 * innerSum s0Star (7, 129, 70) + 72 * innerSum s0Star (11, 6, 58) +
        72 * innerSum s0Star (11, 9, 39) + 144 * innerSum s0Star (11, 24, 31) +
        144 * innerSum s0Star (11, 31, 24) + 144 * innerSum s0Star (11, 39, 9) +
        72 * innerSum s0Star (11, 44, 30) + 144 * innerSum s0Star (11, 45, 50) +
        144 * innerSum s0Star (11, 50, 45) + 72 * innerSum s0Star (11, 58, 6) +
        72 * innerSum s0Star (11, 62, 28) + 24 * innerSum s0Star (11, 68, 5) +
        144 * innerSum s0Star (11, 75, 175) + 288 * innerSum s0Star (11, 76, 165) +
        144 * innerSum s0Star (11, 79, 144) + 288 * innerSum s0Star (11, 82, 245) +
        288 * innerSum s0Star (11, 83, 235) + 288 * innerSum s0Star (11, 101, 274) +
        288 * innerSum s0Star (11, 103, 234) + 288 * innerSum s0Star (11, 135, 172) +
        288 * innerSum s0Star (11, 139, 141) + 144 * innerSum s0Star (11, 157, 170) +
        288 * innerSum s0Star (11, 158, 160) + 48 * innerSum s0Star (11, 159, 140) +
        288 * innerSum s0Star (11, 165, 76) + 144 * innerSum s0Star (11, 175, 75) +
        36 * innerSum s0Star (13, 26, 33) + 36 * innerSum s0Star (13, 64, 30) +
        144 * innerSum s0Star (13, 74, 166) + 72 * innerSum s0Star (13, 121, 254) +
        144 * innerSum s0Star (13, 137, 143) + 288 * innerSum s0Star (13, 156, 75) +
        72 * innerSum s0Star (17, 21, 55) + 72 * innerSum s0Star (17, 45, 22) +
        2 * innerSum s0Star (17, 64, 0) + 48 * innerSum s0Star (17, 100, 246) +
        48 * innerSum s0Star (17, 156, 142) + 18 * innerSum s0Star (18, 49, 53) +
        144 * innerSum s0Star (18, 100, 236) + 72 * innerSum s0Star (18, 154, 163) +
        144 * innerSum s0Star (21, 72, 247) + 288 * innerSum s0Star (21, 73, 237) +
        288 * innerSum s0Star (21, 85, 215) + 144 * innerSum s0Star (21, 89, 184) +
        72 * innerSum s0Star (21, 104, 274) + 144 * innerSum s0Star (21, 106, 234) +
        288 * innerSum s0Star (21, 135, 212) + 144 * innerSum s0Star (21, 139, 181) +
        288 * innerSum s0Star (21, 154, 271) + 144 * innerSum s0Star (21, 156, 231) +
        144 * innerSum s0Star (21, 197, 210) + 288 * innerSum s0Star (21, 198, 200) +
        288 * innerSum s0Star (23, 71, 238) + 288 * innerSum s0Star (23, 84, 206) +
        144 * innerSum s0Star (23, 125, 234) + 144 * innerSum s0Star (23, 134, 203) +
        144 * innerSum s0Star (24, 82, 217) + 144 * innerSum s0Star (24, 83, 207) +
        144 * innerSum s0Star (24, 89, 134) + 144 * innerSum s0Star (24, 134, 89) +
        144 * innerSum s0Star (24, 164, 106) + 144 * innerSum s0Star (24, 175, 95) +
        288 * innerSum s0Star (24, 207, 83) + 72 * innerSum s0Star (28, 82, 188) +
        144 * innerSum s0Star (28, 85, 138) + 144 * innerSum s0Star (28, 100, 238) +
        144 * innerSum s0Star (28, 126, 144) + 144 * innerSum s0Star (28, 138, 85) +
        144 * innerSum s0Star (28, 144, 126) + 144 * innerSum s0Star (71, 197, 230) +
        72 * innerSum s0Star (71, 230, 197) + 24 * innerSum s0Star (81, 138, 212) +
        24 * innerSum s0Star (81, 212, 138) + 16 * innerSum s0Star (88, 131, 215) +
        24 * innerSum s0Star (88, 215, 131) + 8 * innerSum s0Star (156, 261, 100)) := by
  rw [sudokuTensorSum_decomp, sum_purePure_orbits, sum_pureMixed_triTree, sum_pureMixed_orbits,
    sum_mixStack_eq_sum_mixedOrdered, sum_mixedMixed_orbits]
  have h1 : ∀ x, 3360 * (12 * x) = 40320 * x := fun x ↦ by ring
  have h2 : ∀ x, 6720 * (6 * (6 * x)) = 241920 * x := fun x ↦ by ring
  have h3 : ∀ x, 90720 * (6 * x) = 544320 * x := fun x ↦ by ring
  rw [h1, h2, h3]

end MasterOrbitDecomposition

end Sudoku

end PaperLib.Combinatorics.StructuralDecomposition

end
