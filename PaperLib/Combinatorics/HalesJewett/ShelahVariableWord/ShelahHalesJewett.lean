/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.HalesJewett

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Shelah's Variable-Word Proof of Hales–Jewett, Van der Waerden, and Gallai–Witt

This module develops a self-contained, primitive-recursive proof of the Hales–Jewett theorem
following Shelah's variable-word method, together with quantitative and qualitative multidimensional
Hales–Jewett, Van der Waerden, and Gallai–Witt theorems over standard Lean axioms.

## Main definitions

* `PaperLib.SetTheory.NashWilliamsEllentuckHJ.CombinatorialLine`: canonical alias of
  `Combinatorics.Line`.
* `PaperLib.SetTheory.NashWilliamsEllentuckHJ.CombinatorialSubspace`: canonical alias of
  `Combinatorics.Subspace`.
* `PaperLib.SetTheory.NashWilliamsEllentuckHJ.lineWildcards`,
  `PaperLib.SetTheory.NashWilliamsEllentuckHJ.subspaceWildcards`: active wildcard coordinate sets.
* `PaperLib.SetTheory.NashWilliamsEllentuckHJ.reindexLine`,
  `PaperLib.SetTheory.NashWilliamsEllentuckHJ.compSubspaceLine`,
  `PaperLib.SetTheory.NashWilliamsEllentuckHJ.concatLineSubspace`: variable-word combinators.
* `PaperLib.SetTheory.NashWilliamsEllentuckHJ.shelahCubeDim`,
  `PaperLib.SetTheory.NashWilliamsEllentuckHJ.shelahHJ`,
  `PaperLib.SetTheory.NashWilliamsEllentuckHJ.shelahSubspaceHJ`: primitive-recursive Shelah
  dimension bounds.
* `PaperLib.SetTheory.NashWilliamsEllentuckHJ.shelahStepWord`,
  `PaperLib.SetTheory.NashWilliamsEllentuckHJ.shelahIntervalLine`: step words and interval
  variable words.

## Main results

* `PaperLib.SetTheory.NashWilliamsEllentuckHJ.shelah_cube_lemma`: Shelah's Cube Lemma for block
  products.
* `PaperLib.SetTheory.NashWilliamsEllentuckHJ.halesJewett_shelah_quantitative`:
  primitive-recursive quantitative Hales–Jewett theorem.
* `PaperLib.SetTheory.NashWilliamsEllentuckHJ.halesJewett_monochromaticLine`: qualitative
  Hales–Jewett theorem for arbitrary finite alphabets and color types.
* `PaperLib.SetTheory.NashWilliamsEllentuckHJ.halesJewett_subspace_shelah_quantitative` and
  `PaperLib.SetTheory.NashWilliamsEllentuckHJ.halesJewett_monochromaticSubspace`: quantitative and
  qualitative multidimensional Hales–Jewett theorems.
* `PaperLib.SetTheory.NashWilliamsEllentuckHJ.vanDerWaerden_shelah_quantitative` and
  `PaperLib.SetTheory.NashWilliamsEllentuckHJ.vanDerWaerden_monochromaticAP`: quantitative and
  qualitative Van der Waerden theorems.
* `PaperLib.SetTheory.NashWilliamsEllentuckHJ.gallaiWitt_addCommMonoid`,
  `PaperLib.SetTheory.NashWilliamsEllentuckHJ.gallaiWitt_homotheticCopy`,
  `PaperLib.SetTheory.NashWilliamsEllentuckHJ.gallaiWitt_finGrid_quantitative`,
  `PaperLib.SetTheory.NashWilliamsEllentuckHJ.gallaiWitt_int_homotheticCopy`, and
  `PaperLib.SetTheory.NashWilliamsEllentuckHJ.gallaiWitt_unitSquare`: Gallai–Witt theorems over
  commutative monoids, finite grids, integer lattices, and the planar unit square.

## References

* S. Shelah, *Primitive Recursive Bounds for Van Der Waerden Numbers*, Journal of the American
  Mathematical Society, 1988, doi:10.1090/s0894-0347-1988-0929498-x.
* A. W. Hales, R. I. Jewett, *Regularity and positional games*, Transactions of the American
  Mathematical Society, 1963, doi:10.1090/s0002-9947-1963-0143712-1.
* Y. Li, Q. Lin, *Elementary Methods of Graph Ramsey Theory*, Springer, 2022,
  doi:10.1007/978-3-031-12762-5.
* N. Alon, J. H. Spencer, *The Probabilistic Method*, John Wiley & Sons, 2000,
  doi:10.1002/0471722154.
-/

namespace PaperLib.SetTheory.NashWilliamsEllentuckHJ

public section

open scoped Finset

/-! ## Section 1: Variable Words, Combinatorial Lines, and Subspaces -/

/-- A combinatorial line in the cube `ι → α`, represented canonically via `Combinatorics.Line`. -/
abbrev CombinatorialLine (α ι : Type*) := Combinatorics.Line α ι

/-- An `η`-dimensional combinatorial subspace in `ι → α`, represented canonically via
`Combinatorics.Subspace`. -/
abbrev CombinatorialSubspace (η α ι : Type*) := Combinatorics.Subspace η α ι

section LineAndSubspaceAPI

variable {η η' α α' ι ι' κ : Type*}

/-- The set of active wildcard coordinates of a combinatorial line `l`. -/
def lineWildcards (l : CombinatorialLine α ι) : Set ι :=
  {i | l.idxFun i = none}

/-- Definitional characterization of `lineWildcards`. -/
theorem lineWildcards_def (l : CombinatorialLine α ι) :
    lineWildcards l = {i | l.idxFun i = none} := by
  rfl

/-- Membership characterization for `lineWildcards`. -/
@[simp]
theorem mem_lineWildcards_iff (l : CombinatorialLine α ι) (i : ι) :
    i ∈ lineWildcards l ↔ l.idxFun i = none := by
  rfl

/-- Every combinatorial line has at least one active wildcard coordinate. -/
theorem lineWildcards_nonempty (l : CombinatorialLine α ι) :
    (lineWildcards l).Nonempty :=
  l.proper

/-- Evaluating a combinatorial line at a wildcard coordinate returns the substituted letter. -/
theorem line_apply_wildcard {l : CombinatorialLine α ι} {i : ι}
    (hi : i ∈ lineWildcards l) (x : α) :
    l x i = x :=
  l.apply_none x i hi

/-- Evaluating a combinatorial line at a fixed coordinate returns the fixed letter. -/
theorem line_apply_fixed {l : CombinatorialLine α ι} {i : ι} {a : α}
    (hi : l.idxFun i = some a) (x : α) :
    l x i = a :=
  Combinatorics.Line.apply_some hi

/-- The set of coordinates controlled by variable `e : η` in a combinatorial subspace `s`. -/
def subspaceWildcards (s : CombinatorialSubspace η α ι) (e : η) : Set ι :=
  {i | s.idxFun i = Sum.inr e}

/-- Definitional characterization of `subspaceWildcards`. -/
theorem subspaceWildcards_def (s : CombinatorialSubspace η α ι) (e : η) :
    subspaceWildcards s e = {i | s.idxFun i = Sum.inr e} := by
  rfl

/-- Membership characterization for `subspaceWildcards`. -/
@[simp]
theorem mem_subspaceWildcards_iff (s : CombinatorialSubspace η α ι) (e : η) (i : ι) :
    i ∈ subspaceWildcards s e ↔ s.idxFun i = Sum.inr e := by
  rfl

/-- Every variable direction of a combinatorial subspace has at least one wildcard coordinate. -/
theorem subspaceWildcards_nonempty (s : CombinatorialSubspace η α ι) (e : η) :
    (subspaceWildcards s e).Nonempty :=
  s.proper e

/-- Wildcard coordinate sets for distinct variable directions of a subspace are disjoint. -/
theorem subspaceWildcards_pairwise_disjoint (s : CombinatorialSubspace η α ι) :
    Pairwise (fun e₁ e₂ => Disjoint (subspaceWildcards s e₁) (subspaceWildcards s e₂)) := by
  intro e₁ e₂ hne
  rw [Set.disjoint_left]
  intro i hi₁ hi₂
  have h1 : s.idxFun i = Sum.inr e₁ := hi₁
  have h2 : s.idxFun i = Sum.inr e₂ := hi₂
  exact hne (Sum.inr.inj (h1.symm.trans h2))

/-- Evaluating a combinatorial subspace at a wildcard coordinate for `e` returns `x e`. -/
theorem subspace_apply_wildcard {s : CombinatorialSubspace η α ι} {e : η} {i : ι}
    (hi : i ∈ subspaceWildcards s e) (x : η → α) :
    s x i = x e :=
  Combinatorics.Subspace.apply_inr hi

/-- Evaluating a combinatorial subspace at a fixed coordinate returns the fixed letter. -/
theorem subspace_apply_fixed {s : CombinatorialSubspace η α ι} {i : ι} {a : α}
    (hi : s.idxFun i = Sum.inl a) (x : η → α) :
    s x i = a :=
  Combinatorics.Subspace.apply_inl hi

/-- Transport a combinatorial line along equivalences of alphabet and coordinate index types. -/
def reindexLine (l : CombinatorialLine α ι) (eα : α ≃ α') (eι : ι ≃ ι') :
    CombinatorialLine α' ι' where
  idxFun i := (l.idxFun (eι.symm i)).map eα
  proper := by
    obtain ⟨i, hi⟩ := l.proper
    exact ⟨eι i, by simp [hi]⟩

/-- Definitional formula for the underlying word of `reindexLine`. -/
theorem reindexLine_idxFun (l : CombinatorialLine α ι) (eα : α ≃ α') (eι : ι ≃ ι') (i : ι') :
    (reindexLine l eα eι).idxFun i = (l.idxFun (eι.symm i)).map eα := by
  rfl

/-- Evaluation formula for `reindexLine`. -/
@[simp]
theorem reindexLine_apply (l : CombinatorialLine α ι) (eα : α ≃ α') (eι : ι ≃ ι') (x : α') :
    reindexLine l eα eι x = eα ∘ l (eα.symm x) ∘ eι.symm := by
  funext i
  change ((l.idxFun (eι.symm i)).map eα).getD x = eα ((l.idxFun (eι.symm i)).getD (eα.symm x))
  cases h : l.idxFun (eι.symm i) with
  | none => simp
  | some a => simp

/-- Monochromaticity transport under `reindexLine`. -/
@[simp]
theorem isMono_reindexLine {l : CombinatorialLine α ι} {eα : α ≃ α'} {eι : ι ≃ ι'}
    {c : (ι' → α') → κ} :
    (reindexLine l eα eι).IsMono c ↔ l.IsMono (fun v => c (eα ∘ v ∘ eι.symm)) := by
  constructor
  · rintro ⟨col, hcol⟩
    refine ⟨col, fun x => ?_⟩
    have h := hcol (eα x)
    simpa only [reindexLine_apply, Equiv.symm_apply_apply] using h
  · rintro ⟨col, hcol⟩
    refine ⟨col, fun x => ?_⟩
    simpa only [reindexLine_apply] using hcol (eα.symm x)

/-- Compose a combinatorial subspace `s` with a combinatorial line `l` in its parameter cube. -/
def compSubspaceLine (s : CombinatorialSubspace η α ι) (l : CombinatorialLine α η) :
    CombinatorialLine α ι where
  idxFun i :=
    match s.idxFun i with
    | Sum.inl a => some a
    | Sum.inr e => l.idxFun e
  proper := by
    obtain ⟨e, he⟩ := l.proper
    obtain ⟨i, hi⟩ := s.proper e
    exact ⟨i, by simp [hi, he]⟩

/-- Definitional formula for the underlying word of `compSubspaceLine`. -/
theorem compSubspaceLine_idxFun (s : CombinatorialSubspace η α ι)
    (l : CombinatorialLine α η) (i : ι) :
    (compSubspaceLine s l).idxFun i =
      match s.idxFun i with
      | Sum.inl a => some a
      | Sum.inr e => l.idxFun e := by
  rfl

/-- Evaluation formula for `compSubspaceLine`. -/
@[simp]
theorem compSubspaceLine_apply (s : CombinatorialSubspace η α ι)
    (l : CombinatorialLine α η) (x : α) :
    compSubspaceLine s l x = s (l x) := by
  funext i
  change ((compSubspaceLine s l).idxFun i).getD x = (s.idxFun i).elim id (l x)
  rw [compSubspaceLine_idxFun]
  cases h : s.idxFun i with
  | inl a => simp
  | inr e => simp [Combinatorics.Line.coe_apply]

/-- Monochromaticity transport under `compSubspaceLine`. -/
@[simp]
theorem isMono_compSubspaceLine {s : CombinatorialSubspace η α ι}
    {l : CombinatorialLine α η} {c : (ι → α) → κ} :
    (compSubspaceLine s l).IsMono c ↔ l.IsMono (fun v => c (s v)) := by
  refine exists_congr fun col => forall_congr' fun x => ?_
  rw [compSubspaceLine_apply]

/-- Concatenate a combinatorial line in `ι → α` and an `η`-dimensional subspace in `ι' → α` into
an `Option η`-dimensional subspace in `(ι ⊕ ι') → α`. -/
def concatLineSubspace (l : CombinatorialLine α ι) (s : CombinatorialSubspace η α ι') :
    CombinatorialSubspace (Option η) α (ι ⊕ ι') where
  idxFun :=
    Sum.elim
      (fun i => (l.idxFun i).elim (Sum.inr none) Sum.inl)
      (fun i' => (s.idxFun i').map id some)
  proper e := by
    cases e with
    | none =>
      obtain ⟨i, hi⟩ := l.proper
      exact ⟨Sum.inl i, by simp [hi]⟩
    | some e' =>
      obtain ⟨i', hi'⟩ := s.proper e'
      exact ⟨Sum.inr i', by simp [hi']⟩

/-- Combine a single letter `x : α` and an `η`-tuple `y : η → α` into an `Option η`-tuple. -/
def evalConcat (x : α) (y : η → α) : Option η → α
  | none => x
  | some e => y e

/-- Definitional formula for `evalConcat` at `none`. -/
@[simp]
theorem evalConcat_none (x : α) (y : η → α) : evalConcat x y none = x := by
  rfl

/-- Definitional formula for `evalConcat` at `some e`. -/
@[simp]
theorem evalConcat_some (x : α) (y : η → α) (e : η) : evalConcat x y (some e) = y e := by
  rfl

/-- Evaluation of `concatLineSubspace` on the left block `Sum.inl i`. -/
@[simp]
theorem concatLineSubspace_apply_inl (l : CombinatorialLine α ι)
    (s : CombinatorialSubspace η α ι') (z : Option η → α) (i : ι) :
    concatLineSubspace l s z (Sum.inl i) = l (z none) i := by
  change ((l.idxFun i).elim (Sum.inr none) Sum.inl).elim id z = (l.idxFun i).getD (z none)
  cases h : l.idxFun i with
  | none => rfl
  | some a => rfl

/-- Evaluation of `concatLineSubspace` on the right block `Sum.inr i'`. -/
@[simp]
theorem concatLineSubspace_apply_inr (l : CombinatorialLine α ι)
    (s : CombinatorialSubspace η α ι') (z : Option η → α) (i' : ι') :
    concatLineSubspace l s z (Sum.inr i') = s (z ∘ some) i' := by
  change ((s.idxFun i').map id some).elim id z = (s.idxFun i').elim id (z ∘ some)
  cases h : s.idxFun i' with
  | inl a => rfl
  | inr e => rfl

/-- Evaluating `concatLineSubspace l s` at `evalConcat x y` yields `Sum.elim (l x) (s y)`. -/
@[simp]
theorem concatLineSubspace_evalConcat (l : CombinatorialLine α ι)
    (s : CombinatorialSubspace η α ι') (x : α) (y : η → α) :
    concatLineSubspace l s (evalConcat x y) = Sum.elim (l x) (s y) := by
  funext u
  cases u with
  | inl i => simp
  | inr i' =>
    simp only [concatLineSubspace_apply_inr, Sum.elim_inr]
    rfl

end LineAndSubspaceAPI

/-! ## Section 2: Concrete Positive and Negative Non-Vacuity Witnesses -/

/-- Explicit combinatorial line `(0, *, 2, *)` in `(Fin 3)^4`. -/
def exampleLineFin3Fin4 : CombinatorialLine (Fin 3) (Fin 4) where
  idxFun := ![some 0, none, some 2, none]
  proper := ⟨1, rfl⟩

/-- Coordinatewise evaluation of `exampleLineFin3Fin4` on any letter `x : Fin 3`. -/
theorem exampleLineFin3Fin4_coords (x : Fin 3) :
    exampleLineFin3Fin4 x 0 = 0 ∧ exampleLineFin3Fin4 x 1 = x ∧
      exampleLineFin3Fin4 x 2 = 2 ∧ exampleLineFin3Fin4 x 3 = x := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The wildcard set of `exampleLineFin3Fin4` consists of coordinates `1` and `3`. -/
theorem exampleLineFin3Fin4_wildcards :
    lineWildcards exampleLineFin3Fin4 = ({1, 3} : Set (Fin 4)) := by
  ext i
  fin_cases i <;> simp [mem_lineWildcards_iff, exampleLineFin3Fin4]

/-- Explicit 2-dimensional combinatorial subspace `(*₀, 1, *₁, *₀)` in `(Fin 3)^4`. -/
def exampleSubspaceFin2Fin3Fin4 : CombinatorialSubspace (Fin 2) (Fin 3) (Fin 4) where
  idxFun := ![Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inr 0]
  proper e := by
    fin_cases e
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩

/-- Coordinatewise evaluation of `exampleSubspaceFin2Fin3Fin4`. -/
theorem exampleSubspaceFin2Fin3Fin4_coords (x : Fin 2 → Fin 3) :
    exampleSubspaceFin2Fin3Fin4 x 0 = x 0 ∧ exampleSubspaceFin2Fin3Fin4 x 1 = 1 ∧
      exampleSubspaceFin2Fin3Fin4 x 2 = x 1 ∧ exampleSubspaceFin2Fin3Fin4 x 3 = x 0 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Negative sharpness witness: the 1-dimensional binary cube `(Fin 2)^1` admits a 2-coloring
with no monochromatic combinatorial line. -/
theorem exists_no_monochromaticLine_finOne :
    ∃ c : (Fin 1 → Fin 2) → Fin 2, ∀ l : CombinatorialLine (Fin 2) (Fin 1), ¬ l.IsMono c := by
  refine ⟨fun v => v 0, fun l ⟨col, hcol⟩ => ?_⟩
  obtain ⟨i, hi⟩ := l.proper
  have hi0 : i = 0 := Subsingleton.elim i 0
  subst hi0
  have h0 : (0 : Fin 2) = col := by
    have := hcol 0
    simpa [Combinatorics.Line.coe_apply, hi] using this
  have h1 : (1 : Fin 2) = col := by
    have := hcol 1
    simpa [Combinatorics.Line.coe_apply, hi] using this
  have h01 : (0 : Fin 2) = 1 := h0.trans h1.symm
  exact Fin.zero_ne_one h01

/-! ## Section 3: Shelah's Primitive-Recursive Cube Lemma -/

/-- Step word `a^p b^{m-p}` of length `m`: entries with index `< p` are `a`, others are `b`. -/
def shelahStepWord {α : Type*} (a b : α) (m p : ℕ) : Fin m → α :=
  fun i => if i.val < p then a else b

/-- Evaluation formula for `shelahStepWord`. -/
@[simp]
theorem shelahStepWord_apply {α : Type*} (a b : α) (m p : ℕ) (i : Fin m) :
    shelahStepWord a b m p i = if i.val < p then a else b := by
  rfl

/-- Interval variable word `a^p *^{q-p} b^{m-q}` of length `m` for `p < q ≤ m`. -/
def shelahIntervalLine {α : Type*} (a b : α) (m : ℕ) {p q : ℕ}
    (hpq : p < q) (hqm : q ≤ m) : CombinatorialLine α (Fin m) where
  idxFun i := if i.val < p then some a else if i.val < q then none else some b
  proper := ⟨⟨p, Nat.lt_of_lt_of_le hpq hqm⟩, by simp [hpq]⟩

/-- Evaluating `shelahIntervalLine` at `a` produces the step word `a^q b^{m-q}`. -/
@[simp]
theorem shelahIntervalLine_apply_a {α : Type*} (a b : α) (m : ℕ) {p q : ℕ}
    (hpq : p < q) (hqm : q ≤ m) :
    shelahIntervalLine a b m hpq hqm a = shelahStepWord a b m q := by
  funext i
  change (if i.val < p then some a else if i.val < q then none else some b).getD a =
    if i.val < q then a else b
  by_cases h1 : i.val < p
  · have h2 : i.val < q := Nat.lt_trans h1 hpq
    simp [h1, h2]
  · by_cases h2 : i.val < q
    · simp [h1, h2]
    · simp [h1, h2]

/-- Evaluating `shelahIntervalLine` at `b` produces the step word `a^p b^{m-p}`. -/
@[simp]
theorem shelahIntervalLine_apply_b {α : Type*} (a b : α) (m : ℕ) {p q : ℕ}
    (hpq : p < q) (hqm : q ≤ m) :
    shelahIntervalLine a b m hpq hqm b = shelahStepWord a b m p := by
  funext i
  change (if i.val < p then some a else if i.val < q then none else some b).getD b =
    if i.val < p then a else b
  by_cases h1 : i.val < p
  · simp [h1]
  · by_cases h2 : i.val < q
    · simp [h1, h2]
    · simp [h1, h2]

private def shelahCubeDimAux (t : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, r, 0 => r ^ (t ^ (∑ j : Fin k, shelahCubeDimAux t k (r ^ t) j))
  | k + 1, r, j + 1 => shelahCubeDimAux t k (r ^ t) j

/-- Primitive-recursive block dimension function for Shelah's Cube Lemma. For alphabet size `t`,
color count `r`, and `k` blocks, `shelahCubeDim t r k j` is the coordinate length of block `j`. -/
def shelahCubeDim (t r k j : ℕ) : ℕ :=
  shelahCubeDimAux t k r j

/-- Zero-block simplification for `shelahCubeDim`. -/
@[simp]
theorem shelahCubeDim_zero (t r j : ℕ) :
    shelahCubeDim t r 0 j = 0 := by
  rfl

/-- Leading-block recurrence for `shelahCubeDim`. -/
@[simp]
theorem shelahCubeDim_succ_zero (t r k : ℕ) :
    shelahCubeDim t r (k + 1) 0 =
      r ^ (t ^ (∑ j : Fin k, shelahCubeDim t (r ^ t) k j)) := by
  rfl

/-- Tail-block recurrence for `shelahCubeDim`. -/
@[simp]
theorem shelahCubeDim_succ_succ (t r k j : ℕ) :
    shelahCubeDim t r (k + 1) (j + 1) = shelahCubeDim t (r ^ t) k j := by
  rfl

/-- Total number of coordinates in the `k`-block Shelah cube. -/
def shelahCubeTotal (t r k : ℕ) : ℕ :=
  ∑ j : Fin k, shelahCubeDim t r k j

/-- Definitional formula for `shelahCubeTotal`. -/
theorem shelahCubeTotal_def (t r k : ℕ) :
    shelahCubeTotal t r k = ∑ j : Fin k, shelahCubeDim t r k j := by
  rfl

private theorem card_blockCube (t r k : ℕ) :
    Fintype.card (∀ j : Fin k, Fin (shelahCubeDim t r k j) → Fin t) =
      t ^ (∑ j : Fin k, shelahCubeDim t r k j) := by
  rw [Fintype.card_pi]
  simp_rw [Fintype.card_fun, Fintype.card_fin]
  rw [Finset.prod_pow_eq_pow_sum]

private theorem shelah_cube_lemma_aux (t : ℕ) (a b : Fin t) :
    ∀ (k r : ℕ) {C : Type*} [Fintype C],
      Fintype.card C = r →
      ∀ c : (∀ j : Fin k, Fin (shelahCubeDim t r k j) → Fin t) → C,
        ∃ w : ∀ j : Fin k, CombinatorialLine (Fin t) (Fin (shelahCubeDim t r k j)),
          ∀ x y : Fin k → Fin t,
            (∀ j, x j = y j ∨ (x j = a ∧ y j = b) ∨ (x j = b ∧ y j = a)) →
            c (fun j => w j (x j)) = c (fun j => w j (y j))
  | 0, _, _, _, _, c => by
    refine ⟨fun j => Fin.elim0 j, fun x y _ => ?_⟩
    congr 1
    funext j
    exact Fin.elim0 j
  | k + 1, r, C, _, hC, c => by
    let m₀ : ℕ := shelahCubeDim t r (k + 1) 0
    let F : Fin (m₀ + 1) →
        (∀ j : Fin k, Fin (shelahCubeDim t (r ^ t) k j) → Fin t) → C :=
      fun p u => c (Fin.cons (α := fun j : Fin (k + 1) =>
        Fin (shelahCubeDim t r (k + 1) j) → Fin t) (shelahStepWord a b m₀ p.val) u)
    have hcard :
        Fintype.card ((∀ j : Fin k, Fin (shelahCubeDim t (r ^ t) k j) → Fin t) → C) <
          Fintype.card (Fin (m₀ + 1)) := by
      rw [Fintype.card_fun, hC, card_blockCube, Fintype.card_fin]
      exact Nat.lt_succ_self m₀
    obtain ⟨p₁, p₂, hpne, hFeq⟩ := Fintype.exists_ne_map_eq_of_card_lt F hcard
    have hval_ne : p₁.val ≠ p₂.val := fun h => hpne (Fin.ext h)
    have hpq_exists : ∃ p q : ℕ, ∃ (_ : p < q) (_ : q ≤ m₀),
        ∀ u : ∀ j : Fin k, Fin (shelahCubeDim t (r ^ t) k j) → Fin t,
          c (Fin.cons (α := fun j : Fin (k + 1) =>
            Fin (shelahCubeDim t r (k + 1) j) → Fin t) (shelahStepWord a b m₀ q) u) =
          c (Fin.cons (α := fun j : Fin (k + 1) =>
            Fin (shelahCubeDim t r (k + 1) j) → Fin t) (shelahStepWord a b m₀ p) u) := by
      rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
      · refine ⟨p₁.val, p₂.val, hlt, Nat.le_of_lt_succ p₂.isLt, fun u => ?_⟩
        exact (congr_fun hFeq u).symm
      · refine ⟨p₂.val, p₁.val, hgt, Nat.le_of_lt_succ p₁.isLt, fun u => ?_⟩
        exact congr_fun hFeq u
    obtain ⟨p, q, hpq, hqm, hstep⟩ := hpq_exists
    let w₀ : CombinatorialLine (Fin t) (Fin m₀) := shelahIntervalLine a b m₀ hpq hqm
    have hw₀ : ∀ u : ∀ j : Fin k, Fin (shelahCubeDim t (r ^ t) k j) → Fin t,
        c (Fin.cons (α := fun j : Fin (k + 1) =>
          Fin (shelahCubeDim t r (k + 1) j) → Fin t) (w₀ a) u) =
        c (Fin.cons (α := fun j : Fin (k + 1) =>
          Fin (shelahCubeDim t r (k + 1) j) → Fin t) (w₀ b) u) := by
      intro u
      simpa only [w₀, shelahIntervalLine_apply_a, shelahIntervalLine_apply_b] using hstep u
    let c' : (∀ j : Fin k, Fin (shelahCubeDim t (r ^ t) k j) → Fin t) → (Fin t → C) :=
      fun u z => c (Fin.cons (α := fun j : Fin (k + 1) =>
        Fin (shelahCubeDim t r (k + 1) j) → Fin t) (w₀ z) u)
    have hC' : Fintype.card (Fin t → C) = r ^ t := by
      rw [Fintype.card_fun, hC, Fintype.card_fin]
    obtain ⟨wTail, hwTail⟩ := shelah_cube_lemma_aux t a b k (r ^ t) hC' c'
    let w : ∀ j : Fin (k + 1), CombinatorialLine (Fin t) (Fin (shelahCubeDim t r (k + 1) j)) :=
      Fin.cons (α := fun j : Fin (k + 1) =>
        CombinatorialLine (Fin t) (Fin (shelahCubeDim t r (k + 1) j))) w₀ wTail
    refine ⟨w, fun x y hxy => ?_⟩
    have hcons : ∀ z : Fin (k + 1) → Fin t,
        (fun j : Fin (k + 1) => w j (z j)) =
          Fin.cons (α := fun j : Fin (k + 1) =>
            Fin (shelahCubeDim t r (k + 1) j) → Fin t)
            (w₀ (z 0)) (fun j : Fin k => wTail j (z j.succ)) := by
      intro z
      funext j
      refine Fin.cases ?_ ?_ j
      · rfl
      · intro j'
        rfl
    rw [hcons x, hcons y]
    have hhead :
        c (Fin.cons (α := fun j : Fin (k + 1) =>
            Fin (shelahCubeDim t r (k + 1) j) → Fin t)
          (w₀ (x 0)) (fun j : Fin k => wTail j (x j.succ))) =
        c (Fin.cons (α := fun j : Fin (k + 1) =>
            Fin (shelahCubeDim t r (k + 1) j) → Fin t)
          (w₀ (y 0)) (fun j : Fin k => wTail j (x j.succ))) := by
      rcases hxy 0 with h0 | ⟨ha, hb⟩ | ⟨hb, ha⟩
      · rw [h0]
      · rw [ha, hb]
        exact hw₀ _
      · rw [hb, ha]
        exact (hw₀ _).symm
    have htail :
        c (Fin.cons (α := fun j : Fin (k + 1) =>
            Fin (shelahCubeDim t r (k + 1) j) → Fin t)
          (w₀ (y 0)) (fun j : Fin k => wTail j (x j.succ))) =
        c (Fin.cons (α := fun j : Fin (k + 1) =>
            Fin (shelahCubeDim t r (k + 1) j) → Fin t)
          (w₀ (y 0)) (fun j : Fin k => wTail j (y j.succ))) := by
      have h := hwTail (fun j => x j.succ) (fun j => y j.succ) (fun j => hxy j.succ)
      exact congr_fun h (y 0)
    exact hhead.trans htail

/-- **Shelah's Cube Lemma**: every `r`-coloring of the `k`-block product cube with block sizes
`shelahCubeDim t r k j` admits block combinatorial lines `w_j` that are simultaneously
`(a, b)`-insensitive across all blocks, even with arbitrary letters in the remaining blocks. -/
theorem shelah_cube_lemma (t r k : ℕ) (a b : Fin t)
    (c : (∀ j : Fin k, Fin (shelahCubeDim t r k j) → Fin t) → Fin r) :
    ∃ w : ∀ j : Fin k, CombinatorialLine (Fin t) (Fin (shelahCubeDim t r k j)),
      ∀ x y : Fin k → Fin t,
        (∀ j, x j = y j ∨ (x j = a ∧ y j = b) ∨ (x j = b ∧ y j = a)) →
        c (fun j => w j (x j)) = c (fun j => w j (y j)) :=
  shelah_cube_lemma_aux t a b k r (Fintype.card_fin r) c

/-- Boolean-subset formulation of Shelah's Cube Lemma: evaluating the block lines at `a` versus `b`
in any subset of blocks produces the same color as evaluating all blocks at `a`. -/
theorem shelah_cube_lemma_bool (t r k : ℕ) (a b : Fin t)
    (c : (∀ j : Fin k, Fin (shelahCubeDim t r k j) → Fin t) → Fin r) :
    ∃ w : ∀ j : Fin k, CombinatorialLine (Fin t) (Fin (shelahCubeDim t r k j)),
      ∀ s : Fin k → Bool,
        c (fun j => w j (if s j then a else b)) = c (fun j => w j a) := by
  obtain ⟨w, hw⟩ := shelah_cube_lemma t r k a b c
  refine ⟨w, fun s => hw (fun j => if s j then a else b) (fun _ => a) (fun j => ?_)⟩
  cases s j <;> simp

/-! ## Section 4: Shelah's Primitive-Recursive Hales–Jewett Theorems -/

/-- Primitive-recursive Shelah Hales–Jewett number `HJ_S(t, r)`. -/
def shelahHJ : ℕ → ℕ → ℕ
  | 0, 0 => 0
  | 0, _ + 1 => 1
  | 1, _ => 1
  | t + 2, r => shelahCubeTotal (t + 2) r (shelahHJ (t + 1) r)

/-- Exact binary-alphabet evaluation `shelahHJ 2 r = r`. -/
@[simp]
theorem shelahHJ_two (r : ℕ) : shelahHJ 2 r = r := by
  simp [shelahHJ, shelahCubeTotal_def]

/-- Primitive-recursive Shelah bound for `d`-dimensional monochromatic subspaces over an alphabet
of size `t` with `r` colors. -/
def shelahSubspaceHJ (t d r : ℕ) : ℕ :=
  d * shelahHJ (t ^ d) r

/-- Definitional formula for `shelahSubspaceHJ`. -/
theorem shelahSubspaceHJ_def (t d r : ℕ) :
    shelahSubspaceHJ t d r = d * shelahHJ (t ^ d) r := by
  rfl

/-- **Quantitative Shelah Hales–Jewett Theorem**: every `r`-coloring of `(Fin t)^(shelahHJ t r)`
admits a monochromatic combinatorial line. -/
theorem halesJewett_shelah_quantitative :
    ∀ (t r : ℕ) (c : (Fin (shelahHJ t r) → Fin t) → Fin r),
      ∃ l : CombinatorialLine (Fin t) (Fin (shelahHJ t r)), l.IsMono c
  | 0, 0, c => Fin.elim0 (c Fin.elim0)
  | 0, r + 1, _ =>
    ⟨Combinatorics.Line.diagonal (Fin 0) (Fin 1), ⟨0, Nat.succ_pos r⟩, fun x => Fin.elim0 x⟩
  | 1, _, c =>
    ⟨Combinatorics.Line.diagonal (Fin 1) (Fin 1), c (fun _ => 0), fun x => by
      have hx : x = 0 := Subsingleton.elim x 0
      subst hx
      rfl⟩
  | t + 2, r, c => by
    let k : ℕ := shelahHJ (t + 1) r
    let m : Fin k → ℕ := fun j => shelahCubeDim (t + 2) r k j
    let e : (Σ j : Fin k, Fin (m j)) ≃ Fin (shelahHJ (t + 2) r) :=
      finSigmaFinEquiv
    let cBlk : (∀ j : Fin k, Fin (m j) → Fin (t + 2)) → Fin r :=
      fun u => c (fun i => u (e.symm i).1 (e.symm i).2)
    let a : Fin (t + 2) := Fin.castSucc (Fin.last t)
    let b : Fin (t + 2) := Fin.last (t + 1)
    obtain ⟨w, hw⟩ := shelah_cube_lemma (t + 2) r k a b cBlk
    let c' : (Fin k → Fin (t + 1)) → Fin r :=
      fun v => cBlk (fun j => w j (Fin.castSucc (v j)))
    obtain ⟨L, col, hL⟩ := halesJewett_shelah_quantitative (t + 1) r c'
    let bigLine : CombinatorialLine (Fin (t + 2)) (Fin (shelahHJ (t + 2) r)) :=
      { idxFun := fun i =>
          let jb := e.symm i
          match L.idxFun jb.1 with
          | none => (w jb.1).idxFun jb.2
          | some y => some (w jb.1 (Fin.castSucc y) jb.2)
        proper := by
          obtain ⟨j₀, hj₀⟩ := L.proper
          obtain ⟨i₀, hi₀⟩ := (w j₀).proper
          refine ⟨e ⟨j₀, i₀⟩, ?_⟩
          dsimp only
          rw [Equiv.symm_apply_apply]
          dsimp only
          rw [hj₀]
          exact hi₀ }
    refine ⟨bigLine, col, fun x => ?_⟩
    have hbig_eval : ∀ z : Fin (t + 2),
        bigLine z = fun i =>
          let jb := e.symm i
          match L.idxFun jb.1 with
          | none => w jb.1 z jb.2
          | some y => w jb.1 (Fin.castSucc y) jb.2 := by
      intro z
      funext i
      change (match L.idxFun (e.symm i).1 with
        | none => (w (e.symm i).1).idxFun (e.symm i).2
        | some y => some (w (e.symm i).1 (Fin.castSucc y) (e.symm i).2)).getD z = _
      dsimp only
      cases h : L.idxFun (e.symm i).1 with
      | none => rfl
      | some y => rfl
    refine Fin.lastCases ?_ ?_ x
    · have hpoint : bigLine b = fun i =>
          let jb := e.symm i
          w jb.1 (match L.idxFun jb.1 with | none => b | some y => Fin.castSucc y) jb.2 := by
        rw [hbig_eval b]
        funext i
        dsimp only
        cases L.idxFun (e.symm i).1 <;> rfl
      have hpoint_a : (fun j : Fin k =>
          w j (match L.idxFun j with | none => a | some y => Fin.castSucc y)) =
          (fun j : Fin k => w j (Fin.castSucc (L (Fin.last t) j))) := by
        funext j
        cases h : L.idxFun j with
        | none =>
          have hLval : L (Fin.last t) j = Fin.last t := L.apply_none (Fin.last t) j h
          rw [hLval]
        | some y =>
          have hLval : L (Fin.last t) j = y := Combinatorics.Line.apply_some h
          rw [hLval]
      have hEq : c (bigLine b) =
          cBlk (fun j => w j (match L.idxFun j with | none => b | some y => Fin.castSucc y)) := by
        rw [hpoint]
      rw [hEq]
      have hins :
          cBlk (fun j => w j (match L.idxFun j with | none => b | some y => Fin.castSucc y)) =
          cBlk (fun j => w j (match L.idxFun j with | none => a | some y => Fin.castSucc y)) := by
        exact hw
          (fun j => match L.idxFun j with | none => b | some y => Fin.castSucc y)
          (fun j => match L.idxFun j with | none => a | some y => Fin.castSucc y)
          (fun j => by
            cases L.idxFun j with
            | none => exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            | some y => exact Or.inl rfl)
      rw [hins, hpoint_a]
      exact hL (Fin.last t)
    · intro z
      have hpoint : bigLine (Fin.castSucc z) =
          fun i => w (e.symm i).1 (Fin.castSucc (L z (e.symm i).1)) (e.symm i).2 := by
        rw [hbig_eval (Fin.castSucc z)]
        funext i
        dsimp only
        cases h : L.idxFun (e.symm i).1 with
        | none =>
          have hLval : L z (e.symm i).1 = z := L.apply_none z (e.symm i).1 h
          rw [hLval]
        | some y =>
          have hLval : L z (e.symm i).1 = y := Combinatorics.Line.apply_some h
          rw [hLval]
      rw [hpoint]
      exact hL z

/-- **Qualitative Hales–Jewett Theorem**: for any finite alphabet `A` and finite color type `C`,
there exists `N : ℕ` such that every `C`-coloring of `Fin N → A` admits a monochromatic
combinatorial line. -/
theorem halesJewett_monochromaticLine (A C : Type*) [Finite A] [Finite C] :
    ∃ N : ℕ, ∀ c : (Fin N → A) → C, ∃ l : CombinatorialLine A (Fin N), l.IsMono c := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have : Fintype C := Fintype.ofFinite C
  let eA : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  let eC : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
  refine ⟨shelahHJ (Fintype.card A) (Fintype.card C), fun c => ?_⟩
  let c' : (Fin (shelahHJ (Fintype.card A) (Fintype.card C)) → Fin (Fintype.card A)) →
      Fin (Fintype.card C) :=
    fun v => eC (c (eA ∘ v))
  obtain ⟨l, col, hl⟩ := halesJewett_shelah_quantitative (Fintype.card A) (Fintype.card C) c'
  refine ⟨reindexLine l eA (Equiv.refl _), eC.symm col, fun x => ?_⟩
  rw [reindexLine_apply]
  have hval := hl (eA.symm x)
  exact eC.injective (by simpa [c'] using hval)

/-- **Quantitative Multidimensional Shelah Hales–Jewett Theorem**: every `r`-coloring of
`(Fin t)^(shelahSubspaceHJ t d r)` admits a monochromatic `d`-dimensional combinatorial
subspace. -/
theorem halesJewett_subspace_shelah_quantitative (t d r : ℕ)
    (c : (Fin (shelahSubspaceHJ t d r) → Fin t) → Fin r) :
    ∃ s : CombinatorialSubspace (Fin d) (Fin t) (Fin (shelahSubspaceHJ t d r)), s.IsMono c := by
  cases d with
  | zero =>
    let s0 : CombinatorialSubspace (Fin 0) (Fin t) (Fin (shelahSubspaceHJ t 0 r)) :=
      { idxFun := fun i => Fin.elim0 (cast (by simp [shelahSubspaceHJ_def]) i)
        proper := fun e => Fin.elim0 e }
    refine ⟨s0, c (s0 Fin.elim0), fun x => ?_⟩
    have hx : x = Fin.elim0 := by
      funext e
      exact Fin.elim0 e
    rw [hx]
  | succ d' =>
    let H : ℕ := shelahHJ (t ^ (d' + 1)) r
    let eAlpha : (Fin (d' + 1) → Fin t) ≃ Fin (t ^ (d' + 1)) :=
      Fintype.equivFinOfCardEq (by simp)
    let eIdx : Fin H × Fin (d' + 1) ≃ Fin (shelahSubspaceHJ t (d' + 1) r) :=
      finProdFinEquiv.trans (finCongr (by simp [shelahSubspaceHJ_def, H, Nat.mul_comm]))
    let c' : (Fin H → Fin (t ^ (d' + 1))) → Fin r :=
      fun u => c (fun i => eAlpha.symm (u (eIdx.symm i).1) (eIdx.symm i).2)
    obtain ⟨l, col, hl⟩ := halesJewett_shelah_quantitative (t ^ (d' + 1)) r c'
    let lMap : CombinatorialLine (Fin (d' + 1) → Fin t) (Fin H) :=
      l.map eAlpha.symm
    let s : CombinatorialSubspace (Fin (d' + 1)) (Fin t) (Fin (shelahSubspaceHJ t (d' + 1) r)) :=
      lMap.toSubspace.reindex (Equiv.refl _) (Equiv.refl _) eIdx
    refine ⟨s, col, fun x => ?_⟩
    have hfun : s x = fun i => eAlpha.symm (l (eAlpha x) (eIdx.symm i).1) (eIdx.symm i).2 := by
      funext i
      simp only [s, Combinatorics.Subspace.reindex_apply, Equiv.refl_apply, Equiv.refl_symm,
        Equiv.coe_refl, Function.comp_id, Function.id_comp, Combinatorics.Line.toSubspace_apply,
        lMap]
      have hmap : l.map eAlpha.symm (eAlpha.symm (eAlpha x)) = eAlpha.symm ∘ l (eAlpha x) :=
        Combinatorics.Line.map_apply eAlpha.symm l (eAlpha x)
      have hx : eAlpha.symm (eAlpha x) = x := eAlpha.symm_apply_apply x
      conv_lhs => rw [← hx, hmap]
      rfl
    rw [hfun]
    exact hl (eAlpha x)

/-- **Qualitative Multidimensional Hales–Jewett Theorem**: for any finite index type `η`, finite
alphabet `A`, and finite color type `C`, there exists `N : ℕ` such that every `C`-coloring of
`Fin N → A` admits a monochromatic `η`-dimensional combinatorial subspace. -/
theorem halesJewett_monochromaticSubspace (η A C : Type*) [Finite η] [Finite A] [Finite C] :
    ∃ N : ℕ, ∀ c : (Fin N → A) → C, ∃ s : CombinatorialSubspace η A (Fin N), s.IsMono c := by
  classical
  have : Fintype η := Fintype.ofFinite η
  have : Fintype A := Fintype.ofFinite A
  have : Fintype C := Fintype.ofFinite C
  let eη : Fin (Fintype.card η) ≃ η := (Fintype.equivFin η).symm
  let eA : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  let eC : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
  refine ⟨shelahSubspaceHJ (Fintype.card A) (Fintype.card η) (Fintype.card C), fun c => ?_⟩
  let c' : (Fin (shelahSubspaceHJ (Fintype.card A) (Fintype.card η) (Fintype.card C)) →
      Fin (Fintype.card A)) → Fin (Fintype.card C) :=
    fun v => eC (c (eA ∘ v))
  obtain ⟨s, col, hs⟩ :=
    halesJewett_subspace_shelah_quantitative (Fintype.card A) (Fintype.card η) (Fintype.card C) c'
  refine ⟨s.reindex eη eA (Equiv.refl _), eC.symm col, fun x => ?_⟩
  have hfun : s.reindex eη eA (Equiv.refl _) x = eA ∘ s (eA.symm ∘ x ∘ eη) := by
    funext i
    simp
  rw [hfun]
  have hval := hs (eA.symm ∘ x ∘ eη)
  exact eC.injective (by simpa [c'] using hval)

/-! ## Section 5: Van der Waerden and Multidimensional Gallai–Witt Theorems -/

private theorem sum_line_addCommMonoid {M α ι : Type*} [AddCommMonoid M] [Fintype ι]
    (l : CombinatorialLine α ι) (f : α → M) (x : α) :
    let W : Finset ι := Finset.univ.filter (fun i => (l.idxFun i).isNone)
    ∑ i : ι, f (l x i) =
      (∑ i ∈ Finset.univ.filter (fun i => ¬ (l.idxFun i).isNone),
        ((l.idxFun i).map f).getD 0) + W.card • f x := by
  intro W
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => (l.idxFun i).isNone), add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hnot : ¬ (l.idxFun i).isNone := (Finset.mem_filter.mp hi).2
    cases h : l.idxFun i with
    | none => simp [h] at hnot
    | some y => simp [Combinatorics.Line.coe_apply, h]
  · rw [← Finset.sum_const]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hnone : (l.idxFun i).isNone = true := (Finset.mem_filter.mp hi).2
    cases h : l.idxFun i with
    | none => simp [Combinatorics.Line.coe_apply, h]
    | some y => simp [h] at hnone

/-- **Quantitative Shelah Van der Waerden Theorem**: every `r`-coloring of
`Fin ((k - 1) * shelahHJ k r + 1)` contains a monochromatic `k`-term arithmetic progression
`a + j * d` (`0 < d`, `j < k`). -/
theorem vanDerWaerden_shelah_quantitative (k r : ℕ)
    (c : Fin ((k - 1) * shelahHJ k r + 1) → Fin r) :
    ∃ (a d : ℕ) (col : Fin r), 0 < d ∧
      ∀ (j : ℕ) (_hj : j < k),
        ∃ (h : a + j * d < (k - 1) * shelahHJ k r + 1), c ⟨a + j * d, h⟩ = col := by
  cases r with
  | zero => exact Fin.elim0 (c ⟨0, Nat.succ_pos _⟩)
  | succ r' =>
    cases k with
    | zero =>
      exact ⟨0, 1, ⟨0, Nat.succ_pos r'⟩, Nat.zero_lt_one, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
    | succ k' =>
      let H : ℕ := shelahHJ (k' + 1) (r' + 1)
      have hsum_lt : ∀ v : Fin H → Fin (k' + 1),
          (∑ i : Fin H, (v i).val) < k' * H + 1 := by
        intro v
        have hle : ∑ i : Fin H, (v i).val ≤ ∑ _i : Fin H, k' :=
          Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (v i).isLt
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] at hle
        exact Nat.lt_succ_of_le hle
      let c' : (Fin H → Fin (k' + 1)) → Fin (r' + 1) :=
        fun v => c ⟨∑ i : Fin H, (v i).val, hsum_lt v⟩
      obtain ⟨l, col, hl⟩ := halesJewett_shelah_quantitative (k' + 1) (r' + 1) c'
      let W : Finset (Fin H) := Finset.univ.filter (fun i => (l.idxFun i).isNone)
      have hWpos : 0 < W.card := by
        obtain ⟨i₀, hi₀⟩ := l.proper
        exact Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hi₀]⟩⟩
      let a : ℕ :=
        ∑ i ∈ Finset.univ.filter (fun i => ¬ (l.idxFun i).isNone),
          ((l.idxFun i).map Fin.val).getD 0
      refine ⟨a, W.card, col, hWpos, fun j hj => ?_⟩
      have hsum_eq : ∑ i : Fin H, (l ⟨j, hj⟩ i).val = a + j * W.card := by
        have h := sum_line_addCommMonoid l Fin.val ⟨j, hj⟩
        simpa [W, a, smul_eq_mul, mul_comm] using h
      have hlt : a + j * W.card < k' * H + 1 := hsum_eq ▸ hsum_lt (l ⟨j, hj⟩)
      refine ⟨hlt, ?_⟩
      have hval := hl ⟨j, hj⟩
      dsimp only [c'] at hval
      have hfin : (⟨a + j * W.card, hlt⟩ : Fin (k' * H + 1)) =
          ⟨∑ i : Fin H, (l ⟨j, hj⟩ i).val, hsum_lt (l ⟨j, hj⟩)⟩ :=
        Fin.ext hsum_eq.symm
      rw [hfin]
      exact hval

/-- **Qualitative Van der Waerden Theorem**: every finite coloring of `ℕ` contains arbitrarily long
monochromatic arithmetic progressions. -/
theorem vanDerWaerden_monochromaticAP {C : Type*} [Finite C] (k : ℕ) (c : ℕ → C) :
    ∃ (a d : ℕ) (col : C), 0 < d ∧ ∀ j < k, c (a + j * d) = col := by
  classical
  have : Fintype C := Fintype.ofFinite C
  let eC : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
  let c' : Fin ((k - 1) * shelahHJ k (Fintype.card C) + 1) → Fin (Fintype.card C) :=
    fun n => eC (c n.val)
  obtain ⟨a, d, col, hd, hcol⟩ := vanDerWaerden_shelah_quantitative k (Fintype.card C) c'
  refine ⟨a, d, eC.symm col, hd, fun j hj => ?_⟩
  obtain ⟨hlt, heq⟩ := hcol j hj
  exact eC.injective (by simpa [c'] using heq)

/-- **Gallai–Witt Theorem for Commutative Monoids**: every finite coloring of an additive
commutative monoid `M` contains a monochromatic homothetic copy `a + d • F` (`0 < d`) of any
finite subset `F ⊆ M`. -/
theorem gallaiWitt_addCommMonoid {M C : Type*} [AddCommMonoid M] [Finite C]
    (F : Finset M) (c : M → C) :
    ∃ (a : M) (d : ℕ) (col : C), 0 < d ∧ ∀ v ∈ F, c (a + d • v) = col := by
  classical
  obtain ⟨N, hN⟩ := halesJewett_monochromaticLine F C
  let c' : (Fin N → F) → C := fun u => c (∑ i : Fin N, (u i).val)
  obtain ⟨l, col, hl⟩ := hN c'
  let W : Finset (Fin N) := Finset.univ.filter (fun i => (l.idxFun i).isNone)
  have hWpos : 0 < W.card := by
    obtain ⟨i₀, hi₀⟩ := l.proper
    exact Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hi₀]⟩⟩
  let a : M :=
    ∑ i ∈ Finset.univ.filter (fun i => ¬ (l.idxFun i).isNone),
      ((l.idxFun i).map Subtype.val).getD 0
  refine ⟨a, W.card, col, hWpos, fun v hv => ?_⟩
  have hsum_eq : ∑ i : Fin N, (l ⟨v, hv⟩ i).val = a + W.card • v :=
    sum_line_addCommMonoid l Subtype.val ⟨v, hv⟩
  have hval := hl ⟨v, hv⟩
  dsimp only [c'] at hval
  rw [← hsum_eq]
  exact hval

/-- **Multidimensional Gallai–Witt Theorem on `ℕ^m`**: every finite coloring of `Fin m → ℕ`
contains a monochromatic homothetic copy `a + d • F` (`0 < d`) of any finite configuration
`F ⊆ Fin m → ℕ`. -/
theorem gallaiWitt_homotheticCopy {C : Type*} [Finite C] (m : ℕ)
    (F : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → C) :
    ∃ (a : Fin m → ℕ) (d : ℕ) (col : C), 0 < d ∧ ∀ v ∈ F, c (a + d • v) = col :=
  gallaiWitt_addCommMonoid F c

/-- **Quantitative Finite-Grid Gallai–Witt Theorem**: for any finite configuration `F` inside
`[0, B]^m`, every `r`-coloring of the finite box `[0, B * shelahHJ F.card r]^m` admits a
monochromatic homothetic copy `a + d • F` with `0 < d ≤ shelahHJ F.card r`. -/
theorem gallaiWitt_finGrid_quantitative (m B r : ℕ) (F : Finset (Fin m → ℕ))
    (hF : ∀ v ∈ F, ∀ i : Fin m, v i ≤ B)
    (c : (Fin m → Fin (B * shelahHJ F.card r + 1)) → Fin r) :
    ∃ (a : Fin m → ℕ) (d : ℕ) (col : Fin r),
      0 < d ∧ d ≤ shelahHJ F.card r ∧
      ∀ v ∈ F, ∃ (h : ∀ i : Fin m, (a + d • v) i < B * shelahHJ F.card r + 1),
        c (fun i => ⟨(a + d • v) i, h i⟩) = col := by
  classical
  cases r with
  | zero => exact Fin.elim0 (c (fun _ => ⟨0, Nat.succ_pos _⟩))
  | succ r' =>
    by_cases hEmpty : F = ∅
    · subst hEmpty
      refine ⟨0, 1, ⟨0, Nat.succ_pos r'⟩, Nat.zero_lt_one, ?_, fun _ hv => ?_⟩
      · simp [shelahHJ]
      · exact (Finset.notMem_empty _ hv).elim
    · let H : ℕ := shelahHJ F.card (r' + 1)
      let eF : Fin F.card ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
      have hbound : ∀ (u : Fin H → Fin F.card) (i : Fin m),
          (∑ j : Fin H, (eF (u j)).val i) < B * H + 1 := by
        intro u i
        have hle : (∑ j : Fin H, (eF (u j)).val i) ≤ ∑ _j : Fin H, B :=
          Finset.sum_le_sum fun j _ => hF (eF (u j)).val (eF (u j)).property i
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] at hle
        exact Nat.lt_succ_of_le hle
      let c' : (Fin H → Fin F.card) → Fin (r' + 1) :=
        fun u => c (fun i => ⟨∑ j : Fin H, (eF (u j)).val i, hbound u i⟩)
      obtain ⟨l, col, hl⟩ := halesJewett_shelah_quantitative F.card (r' + 1) c'
      let W : Finset (Fin H) := Finset.univ.filter (fun j => (l.idxFun j).isNone)
      have hWpos : 0 < W.card := by
        obtain ⟨j₀, hj₀⟩ := l.proper
        exact Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hj₀]⟩⟩
      have hWle : W.card ≤ H := by
        calc W.card ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ W)
          _ = H := by simp
      let a : Fin m → ℕ :=
        ∑ j ∈ Finset.univ.filter (fun j => ¬ (l.idxFun j).isNone),
          ((l.idxFun j).map (fun x => (eF x).val)).getD 0
      refine ⟨a, W.card, col, hWpos, hWle, fun v hv => ?_⟩
      let x : Fin F.card := eF.symm ⟨v, hv⟩
      have hsum_eq : (∑ j : Fin H, (eF (l x j)).val) = a + W.card • v := by
        have h := sum_line_addCommMonoid l (fun y => (eF y).val) x
        have heFx : (eF x).val = v := congrArg Subtype.val (eF.apply_symm_apply ⟨v, hv⟩)
        simpa [W, a, heFx] using h
      have hcoord : ∀ i : Fin m, (a + W.card • v) i = ∑ j : Fin H, (eF (l x j)).val i := by
        intro i
        have h := congr_fun hsum_eq i
        simpa [Finset.sum_apply] using h.symm
      have hlt : ∀ i : Fin m, (a + W.card • v) i < B * H + 1 := fun i =>
        hcoord i ▸ hbound (l x) i
      refine ⟨hlt, ?_⟩
      have hval := hl x
      have harg : (fun i : Fin m => (⟨(a + W.card • v) i, hlt i⟩ : Fin (B * H + 1))) =
          fun i : Fin m => ⟨∑ j : Fin H, (eF (l x j)).val i, hbound (l x) i⟩ := by
        funext i
        exact Fin.ext (hcoord i)
      rw [harg]
      exact hval

/-- **Multidimensional Gallai–Witt Theorem on `ℤ^m`**: every finite coloring of `Fin m → ℤ`
contains a monochromatic homothetic copy `a + d • F` (`0 < d`) of any finite configuration
`F ⊆ Fin m → ℤ`. -/
theorem gallaiWitt_int_homotheticCopy {C : Type*} [Finite C] (m : ℕ)
    (F : Finset (Fin m → ℤ)) (c : (Fin m → ℤ) → C) :
    ∃ (a : Fin m → ℤ) (d : ℕ) (col : C), 0 < d ∧ ∀ v ∈ F, c (a + d • v) = col :=
  gallaiWitt_addCommMonoid F c

/-- **Planar Unit-Square Gallai–Witt Corollary**: every finite coloring of `ℕ × ℕ` contains an
axis-aligned monochromatic square `{(a, b), (a + d, b), (a, b + d), (a + d, b + d)}` with
`0 < d`. -/
theorem gallaiWitt_unitSquare {C : Type*} [Finite C] (c : ℕ × ℕ → C) :
    ∃ (a b d : ℕ) (col : C), 0 < d ∧
      c (a, b) = col ∧ c (a + d, b) = col ∧
      c (a, b + d) = col ∧ c (a + d, b + d) = col := by
  let F : Finset (ℕ × ℕ) := {(0, 0), (1, 0), (0, 1), (1, 1)}
  obtain ⟨⟨a, b⟩, d, col, hd, hF⟩ := gallaiWitt_addCommMonoid F c
  refine ⟨a, b, d, col, hd, ?_, ?_, ?_, ?_⟩
  · simpa [F] using hF (0, 0) (by simp [F])
  · simpa [F] using hF (1, 0) (by simp [F])
  · simpa [F] using hF (0, 1) (by simp [F])
  · simpa [F] using hF (1, 1) (by simp [F])

end

end PaperLib.SetTheory.NashWilliamsEllentuckHJ
