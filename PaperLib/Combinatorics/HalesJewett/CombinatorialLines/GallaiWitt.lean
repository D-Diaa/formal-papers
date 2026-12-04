/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Ramsey.CombinatorialSubspace
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Shelah's Primitive-Recursive Hales–Jewett, Van der Waerden, and Gallai–Witt Theorems

This module develops a self-contained, constructive primitive-recursive proof of the Hales–Jewett
theorem via Shelah's Cube Lemma and derives quantitative and qualitative forms of the
multidimensional Hales–Jewett theorem, Van der Waerden's theorem on arithmetic progressions, and
the Gallai–Witt multidimensional homothetic Ramsey theorem under standard Lean axioms.

## Main definitions

- `PaperLib.DiscreteGeometry.PackingHalesJewett.CombinatorialLine`,
  `PaperLib.DiscreteGeometry.PackingHalesJewett.CombinatorialSubspace`: indexed combinatorial
  lines and multidimensional combinatorial subspaces, with active-coordinate sets
  (`CombinatorialLine.activeSet`, `CombinatorialSubspace.activeSet`) and structural operations
  (`CombinatorialLine.reindex`, `CombinatorialSubspace.compLine`,
  `CombinatorialSubspace.consLine`).
- `PaperLib.DiscreteGeometry.PackingHalesJewett.shelahCubeSize`,
  `PaperLib.DiscreteGeometry.PackingHalesJewett.shelahBound`,
  `PaperLib.DiscreteGeometry.PackingHalesJewett.shelahSubspaceBound`: primitive-recursive Shelah
  bounds for the Cube Lemma, Hales–Jewett theorem, and multidimensional subspace Hales–Jewett
  theorem.
- `PaperLib.DiscreteGeometry.PackingHalesJewett.stepWord`,
  `PaperLib.DiscreteGeometry.PackingHalesJewett.intervalLine`: step words and interval lines used
  in Shelah's Cube Lemma induction.
- `PaperLib.DiscreteGeometry.PackingHalesJewett.unitSquareInt`: the integer unit square in `ℤ²`.

## Main results

- `PaperLib.DiscreteGeometry.PackingHalesJewett.shelah_cube_lemma`: Shelah's Cube Lemma giving an
  `(a, b)`-insensitive `d`-parameter combinatorial subspace.
- `PaperLib.DiscreteGeometry.PackingHalesJewett.halesJewett_shelah_bound`,
  `PaperLib.DiscreteGeometry.PackingHalesJewett.halesJewett_exists_monochromatic_line`:
  quantitative primitive-recursive and qualitative Hales–Jewett theorems.
- `PaperLib.DiscreteGeometry.PackingHalesJewett.halesJewett_subspace_shelah_bound`,
  `PaperLib.DiscreteGeometry.PackingHalesJewett.halesJewett_exists_monochromatic_subspace`:
  quantitative and qualitative multidimensional subspace Hales–Jewett theorems.
- `PaperLib.DiscreteGeometry.PackingHalesJewett.vanDerWaerden_shelah_bound`,
  `PaperLib.DiscreteGeometry.PackingHalesJewett.vanDerWaerden_exists_mono_ap`,
  `PaperLib.DiscreteGeometry.PackingHalesJewett.vanDerWaerden_exists_mono_ap_int`: Van der
  Waerden's theorem with explicit Shelah bound on `ℕ` and `ℤ`.
- `PaperLib.DiscreteGeometry.PackingHalesJewett.gallaiWitt_addCommMonoid`,
  `PaperLib.DiscreteGeometry.PackingHalesJewett.gallaiWitt_finBox_exists_mono_homothetic`,
  `PaperLib.DiscreteGeometry.PackingHalesJewett.gallaiWitt_multidim_vanDerWaerden`,
  `PaperLib.DiscreteGeometry.PackingHalesJewett.gallaiWitt_unitSquare_exists_mono_homothetic`:
  Gallai–Witt multidimensional homothetic Ramsey theorems for commutative monoids and `ℤ^d`.

## References

- A. W. Hales and R. I. Jewett, *Regularity and positional games*, Trans. Amer. Math. Soc.
  **106** (1963), 222–229, DOI `10.1090/S0002-9947-1963-0143712-1`.
- S. Shelah, *Primitive recursive bounds for van der Waerden numbers*, J. Amer. Math. Soc.
  **1** (1988), no. 3, 683–697, DOI `10.1090/S0894-0347-1988-0929498-X`.
- B. L. van der Waerden, *Beweis einer Baudetschen Vermutung*, Nieuw Arch. Wiskd. **15** (1927),
  212–216.
- E. Witt, *Ein kombinatorischer Satz der Elementargeometrie*, Math. Nachr. **6** (1952),
  261–262, DOI `10.1002/mana.19510060503`.
- R. L. Graham, B. L. Rothschild, and J. H. Spencer, *Ramsey Theory*, 2nd ed., Wiley, 1990,
  ISBN `978-0-471-50046-9`.
-/

public section

namespace PaperLib.DiscreteGeometry.PackingHalesJewett

section LinesAndSubspaces

variable {η α ι κ η' α' ι' : Type*}

/-- A combinatorial line over alphabet `α` in coordinate index type `ι`. -/
abbrev CombinatorialLine (α ι : Type*) := Combinatorics.Line α ι

/-- An `η`-parameter combinatorial subspace over alphabet `α` in coordinate index type `ι`. -/
abbrev CombinatorialSubspace (η α ι : Type*) := Combinatorics.Subspace η α ι

/-- The nonempty set of active (wildcard) coordinates of a combinatorial line `l`. -/
def CombinatorialLine.activeSet (l : CombinatorialLine α ι) : Set ι :=
  {i | l.idxFun i = none}

/-- Definitional equality for `CombinatorialLine.activeSet`. -/
theorem CombinatorialLine.activeSet_def (l : CombinatorialLine α ι) :
    l.activeSet = {i | l.idxFun i = none} := by
  rfl

/-- Membership characterization for `CombinatorialLine.activeSet`. -/
@[simp, grind =]
theorem CombinatorialLine.mem_activeSet_iff {l : CombinatorialLine α ι} {i : ι} :
    i ∈ l.activeSet ↔ l.idxFun i = none :=
  Iff.rfl

/-- Every combinatorial line has at least one active coordinate. -/
theorem CombinatorialLine.activeSet_nonempty (l : CombinatorialLine α ι) :
    l.activeSet.Nonempty :=
  l.proper

/-- At an active coordinate `i`, evaluating `l x` returns `x`. -/
theorem CombinatorialLine.apply_of_mem_activeSet (l : CombinatorialLine α ι) (x : α)
    {i : ι} (hi : i ∈ l.activeSet) : l x i = x :=
  l.apply_none x i (mem_activeSet_iff.mp hi)

/-- Outside the active set, `l x i` is independent of `x`. -/
theorem CombinatorialLine.apply_of_not_mem_activeSet (l : CombinatorialLine α ι)
    {i : ι} (hi : i ∉ l.activeSet) (x y : α) : l x i = l y i := by
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists.mp (mt CombinatorialLine.mem_activeSet_iff.mpr hi)
  rw [l.apply_some ha.symm, l.apply_some ha.symm]

/-- Reindex a combinatorial line along equivalences of the alphabet and coordinate space. -/
def CombinatorialLine.reindex (l : CombinatorialLine α ι)
    (eα : α ≃ α') (eι : ι ≃ ι') : CombinatorialLine α' ι' where
  idxFun i := (l.idxFun (eι.symm i)).map eα
  proper :=
    let ⟨i, hi⟩ := l.proper
    ⟨eι i, by simp [hi]⟩

/-- Definitional equality for `CombinatorialLine.reindex`. -/
theorem CombinatorialLine.reindex_def (l : CombinatorialLine α ι)
    (eα : α ≃ α') (eι : ι ≃ ι') :
    l.reindex eα eι =
      { idxFun := fun i ↦ (l.idxFun (eι.symm i)).map eα
        proper := let ⟨i, hi⟩ := l.proper; ⟨eι i, by simp [hi]⟩ } := by
  rfl

/-- Evaluation formula for `CombinatorialLine.reindex`. -/
theorem CombinatorialLine.reindex_apply (l : CombinatorialLine α ι)
    (eα : α ≃ α') (eι : ι ≃ ι') (x : α') (i : ι') :
    (l.reindex eα eι) x i = eα (l (eα.symm x) (eι.symm i)) := by
  cases h : l.idxFun (eι.symm i) <;> simp [reindex, Combinatorics.Line.coe_apply, h]

/-- Monochromaticity characterization for a reindexed combinatorial line. -/
@[simp]
theorem CombinatorialLine.reindex_isMono {l : CombinatorialLine α ι}
    {eα : α ≃ α'} {eι : ι ≃ ι'} {C : (ι' → α') → κ} :
    (l.reindex eα eι).IsMono C ↔ l.IsMono (fun x ↦ C (eα ∘ x ∘ eι.symm)) := by
  simp only [Combinatorics.Line.IsMono]
  refine exists_congr fun c ↦ (eα.forall_congr fun x ↦ ?_).symm
  have hfun : (l.reindex eα eι) (eα x) = eα ∘ l x ∘ eι.symm := by
    ext i
    exact (CombinatorialLine.reindex_apply l eα eι (eα x) i).trans (by simp)
  rw [hfun]

/-- Monochromaticity is preserved by reindexing a combinatorial line. -/
theorem CombinatorialLine.IsMono.reindex {l : CombinatorialLine α ι}
    {eα : α ≃ α'} {eι : ι ≃ ι'} {C : (ι → α) → κ} (hl : l.IsMono C) :
    (l.reindex eα eι).IsMono (fun x ↦ C (eα.symm ∘ x ∘ eι)) := by
  rw [CombinatorialLine.reindex_isMono]
  have hfun : (fun x ↦ C (eα.symm ∘ (eα ∘ x ∘ eι.symm) ∘ eι)) = C := by
    funext x
    congr 1
    ext i
    simp
  rwa [hfun]

/-- The active coordinate block of parameter `e : η` in a combinatorial subspace `s`. -/
def CombinatorialSubspace.activeSet (s : CombinatorialSubspace η α ι) (e : η) : Set ι :=
  {i | s.idxFun i = Sum.inr e}

/-- Definitional equality for `CombinatorialSubspace.activeSet`. -/
theorem CombinatorialSubspace.activeSet_def (s : CombinatorialSubspace η α ι) (e : η) :
    s.activeSet e = {i | s.idxFun i = Sum.inr e} := by
  rfl

/-- Membership characterization for `CombinatorialSubspace.activeSet`. -/
@[simp, grind =]
theorem CombinatorialSubspace.mem_activeSet_iff {s : CombinatorialSubspace η α ι}
    {e : η} {i : ι} : i ∈ s.activeSet e ↔ s.idxFun i = Sum.inr e :=
  Iff.rfl

/-- Every parameter of a combinatorial subspace has a nonempty active coordinate block. -/
theorem CombinatorialSubspace.activeSet_nonempty (s : CombinatorialSubspace η α ι) (e : η) :
    (s.activeSet e).Nonempty :=
  s.proper e

/-- Distinct parameters of a combinatorial subspace have disjoint active coordinate blocks. -/
theorem CombinatorialSubspace.pairwise_disjoint_activeSet (s : CombinatorialSubspace η α ι) :
    Pairwise (fun e₁ e₂ ↦ Disjoint (s.activeSet e₁) (s.activeSet e₂)) := by
  intro e₁ e₂ hne
  rw [Set.disjoint_left]
  intro i h₁ h₂
  exact hne (Sum.inr.inj ((mem_activeSet_iff.mp h₁).symm.trans (mem_activeSet_iff.mp h₂)))

/-- At a coordinate in `s.activeSet e`, evaluating `s x` returns `x e`. -/
theorem CombinatorialSubspace.apply_of_mem_activeSet (s : CombinatorialSubspace η α ι)
    (x : η → α) {e : η} {i : ι} (hi : i ∈ s.activeSet e) : s x i = x e :=
  s.apply_inr (mem_activeSet_iff.mp hi)

/-- Compose an `η`-parameter combinatorial subspace `s` with a combinatorial line `l` in
parameter space `η` to obtain a combinatorial line in the ambient space `ι`. -/
def CombinatorialSubspace.compLine (s : CombinatorialSubspace η α ι)
    (l : CombinatorialLine α η) : CombinatorialLine α ι where
  idxFun i := (s.idxFun i).elim some l.idxFun
  proper :=
    let ⟨e, he⟩ := l.proper
    let ⟨i, hi⟩ := s.proper e
    ⟨i, by simp [hi, he]⟩

/-- Definitional equality for `CombinatorialSubspace.compLine`. -/
theorem CombinatorialSubspace.compLine_def (s : CombinatorialSubspace η α ι)
    (l : CombinatorialLine α η) :
    s.compLine l =
      { idxFun := fun i ↦ (s.idxFun i).elim some l.idxFun
        proper :=
          let ⟨e, he⟩ := l.proper
          let ⟨i, hi⟩ := s.proper e
          ⟨i, by simp [hi, he]⟩ } := by
  rfl

/-- Evaluation of the composite line `s.compLine l`. -/
@[simp]
theorem CombinatorialSubspace.compLine_apply (s : CombinatorialSubspace η α ι)
    (l : CombinatorialLine α η) (x : α) :
    (s.compLine l) x = s (l x) := by
  ext i
  cases h : s.idxFun i <;>
    simp [compLine, Combinatorics.Line.coe_apply, Combinatorics.Subspace.coe_apply, h]

/-- Monochromaticity characterization for `s.compLine l`. -/
@[simp]
theorem CombinatorialSubspace.compLine_isMono {s : CombinatorialSubspace η α ι}
    {l : CombinatorialLine α η} {C : (ι → α) → κ} :
    (s.compLine l).IsMono C ↔ l.IsMono (fun x ↦ C (s x)) := by
  simp [Combinatorics.Line.IsMono]

/-- If `l` is monochromatic for `x ↦ C (s x)`, then `s.compLine l` is monochromatic for `C`. -/
theorem CombinatorialSubspace.IsMono.compLine {s : CombinatorialSubspace η α ι}
    {l : CombinatorialLine α η} {C : (ι → α) → κ}
    (hl : l.IsMono (fun x ↦ C (s x))) : (s.compLine l).IsMono C :=
  CombinatorialSubspace.compLine_isMono.mpr hl

/-- The range of `s.compLine l` is contained in the range of `s`. -/
theorem CombinatorialSubspace.range_compLine_subset (s : CombinatorialSubspace η α ι)
    (l : CombinatorialLine α η) :
    Set.range (s.compLine l) ⊆ Set.range s := by
  rintro _ ⟨x, rfl⟩
  exact ⟨l x, (s.compLine_apply l x).symm⟩

/-- Glue a 1-parameter combinatorial line `l₀` on `Fin m₀` and a `d`-parameter combinatorial
subspace `s` on `Fin M` into a `(d + 1)`-parameter combinatorial subspace on `Fin (m₀ + M)`. -/
def CombinatorialSubspace.consLine {m₀ d M : ℕ}
    (l₀ : CombinatorialLine α (Fin m₀))
    (s : CombinatorialSubspace (Fin d) α (Fin M)) :
    CombinatorialSubspace (Fin (d + 1)) α (Fin (m₀ + M)) where
  idxFun := Fin.addCases
    (fun i₀ ↦ (l₀.idxFun i₀).elim (Sum.inr 0) Sum.inl)
    (fun i₁ ↦ (s.idxFun i₁).map id Fin.succ)
  proper := Fin.cases
    (let ⟨i₀, hi₀⟩ := l₀.proper
     ⟨Fin.castAdd M i₀, by simp [hi₀]⟩)
    (fun j ↦
     let ⟨i₁, hi₁⟩ := s.proper j
     ⟨Fin.natAdd m₀ i₁, by simp [hi₁]⟩)

/-- Definitional equality for `CombinatorialSubspace.consLine`. -/
theorem CombinatorialSubspace.consLine_def {m₀ d M : ℕ}
    (l₀ : CombinatorialLine α (Fin m₀))
    (s : CombinatorialSubspace (Fin d) α (Fin M)) :
    s.consLine l₀ =
      { idxFun := Fin.addCases
          (fun i₀ ↦ (l₀.idxFun i₀).elim (Sum.inr 0) Sum.inl)
          (fun i₁ ↦ (s.idxFun i₁).map id Fin.succ)
        proper := Fin.cases
          (let ⟨i₀, hi₀⟩ := l₀.proper
           ⟨Fin.castAdd M i₀, by simp [hi₀]⟩)
          (fun j ↦
           let ⟨i₁, hi₁⟩ := s.proper j
           ⟨Fin.natAdd m₀ i₁, by simp [hi₁]⟩) } := by
  rfl

/-- Evaluation of `s.consLine l₀` in terms of `Fin.append`. -/
@[simp]
theorem CombinatorialSubspace.consLine_apply {m₀ d M : ℕ}
    (l₀ : CombinatorialLine α (Fin m₀))
    (s : CombinatorialSubspace (Fin d) α (Fin M))
    (x : Fin (d + 1) → α) :
    (s.consLine l₀) x = Fin.append (l₀ (x 0)) (s (fun j ↦ x j.succ)) := by
  ext i
  refine Fin.addCases (fun i₀ ↦ ?_) (fun i₁ ↦ ?_) i
  · simp only [Combinatorics.Subspace.coe_apply, consLine, Fin.addCases_left, Fin.append_left]
    cases h : l₀.idxFun i₀ <;> simp [Combinatorics.Line.coe_apply, h]
  · simp only [Combinatorics.Subspace.coe_apply, consLine, Fin.addCases_right, Fin.append_right]
    cases s.idxFun i₁ <;> simp

/-- Evaluation of `s.consLine l₀` on the prefix block `Fin.castAdd M i₀`. -/
theorem CombinatorialSubspace.consLine_apply_castAdd {m₀ d M : ℕ}
    (l₀ : CombinatorialLine α (Fin m₀))
    (s : CombinatorialSubspace (Fin d) α (Fin M))
    (x : Fin (d + 1) → α) (i₀ : Fin m₀) :
    (s.consLine l₀) x (Fin.castAdd M i₀) = l₀ (x 0) i₀ := by
  simp

/-- Evaluation of `s.consLine l₀` on the suffix block `Fin.natAdd m₀ i₁`. -/
theorem CombinatorialSubspace.consLine_apply_natAdd {m₀ d M : ℕ}
    (l₀ : CombinatorialLine α (Fin m₀))
    (s : CombinatorialSubspace (Fin d) α (Fin M))
    (x : Fin (d + 1) → α) (i₁ : Fin M) :
    (s.consLine l₀) x (Fin.natAdd m₀ i₁) = s (fun j ↦ x j.succ) i₁ := by
  simp

/-- The range of a `CombinatorialLine α ι` is a set-theoretic combinatorial line. -/
theorem isCombinatorialLine_range (l : CombinatorialLine α ι) :
    Combinatorics.IsCombinatorialLine (Set.range l) :=
  Combinatorics.isCombinatorialLine_iff_exists_range_line.mpr ⟨l, rfl⟩

/-- Characterization of `Combinatorics.IsCombinatorialLine` via `CombinatorialLine`. -/
theorem isCombinatorialLine_iff_exists_range {L : Set (ι → α)} :
    Combinatorics.IsCombinatorialLine L ↔ ∃ l : CombinatorialLine α ι, Set.range l = L :=
  Combinatorics.isCombinatorialLine_iff_exists_range_line

/-- The range of a `CombinatorialSubspace (Fin d) α ι` is a `d`-dimensional combinatorial
subspace. -/
theorem isCombSubspace_range {d : ℕ} (s : CombinatorialSubspace (Fin d) α ι) :
    Combinatorics.IsCombSubspace d (Set.range s) :=
  Combinatorics.isCombSubspace_iff_exists_range_subspace.mpr ⟨s, rfl⟩

/-- Characterization of `Combinatorics.IsCombSubspace d` via `CombinatorialSubspace`. -/
theorem isCombSubspace_iff_exists_range {d : ℕ} {Γ : Set (ι → α)} :
    Combinatorics.IsCombSubspace d Γ ↔
      ∃ s : CombinatorialSubspace (Fin d) α ι, Set.range s = Γ :=
  Combinatorics.isCombSubspace_iff_exists_range_subspace

/-- Explicit non-degenerate combinatorial line `(1, x, 2, x)` in `Fin 4 → Fin 3`. -/
def witnessLine : CombinatorialLine (Fin 3) (Fin 4) where
  idxFun := ![some 1, none, some 2, none]
  proper := ⟨1, rfl⟩

/-- Definitional equality for `witnessLine`. -/
theorem witnessLine_def :
    witnessLine = { idxFun := ![some 1, none, some 2, none], proper := ⟨1, rfl⟩ } := by
  rfl

/-- Evaluation formula for `witnessLine`. -/
@[simp]
theorem witnessLine_apply (x : Fin 3) : witnessLine x = ![1, x, 2, x] := by
  ext i
  fin_cases i <;> rfl

/-- The active coordinate set of `witnessLine` is `{1, 3}`. -/
theorem witnessLine_activeSet : witnessLine.activeSet = {1, 3} := by
  ext i
  fin_cases i <;> simp [witnessLine]

/-- `witnessLine` takes three pairwise distinct points in `Fin 4 → Fin 3`. -/
theorem witnessLine_distinct :
    witnessLine 0 ≠ witnessLine 1 ∧
      witnessLine 1 ≠ witnessLine 2 ∧
      witnessLine 0 ≠ witnessLine 2 := by
  simp only [witnessLine_apply]
  decide

/-- The range of `witnessLine` is a set-theoretic combinatorial line. -/
theorem witnessLine_isCombinatorialLine :
    Combinatorics.IsCombinatorialLine (Set.range witnessLine) :=
  isCombinatorialLine_range witnessLine

/-- Explicit non-degenerate `2`-parameter combinatorial subspace `(x₀, 2, x₁, x₀)` in
`Fin 4 → Fin 3`. -/
def witnessSubspace : CombinatorialSubspace (Fin 2) (Fin 3) (Fin 4) where
  idxFun := ![Sum.inr 0, Sum.inl 2, Sum.inr 1, Sum.inr 0]
  proper j := by
    fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩

/-- Definitional equality for `witnessSubspace`. -/
theorem witnessSubspace_def :
    witnessSubspace =
      { idxFun := ![Sum.inr 0, Sum.inl 2, Sum.inr 1, Sum.inr 0]
        proper := fun j ↦ by
          fin_cases j
          · exact ⟨0, rfl⟩
          · exact ⟨2, rfl⟩ } := by
  rfl

/-- Evaluation formula for `witnessSubspace`. -/
@[simp]
theorem witnessSubspace_apply (x : Fin 2 → Fin 3) :
    witnessSubspace x = ![x 0, 2, x 1, x 0] := by
  ext i
  fin_cases i <;> rfl

/-- The active coordinate block for parameter `0` in `witnessSubspace` is `{0, 3}`. -/
theorem witnessSubspace_activeSet_zero : witnessSubspace.activeSet 0 = {0, 3} := by
  ext i
  fin_cases i <;> simp [witnessSubspace]

/-- The active coordinate block for parameter `1` in `witnessSubspace` is `{2}`. -/
theorem witnessSubspace_activeSet_one : witnessSubspace.activeSet 1 = {2} := by
  ext i
  fin_cases i <;> simp [witnessSubspace]

/-- The active coordinate blocks of `witnessSubspace` are disjoint. -/
theorem witnessSubspace_activeSet_disjoint :
    Disjoint (witnessSubspace.activeSet 0) (witnessSubspace.activeSet 1) :=
  witnessSubspace.pairwise_disjoint_activeSet (by decide)

/-- `witnessSubspace` produces distinct points along both parameter axes. -/
theorem witnessSubspace_distinct :
    witnessSubspace ![0, 0] ≠ witnessSubspace ![1, 0] ∧
      witnessSubspace ![0, 0] ≠ witnessSubspace ![0, 1] ∧
      witnessSubspace ![1, 0] ≠ witnessSubspace ![0, 1] := by
  simp only [witnessSubspace_apply]
  decide

/-- The range of `witnessSubspace` is a `2`-dimensional combinatorial subspace. -/
theorem witnessSubspace_isCombSubspace :
    Combinatorics.IsCombSubspace 2 (Set.range witnessSubspace) :=
  isCombSubspace_range witnessSubspace

/-- Negative witness: `Fin 1 → Fin 2` admits a `2`-coloring with no monochromatic
combinatorial line. -/
theorem exists_twoColoring_no_mono_line_finOne :
    ∃ c : (Fin 1 → Fin 2) → Fin 2, ∀ l : CombinatorialLine (Fin 2) (Fin 1), ¬ l.IsMono c := by
  refine ⟨fun v ↦ v 0, fun l ⟨col, hcol⟩ ↦ ?_⟩
  obtain ⟨i, hi⟩ := l.proper
  have hi0 : i = 0 := Fin.eq_zero i
  have hl0 : l.idxFun 0 = none := hi0 ▸ hi
  have h0 : (0 : Fin 2) = col := by
    have := hcol 0
    simpa [Combinatorics.Line.coe_apply, hl0] using this
  have h1 : (1 : Fin 2) = col := by
    have := hcol 1
    simpa [Combinatorics.Line.coe_apply, hl0] using this
  exact absurd (h0.trans h1.symm) (by decide)

end LinesAndSubspaces

section ShelahHalesJewett

/-- Primitive-recursive cube dimension `shelahCubeSize t r d B` appearing in Shelah's Cube
Lemma for alphabet size `t`, color count `r`, cube dimension `d`, and auxiliary parameter
cardinality `B`. -/
@[expose] def shelahCubeSize (t r : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, B =>
    let m₀ := r ^ (B * t ^ d)
    m₀ + shelahCubeSize t r d (B * t ^ m₀)

/-- Base case equation for `shelahCubeSize`. -/
@[simp]
theorem shelahCubeSize_zero (t r B : ℕ) : shelahCubeSize t r 0 B = 0 := by
  rfl

/-- Recursive step equation for `shelahCubeSize`. -/
@[simp]
theorem shelahCubeSize_succ (t r d B : ℕ) :
    shelahCubeSize t r (d + 1) B =
      r ^ (B * t ^ d) + shelahCubeSize t r d (B * t ^ (r ^ (B * t ^ d))) := by
  rfl

/-- Primitive-recursive Shelah upper bound `shelahBound t r` on the Hales–Jewett dimension
for alphabet size `t` and color count `r`. -/
@[expose] def shelahBound : ℕ → ℕ → ℕ
  | 0, 0 => 0
  | 0, _ + 1 => 1
  | 1, _ => 1
  | t + 2, r => shelahCubeSize (t + 2) r (shelahBound (t + 1) r) 1

/-- Value of `shelahBound` at `(0, 0)`. -/
@[simp]
theorem shelahBound_zero_zero : shelahBound 0 0 = 0 := by
  rfl

/-- Value of `shelahBound` at `(0, r + 1)`. -/
@[simp]
theorem shelahBound_zero_succ (r : ℕ) : shelahBound 0 (r + 1) = 1 := by
  rfl

/-- Value of `shelahBound` at `(1, r)`. -/
@[simp]
theorem shelahBound_one (r : ℕ) : shelahBound 1 r = 1 := by
  rfl

/-- Recursive step equation for `shelahBound` at `(t + 2, r)`. -/
@[simp]
theorem shelahBound_add_two (t r : ℕ) :
    shelahBound (t + 2) r = shelahCubeSize (t + 2) r (shelahBound (t + 1) r) 1 := by
  rfl

private theorem one_le_shelahCubeSize {t r d B : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) :
    1 ≤ shelahCubeSize t r d B := by
  rcases d with _ | d
  · omega
  · simp only [shelahCubeSize_succ]
    exact Nat.le_add_right_of_le (Nat.one_le_pow _ _ hr)

private theorem one_le_shelahBound (t : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    1 ≤ shelahBound t r := by
  induction t with
  | zero =>
    rcases r with _ | r
    · omega
    · simp
  | succ t ih =>
    rcases t with _ | t
    · simp
    · simp only [shelahBound_add_two]
      exact one_le_shelahCubeSize hr ih

/-- Step word of length `m` having `k` leading copies of `a` followed by `m - k` copies of `b`. -/
def stepWord {α : Type*} (a b : α) (m : ℕ) (k : Fin (m + 1)) : Fin m → α :=
  fun i ↦ if i.val < k.val then a else b

/-- Definitional equality for `stepWord`. -/
theorem stepWord_def {α : Type*} (a b : α) (m : ℕ) (k : Fin (m + 1)) :
    stepWord a b m k = fun i ↦ if i.val < k.val then a else b := by
  rfl

/-- Coordinate evaluation of `stepWord`. -/
@[simp]
theorem stepWord_apply {α : Type*} (a b : α) (m : ℕ) (k : Fin (m + 1)) (i : Fin m) :
    stepWord a b m k i = if i.val < k.val then a else b := by
  rfl

/-- Combinatorial line connecting `stepWord a b m q` (at `a`) and `stepWord a b m p` (at `b`)
for `p < q` in `Fin (m + 1)`. -/
def intervalLine {α : Type*} (a b : α) (m : ℕ) {p q : Fin (m + 1)} (hpq : p < q) :
    CombinatorialLine α (Fin m) where
  idxFun i :=
    if i.val < p.val then some a
    else if i.val < q.val then none
    else some b
  proper :=
    ⟨⟨p.val, Nat.lt_of_lt_of_le hpq (Nat.lt_succ_iff.mp q.isLt)⟩,
      by simp [hpq]⟩

/-- Definitional equality for `intervalLine`. -/
theorem intervalLine_def {α : Type*} (a b : α) (m : ℕ) {p q : Fin (m + 1)} (hpq : p < q) :
    intervalLine a b m hpq =
      { idxFun := fun i ↦
          if i.val < p.val then some a
          else if i.val < q.val then none
          else some b
        proper :=
          ⟨⟨p.val, Nat.lt_of_lt_of_le hpq (Nat.lt_succ_iff.mp q.isLt)⟩,
            by simp [hpq]⟩ } := by
  rfl

/-- Evaluating `intervalLine a b m hpq` at `a` yields `stepWord a b m q`. -/
@[simp]
theorem intervalLine_apply_left {α : Type*} (a b : α) (m : ℕ)
    {p q : Fin (m + 1)} (hpq : p < q) :
    intervalLine a b m hpq a = stepWord a b m q := by
  ext i
  dsimp [intervalLine, stepWord, Combinatorics.Line.coe_apply]
  split_ifs <;> first | rfl | exact absurd (Fin.lt_def.mp hpq) (by omega)

/-- Evaluating `intervalLine a b m hpq` at `b` yields `stepWord a b m p`. -/
@[simp]
theorem intervalLine_apply_right {α : Type*} (a b : α) (m : ℕ)
    {p q : Fin (m + 1)} (hpq : p < q) :
    intervalLine a b m hpq b = stepWord a b m p := by
  ext i
  dsimp [intervalLine, stepWord, Combinatorics.Line.coe_apply]
  split_ifs <;> rfl

private theorem update_zero_succ {α : Type*} {d : ℕ} (y : Fin (d + 1) → α) (a : α) :
    (fun j : Fin d ↦ Function.update y 0 a j.succ) = fun j ↦ y j.succ := by
  ext j
  exact Function.update_of_ne (Fin.succ_ne_zero j) a y

private theorem update_succ_succ {α : Type*} {d : ℕ}
    (y : Fin (d + 1) → α) (j₀ : Fin d) (a : α) :
    (fun j : Fin d ↦ Function.update y j₀.succ a j.succ) =
      Function.update (fun j ↦ y j.succ) j₀ a := by
  ext j
  by_cases hj : j = j₀
  · subst hj
    simp
  · simp [hj, Fin.succ_inj]

universe u₁ u₂ u₃

private theorem shelah_cube_lemma_aux {α : Type u₂} {κ : Type u₃}
    [Fintype α] [Fintype κ] {t r : ℕ} (ht : Fintype.card α = t)
    (hr : Fintype.card κ = r + 1) (a b : α) :
    ∀ (d B_num : ℕ) (B : Type (max u₁ u₂)) [Fintype B] (_hB : Fintype.card B = B_num)
      (c : B × (Fin (shelahCubeSize t (r + 1) d B_num) → α) → κ),
      ∃ s : CombinatorialSubspace (Fin d) α (Fin (shelahCubeSize t (r + 1) d B_num)),
        ∀ (u : B) (x : Fin d → α) (j : Fin d),
          c (u, s (Function.update x j a)) = c (u, s (Function.update x j b)) := by
  classical
  intro d
  induction d with
  | zero =>
    intro B_num B _ _ c
    exact ⟨⟨fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩, fun _ _ j ↦ Fin.elim0 j⟩
  | succ d ih =>
    intro B_num B _ hB c
    let m₀ : ℕ := (r + 1) ^ (B_num * t ^ d)
    let M : ℕ := shelahCubeSize t (r + 1) d (B_num * t ^ m₀)
    let B' : Type (max u₁ u₂) := B × (Fin m₀ → α)
    have hB' : Fintype.card B' = B_num * t ^ m₀ := by
      simp [B', Fintype.card_prod, Fintype.card_fin, hB, ht]
    let c' : B' × (Fin M → α) → κ := fun ((u, w₀), w₁) ↦ c (u, Fin.append w₀ w₁)
    obtain ⟨s₁, hs₁⟩ := ih (B_num * t ^ m₀) B' hB' c'
    let Φ : Fin (m₀ + 1) → (B × (Fin d → α) → κ) :=
      fun k (u, y) ↦ c (u, Fin.append (stepWord a b m₀ k) (s₁ y))
    have hcard_lt :
        Fintype.card (B × (Fin d → α) → κ) < Fintype.card (Fin (m₀ + 1)) := by
      rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, hB, ht, hr]
      exact Nat.lt_succ_self m₀
    obtain ⟨k₁, k₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt Φ hcard_lt
    have hpq_ex : ∃ (p q : Fin (m₀ + 1)), p < q ∧ Φ p = Φ q := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨k₁, k₂, hlt, heq⟩
      · exact ⟨k₂, k₁, hgt, heq.symm⟩
    obtain ⟨p, q, hpq, hΦ⟩ := hpq_ex
    let l₀ : CombinatorialLine α (Fin m₀) := intervalLine a b m₀ hpq
    let s : CombinatorialSubspace (Fin (d + 1)) α
        (Fin (shelahCubeSize t (r + 1) (d + 1) B_num)) :=
      s₁.consLine l₀
    have hs_apply : ∀ y : Fin (d + 1) → α,
        s y = Fin.append (l₀ (y 0)) (s₁ (fun j ↦ y j.succ)) :=
      fun y ↦ CombinatorialSubspace.consLine_apply l₀ s₁ y
    refine ⟨s, fun u x j ↦ ?_⟩
    refine Fin.cases ?_ (fun j₀ ↦ ?_) j
    · rw [hs_apply, hs_apply]
      simp only [Function.update_self, update_zero_succ]
      dsimp only [l₀]
      rw [intervalLine_apply_left, intervalLine_apply_right]
      exact (congrFun hΦ (u, fun i ↦ x i.succ)).symm
    · have h0 : Function.update x j₀.succ a 0 = x 0 :=
        Function.update_of_ne (Fin.succ_ne_zero j₀).symm a x
      have h0' : Function.update x j₀.succ b 0 = x 0 :=
        Function.update_of_ne (Fin.succ_ne_zero j₀).symm b x
      rw [hs_apply, hs_apply, h0, h0', update_succ_succ, update_succ_succ]
      exact hs₁ (u, l₀ (x 0)) (fun i ↦ x i.succ) j₀

/-- **Shelah's Cube Lemma**: Given finite types `B`, `α`, `κ` with `|α| = t`, `|κ| = r ≥ 1`,
two letters `a b : α`, dimension `d : ℕ`, and a coloring `c` of
`B × (Fin (shelahCubeSize t r d |B|) → α)`, there exists a `d`-parameter combinatorial subspace
`s` such that for every `u : B`, `x : Fin d → α`, and coordinate `j : Fin d`, replacing `x j`
with `a` or `b` yields the same color under `c (u, s ·)`. -/
theorem shelah_cube_lemma {B : Type u₁} {α : Type u₂} {κ : Type u₃}
    [Fintype B] [Fintype α] [Fintype κ]
    {t r : ℕ} (ht : Fintype.card α = t) (hr : Fintype.card κ = r) (hr1 : 1 ≤ r)
    (a b : α) (d : ℕ)
    (c : B × (Fin (shelahCubeSize t r d (Fintype.card B)) → α) → κ) :
    ∃ s : CombinatorialSubspace (Fin d) α (Fin (shelahCubeSize t r d (Fintype.card B))),
      ∀ (u : B) (x : Fin d → α) (j : Fin d),
        c (u, s (Function.update x j a)) = c (u, s (Function.update x j b)) := by
  rcases r with _ | r
  · exact absurd hr1 (by decide)
  · let B' := ULift.{u₂, u₁} B
    have hB' : Fintype.card B' = Fintype.card B := Fintype.card_ulift B
    let c' : B' × (Fin (shelahCubeSize t (r + 1) d (Fintype.card B)) → α) → κ :=
      fun (u', w) ↦ c (u'.down, w)
    obtain ⟨s, hs⟩ :=
      shelah_cube_lemma_aux.{u₁, u₂, u₃} ht hr a b d (Fintype.card B) B' hB' c'
    exact ⟨s, fun u x j ↦ hs (ULift.up u) x j⟩

/-- **Shelah's Primitive-Recursive Hales–Jewett Theorem**: Every `r`-coloring of the `n`-cube
`(Fin n → Fin t)` with `n = shelahBound t r` admits a monochromatic combinatorial line. -/
theorem halesJewett_shelah_bound (t r : ℕ)
    (c : (Fin (shelahBound t r) → Fin t) → Fin r) :
    ∃ l : CombinatorialLine (Fin t) (Fin (shelahBound t r)), l.IsMono c := by
  induction t with
  | zero =>
    rcases r with _ | r
    · exact Fin.elim0 (c Fin.elim0)
    · refine ⟨⟨fun _ ↦ none, ⟨⟨0, by simp⟩, rfl⟩⟩, ⟨0, fun x ↦ Fin.elim0 x⟩⟩
  | succ t ih =>
    rcases t with _ | t
    · rcases r with _ | r
      · exact Fin.elim0 (c (fun _ ↦ 0))
      · refine ⟨⟨fun _ ↦ none, ⟨⟨0, by simp⟩, rfl⟩⟩, ⟨c (fun _ ↦ 0), fun x ↦ ?_⟩⟩
        have hx : x = 0 := Fin.eq_zero x
        subst hx
        rfl
    · rcases r with _ | r
      · exact Fin.elim0 (c (fun _ ↦ 0))
      · let d : ℕ := shelahBound (t + 1) (r + 1)
        let a : Fin (t + 2) := Fin.castSucc (Fin.last t)
        let b : Fin (t + 2) := Fin.last (t + 1)
        have hcube := shelah_cube_lemma (B := Unit) (α := Fin (t + 2)) (κ := Fin (r + 1))
          (Fintype.card_fin (t + 2)) (Fintype.card_fin (r + 1)) (Nat.succ_pos r)
          a b d (fun (_, w) ↦ c w)
        simp only [Fintype.card_unit] at hcube
        obtain ⟨s : CombinatorialSubspace (Fin d) (Fin (t + 2))
            (Fin (shelahBound (t + 2) (r + 1))), hs⟩ := hcube
        let c' : (Fin d → Fin (t + 1)) → Fin (r + 1) :=
          fun y ↦ c (s (Fin.castSucc ∘ y))
        obtain ⟨l₀, col, hl₀⟩ := ih c'
        let l₁ : CombinatorialLine (Fin (t + 2)) (Fin d) := l₀.map Fin.castSucc
        let A : Finset (Fin d) := Finset.univ.filter (fun j ↦ l₀.idxFun j = none)
        let w : Finset (Fin d) → Fin d → Fin (t + 2) :=
          fun S j ↦ if j ∈ S then b else l₁ a j
        have hw_empty : w ∅ = l₁ a := by
          ext j
          simp [w]
        have hw_A : w A = l₁ b := by
          ext j
          by_cases hj : j ∈ A
          · have hj0 : l₀.idxFun j = none := (Finset.mem_filter.mp hj).2
            have hj1 : l₁.idxFun j = none := by simp [l₁, Combinatorics.Line.map, hj0]
            simp [w, hj, Combinatorics.Line.coe_apply, hj1]
          · have hj0 : l₀.idxFun j ≠ none := by
              intro h
              exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
            obtain ⟨u, hu⟩ := Option.ne_none_iff_exists.mp hj0
            have hj1 : l₁.idxFun j = some (Fin.castSucc u) := by
              simp [l₁, Combinatorics.Line.map, ← hu]
            simp [w, hj, Combinatorics.Line.coe_apply, hj1]
        have hw_step : ∀ (S : Finset (Fin d)), S ⊆ A → c (s (w S)) = c (s (w ∅)) := by
          intro S
          refine Finset.induction_on S (fun _ ↦ rfl) ?_
          intro j₀ S hj₀ ihS hsub
          have hj₀A : j₀ ∈ A := hsub (Finset.mem_insert_self j₀ S)
          have hsub' : S ⊆ A := Finset.Subset.trans (Finset.subset_insert j₀ S) hsub
          have hj₀_none : l₁.idxFun j₀ = none := by
            have h0 : l₀.idxFun j₀ = none := (Finset.mem_filter.mp hj₀A).2
            simp [l₁, Combinatorics.Line.map, h0]
          have hupd_a : Function.update (w S) j₀ a = w S := by
            ext j
            by_cases hj : j = j₀
            · subst hj
              simp [w, hj₀, Combinatorics.Line.coe_apply, hj₀_none]
            · simp [hj]
          have hupd_b : Function.update (w S) j₀ b = w (insert j₀ S) := by
            ext j
            by_cases hj : j = j₀
            · subst hj
              simp [w]
            · simp [w, hj]
          have hstep := hs () (w S) j₀
          rw [hupd_a, hupd_b] at hstep
          exact hstep.symm.trans (ihS hsub')
        have hb_col : c (s (l₁ b)) = col := by
          rw [← hw_A, hw_step A Finset.Subset.rfl, hw_empty]
          have ha_eq : l₁ a = Fin.castSucc ∘ l₀ (Fin.last t) :=
            Combinatorics.Line.map_apply Fin.castSucc l₀ (Fin.last t)
          rw [ha_eq]
          exact hl₀ (Fin.last t)
        refine ⟨s.compLine l₁, ⟨col, fun x ↦ ?_⟩⟩
        rw [CombinatorialSubspace.compLine_apply]
        refine Fin.lastCases hb_col (fun z ↦ ?_) x
        have hz_eq : l₁ (Fin.castSucc z) = Fin.castSucc ∘ l₀ z :=
          Combinatorics.Line.map_apply Fin.castSucc l₀ z
        rw [hz_eq]
        exact hl₀ z

/-- **Hales–Jewett Theorem**: For any finite alphabet `A` and finite color set `C`, there exists
`n : ℕ` such that every `C`-coloring of `Fin n → A` admits a monochromatic combinatorial line. -/
theorem halesJewett_exists_monochromatic_line (A C : Type*) [Finite A] [Finite C] :
    ∃ n : ℕ, ∀ c : (Fin n → A) → C, ∃ l : CombinatorialLine A (Fin n), l.IsMono c := by
  cases nonempty_fintype A
  cases nonempty_fintype C
  let eA : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  let eC : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
  refine ⟨shelahBound (Fintype.card A) (Fintype.card C), fun c ↦ ?_⟩
  obtain ⟨l', col, hl'⟩ :=
    halesJewett_shelah_bound (Fintype.card A) (Fintype.card C) (fun v ↦ eC (c (eA.symm ∘ v)))
  refine ⟨l'.reindex eA.symm (Equiv.refl _), ⟨eC.symm col, fun x ↦ ?_⟩⟩
  have hfun : (l'.reindex eA.symm (Equiv.refl _)) x = eA.symm ∘ l' (eA x) := by
    ext i
    rw [CombinatorialLine.reindex_apply]
    simp
  rw [hfun]
  exact (eC.symm_apply_eq.mpr (hl' (eA x)).symm).symm

end ShelahHalesJewett

section MultidimensionalSubspace

/-- Explicit primitive-recursive bound `m * shelahBound (t ^ m) r` for the `m`-parameter
multidimensional Hales–Jewett theorem over an alphabet of size `t` with `r` colors. -/
@[expose] def shelahSubspaceBound (t m r : ℕ) : ℕ :=
  m * shelahBound (t ^ m) r

/-- Definitional equality for `shelahSubspaceBound`. -/
theorem shelahSubspaceBound_def (t m r : ℕ) :
    shelahSubspaceBound t m r = m * shelahBound (t ^ m) r := by
  rfl

/-- **Multidimensional Hales–Jewett Theorem (Explicit Bound)**: Every `r`-coloring of
`Fin (shelahSubspaceBound t m r) → Fin t` admits a monochromatic `m`-parameter combinatorial
subspace. -/
theorem halesJewett_subspace_shelah_bound (t m r : ℕ)
    (c : (Fin (shelahSubspaceBound t m r) → Fin t) → Fin r) :
    ∃ s : CombinatorialSubspace (Fin m) (Fin t) (Fin (shelahSubspaceBound t m r)),
      s.IsMono c := by
  let N : ℕ := shelahBound (t ^ m) r
  let eAlpha : (Fin m → Fin t) ≃ Fin (t ^ m) :=
    Fintype.equivFinOfCardEq (by simp)
  let eCoord : Fin N × Fin m ≃ Fin (shelahSubspaceBound t m r) :=
    (Equiv.prodComm (Fin N) (Fin m)).trans finProdFinEquiv
  let c' : (Fin N → Fin (t ^ m)) → Fin r :=
    fun w ↦ c (fun k ↦ eAlpha.symm (w (eCoord.symm k).1) (eCoord.symm k).2)
  obtain ⟨l', col, hl'⟩ := halesJewett_shelah_bound (t ^ m) r c'
  let l : CombinatorialLine (Fin m → Fin t) (Fin N) :=
    l'.reindex eAlpha.symm (Equiv.refl (Fin N))
  let s : CombinatorialSubspace (Fin m) (Fin t) (Fin (shelahSubspaceBound t m r)) :=
    l.toSubspace.reindex (Equiv.refl (Fin m)) (Equiv.refl (Fin t)) eCoord
  refine ⟨s, ⟨col, fun x ↦ ?_⟩⟩
  have hsx :
      s x = fun k ↦ eAlpha.symm (l' (eAlpha x) (eCoord.symm k).1) (eCoord.symm k).2 := by
    ext k
    rw [Combinatorics.Subspace.reindex_apply]
    simp only [Equiv.refl_symm, Equiv.coe_refl, Function.comp_id, Function.id_comp]
    rw [Combinatorics.Line.toSubspace_apply, CombinatorialLine.reindex_apply]
    rfl
  rw [hsx]
  exact hl' (eAlpha x)

/-- **Multidimensional Hales–Jewett Theorem**: For any finite parameter set `M`, finite alphabet
`A`, and finite color set `C`, there exists `n : ℕ` such that every `C`-coloring of `Fin n → A`
admits a monochromatic `M`-parameter combinatorial subspace. -/
theorem halesJewett_exists_monochromatic_subspace (M A C : Type*)
    [Finite M] [Finite A] [Finite C] :
    ∃ n : ℕ, ∀ c : (Fin n → A) → C, ∃ s : CombinatorialSubspace M A (Fin n), s.IsMono c := by
  cases nonempty_fintype M
  cases nonempty_fintype A
  cases nonempty_fintype C
  let eM : M ≃ Fin (Fintype.card M) := Fintype.equivFin M
  let eA : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  let eC : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
  refine ⟨shelahSubspaceBound (Fintype.card A) (Fintype.card M) (Fintype.card C), fun c ↦ ?_⟩
  obtain ⟨s', col, hs'⟩ :=
    halesJewett_subspace_shelah_bound (Fintype.card A) (Fintype.card M) (Fintype.card C)
      (fun v ↦ eC (c (eA.symm ∘ v)))
  refine ⟨s'.reindex eM.symm eA.symm (Equiv.refl _), ⟨eC.symm col, fun x ↦ ?_⟩⟩
  have hfun : (s'.reindex eM.symm eA.symm (Equiv.refl _)) x =
      eA.symm ∘ s' (eA ∘ x ∘ eM.symm) := by
    ext i
    simp [Combinatorics.Subspace.reindex_apply]
  rw [hfun]
  exact (eC.symm_apply_eq.mpr (hs' (eA ∘ x ∘ eM.symm)).symm).symm

end MultidimensionalSubspace

section VanDerWaerdenAndGallaiWitt

private theorem line_sum_decomp {M α : Type*} [AddCommMonoid M] {n : ℕ}
    (l : CombinatorialLine α (Fin n)) (φ : α → M) :
    ∃ (a : M) (k : ℕ), 0 < k ∧ k ≤ n ∧
      ∀ x : α, (∑ i : Fin n, φ (l x i)) = a + k • φ x := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun i ↦ l.idxFun i = none)
  obtain ⟨i₀, hi₀⟩ := l.proper
  have hi₀S : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩
  let a : M := ∑ i ∈ Sᶜ, ((l.idxFun i).map φ).getD 0
  refine ⟨a, S.card, Finset.card_pos.mpr ⟨i₀, hi₀S⟩, ?_, fun x ↦ ?_⟩
  · simpa using Finset.card_le_univ S
  · rw [← Finset.sum_add_sum_compl S, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : l.idxFun i ≠ none := by
        intro h
        exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists.mp hne
      simp [Combinatorics.Line.coe_apply, ← hy]
    · rw [← Finset.sum_const]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [l.apply_none x i (Finset.mem_filter.mp hi).2]

/-- **Van der Waerden's Theorem (Explicit Shelah Bound)**: For `1 ≤ k` and `1 ≤ r`, every
`r`-coloring of `{0, ..., (k - 1) * shelahBound k r}` contains a monochromatic `k`-term
arithmetic progression `a, a + d, ..., a + (k - 1) * d` with `0 < d`. -/
theorem vanDerWaerden_shelah_bound (k r : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r)
    (c : Fin ((k - 1) * shelahBound k r + 1) → Fin r) :
    ∃ (a d : ℕ) (col : Fin r), 0 < d ∧
      a + (k - 1) * d < (k - 1) * shelahBound k r + 1 ∧
      ∀ (j : Fin k) (hj : a + j.val * d < (k - 1) * shelahBound k r + 1),
        c ⟨a + j.val * d, hj⟩ = col := by
  rcases r with _ | r
  · exact absurd hr (by decide)
  · let n : ℕ := shelahBound k (r + 1)
    have hsum_lt : ∀ w : Fin n → Fin k, (∑ i : Fin n, (w i).val) < (k - 1) * n + 1 := by
      intro w
      have hle : (∑ i : Fin n, (w i).val) ≤ ∑ _i : Fin n, (k - 1) :=
        Finset.sum_le_sum fun i _ ↦ Nat.le_pred_of_lt (w i).isLt
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] at hle
      exact Nat.lt_succ_of_le hle
    let c' : (Fin n → Fin k) → Fin (r + 1) := fun w ↦ c ⟨∑ i : Fin n, (w i).val, hsum_lt w⟩
    obtain ⟨l, col, hl⟩ := halesJewett_shelah_bound k (r + 1) c'
    obtain ⟨a, d, hd, _, hdecomp⟩ := line_sum_decomp l Fin.val
    have hval : ∀ j : Fin k, (∑ i : Fin n, (l j i).val) = a + j.val * d := by
      intro j
      rw [hdecomp j, smul_eq_mul, mul_comm]
    have had : a + (k - 1) * d < (k - 1) * n + 1 := by
      have hlt := hsum_lt (l ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩)
      have hlast : (∑ i : Fin n, (l ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ i).val) =
          a + (k - 1) * d :=
        hval ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
      exact hlast ▸ hlt
    refine ⟨a, d, col, hd, had, fun j hj ↦ ?_⟩
    have h_eq : (⟨a + j.val * d, hj⟩ : Fin ((k - 1) * n + 1)) =
        ⟨∑ i : Fin n, (l j i).val, hsum_lt (l j)⟩ :=
      Fin.ext (hval j).symm
    rw [h_eq]
    exact hl j

/-- **Van der Waerden's Theorem on `ℕ`**: Every finite coloring of `ℕ` contains arbitrarily
long monochromatic arithmetic progressions with positive common difference. -/
theorem vanDerWaerden_exists_mono_ap {C : Type*} [Finite C] (k : ℕ) (c : ℕ → C) :
    ∃ (a d : ℕ) (col : C), 0 < d ∧ ∀ j < k, c (a + j * d) = col := by
  rcases k with _ | k
  · exact ⟨0, 1, c 0, Nat.one_pos, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
  · cases nonempty_fintype C
    let eC : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
    have hr : 1 ≤ Fintype.card C := Fintype.card_pos_iff.mpr ⟨c 0⟩
    obtain ⟨a, d, col', hd, had, hcol⟩ :=
      vanDerWaerden_shelah_bound (k + 1) (Fintype.card C) (Nat.succ_pos k) hr
        (fun i ↦ eC (c i.val))
    refine ⟨a, d, eC.symm col', hd, fun j hj ↦ ?_⟩
    have hjlt : a + j * d < (k + 1 - 1) * shelahBound (k + 1) (Fintype.card C) + 1 :=
      Nat.lt_of_le_of_lt
        (Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.le_of_lt_succ hj)) a) had
    exact (eC.symm_apply_eq.mpr (hcol ⟨j, hj⟩ hjlt).symm).symm

/-- **Van der Waerden's Theorem on `ℤ`**: Every finite coloring of `ℤ` contains arbitrarily
long monochromatic arithmetic progressions with positive integer common difference. -/
theorem vanDerWaerden_exists_mono_ap_int {C : Type*} [Finite C] (k : ℕ) (c : ℤ → C) :
    ∃ (a : ℤ) (d : ℕ) (col : C), 0 < d ∧ ∀ j < k, c (a + (j : ℤ) * (d : ℤ)) = col := by
  obtain ⟨a, d, col, hd, hcol⟩ := vanDerWaerden_exists_mono_ap k (fun n : ℕ ↦ c (n : ℤ))
  refine ⟨(a : ℤ), d, col, hd, fun j hj ↦ ?_⟩
  exact_mod_cast hcol j hj

/-- **Gallai–Witt Theorem for Commutative Monoids**: For any commutative monoid `M`, finite
subset `F : Finset M`, and finite coloring `c : M → C`, there exist `a : M`, `k : ℕ` with
`0 < k`, and `col : C` such that `c (a + k • v) = col` for all `v ∈ F`. -/
theorem gallaiWitt_addCommMonoid {M C : Type*} [AddCommMonoid M]
    (F : Finset M) [Finite C] (c : M → C) :
    ∃ (a : M) (k : ℕ) (col : C), 0 < k ∧ ∀ v ∈ F, c (a + k • v) = col := by
  cases nonempty_fintype C
  let eF : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
  let eC : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
  let n : ℕ := shelahBound (Fintype.card F) (Fintype.card C)
  let c' : (Fin n → Fin (Fintype.card F)) → Fin (Fintype.card C) :=
    fun w ↦ eC (c (∑ i : Fin n, (eF.symm (w i) : M)))
  obtain ⟨l, col', hl⟩ := halesJewett_shelah_bound (Fintype.card F) (Fintype.card C) c'
  obtain ⟨a, k, hk, _, hdecomp⟩ := line_sum_decomp l (fun u ↦ (eF.symm u : M))
  refine ⟨a, k, eC.symm col', hk, fun v hv ↦ ?_⟩
  let u : Fin (Fintype.card F) := eF ⟨v, hv⟩
  have hu : (eF.symm u : M) = v := by simp [u]
  have hcol := hl u
  change eC (c (∑ i : Fin n, (eF.symm (l u i) : M))) = col' at hcol
  rw [hdecomp u, hu] at hcol
  exact (eC.symm_apply_eq.mpr hcol.symm).symm

/-- **Quantitative Finite-Box Gallai–Witt Theorem**: For any dimension `d : ℕ`, finite configuration
`F : Finset (Fin d → ℤ)`, and finite color set `C`, there exists a computable box bound `N > 0`
such that every coloring `c : (Fin d → ℤ) → C` admits a monochromatic homothetic copy
`a + k • F` with `0 < k ≤ N` and all coordinates bounded in absolute value by `N`. -/
theorem gallaiWitt_finBox_exists_mono_homothetic (d : ℕ) (F : Finset (Fin d → ℤ))
    (C : Type*) [Finite C] :
    ∃ N : ℕ, 0 < N ∧ ∀ c : (Fin d → ℤ) → C,
      ∃ (a : Fin d → ℤ) (k : ℕ) (col : C),
        0 < k ∧ k ≤ N ∧
        ∀ v ∈ F, (∀ i, |(a + (k : ℤ) • v) i| ≤ N) ∧ c (a + (k : ℤ) • v) = col := by
  cases nonempty_fintype C
  let M_F : ℕ := F.sup (fun v ↦ Finset.univ.sup (fun i : Fin d ↦ (v i).natAbs))
  let n : ℕ := shelahBound (Fintype.card F) (max 1 (Fintype.card C))
  have hn1 : 1 ≤ n := one_le_shelahBound (Fintype.card F) (le_max_left 1 _)
  refine ⟨n * (M_F + 1), Nat.mul_pos hn1 (Nat.succ_pos M_F), fun c ↦ ?_⟩
  have hr1 : 1 ≤ Fintype.card C := Fintype.card_pos_iff.mpr ⟨c 0⟩
  have hn_eq : n = shelahBound (Fintype.card F) (Fintype.card C) := by
    simp [n, max_eq_right hr1]
  let eF : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
  let eC : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
  let c' : (Fin (shelahBound (Fintype.card F) (Fintype.card C)) → Fin (Fintype.card F)) →
      Fin (Fintype.card C) :=
    fun w ↦ eC (c (∑ j, (eF.symm (w j) : Fin d → ℤ)))
  obtain ⟨l, col', hl⟩ := halesJewett_shelah_bound (Fintype.card F) (Fintype.card C) c'
  obtain ⟨a, k, hk_pos, hk_le, hdecomp⟩ :=
    line_sum_decomp l (fun u ↦ (eF.symm u : Fin d → ℤ))
  refine ⟨a, k, eC.symm col', hk_pos,
    le_trans (hn_eq ▸ hk_le) (Nat.le_mul_of_pos_right n (Nat.succ_pos M_F)), fun v hv ↦ ?_⟩
  let u : Fin (Fintype.card F) := eF ⟨v, hv⟩
  have hu : (eF.symm u : Fin d → ℤ) = v := by simp [u]
  have hsum_eq : a + (k : ℤ) • v = ∑ j, (eF.symm (l u j) : Fin d → ℤ) := by
    rw [natCast_zsmul, ← hu, hdecomp u]
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hsum_apply :
        ∀ (S : Finset (Fin (shelahBound (Fintype.card F) (Fintype.card C))))
          (f : Fin (shelahBound (Fintype.card F) (Fintype.card C)) → Fin d → ℤ),
          (∑ j ∈ S, f j) i = ∑ j ∈ S, f j i :=
      fun S f ↦ Finset.induction_on S (by simp) (fun j S hj ih ↦ by simp [hj, ih])
    have hcoord_le : ∀ w ∈ F, (w i).natAbs ≤ M_F := fun w hw ↦
      le_trans (Finset.le_sup (f := fun i' : Fin d ↦ (w i').natAbs) (Finset.mem_univ i))
        (Finset.le_sup (f := fun w' ↦ Finset.univ.sup (fun i' : Fin d ↦ (w' i').natAbs)) hw)
    have hsum_abs :
        (∑ j, (eF.symm (l u j) : Fin d → ℤ) i).natAbs ≤ n * (M_F + 1) := by
      have h1 :
          (∑ j, (eF.symm (l u j) : Fin d → ℤ) i).natAbs ≤
            ∑ _j : Fin (shelahBound (Fintype.card F) (Fintype.card C)), M_F := by
        refine le_trans (Int.natAbs_sum_le _ _) (Finset.sum_le_sum fun j _ ↦ ?_)
        exact hcoord_le (eF.symm (l u j)).1 (eF.symm (l u j)).2
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
      have h2 : shelahBound (Fintype.card F) (Fintype.card C) * M_F ≤ n * (M_F + 1) := by
        rw [← hn_eq]
        exact Nat.mul_le_mul_left n (Nat.le_succ M_F)
      exact le_trans h1 h2
    rw [hsum_eq, hsum_apply]
    rcases Int.natAbs_eq (∑ j, (eF.symm (l u j) : Fin d → ℤ) i) with h | h <;> rw [h]
    · rw [abs_of_nonneg (Int.natCast_nonneg _)]
      exact Int.ofNat_le.mpr hsum_abs
    · rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]
      exact Int.ofNat_le.mpr hsum_abs
  · have hcol := hl u
    change eC (c (∑ j, (eF.symm (l u j) : Fin d → ℤ))) = col' at hcol
    rw [← hsum_eq] at hcol
    exact (eC.symm_apply_eq.mpr hcol.symm).symm

/-- **Gallai–Witt Multidimensional Van der Waerden Theorem**: For any dimension `d : ℕ`, finite
subset `F : Finset (Fin d → ℤ)`, and finite coloring `c : (Fin d → ℤ) → C`, there exist a
translation `a : Fin d → ℤ`, a positive integer dilation `k : ℕ` (`0 < k`), and a color `col : C`
such that `c (a + (k : ℤ) • v) = col` for all `v ∈ F`. -/
theorem gallaiWitt_multidim_vanDerWaerden (d : ℕ) (F : Finset (Fin d → ℤ))
    {C : Type*} [Finite C] (c : (Fin d → ℤ) → C) :
    ∃ (a : Fin d → ℤ) (k : ℕ) (col : C), 0 < k ∧ ∀ v ∈ F, c (a + (k : ℤ) • v) = col := by
  obtain ⟨_, _, hbox⟩ := gallaiWitt_finBox_exists_mono_homothetic d F C
  obtain ⟨a, k, col, hk, _, hmem⟩ := hbox c
  exact ⟨a, k, col, hk, fun v hv ↦ (hmem v hv).2⟩

/-- The unit square `{(0, 0), (1, 0), (0, 1), (1, 1)}` in `ℤ²`. -/
def unitSquareInt : Finset (Fin 2 → ℤ) :=
  {![0, 0], ![1, 0], ![0, 1], ![1, 1]}

/-- Definitional equality for `unitSquareInt`. -/
theorem unitSquareInt_def :
    unitSquareInt = {![0, 0], ![1, 0], ![0, 1], ![1, 1]} := by
  rfl

/-- Membership characterization for `unitSquareInt`. -/
@[simp, grind =]
theorem mem_unitSquareInt_iff {v : Fin 2 → ℤ} :
    v ∈ unitSquareInt ↔ v = ![0, 0] ∨ v = ![1, 0] ∨ v = ![0, 1] ∨ v = ![1, 1] := by
  simp [unitSquareInt]

/-- Concrete geometric witness on `ℤ²`: every finite coloring of `Fin 2 → ℤ` contains a
monochromatic axis-aligned square `{a, a + (k, 0), a + (0, k), a + (k, k)}` with `k > 0`. -/
theorem gallaiWitt_unitSquare_exists_mono_homothetic {C : Type*} [Finite C]
    (c : (Fin 2 → ℤ) → C) :
    ∃ (a : Fin 2 → ℤ) (k : ℕ) (col : C), 0 < k ∧
      c a = col ∧
      c (a + ![(k : ℤ), 0]) = col ∧
      c (a + ![0, (k : ℤ)]) = col ∧
      c (a + ![(k : ℤ), (k : ℤ)]) = col := by
  obtain ⟨a, k, col, hk, hmem⟩ := gallaiWitt_multidim_vanDerWaerden 2 unitSquareInt c
  have h00 : a + (k : ℤ) • (![0, 0] : Fin 2 → ℤ) = a := by
    ext i
    fin_cases i <;> simp
  have h10 : a + (k : ℤ) • (![1, 0] : Fin 2 → ℤ) = a + ![(k : ℤ), 0] := by
    ext i
    fin_cases i <;> simp
  have h01 : a + (k : ℤ) • (![0, 1] : Fin 2 → ℤ) = a + ![0, (k : ℤ)] := by
    ext i
    fin_cases i <;> simp
  have h11 : a + (k : ℤ) • (![1, 1] : Fin 2 → ℤ) = a + ![(k : ℤ), (k : ℤ)] := by
    ext i
    fin_cases i <;> simp
  have hv00 : (![0, 0] : Fin 2 → ℤ) ∈ unitSquareInt := by simp
  have hv10 : (![1, 0] : Fin 2 → ℤ) ∈ unitSquareInt := by simp
  have hv01 : (![0, 1] : Fin 2 → ℤ) ∈ unitSquareInt := by simp
  have hv11 : (![1, 1] : Fin 2 → ℤ) ∈ unitSquareInt := by simp
  have hc00 := hmem ![0, 0] hv00
  have hc10 := hmem ![1, 0] hv10
  have hc01 := hmem ![0, 1] hv01
  have hc11 := hmem ![1, 1] hv11
  rw [h00] at hc00
  rw [h10] at hc10
  rw [h01] at hc01
  rw [h11] at hc11
  exact ⟨a, k, col, hk, hc00, hc10, hc01, hc11⟩

end VanDerWaerdenAndGallaiWitt

end PaperLib.DiscreteGeometry.PackingHalesJewett
