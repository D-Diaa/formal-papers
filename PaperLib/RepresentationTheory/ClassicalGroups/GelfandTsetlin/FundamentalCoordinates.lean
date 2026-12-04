/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.ClassicalGroups.GelfandTsetlin.OrthogonalInterlacing

import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.FinCases

/-!
# Orthogonal Fundamental-Weight Coordinates and Low-Rank Branching Bijections

This module develops fundamental-weight (coroot) coordinate maps for the odd and even orthogonal Lie
algebras $\mathfrak{so}_{2r+3}$ ($B_{r+1}$) and $\mathfrak{so}_{2r+4}$ ($D_{r+2}$), characterizes
the index-$2$ parity sublattices of orthogonal integer weights inside the full spin weight lattices,
relates the chirality involution to the Dynkin fork transposition, and establishes rectangular
branching box bijections for $B_2 \downarrow D_2$ and $B_3 \downarrow D_3$ under standard Lean
axioms:

- Type $B_{r+1}$ fundamental-weight coordinate map
  (`PaperLib.RepresentationTheory.ClassicalGroups.typeBFundamentalCoords`) and Type $D_{r+2}$
  fundamental-weight coordinate map
  (`PaperLib.RepresentationTheory.ClassicalGroups.typeDFundamentalCoords`), together with
  injectivity, characterization of orthogonal dominance as componentwise nonnegativity, parity
  characterizations of their images (`Even (w (Fin.last r))` and
  `Even (w (Fin.castSucc (Fin.last r)) + w (Fin.last (r + 1)))`), and the action of
  `LieAlgebra.chiralityFlip` swapping the two Dynkin fork coordinates.
- Low-rank $B_2 \downarrow D_2$ and $B_3 \downarrow D_3$ rectangular parameter boxes
  (`PaperLib.RepresentationTheory.ClassicalGroups.b2BranchingBox`,
  `PaperLib.RepresentationTheory.ClassicalGroups.b3BranchingBox`), fundamental-weight branching
  maps (`PaperLib.RepresentationTheory.ClassicalGroups.b2ToD2BranchingWeight`,
  `PaperLib.RepresentationTheory.ClassicalGroups.b3ToD3BranchingWeight`), and explicit pair/triple
  $D_2$ and $D_3$ fundamental-weight maps
  (`PaperLib.RepresentationTheory.ClassicalGroups.d2FundamentalCoords`,
  `PaperLib.RepresentationTheory.ClassicalGroups.d3FundamentalCoords`).
- Injectivity and cardinality formulas for the low-rank branching maps, together with exact image
  identifications with `LieAlgebra.typeBDInterlacingFinset` on the even parity sublattice.
- Explicit parity separation witnesses on $\mathrm{Fin}\,2 \to \mathbb{Z}$ and
  $\mathrm{Fin}\,3 \to \mathbb{Z}$ and concrete evaluation of the $B_2 \downarrow D_2$ branching
  box at $(k, l_0) = (1, 1)$.

## Main definitions

- `PaperLib.RepresentationTheory.ClassicalGroups.typeBFundamentalCoords`,
  `PaperLib.RepresentationTheory.ClassicalGroups.typeDFundamentalCoords`: Type $B_{r+1}$ and
  Type $D_{r+2}$ fundamental-weight (coroot) coordinate maps on $\mathrm{Fin}\,(r + 1) \to
  \mathbb{Z}$ and $\mathrm{Fin}\,(r + 2) \to \mathbb{Z}$.
- `PaperLib.RepresentationTheory.ClassicalGroups.b2BranchingBox`,
  `PaperLib.RepresentationTheory.ClassicalGroups.b2ToD2BranchingWeight`,
  `PaperLib.RepresentationTheory.ClassicalGroups.d2FundamentalCoords`: $B_2 \downarrow D_2$
  parameter box, fundamental-weight branching map, and pair-valued $D_2$ fundamental-weight map.
- `PaperLib.RepresentationTheory.ClassicalGroups.b3BranchingBox`,
  `PaperLib.RepresentationTheory.ClassicalGroups.b3ToD3BranchingWeight`,
  `PaperLib.RepresentationTheory.ClassicalGroups.d3FundamentalCoords`: $B_3 \downarrow D_3$
  parameter box, fundamental-weight branching map, and triple-valued $D_3$ fundamental-weight map.

## Main results

- `PaperLib.RepresentationTheory.ClassicalGroups.typeBFundamentalCoords_injective`,
  `PaperLib.RepresentationTheory.ClassicalGroups.forall_nonneg_typeBFundamentalCoords_iff`,
  `PaperLib.RepresentationTheory.ClassicalGroups.mem_range_typeBFundamentalCoords_iff`:
  injectivity, dominance equivalence, and even-last-entry image characterization for Type $B_{r+1}$
  fundamental-weight coordinates.
- `PaperLib.RepresentationTheory.ClassicalGroups.typeDFundamentalCoords_injective`,
  `PaperLib.RepresentationTheory.ClassicalGroups.forall_nonneg_typeDFundamentalCoords_iff`,
  `PaperLib.RepresentationTheory.ClassicalGroups.mem_range_typeDFundamentalCoords_iff`:
  injectivity, dominance equivalence, and even-fork-sum image characterization for Type $D_{r+2}$
  fundamental-weight coordinates.
- `PaperLib.RepresentationTheory.ClassicalGroups.typeDFundamentalCoords_chiralityFlip_of_lt`,
  `PaperLib.RepresentationTheory.ClassicalGroups.typeDFundamentalCoords_chiralityFlip_penultimate`,
  `PaperLib.RepresentationTheory.ClassicalGroups.typeDFundamentalCoords_chiralityFlip_last`:
  action of `LieAlgebra.chiralityFlip` on Type $D_{r+2}$ fundamental-weight coordinates, fixing
  non-fork entries and swapping the two fork entries.
- `PaperLib.RepresentationTheory.ClassicalGroups.b2ToD2BranchingWeight_injective`,
  `PaperLib.RepresentationTheory.ClassicalGroups.card_b2BranchingBox`,
  `PaperLib.RepresentationTheory.ClassicalGroups.card_image_b2BranchingBox`,
  `PaperLib.RepresentationTheory.ClassicalGroups.image_d2FundamentalCoords_typeBDInterlacingFinset`:
  $B_2 \downarrow D_2$ injectivity, cardinality, and image identification with odd-to-even
  orthogonal interlacing.
- `PaperLib.RepresentationTheory.ClassicalGroups.b3ToD3BranchingWeight_injective`,
  `PaperLib.RepresentationTheory.ClassicalGroups.card_b3BranchingBox`,
  `PaperLib.RepresentationTheory.ClassicalGroups.card_image_b3BranchingBox`,
  `PaperLib.RepresentationTheory.ClassicalGroups.image_d3FundamentalCoords_typeBDInterlacingFinset`:
  $B_3 \downarrow D_3$ injectivity, cardinality, and image identification with odd-to-even
  orthogonal interlacing.

## References

- [N. Bourbaki, *Lie Groups and Lie Algebras. Chapters 4--6*][bourbaki1968] (2002), Elements of
  Mathematics (Berlin), Springer-Verlag, Berlin, Ch. VI, Section 4, Plates II and IV,
  ISBN 3-540-42650-7, MR1890629.
- [J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972] (1972),
  Graduate Texts in Mathematics 9, Springer-Verlag, New York-Berlin, Ch. III, Section 13 and
  Ch. VI, Section 21, MR323842.
- [W. Fulton and J. Harris, *Representation Theory: A First Course*][fulton2004] (2004),
  Graduate Texts in Mathematics 129, Springer, Lectures 18--20 and 23, ISBN 0-387-97495-4,
  doi:10.1007/978-1-4612-0979-9, MR1153249.

## Tags

gelfand-tsetlin, orthogonal group, fundamental weights, coroot coordinates, spin branching
-/

public section

namespace PaperLib.RepresentationTheory.ClassicalGroups

open LieAlgebra (IsTypeBDominant isTypeBDominant_iff IsTypeDDominant isTypeDDominant_iff
  isTypeDDominant_succ_iff InterlacesTypeBD interlacesTypeBD_iff typeBDInterlacingFinset
  mem_typeBDInterlacingFinset_iff chiralityFlip chiralityFlip_castSucc chiralityFlip_last)

section FundamentalWeightMaps

/-- The Type $B_{r+1}$ fundamental-weight (coroot) coordinate map sending an orthogonal weight
tuple $f : \mathrm{Fin}\,(r + 1) \to \mathbb{Z}$ to
$(f_0 - f_1, \dots, f_{r-1} - f_r, 2 f_r)$. -/
@[expose]
def typeBFundamentalCoords {r : ℕ} (f : Fin (r + 1) → ℤ) : Fin (r + 1) → ℤ :=
  Fin.lastCases (2 * f (Fin.last r)) fun i : Fin r ↦ f i.castSucc - f i.succ

/-- Definitional equality for
`PaperLib.RepresentationTheory.ClassicalGroups.typeBFundamentalCoords`. -/
lemma typeBFundamentalCoords_def {r : ℕ} (f : Fin (r + 1) → ℤ) :
    typeBFundamentalCoords f =
      Fin.lastCases (2 * f (Fin.last r)) fun i : Fin r ↦ f i.castSucc - f i.succ :=
  rfl

/-- Evaluation of `PaperLib.RepresentationTheory.ClassicalGroups.typeBFundamentalCoords` at the
final index `Fin.last r`. -/
@[simp, grind =]
lemma typeBFundamentalCoords_last {r : ℕ} (f : Fin (r + 1) → ℤ) :
    typeBFundamentalCoords f (Fin.last r) = 2 * f (Fin.last r) :=
  (congrFun (typeBFundamentalCoords_def f) (Fin.last r)).trans (Fin.lastCases_last ..)

/-- Evaluation of `PaperLib.RepresentationTheory.ClassicalGroups.typeBFundamentalCoords` at any
non-final index `i.castSucc`. -/
@[simp, grind =]
lemma typeBFundamentalCoords_castSucc {r : ℕ} (f : Fin (r + 1) → ℤ) (i : Fin r) :
    typeBFundamentalCoords f i.castSucc = f i.castSucc - f i.succ :=
  (congrFun (typeBFundamentalCoords_def f) i.castSucc).trans (Fin.lastCases_castSucc ..)

/-- The Type $D_{r+2}$ fundamental-weight (coroot) coordinate map sending an orthogonal weight
tuple $g : \mathrm{Fin}\,(r + 2) \to \mathbb{Z}$ to
$(g_0 - g_1, \dots, g_r - g_{r+1}, g_r + g_{r+1})$. -/
@[expose]
def typeDFundamentalCoords {r : ℕ} (g : Fin (r + 2) → ℤ) : Fin (r + 2) → ℤ :=
  Fin.lastCases (g (Fin.castSucc (Fin.last r)) + g (Fin.last (r + 1)))
    fun i : Fin (r + 1) ↦ g i.castSucc - g i.succ

/-- Definitional equality for
`PaperLib.RepresentationTheory.ClassicalGroups.typeDFundamentalCoords`. -/
lemma typeDFundamentalCoords_def {r : ℕ} (g : Fin (r + 2) → ℤ) :
    typeDFundamentalCoords g =
      Fin.lastCases (g (Fin.castSucc (Fin.last r)) + g (Fin.last (r + 1)))
        fun i : Fin (r + 1) ↦ g i.castSucc - g i.succ :=
  rfl

/-- Evaluation of `PaperLib.RepresentationTheory.ClassicalGroups.typeDFundamentalCoords` at the
final index `Fin.last (r + 1)`. -/
@[simp, grind =]
lemma typeDFundamentalCoords_last {r : ℕ} (g : Fin (r + 2) → ℤ) :
    typeDFundamentalCoords g (Fin.last (r + 1)) =
      g (Fin.castSucc (Fin.last r)) + g (Fin.last (r + 1)) :=
  (congrFun (typeDFundamentalCoords_def g) (Fin.last (r + 1))).trans (Fin.lastCases_last ..)

/-- Evaluation of `PaperLib.RepresentationTheory.ClassicalGroups.typeDFundamentalCoords` at any
non-final index `i.castSucc`. -/
@[simp, grind =]
lemma typeDFundamentalCoords_castSucc {r : ℕ} (g : Fin (r + 2) → ℤ) (i : Fin (r + 1)) :
    typeDFundamentalCoords g i.castSucc = g i.castSucc - g i.succ :=
  (congrFun (typeDFundamentalCoords_def g) i.castSucc).trans (Fin.lastCases_castSucc ..)

private lemma fin_succ_last (n : ℕ) : (Fin.last n).succ = Fin.last (n + 1) :=
  Fin.succ_last n

private lemma fin_castSucc_last_succ (n : ℕ) :
    (Fin.castSucc (Fin.last n)).succ = Fin.castSucc (Fin.last (n + 1)) := by
  rw [Fin.succ_castSucc, fin_succ_last]

private lemma cons_coords_injective {n : ℕ}
    {F : (Fin (n + 2) → ℤ) → Fin (n + 2) → ℤ}
    {G : (Fin (n + 1) → ℤ) → Fin (n + 1) → ℤ}
    (hG : Function.Injective G)
    (hzero : ∀ a x, F (Fin.cons a x) 0 = a - x 0)
    (hsucc : ∀ a x j, F (Fin.cons a x) j.succ = G x j) :
    Function.Injective F := by
  intro x x' h
  have htail : G (Fin.tail x) = G (Fin.tail x') := by
    ext j
    have hj := congrFun h j.succ
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail x', hsucc, hsucc] at hj
    exact hj
  have hteq : Fin.tail x = Fin.tail x' := hG htail
  have h0 := congrFun h 0
  rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail x', hzero, hzero, hteq] at h0
  have hx0 : x 0 = x' 0 := by omega
  rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail x', hx0, hteq]

private lemma cons_coords_mem_range {n : ℕ}
    {F : (Fin (n + 2) → ℤ) → Fin (n + 2) → ℤ}
    {G : (Fin (n + 1) → ℤ) → Fin (n + 1) → ℤ}
    (hzero : ∀ a x, F (Fin.cons a x) 0 = a - x 0)
    (hsucc : ∀ a x j, F (Fin.cons a x) j.succ = G x j)
    {w : Fin (n + 2) → ℤ} (hw : Fin.tail w ∈ Set.range G) :
    w ∈ Set.range F := by
  obtain ⟨x', hx'⟩ := hw
  refine ⟨Fin.cons (w 0 + x' 0) x', ?_⟩
  ext j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · rw [hzero]
    omega
  · rw [hsucc, hx']
    rfl

private lemma typeBFundamentalCoords_cons_zero {r : ℕ} (a : ℤ) (f : Fin (r + 1) → ℤ) :
    typeBFundamentalCoords (Fin.cons a f) 0 = a - f 0 := by
  rw [← Fin.castSucc_zero, typeBFundamentalCoords_castSucc, Fin.castSucc_zero,
    Fin.cons_zero, Fin.cons_succ]

private lemma typeBFundamentalCoords_cons_succ {r : ℕ} (a : ℤ) (f : Fin (r + 1) → ℤ)
    (j : Fin (r + 1)) :
    typeBFundamentalCoords (Fin.cons a f) j.succ = typeBFundamentalCoords f j := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · rw [fin_succ_last, typeBFundamentalCoords_last, typeBFundamentalCoords_last,
      ← fin_succ_last, Fin.cons_succ]
  · rw [Fin.succ_castSucc, typeBFundamentalCoords_castSucc, typeBFundamentalCoords_castSucc,
      ← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]

/-- The Type $B_{r+1}$ fundamental-weight coordinate map
`PaperLib.RepresentationTheory.ClassicalGroups.typeBFundamentalCoords` is injective on
$\mathrm{Fin}\,(r + 1) \to \mathbb{Z}$. -/
theorem typeBFundamentalCoords_injective {r : ℕ} :
    Function.Injective (@typeBFundamentalCoords r) := by
  induction r with
  | zero =>
    intro f f' h
    have hlast := congrFun h (Fin.last 0)
    rw [typeBFundamentalCoords_last, typeBFundamentalCoords_last] at hlast
    ext i
    rw [Fin.eq_zero i]
    change f (Fin.last 0) = f' (Fin.last 0)
    omega
  | succ r ih =>
    exact cons_coords_injective ih typeBFundamentalCoords_cons_zero
      typeBFundamentalCoords_cons_succ

/-- All Type $B_{r+1}$ fundamental-weight coordinates of $f : \mathrm{Fin}\,(r + 1) \to \mathbb{Z}$
are nonnegative if and only if $f$ is Type $B_{r+1}$ dominant. -/
theorem forall_nonneg_typeBFundamentalCoords_iff {r : ℕ} {f : Fin (r + 1) → ℤ} :
    (∀ i : Fin (r + 1), 0 ≤ typeBFundamentalCoords f i) ↔ IsTypeBDominant f := by
  rw [Fin.forall_iff_castSucc, typeBFundamentalCoords_last, isTypeBDominant_iff, and_comm]
  refine and_congr (forall_congr' fun i ↦ ?_) (by omega)
  rw [typeBFundamentalCoords_castSucc]
  omega

/-- An integer tuple $w : \mathrm{Fin}\,(r + 1) \to \mathbb{Z}$ lies in the range of
`PaperLib.RepresentationTheory.ClassicalGroups.typeBFundamentalCoords` if and only if its final
coordinate $w_r$ is even. -/
theorem mem_range_typeBFundamentalCoords_iff {r : ℕ} {w : Fin (r + 1) → ℤ} :
    w ∈ Set.range (@typeBFundamentalCoords r) ↔ Even (w (Fin.last r)) := by
  constructor
  · rintro ⟨f, rfl⟩
    rw [typeBFundamentalCoords_last]
    exact ⟨f (Fin.last r), by omega⟩
  · induction r with
    | zero =>
      rintro ⟨c, hc⟩
      refine ⟨![c], ?_⟩
      ext i
      rw [Fin.eq_zero i]
      change typeBFundamentalCoords ![c] (Fin.last 0) = w (Fin.last 0)
      rw [typeBFundamentalCoords_last]
      change 2 * (![c] : Fin 1 → ℤ) 0 = w (Fin.last 0)
      rw [Matrix.cons_val_zero, hc]
      omega
    | succ r ih =>
      intro heven
      refine cons_coords_mem_range typeBFundamentalCoords_cons_zero
        typeBFundamentalCoords_cons_succ (ih ?_)
      change Even (w (Fin.last r).succ)
      rw [fin_succ_last]
      exact heven

private lemma typeDFundamentalCoords_cons_zero {r : ℕ} (a : ℤ) (g : Fin (r + 2) → ℤ) :
    typeDFundamentalCoords (Fin.cons a g) 0 = a - g 0 := by
  rw [← Fin.castSucc_zero, typeDFundamentalCoords_castSucc, Fin.castSucc_zero,
    Fin.cons_zero, Fin.cons_succ]

private lemma typeDFundamentalCoords_cons_succ {r : ℕ} (a : ℤ) (g : Fin (r + 2) → ℤ)
    (j : Fin (r + 2)) :
    typeDFundamentalCoords (Fin.cons a g) j.succ = typeDFundamentalCoords g j := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · rw [fin_succ_last, typeDFundamentalCoords_last, typeDFundamentalCoords_last,
      ← fin_castSucc_last_succ, ← fin_succ_last, Fin.cons_succ, Fin.cons_succ]
  · rw [Fin.succ_castSucc, typeDFundamentalCoords_castSucc, typeDFundamentalCoords_castSucc,
      ← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]

/-- The Type $D_{r+2}$ fundamental-weight coordinate map
`PaperLib.RepresentationTheory.ClassicalGroups.typeDFundamentalCoords` is injective on
$\mathrm{Fin}\,(r + 2) \to \mathbb{Z}$. -/
theorem typeDFundamentalCoords_injective {r : ℕ} :
    Function.Injective (@typeDFundamentalCoords r) := by
  induction r with
  | zero =>
    intro g g' h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h0c : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
    have h1l : (1 : Fin 2) = Fin.last 1 := rfl
    rw [h0c, typeDFundamentalCoords_castSucc, typeDFundamentalCoords_castSucc] at h0
    rw [h1l, typeDFundamentalCoords_last, typeDFundamentalCoords_last] at h1
    change g 0 - g 1 = g' 0 - g' 1 at h0
    change g 0 + g 1 = g' 0 + g' 1 at h1
    ext i
    fin_cases i
    · change g 0 = g' 0; omega
    · change g 1 = g' 1; omega
  | succ r ih =>
    exact cons_coords_injective ih typeDFundamentalCoords_cons_zero
      typeDFundamentalCoords_cons_succ

/-- All Type $D_{r+2}$ fundamental-weight coordinates of $g : \mathrm{Fin}\,(r + 2) \to \mathbb{Z}$
are nonnegative if and only if $g$ is Type $D_{r+2}$ dominant. -/
theorem forall_nonneg_typeDFundamentalCoords_iff {r : ℕ} {g : Fin (r + 2) → ℤ} :
    (∀ i : Fin (r + 2), 0 ≤ typeDFundamentalCoords g i) ↔ IsTypeDDominant g := by
  rw [Fin.forall_iff_castSucc, typeDFundamentalCoords_last, isTypeDDominant_succ_iff, abs_le]
  constructor
  · rintro ⟨hlast_nn, hstep⟩
    refine ⟨fun i ↦ ?_, by omega, ?_⟩
    · have hi := hstep i
      rw [typeDFundamentalCoords_castSucc] at hi
      omega
    · have hr := hstep (Fin.last r)
      rw [typeDFundamentalCoords_castSucc, fin_succ_last] at hr
      omega
  · rintro ⟨hanti, hneg, _⟩
    refine ⟨by omega, fun i ↦ ?_⟩
    rw [typeDFundamentalCoords_castSucc]
    have hi := hanti i
    omega

/-- An integer tuple $w : \mathrm{Fin}\,(r + 2) \to \mathbb{Z}$ lies in the range of
`PaperLib.RepresentationTheory.ClassicalGroups.typeDFundamentalCoords` if and only if the sum
$w_r + w_{r+1}$ of its two fork coordinates is even. -/
theorem mem_range_typeDFundamentalCoords_iff {r : ℕ} {w : Fin (r + 2) → ℤ} :
    w ∈ Set.range (@typeDFundamentalCoords r) ↔
      Even (w (Fin.castSucc (Fin.last r)) + w (Fin.last (r + 1))) := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [typeDFundamentalCoords_castSucc, typeDFundamentalCoords_last, fin_succ_last]
    exact ⟨g (Fin.castSucc (Fin.last r)), by omega⟩
  · induction r with
    | zero =>
      rintro ⟨c, hc⟩
      change w 0 + w 1 = c + c at hc
      refine ⟨![c, c - w 0], ?_⟩
      have h0c : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
      have h1l : (1 : Fin 2) = Fin.last 1 := rfl
      ext i
      fin_cases i
      · change typeDFundamentalCoords ![c, c - w 0] 0 = w 0
        rw [h0c, typeDFundamentalCoords_castSucc]
        change (![c, c - w 0] : Fin 2 → ℤ) 0 - (![c, c - w 0] : Fin 2 → ℤ) 1 = w 0
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        omega
      · change typeDFundamentalCoords ![c, c - w 0] 1 = w 1
        rw [h1l, typeDFundamentalCoords_last]
        change (![c, c - w 0] : Fin 2 → ℤ) 0 + (![c, c - w 0] : Fin 2 → ℤ) 1 = w 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        omega
    | succ r ih =>
      intro heven
      refine cons_coords_mem_range typeDFundamentalCoords_cons_zero
        typeDFundamentalCoords_cons_succ (ih ?_)
      change Even (w (Fin.castSucc (Fin.last r)).succ + w (Fin.last (r + 1)).succ)
      rw [fin_castSucc_last_succ, fin_succ_last]
      exact heven

/-- Applying `LieAlgebra.chiralityFlip` to $g : \mathrm{Fin}\,(r + 2) \to \mathbb{Z}$ leaves every
non-fork Type $D_{r+2}$ fundamental-weight coordinate $i < r$ unchanged. -/
theorem typeDFundamentalCoords_chiralityFlip_of_lt {r : ℕ} (g : Fin (r + 2) → ℤ) (i : Fin r) :
    typeDFundamentalCoords (chiralityFlip g) i.castSucc.castSucc =
      typeDFundamentalCoords g i.castSucc.castSucc := by
  rw [typeDFundamentalCoords_castSucc, typeDFundamentalCoords_castSucc, Fin.succ_castSucc,
    chiralityFlip_castSucc, chiralityFlip_castSucc]

/-- Applying `LieAlgebra.chiralityFlip` to $g : \mathrm{Fin}\,(r + 2) \to \mathbb{Z}$ maps the
penultimate fork coordinate $r$ to the final fork coordinate $r + 1$. -/
@[grind =]
theorem typeDFundamentalCoords_chiralityFlip_penultimate {r : ℕ} (g : Fin (r + 2) → ℤ) :
    typeDFundamentalCoords (chiralityFlip g) (Fin.castSucc (Fin.last r)) =
      typeDFundamentalCoords g (Fin.last (r + 1)) := by
  rw [typeDFundamentalCoords_castSucc, typeDFundamentalCoords_last, fin_succ_last,
    chiralityFlip_castSucc, chiralityFlip_last, sub_neg_eq_add]

/-- Applying `LieAlgebra.chiralityFlip` to $g : \mathrm{Fin}\,(r + 2) \to \mathbb{Z}$ maps the final
fork coordinate $r + 1$ to the penultimate fork coordinate $r$. -/
@[grind =]
theorem typeDFundamentalCoords_chiralityFlip_last {r : ℕ} (g : Fin (r + 2) → ℤ) :
    typeDFundamentalCoords (chiralityFlip g) (Fin.last (r + 1)) =
      typeDFundamentalCoords g (Fin.castSucc (Fin.last r)) := by
  rw [typeDFundamentalCoords_last, typeDFundamentalCoords_castSucc, fin_succ_last,
    chiralityFlip_castSucc, chiralityFlip_last, ← sub_eq_add_neg]

end FundamentalWeightMaps

section LowRankBranchingBoxes

/-- The $B_2 \downarrow D_2$ rectangular branching parameter box
$([0, k] \cap \mathbb{Z}) \times ([0, l] \cap \mathbb{Z}) \subseteq \mathbb{Z}^2$. -/
@[expose]
def b2BranchingBox (k l : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc 0 (k : ℤ) ×ˢ Finset.Icc 0 (l : ℤ)

/-- Definitional equality for `PaperLib.RepresentationTheory.ClassicalGroups.b2BranchingBox`. -/
lemma b2BranchingBox_def (k l : ℕ) :
    b2BranchingBox k l = Finset.Icc 0 (k : ℤ) ×ˢ Finset.Icc 0 (l : ℤ) :=
  rfl

/-- Membership characterization for `PaperLib.RepresentationTheory.ClassicalGroups.b2BranchingBox`.
-/
@[grind =]
lemma mem_b2BranchingBox_iff {k l : ℕ} {p : ℤ × ℤ} :
    p ∈ b2BranchingBox k l ↔ (0 ≤ p.1 ∧ p.1 ≤ k) ∧ (0 ≤ p.2 ∧ p.2 ≤ l) := by
  rw [b2BranchingBox_def, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]

/-- The $B_2 \downarrow D_2$ fundamental-weight branching map $(r, s) \mapsto (r + s, r + l - s)$
on $\mathbb{Z} \times \mathbb{Z}$. -/
@[expose]
def b2ToD2BranchingWeight (l : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 + p.2, p.1 + l - p.2)

/-- Definitional equality for
`PaperLib.RepresentationTheory.ClassicalGroups.b2ToD2BranchingWeight`. -/
lemma b2ToD2BranchingWeight_def (l : ℤ) (p : ℤ × ℤ) :
    b2ToD2BranchingWeight l p = (p.1 + p.2, p.1 + l - p.2) :=
  rfl

/-- First component of `PaperLib.RepresentationTheory.ClassicalGroups.b2ToD2BranchingWeight`. -/
@[simp, grind =]
lemma b2ToD2BranchingWeight_fst (l : ℤ) (p : ℤ × ℤ) :
    (b2ToD2BranchingWeight l p).1 = p.1 + p.2 :=
  rfl

/-- Second component of `PaperLib.RepresentationTheory.ClassicalGroups.b2ToD2BranchingWeight`. -/
@[simp, grind =]
lemma b2ToD2BranchingWeight_snd (l : ℤ) (p : ℤ × ℤ) :
    (b2ToD2BranchingWeight l p).2 = p.1 + l - p.2 :=
  rfl

/-- Pair-valued $D_2$ fundamental-weight coordinate map $g \mapsto (g_0 - g_1, g_0 + g_1)$ on
$\mathrm{Fin}\,2 \to \mathbb{Z}$. -/
@[expose]
def d2FundamentalCoords (g : Fin 2 → ℤ) : ℤ × ℤ :=
  (g 0 - g 1, g 0 + g 1)

/-- Definitional equality for
`PaperLib.RepresentationTheory.ClassicalGroups.d2FundamentalCoords`. -/
lemma d2FundamentalCoords_def (g : Fin 2 → ℤ) :
    d2FundamentalCoords g = (g 0 - g 1, g 0 + g 1) :=
  rfl

/-- First component of `PaperLib.RepresentationTheory.ClassicalGroups.d2FundamentalCoords`. -/
@[simp, grind =]
lemma d2FundamentalCoords_fst (g : Fin 2 → ℤ) :
    (d2FundamentalCoords g).1 = g 0 - g 1 :=
  rfl

/-- Second component of `PaperLib.RepresentationTheory.ClassicalGroups.d2FundamentalCoords`. -/
@[simp, grind =]
lemma d2FundamentalCoords_snd (g : Fin 2 → ℤ) :
    (d2FundamentalCoords g).2 = g 0 + g 1 :=
  rfl

/-- Compatibility of `PaperLib.RepresentationTheory.ClassicalGroups.d2FundamentalCoords` with
`PaperLib.RepresentationTheory.ClassicalGroups.typeDFundamentalCoords` at rank $r = 0$. -/
theorem d2FundamentalCoords_eq_typeDFundamentalCoords (g : Fin 2 → ℤ) :
    d2FundamentalCoords g = (typeDFundamentalCoords g 0, typeDFundamentalCoords g 1) := by
  have h0c : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
  have h1l : (1 : Fin 2) = Fin.last 1 := rfl
  rw [d2FundamentalCoords_def, h0c, typeDFundamentalCoords_castSucc, h1l,
    typeDFundamentalCoords_last]
  rfl

/-- The $B_3 \downarrow D_3$ rectangular branching parameter box
$([0, a] \cap \mathbb{Z}) \times ([0, b] \cap \mathbb{Z}) \times ([0, c] \cap \mathbb{Z}) \subseteq
\mathbb{Z} \times \mathbb{Z} \times \mathbb{Z}$. -/
@[expose]
def b3BranchingBox (a b c : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  Finset.Icc 0 (a : ℤ) ×ˢ (Finset.Icc 0 (b : ℤ) ×ˢ Finset.Icc 0 (c : ℤ))

/-- Definitional equality for `PaperLib.RepresentationTheory.ClassicalGroups.b3BranchingBox`. -/
lemma b3BranchingBox_def (a b c : ℕ) :
    b3BranchingBox a b c =
      Finset.Icc 0 (a : ℤ) ×ˢ (Finset.Icc 0 (b : ℤ) ×ˢ Finset.Icc 0 (c : ℤ)) :=
  rfl

/-- Membership characterization for `PaperLib.RepresentationTheory.ClassicalGroups.b3BranchingBox`.
-/
@[grind =]
lemma mem_b3BranchingBox_iff {a b c : ℕ} {p : ℤ × ℤ × ℤ} :
    p ∈ b3BranchingBox a b c ↔
      (0 ≤ p.1 ∧ p.1 ≤ a) ∧ (0 ≤ p.2.1 ∧ p.2.1 ≤ b) ∧ (0 ≤ p.2.2 ∧ p.2.2 ≤ c) := by
  rw [b3BranchingBox_def, Finset.mem_product, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc,
    Finset.mem_Icc]

/-- The $B_3 \downarrow D_3$ fundamental-weight branching map
$(t, r, s) \mapsto (a + b - t - r, r + s, r + c - s)$ on
$\mathbb{Z} \times \mathbb{Z} \times \mathbb{Z}$. -/
@[expose]
def b3ToD3BranchingWeight (a b c : ℤ) (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (a + b - p.1 - p.2.1, p.2.1 + p.2.2, p.2.1 + c - p.2.2)

/-- Definitional equality for
`PaperLib.RepresentationTheory.ClassicalGroups.b3ToD3BranchingWeight`. -/
lemma b3ToD3BranchingWeight_def (a b c : ℤ) (p : ℤ × ℤ × ℤ) :
    b3ToD3BranchingWeight a b c p = (a + b - p.1 - p.2.1, p.2.1 + p.2.2, p.2.1 + c - p.2.2) :=
  rfl

/-- First component of `PaperLib.RepresentationTheory.ClassicalGroups.b3ToD3BranchingWeight`. -/
@[simp, grind =]
lemma b3ToD3BranchingWeight_fst (a b c : ℤ) (p : ℤ × ℤ × ℤ) :
    (b3ToD3BranchingWeight a b c p).1 = a + b - p.1 - p.2.1 :=
  rfl

/-- Second component of `PaperLib.RepresentationTheory.ClassicalGroups.b3ToD3BranchingWeight`. -/
@[simp, grind =]
lemma b3ToD3BranchingWeight_snd_fst (a b c : ℤ) (p : ℤ × ℤ × ℤ) :
    (b3ToD3BranchingWeight a b c p).2.1 = p.2.1 + p.2.2 :=
  rfl

/-- Third component of `PaperLib.RepresentationTheory.ClassicalGroups.b3ToD3BranchingWeight`. -/
@[simp, grind =]
lemma b3ToD3BranchingWeight_snd_snd (a b c : ℤ) (p : ℤ × ℤ × ℤ) :
    (b3ToD3BranchingWeight a b c p).2.2 = p.2.1 + c - p.2.2 :=
  rfl

/-- Triple-valued $D_3$ fundamental-weight coordinate map
$g \mapsto (g_0 - g_1, g_1 - g_2, g_1 + g_2)$ on $\mathrm{Fin}\,3 \to \mathbb{Z}$. -/
@[expose]
def d3FundamentalCoords (g : Fin 3 → ℤ) : ℤ × ℤ × ℤ :=
  (g 0 - g 1, g 1 - g 2, g 1 + g 2)

/-- Definitional equality for
`PaperLib.RepresentationTheory.ClassicalGroups.d3FundamentalCoords`. -/
lemma d3FundamentalCoords_def (g : Fin 3 → ℤ) :
    d3FundamentalCoords g = (g 0 - g 1, g 1 - g 2, g 1 + g 2) :=
  rfl

/-- First component of `PaperLib.RepresentationTheory.ClassicalGroups.d3FundamentalCoords`. -/
@[simp, grind =]
lemma d3FundamentalCoords_fst (g : Fin 3 → ℤ) :
    (d3FundamentalCoords g).1 = g 0 - g 1 :=
  rfl

/-- Second component of `PaperLib.RepresentationTheory.ClassicalGroups.d3FundamentalCoords`. -/
@[simp, grind =]
lemma d3FundamentalCoords_snd_fst (g : Fin 3 → ℤ) :
    (d3FundamentalCoords g).2.1 = g 1 - g 2 :=
  rfl

/-- Third component of `PaperLib.RepresentationTheory.ClassicalGroups.d3FundamentalCoords`. -/
@[simp, grind =]
lemma d3FundamentalCoords_snd_snd (g : Fin 3 → ℤ) :
    (d3FundamentalCoords g).2.2 = g 1 + g 2 :=
  rfl

/-- Compatibility of `PaperLib.RepresentationTheory.ClassicalGroups.d3FundamentalCoords` with
`PaperLib.RepresentationTheory.ClassicalGroups.typeDFundamentalCoords` at rank $r = 1$. -/
theorem d3FundamentalCoords_eq_typeDFundamentalCoords (g : Fin 3 → ℤ) :
    d3FundamentalCoords g =
      (typeDFundamentalCoords g 0, typeDFundamentalCoords g 1, typeDFundamentalCoords g 2) := by
  have h0c : (0 : Fin 3) = (0 : Fin 2).castSucc := rfl
  have h1c : (1 : Fin 3) = (1 : Fin 2).castSucc := rfl
  have h2l : (2 : Fin 3) = Fin.last 2 := rfl
  rw [d3FundamentalCoords_def, h0c, typeDFundamentalCoords_castSucc, h1c,
    typeDFundamentalCoords_castSucc, h2l, typeDFundamentalCoords_last]
  rfl

/-- Every point in `PaperLib.RepresentationTheory.ClassicalGroups.b2BranchingBox k l` maps under
`PaperLib.RepresentationTheory.ClassicalGroups.b2ToD2BranchingWeight l` into the dominant chamber
$\mathbb{N}^2 \subseteq \mathbb{Z}^2$ regardless of the parity of $l$. -/
theorem b2ToD2BranchingWeight_nonneg_of_mem {k l : ℕ} {p : ℤ × ℤ} (hp : p ∈ b2BranchingBox k l) :
    0 ≤ (b2ToD2BranchingWeight l p).1 ∧ 0 ≤ (b2ToD2BranchingWeight l p).2 := by
  rw [mem_b2BranchingBox_iff] at hp
  rw [b2ToD2BranchingWeight_fst, b2ToD2BranchingWeight_snd]
  omega

/-- Every point in `PaperLib.RepresentationTheory.ClassicalGroups.b3BranchingBox a b c` maps under
`PaperLib.RepresentationTheory.ClassicalGroups.b3ToD3BranchingWeight a b c` into the dominant
chamber $\mathbb{N}^3 \subseteq \mathbb{Z}^3$ regardless of the parity of $c$. -/
theorem b3ToD3BranchingWeight_nonneg_of_mem {a b c : ℕ} {p : ℤ × ℤ × ℤ}
    (hp : p ∈ b3BranchingBox a b c) :
    0 ≤ (b3ToD3BranchingWeight a b c p).1 ∧
      0 ≤ (b3ToD3BranchingWeight a b c p).2.1 ∧
        0 ≤ (b3ToD3BranchingWeight a b c p).2.2 := by
  rw [mem_b3BranchingBox_iff] at hp
  rw [b3ToD3BranchingWeight_fst, b3ToD3BranchingWeight_snd_fst, b3ToD3BranchingWeight_snd_snd]
  omega

end LowRankBranchingBoxes

section LowRankBranchingBijections

/-- The $B_2 \downarrow D_2$ fundamental-weight branching map
`PaperLib.RepresentationTheory.ClassicalGroups.b2ToD2BranchingWeight l` is injective on
$\mathbb{Z} \times \mathbb{Z}$. -/
theorem b2ToD2BranchingWeight_injective (l : ℤ) :
    Function.Injective (b2ToD2BranchingWeight l) := by
  intro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ h
  rw [b2ToD2BranchingWeight_def, b2ToD2BranchingWeight_def, Prod.mk.injEq] at h
  ext <;> omega

/-- The $B_2 \downarrow D_2$ parameter box
`PaperLib.RepresentationTheory.ClassicalGroups.b2BranchingBox k l` has cardinality
$(k + 1)(l + 1)$. -/
theorem card_b2BranchingBox (k l : ℕ) :
    (b2BranchingBox k l).card = (k + 1) * (l + 1) := by
  rw [b2BranchingBox_def, Finset.card_product, Int.card_Icc, Int.card_Icc]
  have hk : ((k : ℤ) + 1 - 0).toNat = k + 1 := by omega
  have hl : ((l : ℤ) + 1 - 0).toNat = l + 1 := by omega
  rw [hk, hl]

/-- The image of `PaperLib.RepresentationTheory.ClassicalGroups.b2BranchingBox k l` under
`PaperLib.RepresentationTheory.ClassicalGroups.b2ToD2BranchingWeight l` has cardinality
$(k + 1)(l + 1)$. -/
theorem card_image_b2BranchingBox (k l : ℕ) :
    ((b2BranchingBox k l).image (b2ToD2BranchingWeight l)).card = (k + 1) * (l + 1) := by
  rw [Finset.card_image_of_injective _ (b2ToD2BranchingWeight_injective l), card_b2BranchingBox]

/-- Under the orthogonal substitution $g = (l_0 + r, l_0 - s)$ at $l = 2 l_0$,
`PaperLib.RepresentationTheory.ClassicalGroups.d2FundamentalCoords` agrees with
`PaperLib.RepresentationTheory.ClassicalGroups.b2ToD2BranchingWeight (2 * l₀)`. -/
theorem d2FundamentalCoords_eq_b2ToD2BranchingWeight (l₀ r s : ℤ) :
    d2FundamentalCoords ![l₀ + r, l₀ - s] = b2ToD2BranchingWeight (2 * l₀) (r, s) := by
  rw [d2FundamentalCoords_def, b2ToD2BranchingWeight_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.injEq]
  omega

/-- A parameter pair $(r, s) \in \mathbb{Z}^2$ lies in
`PaperLib.RepresentationTheory.ClassicalGroups.b2BranchingBox k (2 * l₀)` if and only if
$g = (l_0 + r, l_0 - s)$ interlaces $f = (k + l_0, l_0)$ along $B_2 \downarrow D_2$. -/
theorem mem_b2BranchingBox_iff_interlacesTypeBD (k l₀ : ℕ) (r s : ℤ) :
    (r, s) ∈ b2BranchingBox k (2 * l₀) ↔
      InterlacesTypeBD ![(k : ℤ) + l₀, (l₀ : ℤ)] ![(l₀ : ℤ) + r, (l₀ : ℤ) - s] := by
  rw [mem_b2BranchingBox_iff, interlacesTypeBD_iff, Fin.forall_fin_one]
  have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
  rw [hlast]
  simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Nat.cast_mul, Nat.cast_ofNat]
  omega

/-- On the even parity sublattice $l = 2 l_0$, the image of
`LieAlgebra.typeBDInterlacingFinset (k + l₀, l₀)` under
`PaperLib.RepresentationTheory.ClassicalGroups.d2FundamentalCoords` equals the image of
`PaperLib.RepresentationTheory.ClassicalGroups.b2BranchingBox k (2 * l₀)` under
`PaperLib.RepresentationTheory.ClassicalGroups.b2ToD2BranchingWeight (2 * l₀)`. -/
theorem image_d2FundamentalCoords_typeBDInterlacingFinset (k l₀ : ℕ) :
    (typeBDInterlacingFinset ![(k : ℤ) + l₀, (l₀ : ℤ)]).image d2FundamentalCoords =
      (b2BranchingBox k (2 * l₀)).image (b2ToD2BranchingWeight (2 * l₀)) := by
  ext w
  simp only [Finset.mem_image, mem_typeBDInterlacingFinset_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨(g 0 - l₀, (l₀ : ℤ) - g 1), ?_, ?_⟩
    · rw [mem_b2BranchingBox_iff_interlacesTypeBD]
      have hgeq : ![(l₀ : ℤ) + (g 0 - l₀), (l₀ : ℤ) - ((l₀ : ℤ) - g 1)] = g := by
        ext i
        fin_cases i <;> simp
      rw [hgeq]
      exact hg
    · rw [b2ToD2BranchingWeight_def, d2FundamentalCoords_def]
      simp only [Prod.mk.injEq]
      omega
  · rintro ⟨⟨r, s⟩, hmem, rfl⟩
    exact ⟨![(l₀ : ℤ) + r, (l₀ : ℤ) - s],
      (mem_b2BranchingBox_iff_interlacesTypeBD k l₀ r s).mp hmem,
      d2FundamentalCoords_eq_b2ToD2BranchingWeight l₀ r s⟩

/-- The $B_3 \downarrow D_3$ fundamental-weight branching map
`PaperLib.RepresentationTheory.ClassicalGroups.b3ToD3BranchingWeight a b c` is injective on
$\mathbb{Z} \times \mathbb{Z} \times \mathbb{Z}$. -/
theorem b3ToD3BranchingWeight_injective (a b c : ℤ) :
    Function.Injective (b3ToD3BranchingWeight a b c) := by
  intro ⟨t₁, r₁, s₁⟩ ⟨t₂, r₂, s₂⟩ h
  rw [b3ToD3BranchingWeight_def, b3ToD3BranchingWeight_def] at h
  simp only [Prod.mk.injEq] at h
  ext <;> dsimp <;> omega

/-- The $B_3 \downarrow D_3$ parameter box
`PaperLib.RepresentationTheory.ClassicalGroups.b3BranchingBox a b c` has cardinality
$(a + 1)(b + 1)(c + 1)$. -/
theorem card_b3BranchingBox (a b c : ℕ) :
    (b3BranchingBox a b c).card = (a + 1) * (b + 1) * (c + 1) := by
  rw [b3BranchingBox_def, Finset.card_product, Finset.card_product, Int.card_Icc, Int.card_Icc,
    Int.card_Icc]
  have ha : ((a : ℤ) + 1 - 0).toNat = a + 1 := by omega
  have hb : ((b : ℤ) + 1 - 0).toNat = b + 1 := by omega
  have hc : ((c : ℤ) + 1 - 0).toNat = c + 1 := by omega
  rw [ha, hb, hc, mul_assoc]

/-- The image of `PaperLib.RepresentationTheory.ClassicalGroups.b3BranchingBox a b c` under
`PaperLib.RepresentationTheory.ClassicalGroups.b3ToD3BranchingWeight a b c` has cardinality
$(a + 1)(b + 1)(c + 1)$. -/
theorem card_image_b3BranchingBox (a b c : ℕ) :
    ((b3BranchingBox a b c).image (b3ToD3BranchingWeight a b c)).card =
      (a + 1) * (b + 1) * (c + 1) := by
  rw [Finset.card_image_of_injective _ (b3ToD3BranchingWeight_injective a b c), card_b3BranchingBox]

/-- Under the orthogonal substitution $g = (a + b + c_0 - t, c_0 + r, c_0 - s)$ at $c = 2 c_0$,
`PaperLib.RepresentationTheory.ClassicalGroups.d3FundamentalCoords` agrees with
`PaperLib.RepresentationTheory.ClassicalGroups.b3ToD3BranchingWeight a b (2 * c₀)`. -/
theorem d3FundamentalCoords_eq_b3ToD3BranchingWeight (a b c₀ t r s : ℤ) :
    d3FundamentalCoords ![a + b + c₀ - t, c₀ + r, c₀ - s] =
      b3ToD3BranchingWeight a b (2 * c₀) (t, r, s) := by
  rw [d3FundamentalCoords_def, b3ToD3BranchingWeight_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Prod.mk.injEq]
  omega

/-- A parameter triple $(t, r, s) \in \mathbb{Z}^3$ lies in
`PaperLib.RepresentationTheory.ClassicalGroups.b3BranchingBox a b (2 * c₀)` if and only if
$g = (a + b + c_0 - t, c_0 + r, c_0 - s)$ interlaces $f = (a + b + c_0, b + c_0, c_0)$ along
$B_3 \downarrow D_3$. -/
theorem mem_b3BranchingBox_iff_interlacesTypeBD (a b c₀ : ℕ) (t r s : ℤ) :
    (t, r, s) ∈ b3BranchingBox a b (2 * c₀) ↔
      InterlacesTypeBD ![(a : ℤ) + b + c₀, (b : ℤ) + c₀, (c₀ : ℤ)]
        ![(a : ℤ) + b + c₀ - t, (c₀ : ℤ) + r, (c₀ : ℤ) - s] := by
  rw [mem_b3BranchingBox_iff, interlacesTypeBD_iff, Fin.forall_fin_two]
  have hlast : (Fin.last 2 : Fin 3) = 2 := rfl
  rw [hlast]
  simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.succ_one_eq_two, Fin.castSucc_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Nat.cast_mul, Nat.cast_ofNat]
  omega

/-- On the even parity sublattice $c = 2 c_0$, the image of
`LieAlgebra.typeBDInterlacingFinset (a + b + c₀, b + c₀, c₀)` under
`PaperLib.RepresentationTheory.ClassicalGroups.d3FundamentalCoords` equals the image of
`PaperLib.RepresentationTheory.ClassicalGroups.b3BranchingBox a b (2 * c₀)` under
`PaperLib.RepresentationTheory.ClassicalGroups.b3ToD3BranchingWeight a b (2 * c₀)`. -/
theorem image_d3FundamentalCoords_typeBDInterlacingFinset (a b c₀ : ℕ) :
    (typeBDInterlacingFinset ![(a : ℤ) + b + c₀, (b : ℤ) + c₀, (c₀ : ℤ)]).image
        d3FundamentalCoords =
      (b3BranchingBox a b (2 * c₀)).image (b3ToD3BranchingWeight a b (2 * c₀)) := by
  ext w
  simp only [Finset.mem_image, mem_typeBDInterlacingFinset_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨((a : ℤ) + b + c₀ - g 0, (g 1 - c₀, (c₀ : ℤ) - g 2)), ?_, ?_⟩
    · rw [mem_b3BranchingBox_iff_interlacesTypeBD]
      have hgeq :
          ![(a : ℤ) + b + c₀ - ((a : ℤ) + b + c₀ - g 0),
            (c₀ : ℤ) + (g 1 - c₀), (c₀ : ℤ) - ((c₀ : ℤ) - g 2)] = g := by
        ext i
        fin_cases i <;> simp
      rw [hgeq]
      exact hg
    · rw [b3ToD3BranchingWeight_def, d3FundamentalCoords_def]
      simp only [Prod.mk.injEq]
      omega
  · rintro ⟨⟨t, r, s⟩, hmem, rfl⟩
    exact ⟨![(a : ℤ) + b + c₀ - t, (c₀ : ℤ) + r, (c₀ : ℤ) - s],
      (mem_b3BranchingBox_iff_interlacesTypeBD a b c₀ t r s).mp hmem,
      d3FundamentalCoords_eq_b3ToD3BranchingWeight a b c₀ t r s⟩

end LowRankBranchingBijections

section SeparationWitnesses

/-- Explicit $B_2$ evaluation: $(2, 1)$ is Type $B_2$ dominant and maps under
`PaperLib.RepresentationTheory.ClassicalGroups.typeBFundamentalCoords` to $(1, 2)$. -/
theorem typeBFundamentalCoords_two_one_eq :
    IsTypeBDominant ![2, 1] ∧ typeBFundamentalCoords ![2, 1] = ![1, 2] := by
  refine ⟨by rw [isTypeBDominant_iff]; decide, ?_⟩
  ext i
  fin_cases i
  · exact typeBFundamentalCoords_castSucc ![2, 1] 0
  · exact typeBFundamentalCoords_last ![2, 1]

/-- Non-vacuity witness for the range of
`PaperLib.RepresentationTheory.ClassicalGroups.typeBFundamentalCoords` in rank $2$ ($B_2$):
$w = (1, 2) = \omega_{B_2}(2, 1)$ lies in the range. -/
theorem exists_mem_range_typeBFundamentalCoords :
    ∃ w : Fin 2 → ℤ, w ∈ Set.range (@typeBFundamentalCoords 1) :=
  ⟨![1, 2], ![2, 1], typeBFundamentalCoords_two_one_eq.2⟩

/-- Separation witness for the range of
`PaperLib.RepresentationTheory.ClassicalGroups.typeBFundamentalCoords` in rank $2$ ($B_2$): the
dominant spinor weight $w' = (0, 1)$ has nonnegative coordinates yet does not lie in the range of
$\omega_{B_2}$. -/
theorem exists_not_mem_range_typeBFundamentalCoords :
    ∃ w : Fin 2 → ℤ, (∀ i, 0 ≤ w i) ∧ w ∉ Set.range (@typeBFundamentalCoords 1) :=
  ⟨![0, 1], by decide, by rw [mem_range_typeBFundamentalCoords_iff]; decide⟩

/-- Explicit $D_3$ evaluation: $g_0 = (3, 2, 1)$ is Type $D_3$ dominant with
$\omega_{D_3}(g_0) = (1, 1, 3)$, and its chirality flip $\tau(g_0) = (3, 2, -1)$ satisfies
$\omega_{D_3}(\tau(g_0)) = (1, 3, 1)$, swapping the two fork coordinates. -/
theorem typeDFundamentalCoords_three_two_one_eq :
    IsTypeDDominant ![3, 2, 1] ∧
      typeDFundamentalCoords ![3, 2, 1] = ![1, 1, 3] ∧
      chiralityFlip ![3, 2, 1] = ![3, 2, -1] ∧
      typeDFundamentalCoords (chiralityFlip ![3, 2, 1]) = ![1, 3, 1] := by
  have hg : typeDFundamentalCoords ![3, 2, 1] = ![1, 1, 3] := by
    ext i
    fin_cases i
    · exact typeDFundamentalCoords_castSucc ![3, 2, 1] 0
    · exact typeDFundamentalCoords_castSucc ![3, 2, 1] 1
    · exact typeDFundamentalCoords_last ![3, 2, 1]
  have htau : chiralityFlip ![3, 2, 1] = ![3, 2, -1] := by
    ext i
    fin_cases i
    · exact chiralityFlip_castSucc ![3, 2, 1] 0
    · exact chiralityFlip_castSucc ![3, 2, 1] 1
    · exact chiralityFlip_last ![3, 2, 1]
  have htau_coords : typeDFundamentalCoords (chiralityFlip ![3, 2, 1]) = ![1, 3, 1] := by
    ext i
    fin_cases i
    · exact (typeDFundamentalCoords_chiralityFlip_of_lt ![3, 2, 1] 0).trans (congrFun hg 0)
    · exact (typeDFundamentalCoords_chiralityFlip_penultimate ![3, 2, 1]).trans (congrFun hg 2)
    · exact (typeDFundamentalCoords_chiralityFlip_last ![3, 2, 1]).trans (congrFun hg 1)
  exact ⟨by rw [isTypeDDominant_iff]; decide, hg, htau, htau_coords⟩

/-- Non-vacuity witness for the range of
`PaperLib.RepresentationTheory.ClassicalGroups.typeDFundamentalCoords` in rank $3$ ($D_3$):
$u = (1, 1, 3) = \omega_{D_3}(3, 2, 1)$ lies in the range. -/
theorem exists_mem_range_typeDFundamentalCoords :
    ∃ u : Fin 3 → ℤ, u ∈ Set.range (@typeDFundamentalCoords 1) :=
  ⟨![1, 1, 3], ![3, 2, 1], typeDFundamentalCoords_three_two_one_eq.2.1⟩

/-- Separation witness for the range of
`PaperLib.RepresentationTheory.ClassicalGroups.typeDFundamentalCoords` in rank $3$ ($D_3$): the
dominant half-spinor weight $u' = (0, 0, 1)$ has nonnegative coordinates yet does not lie in the
range of $\omega_{D_3}$. -/
theorem exists_not_mem_range_typeDFundamentalCoords :
    ∃ u : Fin 3 → ℤ, (∀ i, 0 ≤ u i) ∧ u ∉ Set.range (@typeDFundamentalCoords 1) :=
  ⟨![0, 0, 1], by decide, by rw [mem_range_typeDFundamentalCoords_iff]; decide⟩

/-- Concrete evaluation of the $B_2 \downarrow D_2$ branching bijection at $(k, l_0) = (1, 1)$
($f = (2, 1)$): `PaperLib.RepresentationTheory.ClassicalGroups.b2BranchingBox 1 2` has cardinality
$6$ and maps onto $\{(0, 2), (1, 1), (2, 0), (1, 3), (2, 2), (3, 1)\} =
\omega_{D_2}^{\mathrm{pair}}(\mathcal{P}_{B \downarrow D}(2, 1))$. -/
theorem image_b2BranchingBox_one_two_eq :
    (b2BranchingBox 1 2).card = 6 ∧
      (b2BranchingBox 1 2).image (b2ToD2BranchingWeight 2) =
        {(0, 2), (1, 1), (2, 0), (1, 3), (2, 2), (3, 1)} ∧
      (typeBDInterlacingFinset ![2, 1]).image d2FundamentalCoords =
        {(0, 2), (1, 1), (2, 0), (1, 3), (2, 2), (3, 1)} := by
  have hcard : (b2BranchingBox 1 2).card = 6 := card_b2BranchingBox 1 2
  have himg :
      (b2BranchingBox 1 2).image (b2ToD2BranchingWeight 2) =
        {(0, 2), (1, 1), (2, 0), (1, 3), (2, 2), (3, 1)} := by
    rw [b2BranchingBox_def]
    decide
  refine ⟨hcard, himg, ?_⟩
  have hbd := image_d2FundamentalCoords_typeBDInterlacingFinset 1 1
  simpa only [Nat.cast_one, Int.reduceAdd, mul_one] using hbd.trans himg

end SeparationWitnesses

end PaperLib.RepresentationTheory.ClassicalGroups
