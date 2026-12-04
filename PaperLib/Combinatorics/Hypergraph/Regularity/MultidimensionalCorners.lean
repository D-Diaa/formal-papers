/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Additive.Corner.Defs

import PaperLib.Combinatorics.HypergraphRegularity.SimplexRemoval
import Mathlib.Tactic.Positivity

/-!
# Multidimensional Corners, Solymosi's Theorem, and Szemerédi Recovery

This module develops the theory of multidimensional axis-aligned corners in additive spaces and
finite abelian groups under standard Lean axioms, deriving Solymosi's multidimensional corners
theorem from the partite `(d + 1)`-simplex removal lemma
(`HypergraphRegularity.Loeb.simplex_removal`) and recovering the two-dimensional corners theorem,
box-restricted integer and natural-number multidimensional corners theorems, and Szemerédi's
`k`-term arithmetic progression theorem:

1. **Multidimensional corners API (`PaperLib.Set`)**:
   `PaperLib.Set.IsMultidimCorner`, `PaperLib.Set.IsMultidimCornerFree`, semantic projection and
   boundary lemmas, monotonicity, empty/subsingleton/singleton corner-freeness (`[NeZero d]`), a
   `d = 0` sharpness theorem, and the two-dimensional `AddCommGroup` equivalence with Mathlib's
   `IsCornerFree`.
2. **Solymosi's theorem in finite abelian groups (`PaperLib.Finset`)**:
   `PaperLib.Finset.solymosi_corners_addCommGroup`, proved uniformly for `1 ≤ d` via the
   `d`-dependent simplex family on `Fin (d + 1) → G`.
3. **Recovery of two-dimensional corners (`PaperLib.Finset`)**:
   `PaperLib.Finset.corners_theorem_two_of_multidimCorners`, bridging
   `PaperLib.Set.IsMultidimCornerFree` at `d = 2` to Mathlib's `IsCornerFree` on `G × G`.
4. **Integer and natural-number box corners and Szemerédi's theorem (`PaperLib.Finset`,
   `PaperLib.Nat`)**:
   `PaperLib.Finset.solymosi_corners_int` via embedding `[0, N) ^ d` into
   `(ZMod (2 * N + 1)) ^ d`, `PaperLib.Finset.solymosi_corners_nat` via a difference-lift to
   `[0, 2 * N) ^ (2 * d)`, and `PaperLib.Nat.szemeredi_arithProg_of_multidimCorners` via
   linear-form averaging.

## Main definitions

* `PaperLib.Set.IsMultidimCorner`, `PaperLib.Set.IsMultidimCornerFree`: multidimensional
  axis-aligned corners and corner-freeness in `Fin d → G`.

## Main results

* `PaperLib.Set.isMultidimCorner_iff`, `PaperLib.Set.IsMultidimCorner.mem`,
  `PaperLib.Set.IsMultidimCorner.update_mem`, `PaperLib.Set.not_isMultidimCorner_empty`,
  `PaperLib.Set.isMultidimCorner_zero_step_iff`, `PaperLib.Set.isMultidimCorner_zero_dim_iff`,
  `PaperLib.Set.isMultidimCornerFree_iff`, `PaperLib.Set.IsMultidimCornerFree.eq_zero`,
  `PaperLib.Set.IsMultidimCorner.mono`, `PaperLib.Set.IsMultidimCornerFree.mono`,
  `PaperLib.Set.IsMultidimCornerFree.empty`, `PaperLib.Set.IsMultidimCornerFree.subsingleton`,
  `PaperLib.Set.IsMultidimCornerFree.singleton`, `PaperLib.Set.not_isMultidimCornerFree_univ`,
  `PaperLib.Set.not_isMultidimCornerFree_of_zero_dim`,
  `PaperLib.Set.isMultidimCornerFree_preimage_finTwo_iff`: structural API, `d = 0` sharpness,
  and 2D corner-freeness bridge under standard Lean axioms.
* `PaperLib.Finset.solymosi_corners_addCommGroup`: Solymosi's multidimensional corners theorem in
  finite abelian groups under standard Lean axioms.
* `PaperLib.Finset.corners_theorem_two_of_multidimCorners`: uniform two-dimensional corners theorem
  on `G × G` under standard Lean axioms.
* `PaperLib.Finset.solymosi_corners_int`, `PaperLib.Finset.solymosi_corners_nat`: multidimensional
  corners in integer and natural-number boxes under standard Lean axioms.
* `PaperLib.Nat.szemeredi_arithProg_of_multidimCorners`: Szemerédi's `k`-term arithmetic
  progression theorem derived from `PaperLib.Finset.solymosi_corners_nat` under standard Lean
  axioms.

## References

* J. Solymosi, *A note on a question of Erdős and Graham*, Combin. Probab. Comput. **13** (2004),
  no. 2, 263–267.
* M. Ajtai and E. Szemerédi, *Sets of lattice points that form no squares*, Studia Sci. Math.
  Hungar. **9** (1974), 9–11.
* E. Szemerédi, *On sets of integers containing no `k` elements in arithmetic progression*, Acta
  Arith. **27** (1975), 199–245.
* [T. Tao and V. H. Vu, *Additive Combinatorics*][tao-vu], Cambridge Studies in Advanced Mathematics
  **105**, Cambridge University Press, 2006, ISBN 0-521-85386-9, Zbl 1127.11002.

## Tags

multidimensional corners, Solymosi theorem, simplex removal, Szemerédi theorem,
additive combinatorics
-/

public section

namespace PaperLib

/-! ### Multidimensional corners API -/

namespace Set

open _root_.Set (mem_singleton_iff mem_univ notMem_empty)

/-- A **multidimensional corner** in `A ⊆ (Fin d → G)` with base point `x : Fin d → G` and step
`h : G`: both `x` and every axis-aligned translate `Function.update x i (x i + h)` belong to `A`.
-/
def IsMultidimCorner {d : ℕ} {G : Type*} [Add G]
    (A : Set (Fin d → G)) (x : Fin d → G) (h : G) : Prop :=
  x ∈ A ∧ ∀ i : Fin d, Function.update x i (x i + h) ∈ A

/-- Characterization of `PaperLib.Set.IsMultidimCorner`. -/
@[grind =] lemma isMultidimCorner_iff {d : ℕ} {G : Type*} [Add G]
    {A : Set (Fin d → G)} {x : Fin d → G} {h : G} :
    IsMultidimCorner A x h ↔ x ∈ A ∧ ∀ i : Fin d, Function.update x i (x i + h) ∈ A :=
  Iff.rfl

/-- The base point of a multidimensional corner in `A` belongs to `A`. -/
lemma IsMultidimCorner.mem {d : ℕ} {G : Type*} [Add G] {A : Set (Fin d → G)}
    {x : Fin d → G} {h : G} (hc : IsMultidimCorner A x h) : x ∈ A :=
  hc.1

/-- Every axis-aligned step `Function.update x i (x i + h)` of a multidimensional corner in `A`
belongs to `A`. -/
lemma IsMultidimCorner.update_mem {d : ℕ} {G : Type*} [Add G] {A : Set (Fin d → G)}
    {x : Fin d → G} {h : G} (hc : IsMultidimCorner A x h) (i : Fin d) :
    Function.update x i (x i + h) ∈ A :=
  hc.2 i

/-- The empty set contains no multidimensional corner. -/
@[simp] theorem not_isMultidimCorner_empty {d : ℕ} {G : Type*} [Add G]
    (x : Fin d → G) (h : G) :
    ¬ IsMultidimCorner (∅ : Set (Fin d → G)) x h :=
  fun hc ↦ notMem_empty x hc.mem

/-- A pair `(x, 0)` is a multidimensional corner in `A` if and only if `x ∈ A`. -/
@[simp] theorem isMultidimCorner_zero_step_iff {d : ℕ} {G : Type*} [AddZeroClass G]
    {A : Set (Fin d → G)} {x : Fin d → G} :
    IsMultidimCorner A x 0 ↔ x ∈ A := by
  refine ⟨fun hc ↦ hc.mem, fun hx ↦ isMultidimCorner_iff.mpr ⟨hx, fun i ↦ ?_⟩⟩
  simpa only [add_zero, Function.update_eq_self] using hx

/-- In dimension `d = 0`, every pair `(x, h)` with `x ∈ A` is a multidimensional corner. -/
@[simp] theorem isMultidimCorner_zero_dim_iff {G : Type*} [Add G]
    {A : Set (Fin 0 → G)} {x : Fin 0 → G} {h : G} :
    IsMultidimCorner A x h ↔ x ∈ A :=
  ⟨fun hc ↦ hc.mem, fun hx ↦ isMultidimCorner_iff.mpr ⟨hx, fun i ↦ i.elim0⟩⟩

/-- A set `A ⊆ (Fin d → G)` is **multidimensional corner-free** if every multidimensional corner
`(x, h)` in `A` is trivial (`h = 0`). -/
def IsMultidimCornerFree {d : ℕ} {G : Type*} [Add G] [Zero G]
    (A : Set (Fin d → G)) : Prop :=
  ∀ ⦃x : Fin d → G⦄ ⦃h : G⦄, IsMultidimCorner A x h → h = 0

/-- Characterization of `PaperLib.Set.IsMultidimCornerFree`. -/
@[grind =] lemma isMultidimCornerFree_iff {d : ℕ} {G : Type*} [Add G] [Zero G]
    {A : Set (Fin d → G)} :
    IsMultidimCornerFree A ↔
      ∀ ⦃x : Fin d → G⦄ ⦃h : G⦄, IsMultidimCorner A x h → h = 0 :=
  Iff.rfl

/-- Any multidimensional corner in a multidimensional corner-free set has step `h = 0`. -/
lemma IsMultidimCornerFree.eq_zero {d : ℕ} {G : Type*} [Add G] [Zero G]
    {A : Set (Fin d → G)} (hA : IsMultidimCornerFree A) {x : Fin d → G} {h : G}
    (hc : IsMultidimCorner A x h) : h = 0 :=
  hA hc

/-- Multidimensional corners are preserved upward under set inclusion. -/
theorem IsMultidimCorner.mono {d : ℕ} {G : Type*} [Add G] {A B : Set (Fin d → G)}
    (hAB : A ⊆ B) {x : Fin d → G} {h : G} (hc : IsMultidimCorner A x h) :
    IsMultidimCorner B x h :=
  isMultidimCorner_iff.mpr ⟨hAB hc.mem, fun i ↦ hAB (hc.update_mem i)⟩

/-- Multidimensional corner-freeness passes downward under set inclusion. -/
theorem IsMultidimCornerFree.mono {d : ℕ} {G : Type*} [Add G] [Zero G] {A B : Set (Fin d → G)}
    (hAB : A ⊆ B) (hB : IsMultidimCornerFree B) : IsMultidimCornerFree A :=
  fun _ _ hc ↦ hB.eq_zero (hc.mono hAB)

/-- The empty set is multidimensional corner-free in every dimension. -/
@[simp] theorem IsMultidimCornerFree.empty (d : ℕ) (G : Type*) [Add G] [Zero G] :
    IsMultidimCornerFree (∅ : Set (Fin d → G)) :=
  fun _ _ hc ↦ absurd hc.mem (notMem_empty _)

/-- Every subsingleton set in positive dimension `d ≥ 1` (`[NeZero d]`) over a left-cancellative
additive unital magma is multidimensional corner-free. -/
theorem IsMultidimCornerFree.subsingleton {d : ℕ} {G : Type*} [AddZeroClass G]
    [IsLeftCancelAdd G] [NeZero d] {A : Set (Fin d → G)} (hA : A.Subsingleton) :
    IsMultidimCornerFree A := by
  intro y h hy
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  have heq : Function.update y i₀ (y i₀ + h) = y := hA (hy.update_mem i₀) hy.mem
  have hcoord : y i₀ + h = y i₀ + 0 := by
    have h0 := congrFun heq i₀
    rw [Function.update_self] at h0
    simpa only [add_zero] using h0
  exact add_left_cancel hcoord

/-- Every singleton set in positive dimension `d ≥ 1` (`[NeZero d]`) over a left-cancellative
additive monoid is multidimensional corner-free. -/
@[simp] theorem IsMultidimCornerFree.singleton {d : ℕ} {G : Type*} [AddZeroClass G]
    [IsLeftCancelAdd G] [NeZero d] (x : Fin d → G) :
    IsMultidimCornerFree ({x} : Set (Fin d → G)) :=
  IsMultidimCornerFree.subsingleton _root_.Set.subsingleton_singleton

/-- Over a nontrivial additive space with zero, `Set.univ` is never multidimensional corner-free.
-/
theorem not_isMultidimCornerFree_univ (d : ℕ) (G : Type*) [Add G] [Zero G] [Nontrivial G] :
    ¬ IsMultidimCornerFree (_root_.Set.univ : Set (Fin d → G)) := by
  intro huniv
  obtain ⟨h, hh⟩ := exists_ne (0 : G)
  exact hh (huniv.eq_zero (isMultidimCorner_iff.mpr
    ⟨mem_univ (fun _ ↦ (0 : G)), fun _ ↦ mem_univ _⟩))

/-- In dimension `d = 0`, no nonempty set over a nontrivial additive space with zero is
multidimensional corner-free, witnessing that `[NeZero d]` in
`PaperLib.Set.IsMultidimCornerFree.singleton` cannot be omitted. -/
theorem not_isMultidimCornerFree_of_zero_dim {G : Type*} [Add G] [Zero G] [Nontrivial G]
    {A : Set (Fin 0 → G)} (hA : A.Nonempty) :
    ¬ IsMultidimCornerFree A := by
  intro hfree
  obtain ⟨x, hx⟩ := hA
  obtain ⟨h, hh⟩ := exists_ne (0 : G)
  exact hh (hfree.eq_zero (isMultidimCorner_zero_dim_iff.mpr hx))

/-- Over an abelian group `G`, a set `A ⊆ G × G` is corner-free in the sense of Mathlib's
`IsCornerFree` if and only if its preimage under `fun v : Fin 2 → G ↦ (v 0, v 1)` is
`2`-dimensional corner-free. -/
theorem isMultidimCornerFree_preimage_finTwo_iff {G : Type*} [AddCommGroup G]
    {A : Set (G × G)} :
    IsMultidimCornerFree ((fun v : Fin 2 → G ↦ (v 0, v 1)) ⁻¹' A) ↔ IsCornerFree A := by
  constructor
  · intro hB x₁ y₁ x₂ y₂ hc
    let x : Fin 2 → G := ![x₁, y₁]
    let h : G := x₂ - x₁
    have hy₂ : y₁ + h = y₂ := by
      calc y₁ + (x₂ - x₁) = (x₂ + y₁) - x₁ := by abel
        _ = (x₁ + y₂) - x₁ := by rw [hc.add_eq_add]
        _ = y₂ := by abel
    have hcorner : IsMultidimCorner ((fun v : Fin 2 → G ↦ (v 0, v 1)) ⁻¹' A) x h := by
      refine isMultidimCorner_iff.mpr ⟨hc.fst_fst_mem, fun i ↦ ?_⟩
      fin_cases i
      · change (x₁ + (x₂ - x₁), y₁) ∈ A
        simpa only [add_sub_cancel] using hc.snd_fst_mem
      · change (x₁, y₁ + h) ∈ A
        simpa only [hy₂] using hc.fst_snd_mem
    have hh0 : h = 0 := hB.eq_zero hcorner
    exact (sub_eq_zero.mp hh0).symm
  · intro hfree x h hx
    have hc : IsCorner A (x 0) (x 1) (x 0 + h) (x 1 + h) :=
      { fst_fst_mem := hx.mem
        fst_snd_mem := hx.update_mem 1
        snd_fst_mem := hx.update_mem 0
        add_eq_add := by abel }
    have h0 : x 0 + 0 = x 0 + h := by simpa only [add_zero] using hfree hc
    exact (add_left_cancel h0).symm

-- Sanity examples for `PaperLib.Set.IsMultidimCorner` and `PaperLib.Set.IsMultidimCornerFree`.
example : IsMultidimCornerFree ({(0 : Fin 2 → ℤ)} : Set (Fin 2 → ℤ)) :=
  IsMultidimCornerFree.singleton 0

example :
    IsMultidimCornerFree ({![(0 : ℤ), 0], ![1, 0], ![1, 1]} : Set (Fin 2 → ℤ)) := by
  intro x h hc
  have hx := hc.mem
  have h0 := hc.update_mem 0
  have h1 := hc.update_mem 1
  simp only [_root_.Set.mem_insert_iff, _root_.Set.mem_singleton_iff] at hx h0 h1
  rcases hx with rfl | rfl | rfl
  · rcases h0 with h0 | h0 | h0
    · simpa using congrFun h0 0
    · have hh0 : h = 1 := by simpa using congrFun h0 0
      subst hh0
      rcases h1 with h1 | h1 | h1
      · have := congrFun h1 1; simp at this
      · have := congrFun h1 1; simp at this
      · have := congrFun h1 0; simp at this
    · have := congrFun h0 1; simp at this
  · rcases h0 with h0 | h0 | h0
    · have hh0 : 1 + h = 0 := by simpa using congrFun h0 0
      have hh : h = -1 := by omega
      subst hh
      rcases h1 with h1 | h1 | h1
      · have := congrFun h1 0; simp at this
      · have := congrFun h1 1; simp at this
      · have := congrFun h1 1; simp at this
    · simpa using congrFun h0 0
    · have := congrFun h0 1; simp at this
  · rcases h0 with h0 | h0 | h0
    · have := congrFun h0 1; simp at this
    · have := congrFun h0 1; simp at this
    · simpa using congrFun h0 0

example : ¬ IsMultidimCornerFree (_root_.Set.univ : Set (Fin 2 → ℤ)) :=
  not_isMultidimCornerFree_univ 2 ℤ

example : ¬ IsMultidimCornerFree ({(0 : Fin 0 → ℤ)} : Set (Fin 0 → ℤ)) :=
  not_isMultidimCornerFree_of_zero_dim (_root_.Set.singleton_nonempty _)

end Set

/-! ### Solymosi's multidimensional corners theorem in finite abelian groups -/

namespace Finset

open _root_.Finset

section SolymosiAddCommGroup

private def solTuple {d : ℕ} {G : Type*} [AddCommGroup G]
    (x : Fin d → G) : Fin (d + 1) → G := fun k ↦
  if hk : k.1 < d then x ⟨k.1, hk⟩ else ∑ i : Fin d, x i

private lemma solTuple_castSucc {d : ℕ} {G : Type*} [AddCommGroup G]
    (x : Fin d → G) (i : Fin d) :
    solTuple x i.castSucc = x i := by
  dsimp only [solTuple]
  simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.eta]

private lemma solTuple_last {d : ℕ} {G : Type*} [AddCommGroup G]
    (x : Fin d → G) :
    solTuple x (Fin.last d) = ∑ i : Fin d, x i := by
  dsimp only [solTuple]
  simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]

private def recoverVec {d : ℕ} {G : Type*} [AddCommGroup G]
    (z : Fin (d + 1) → G) (i₀ : Fin d) : Fin d → G := fun i ↦
  if i = i₀ then z (Fin.last d) - ∑ j ∈ univ.erase i₀, z j.castSucc else z i.castSucc

private lemma recoverVec_solTuple {d : ℕ} {G : Type*} [AddCommGroup G]
    (x : Fin d → G) (i₀ : Fin d) :
    recoverVec (solTuple x) i₀ = x := by
  ext i
  dsimp only [recoverVec]
  split_ifs with hi
  · subst hi
    rw [solTuple_last]
    have herase : ∑ j ∈ univ.erase i, solTuple x j.castSucc = ∑ j ∈ univ.erase i, x j :=
      sum_congr rfl fun j _ ↦ solTuple_castSucc x j
    rw [herase, ← add_sum_erase univ x (mem_univ i), add_sub_cancel_right]
  · exact solTuple_castSucc x i

private def solFace {d : ℕ} {G : Type*} [AddCommGroup G]
    (A : Finset (Fin d → G)) (j : Fin (d + 1)) : Set (Fin (d + 1) → G) :=
  if hj : j.1 < d then {z | recoverVec z ⟨j.1, hj⟩ ∈ A}
  else {z | (fun i : Fin d ↦ z i.castSucc) ∈ A}

private lemma mem_solFace_last {d : ℕ} {G : Type*} [AddCommGroup G]
    {A : Finset (Fin d → G)} {z : Fin (d + 1) → G} :
    z ∈ solFace A (Fin.last d) ↔ (fun i : Fin d ↦ z i.castSucc) ∈ A := by
  dsimp only [solFace]
  simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, _root_.Set.mem_ofPred_eq]

private lemma mem_solFace_castSucc {d : ℕ} {G : Type*} [AddCommGroup G]
    {A : Finset (Fin d → G)} {i₀ : Fin d} {z : Fin (d + 1) → G} :
    z ∈ solFace A i₀.castSucc ↔ recoverVec z i₀ ∈ A := by
  dsimp only [solFace]
  simp only [Fin.val_castSucc, i₀.isLt, ↓reduceDIte, Fin.eta, _root_.Set.mem_ofPred_eq]

private lemma isDep_erase_solFace {d : ℕ} {G : Type*} [AddCommGroup G]
    (A : Finset (Fin d → G)) (j : Fin (d + 1)) :
    HypergraphRegularity.Loeb.IsDep (univ.erase j) (solFace A j) := by
  intro z₁ z₂ hz
  by_cases hj : j.1 < d
  · have hj_eq : j = (⟨j.1, hj⟩ : Fin d).castSucc := Fin.ext rfl
    rw [hj_eq, mem_solFace_castSucc, mem_solFace_castSucc]
    have hrec : recoverVec z₁ ⟨j.1, hj⟩ = recoverVec z₂ ⟨j.1, hj⟩ := by
      ext i
      dsimp only [recoverVec]
      split_ifs with hi
      · have hlast : z₁ (Fin.last d) = z₂ (Fin.last d) :=
          hz (Fin.last d) (mem_erase.mpr ⟨fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega, mem_univ _⟩)
        have hsum : ∑ k ∈ univ.erase (⟨j.1, hj⟩ : Fin d), z₁ k.castSucc =
            ∑ k ∈ univ.erase (⟨j.1, hj⟩ : Fin d), z₂ k.castSucc :=
          sum_congr rfl fun k hk ↦ hz k.castSucc (mem_erase.mpr ⟨fun h ↦
            (mem_erase.mp hk).1 (Fin.ext (by
              have := congrArg Fin.val h
              simpa only [Fin.val_castSucc] using this)),
            mem_univ _⟩)
        rw [hlast, hsum]
      · exact hz i.castSucc (mem_erase.mpr ⟨fun h ↦
          hi (Fin.ext (by
            have := congrArg Fin.val h
            simpa only [Fin.val_castSucc] using this)),
          mem_univ _⟩)
    rw [hrec]
  · have hj_eq : j = Fin.last d := Fin.ext (by rw [Fin.val_last]; omega)
    rw [hj_eq] at hz
    rw [hj_eq, mem_solFace_last, mem_solFace_last]
    have hvec : (fun i : Fin d ↦ z₁ i.castSucc) = (fun i : Fin d ↦ z₂ i.castSucc) :=
      funext fun i ↦ hz i.castSucc (mem_erase.mpr ⟨(Fin.castSucc_lt_last i).ne, mem_univ _⟩)
    rw [hvec]

private lemma card_sdiff_eq_one_of_card_eq {d : ℕ}
    (e : {e : Finset (Fin (d + 1)) // e.card = d}) :
    #(univ \ e.1) = 1 := by
  rw [card_sdiff_of_subset (subset_univ e.1), card_univ, Fintype.card_fin, e.2]
  omega

private noncomputable def missingCoord {d : ℕ}
    (e : {e : Finset (Fin (d + 1)) // e.card = d}) : Fin (d + 1) :=
  (card_eq_one.mp (card_sdiff_eq_one_of_card_eq e)).choose

private lemma sdiff_eq_singleton_missingCoord {d : ℕ}
    (e : {e : Finset (Fin (d + 1)) // e.card = d}) :
    univ \ e.1 = {missingCoord e} :=
  (card_eq_one.mp (card_sdiff_eq_one_of_card_eq e)).choose_spec

private lemma missingCoord_notMem {d : ℕ}
    (e : {e : Finset (Fin (d + 1)) // e.card = d}) :
    missingCoord e ∉ e.1 := by
  have hmem : missingCoord e ∈ (univ \ e.1) := by
    rw [sdiff_eq_singleton_missingCoord e]
    exact mem_singleton_self _
  exact (mem_sdiff.mp hmem).2

private lemma erase_missingCoord {d : ℕ}
    (e : {e : Finset (Fin (d + 1)) // e.card = d}) :
    univ.erase (missingCoord e) = e.1 := by
  ext k
  rw [mem_erase, and_iff_left (mem_univ k)]
  by_cases hk : k ∈ e.1
  · exact iff_of_true (fun h ↦ missingCoord_notMem e (h ▸ hk)) hk
  · have hmem : k ∈ univ \ e.1 := mem_sdiff.mpr ⟨mem_univ k, hk⟩
    rw [sdiff_eq_singleton_missingCoord e, mem_singleton] at hmem
    exact iff_of_false (fun h ↦ h hmem) hk

private lemma missingCoord_erase {d : ℕ} (j : Fin (d + 1))
    (hcard : (univ.erase j).card = d) :
    missingCoord ⟨univ.erase j, hcard⟩ = j := by
  have hj : j ∈ (univ \ univ.erase j) := mem_sdiff.mpr ⟨mem_univ j, notMem_erase j univ⟩
  rw [sdiff_eq_singleton_missingCoord ⟨univ.erase j, hcard⟩, mem_singleton] at hj
  exact hj.symm

private lemma card_codimOne {d : ℕ} :
    Fintype.card {e : Finset (Fin (d + 1)) // e.card = d} = d + 1 := by
  let eqv : {e : Finset (Fin (d + 1)) // e.card = d} ≃ Fin (d + 1) :=
    { toFun := missingCoord
      invFun := fun j ↦ ⟨univ.erase j, by
        rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]
        omega⟩
      left_inv := fun e ↦ Subtype.ext (erase_missingCoord e)
      right_inv := fun j ↦ missingCoord_erase j _ }
  rw [Fintype.card_congr eqv, Fintype.card_fin]

private lemma solTuple_mem_solFace {d : ℕ} {G : Type*} [AddCommGroup G]
    {A : Finset (Fin d → G)} {x : Fin d → G} (hx : x ∈ A) (j : Fin (d + 1)) :
    solTuple x ∈ solFace A j := by
  by_cases hj : j.1 < d
  · have hj_eq : j = (⟨j.1, hj⟩ : Fin d).castSucc := Fin.ext rfl
    rw [hj_eq, mem_solFace_castSucc, recoverVec_solTuple]
    exact hx
  · have hj_eq : j = Fin.last d := Fin.ext (by rw [Fin.val_last]; omega)
    rw [hj_eq, mem_solFace_last]
    have hvec : (fun i : Fin d ↦ solTuple x i.castSucc) = x :=
      funext fun i ↦ solTuple_castSucc x i
    rwa [hvec]

private lemma iInter_solFace_subset_image {d : ℕ} {G : Type*} [AddCommGroup G]
    {A : Finset (Fin d → G)}
    (hfree : PaperLib.Set.IsMultidimCornerFree (A : _root_.Set (Fin d → G))) :
    (⋂ e : {e : Finset (Fin (d + 1)) // e.card = d}, solFace A (missingCoord e)) ⊆
      solTuple '' (A : _root_.Set (Fin d → G)) := by
  intro z hz
  rw [_root_.Set.mem_iInter] at hz
  have hz_all : ∀ j : Fin (d + 1), z ∈ solFace A j := fun j ↦ by
    have hcard : (univ.erase j).card = d := by
      rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]; omega
    have h := hz ⟨univ.erase j, hcard⟩
    rwa [missingCoord_erase j hcard] at h
  let x : Fin d → G := fun i ↦ z i.castSucc
  have hxA : x ∈ A := mem_solFace_last.mp (hz_all (Fin.last d))
  let h : G := z (Fin.last d) - ∑ i : Fin d, x i
  have hcorner : PaperLib.Set.IsMultidimCorner (A : _root_.Set (Fin d → G)) x h := by
    refine PaperLib.Set.isMultidimCorner_iff.mpr ⟨hxA, fun i₀ ↦ ?_⟩
    have hi₀ := mem_solFace_castSucc.mp (hz_all i₀.castSucc)
    have hup : Function.update x i₀ (x i₀ + h) = recoverVec z i₀ := by
      ext i
      dsimp only [recoverVec]
      by_cases hi : i = i₀
      · subst hi
        simp only [↓reduceIte, Function.update_self]
        have hsum : ∑ j : Fin d, x j = x i + ∑ j ∈ univ.erase i, x j :=
          (add_sum_erase univ x (mem_univ i)).symm
        dsimp only [h, x]
        rw [hsum]
        abel
      · simp only [hi, ↓reduceIte, Function.update_of_ne hi]; rfl
    exact hup ▸ mem_coe.mpr hi₀
  have hh0 : h = 0 := hfree.eq_zero hcorner
  have hlast : z (Fin.last d) = ∑ i : Fin d, x i := sub_eq_zero.mp hh0
  refine ⟨x, hxA, funext fun k ↦ ?_⟩
  dsimp only [solTuple]
  split_ifs with hk
  · exact rfl
  · have hk_eq : k = Fin.last d := Fin.ext (by rw [Fin.val_last]; omega)
    rw [hk_eq, hlast]

private lemma update_solTuple_inj {d : ℕ} {G : Type*} [AddCommGroup G]
    (j : Fin (d + 1)) :
    Function.Injective (fun p : (Fin d → G) × G ↦ Function.update (solTuple p.1) j p.2) := by
  intro ⟨x₁, g₁⟩ ⟨x₂, g₂⟩ heq
  have hg : g₁ = g₂ := by
    have hc := congrFun heq j
    simpa only [Function.update_self] using hc
  have hx : x₁ = x₂ := by
    by_cases hj : j.1 < d
    · let i₀ : Fin d := ⟨j.1, hj⟩
      have hj_eq : j = i₀.castSucc := Fin.ext rfl
      have hcoord : ∀ i : Fin d, i ≠ i₀ → x₁ i = x₂ i := fun i hi ↦ by
        have hne : i.castSucc ≠ j := by
          rw [hj_eq]; exact fun h ↦ hi (Fin.castSucc_injective d h)
        have hc := congrFun heq i.castSucc
        dsimp only at hc
        rw [Function.update_of_ne hne, Function.update_of_ne hne,
          solTuple_castSucc, solTuple_castSucc] at hc
        exact hc
      have hsum : ∑ i : Fin d, x₁ i = ∑ i : Fin d, x₂ i := by
        have hne : Fin.last d ≠ j := by
          rw [hj_eq]; exact (Fin.castSucc_lt_last i₀).ne.symm
        have hc := congrFun heq (Fin.last d)
        dsimp only at hc
        rw [Function.update_of_ne hne, Function.update_of_ne hne,
          solTuple_last, solTuple_last] at hc
        exact hc
      have herase : ∑ i ∈ univ.erase i₀, x₁ i = ∑ i ∈ univ.erase i₀, x₂ i :=
        sum_congr rfl fun i hi ↦ hcoord i (mem_erase.mp hi).1
      have h1 := add_sum_erase univ x₁ (mem_univ i₀)
      have h2 := add_sum_erase univ x₂ (mem_univ i₀)
      have hxi0 : x₁ i₀ = x₂ i₀ := add_right_cancel (b := ∑ i ∈ univ.erase i₀, x₁ i) (by
        rw [h1, hsum, ← h2, herase])
      exact funext fun i ↦ if hi : i = i₀ then hi ▸ hxi0 else hcoord i hi
    · have hj_eq : j = Fin.last d := Fin.ext (by rw [Fin.val_last]; omega)
      refine funext fun i ↦ ?_
      have hne : i.castSucc ≠ j := by
        rw [hj_eq]; exact (Fin.castSucc_lt_last i).ne
      have hc := congrFun heq i.castSucc
      dsimp only at hc
      rw [Function.update_of_ne hne, Function.update_of_ne hne,
        solTuple_castSucc, solTuple_castSucc] at hc
      exact hc
  exact Prod.ext hx hg

end SolymosiAddCommGroup

/-- **Solymosi's Multidimensional Corners Theorem** in finite abelian groups: for every `d ≥ 1`
and `ε > 0`, there exists `N₀ ≥ 1` such that every subset `A ⊆ (Fin d → G)` of a finite abelian
group `G` with `|G| ≥ N₀` and `#A ≥ ε * |G| ^ d` contains a nontrivial multidimensional corner.
Proved under standard Lean axioms from `HypergraphRegularity.Loeb.simplex_removal`. -/
theorem solymosi_corners_addCommGroup.{u} {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ {G : Type u} [AddCommGroup G] [Fintype G],
        N₀ ≤ Fintype.card G →
        ∀ (A : Finset (Fin d → G)),
          ε * (Fintype.card G : ℝ) ^ d ≤ (#A : ℝ) →
          ¬ PaperLib.Set.IsMultidimCornerFree (A : _root_.Set (Fin d → G)) := by
  classical
  -- Step 1: Apply `(d + 1)`-simplex removal at tolerance `ε / (2 * (d + 1))`.
  let ε' : ℝ := ε / (2 * ((d + 1 : ℕ) : ℝ))
  have hε' : 0 < ε' := by positivity
  obtain ⟨δ, hδ, hrem⟩ :=
    HypergraphRegularity.Loeb.simplex_removal.{u} (k := d + 1) (r := d) hd (Nat.le_succ d) hε'
  refine ⟨max 1 ⌈1 / δ⌉₊, le_max_left _ _, fun {G} _ _ hG A hA hfree ↦ ?_⟩
  have hG1 : 1 ≤ Fintype.card G := (le_max_left _ _).trans hG
  have : Nonempty G := Fintype.card_pos_iff.mp hG1
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr hG1
  have h1_le_δG : 1 ≤ δ * (Fintype.card G : ℝ) := by
    have hceil : 1 / δ ≤ (Fintype.card G : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hG)
    exact (div_le_iff₀' hδ).mp hceil
  -- Step 2: Build the `e`-dependent face family `E` and bound `|(⋂ e, E e)| ≤ δ * |G| ^ (d + 1)`.
  let E : {e : Finset (Fin (d + 1)) // e.card = d} → _root_.Set (Fin (d + 1) → G) :=
    fun e ↦ solFace A (missingCoord e)
  have hE_dep : ∀ e, HypergraphRegularity.Loeb.IsDep e.1 (E e) := fun e ↦ by
    dsimp only [E]
    rw [← erase_missingCoord e]
    exact isDep_erase_solFace A (missingCoord e)
  have hInter_ncard : ((⋂ e, E e).ncard : ℝ) ≤ (#A : ℝ) := by
    have hle := _root_.Set.ncard_le_ncard
      (iInter_solFace_subset_image hfree) (_root_.Set.toFinite _)
    rw [_root_.Set.ncard_image_of_injective _ (fun x y h ↦ funext fun i ↦ by
      have hc := congrFun h i.castSucc
      rwa [solTuple_castSucc, solTuple_castSucc] at hc), _root_.Set.ncard_coe_finset] at hle
    exact_mod_cast hle
  have hcardA_le : (#A : ℝ) ≤ (Fintype.card G : ℝ) ^ d := by
    have hle : #A ≤ Fintype.card (Fin d → G) := card_le_univ A
    rw [Fintype.card_fun, Fintype.card_fin] at hle
    exact_mod_cast hle
  have hInter_le : ((⋂ e, E e).ncard : ℝ) ≤ δ * (Fintype.card G : ℝ) ^ (d + 1) := by
    calc ((⋂ e, E e).ncard : ℝ)
        ≤ (#A : ℝ) := hInter_ncard
      _ ≤ (Fintype.card G : ℝ) ^ d := hcardA_le
      _ = 1 * (Fintype.card G : ℝ) ^ d := (one_mul _).symm
      _ ≤ (δ * (Fintype.card G : ℝ)) * (Fintype.card G : ℝ) ^ d := by gcongr
      _ = δ * (Fintype.card G : ℝ) ^ (d + 1) := by rw [pow_succ']; ring
  -- Step 3: Remove `E' e` and bound `#(Ae e) * |G| ≤ (E e \ E' e).ncard` via missing-coord fibers.
  obtain ⟨E', hE'_dep, _, hE'_diff, hE'_empty⟩ := hrem E hE_dep hInter_le
  have hcover : ∀ x ∈ A, ∃ e : {e : Finset (Fin (d + 1)) // e.card = d},
      solTuple x ∈ E e \ E' e := fun x hx ↦ by
    have hnot : solTuple x ∉ ⋂ e, E' e := by rw [hE'_empty]; exact _root_.Set.notMem_empty _
    rw [_root_.Set.mem_iInter] at hnot
    push Not at hnot
    obtain ⟨e, he⟩ := hnot
    exact ⟨e, solTuple_mem_solFace hx (missingCoord e), he⟩
  let Ae : {e : Finset (Fin (d + 1)) // e.card = d} → Finset (Fin d → G) :=
    fun e ↦ A.filter fun x ↦ solTuple x ∈ E e \ E' e
  have hA_sub : A ⊆ univ.biUnion Ae := fun x hx ↦ by
    obtain ⟨e, he⟩ := hcover x hx
    exact mem_biUnion.mpr ⟨e, mem_univ e, mem_filter.mpr ⟨hx, he⟩⟩
  have hA_le_sum : #A ≤ ∑ e : {e : Finset (Fin (d + 1)) // e.card = d}, #(Ae e) :=
    (card_le_card hA_sub).trans card_biUnion_le
  have hAe_bound : ∀ e : {e : Finset (Fin (d + 1)) // e.card = d},
      (#(Ae e) : ℝ) * (Fintype.card G : ℝ) ≤ ((E e \ E' e).ncard : ℝ) := fun e ↦ by
    let ψ : (Fin d → G) × G → Fin (d + 1) → G :=
      fun p ↦ Function.update (solTuple p.1) (missingCoord e) p.2
    have himg : ψ '' ((Ae e ×ˢ (univ : Finset G) : Finset _) : _root_.Set _) ⊆ E e \ E' e := by
      rintro z ⟨⟨x, g⟩, hxg, rfl⟩
      rcases mem_product.mp (mem_coe.mp hxg) with ⟨hxAe, _⟩
      have hx_mem : solTuple x ∈ E e \ E' e := (mem_filter.mp hxAe).2
      have hcoord : ∀ k ∈ e.1, solTuple x k = ψ (x, g) k := fun k hk ↦ by
        have hne : k ≠ missingCoord e := fun h ↦ missingCoord_notMem e (h ▸ hk)
        exact (Function.update_of_ne hne g (solTuple x)).symm
      exact ⟨(hE_dep e _ _ hcoord).mp hx_mem.1,
        fun h' ↦ hx_mem.2 ((hE'_dep e _ _ hcoord).mpr h')⟩
    have hncard := _root_.Set.ncard_le_ncard himg (_root_.Set.toFinite _)
    rw [_root_.Set.ncard_image_of_injective _ (update_solTuple_inj (missingCoord e)),
      _root_.Set.ncard_coe_finset, card_product, card_univ] at hncard
    exact_mod_cast hncard
  -- Step 4: Sum over the `d + 1` faces to contradict `#A ≥ ε * |G| ^ d`.
  have hAG_le : (#A : ℝ) * (Fintype.card G : ℝ) ≤
      (ε / 2) * (Fintype.card G : ℝ) ^ (d + 1) := by
    calc (#A : ℝ) * (Fintype.card G : ℝ)
        ≤ (∑ e : {e : Finset (Fin (d + 1)) // e.card = d}, (#(Ae e) : ℝ)) *
            (Fintype.card G : ℝ) := by
          gcongr
          exact_mod_cast hA_le_sum
      _ = ∑ e : {e : Finset (Fin (d + 1)) // e.card = d},
            (#(Ae e) : ℝ) * (Fintype.card G : ℝ) := sum_mul _ _ _
      _ ≤ ∑ e : {e : Finset (Fin (d + 1)) // e.card = d}, ((E e \ E' e).ncard : ℝ) :=
          sum_le_sum fun e _ ↦ hAe_bound e
      _ ≤ ∑ _e : {e : Finset (Fin (d + 1)) // e.card = d},
            ε' * (Fintype.card G : ℝ) ^ (d + 1) := sum_le_sum fun e _ ↦ hE'_diff e
      _ = ((d + 1 : ℕ) : ℝ) * (ε' * (Fintype.card G : ℝ) ^ (d + 1)) := by
          rw [sum_const, card_univ, card_codimOne, nsmul_eq_mul]
      _ = (ε / 2) * (Fintype.card G : ℝ) ^ (d + 1) := by
          dsimp only [ε']
          field_simp
  have hGd_pos : (0 : ℝ) < (Fintype.card G : ℝ) ^ d := by positivity
  have hA_mul : (#A : ℝ) * (Fintype.card G : ℝ) ≤ (ε / 2) * (Fintype.card G : ℝ) ^ d *
      (Fintype.card G : ℝ) := by
    rwa [pow_succ, ← mul_assoc] at hAG_le
  have hA_half : (#A : ℝ) ≤ (ε / 2) * (Fintype.card G : ℝ) ^ d :=
    le_of_mul_le_mul_right hA_mul hG_pos
  nlinarith

/-! ### Recovery of the two-dimensional corners theorem -/

/-- **Two-Dimensional Corners Theorem** recovered from
`PaperLib.Finset.solymosi_corners_addCommGroup` at `d = 2`: for every `ε > 0`, there exists
`N₀ ≥ 1` such that every subset `A ⊆ G × G` of size `#A ≥ ε * |G| ^ 2` in a finite abelian group
`G` of order `|G| ≥ N₀` contains a nontrivial corner in the sense of Mathlib's `IsCornerFree`. -/
theorem corners_theorem_two_of_multidimCorners.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ {G : Type u} [AddCommGroup G] [Fintype G],
        N₀ ≤ Fintype.card G →
        ∀ (A : Finset (G × G)),
          ε * (Fintype.card G : ℝ) ^ 2 ≤ (#A : ℝ) →
          ¬ IsCornerFree (A : _root_.Set (G × G)) := by
  classical
  obtain ⟨N₀, hN₀, hsol⟩ := solymosi_corners_addCommGroup.{u} (d := 2) (by omega) hε
  refine ⟨N₀, hN₀, fun {G} _ _ hG A hA hfree ↦ ?_⟩
  let e : (Fin 2 → G) ≃ G × G :=
    { toFun := fun v ↦ (v 0, v 1)
      invFun := fun p i ↦ if i = 0 then p.1 else p.2
      left_inv := fun v ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun p ↦ Prod.ext rfl rfl }
  let B : Finset (Fin 2 → G) := A.image e.symm
  have hB : ε * (Fintype.card G : ℝ) ^ 2 ≤ (#B : ℝ) := by
    rwa [card_image_of_injective _ e.symm.injective]
  have hB_eq : (B : _root_.Set (Fin 2 → G)) = (fun v : Fin 2 → G ↦ (v 0, v 1)) ⁻¹' A := by
    ext v
    rw [mem_coe, mem_image, _root_.Set.mem_preimage, mem_coe]
    refine ⟨fun ⟨p, hpA, hpx⟩ ↦ ?_, fun hv ↦ ⟨e v, hv, e.symm_apply_apply v⟩⟩
    have hep : (v 0, v 1) = p := (congrArg e hpx).symm.trans (e.apply_symm_apply p)
    exact hep ▸ hpA
  refine hsol hG B hB ?_
  rw [hB_eq]
  exact PaperLib.Set.isMultidimCornerFree_preimage_finTwo_iff.mpr hfree

/-! ### Integer and natural-number box corners -/

private lemma eq_of_zmod_cast_eq_of_abs_lt {N : ℕ} {a b : ℤ}
    (ha : -(2 * (N : ℤ) + 1) < a - b) (hb : a - b < 2 * (N : ℤ) + 1)
    (hmod : (a : ZMod (2 * N + 1)) = (b : ZMod (2 * N + 1))) : a = b := by
  have hdvd : ((2 * N + 1 : ℕ) : ℤ) ∣ b - a :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub a b (2 * N + 1)).mp hmod
  rcases hdvd with ⟨k, hk⟩
  have hcast : ((2 * N + 1 : ℕ) : ℤ) = 2 * (N : ℤ) + 1 := by omega
  rw [hcast] at hk
  have hk0 : k = 0 := by
    by_contra hkne
    rcases lt_or_gt_of_ne hkne with hkneg | hkpos
    · have : k ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ k := by omega
      nlinarith
  rw [hk0, mul_zero] at hk
  omega

/-- **Multidimensional Corners Theorem in Integer Boxes `[0, N) ^ d`**: for every `d ≥ 1` and
`ε > 0`, there exists `N₀ ≥ 1` such that every subset `A ⊆ [0, N) ^ d ⊆ (Fin d → ℤ)` (`N ≥ N₀`)
of cardinality `#A ≥ ε * N ^ d` contains a nontrivial multidimensional corner. -/
theorem solymosi_corners_int {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ (A : Finset (Fin d → ℤ)),
          (∀ x ∈ A, ∀ i : Fin d, 0 ≤ x i ∧ x i < N) →
          ε * (N : ℝ) ^ d ≤ (#A : ℝ) →
          ¬ PaperLib.Set.IsMultidimCornerFree (A : _root_.Set (Fin d → ℤ)) := by
  -- Step 1: Reduce to `ZMod (2 * N + 1)` at density `ε / 3 ^ d`.
  have hε1 : 0 < ε / (3 : ℝ) ^ d := div_pos hε (by positivity)
  obtain ⟨M₀, _, hsol⟩ := solymosi_corners_addCommGroup.{0} hd hε1
  refine ⟨max 1 M₀, le_max_left _ _, fun N hN A hbox hA hfree ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hM0_le : M₀ ≤ Fintype.card (ZMod (2 * N + 1)) := by
    rw [ZMod.card]
    have hM : M₀ ≤ N := (le_max_right _ _).trans hN
    omega
  -- Step 2: Embed `A` injectively into `(Fin d → ZMod (2 * N + 1))` and obtain a modular corner.
  let π : (Fin d → ℤ) → (Fin d → ZMod (2 * N + 1)) := fun x i ↦ (x i : ZMod (2 * N + 1))
  have hinj : _root_.Set.InjOn π (A : _root_.Set (Fin d → ℤ)) := fun x hx y hy hxy ↦ by
    ext i
    have hxi := hbox x (mem_coe.mp hx) i
    have hyi := hbox y (mem_coe.mp hy) i
    exact eq_of_zmod_cast_eq_of_abs_lt (by omega) (by omega) (congrFun hxy i)
  let B : Finset (Fin d → ZMod (2 * N + 1)) := A.image π
  have hB_card : #B = #A := card_image_of_injOn hinj
  have hB_dens : (ε / (3 : ℝ) ^ d) * (Fintype.card (ZMod (2 * N + 1)) : ℝ) ^ d ≤ (#B : ℝ) := by
    rw [hB_card, ZMod.card]
    have h2N1 : ((2 * N + 1 : ℕ) : ℝ) ≤ 3 * (N : ℝ) := by
      have : 2 * N + 1 ≤ 3 * N := by omega
      exact_mod_cast this
    calc (ε / (3 : ℝ) ^ d) * ((2 * N + 1 : ℕ) : ℝ) ^ d
        ≤ (ε / (3 : ℝ) ^ d) * (3 * (N : ℝ)) ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2N1 d) (le_of_lt hε1)
      _ = ε * (N : ℝ) ^ d := by rw [mul_pow]; field_simp
      _ ≤ (#A : ℝ) := hA
  refine hsol hM0_le B hB_dens fun y hbar hyB ↦ ?_
  -- Step 3: Lift the modular corner `(y, hbar)` to an integer corner `(x, h)` in `A`.
  rcases mem_image.mp (mem_coe.mp hyB.mem) with ⟨x, hxA, rfl⟩
  let i₀ : Fin d := ⟨0, hd⟩
  rcases mem_image.mp (mem_coe.mp (hyB.update_mem i₀)) with ⟨x₀, hx₀A, hx₀_eq⟩
  let h : ℤ := x₀ i₀ - x i₀
  have hcast_h : (h : ZMod (2 * N + 1)) = hbar := by
    have hcoord := congrFun hx₀_eq i₀
    simp only [π, Function.update_self] at hcoord
    rw [Int.cast_sub, hcoord]
    abel
  have hx_i0 := hbox x hxA i₀
  have hx0_i0 := hbox x₀ hx₀A i₀
  have hh_bounds : -(N : ℤ) < h ∧ h < N := ⟨by omega, by omega⟩
  have hcorner : PaperLib.Set.IsMultidimCorner (A : _root_.Set (Fin d → ℤ)) x h := by
    refine PaperLib.Set.isMultidimCorner_iff.mpr ⟨hxA, fun i ↦ ?_⟩
    rcases mem_image.mp (mem_coe.mp (hyB.update_mem i)) with ⟨xi, hxiA, hxi_eq⟩
    have hxi_eq_up : xi = Function.update x i (x i + h) := by
      ext j
      have hcoord := congrFun hxi_eq j
      have hxij := hbox xi hxiA j
      have hxj := hbox x hxA j
      by_cases hij : j = i
      · subst hij
        simp only [π, Function.update_self] at hcoord ⊢
        rw [← hcast_h, ← Int.cast_add] at hcoord
        exact eq_of_zmod_cast_eq_of_abs_lt (by omega) (by omega) hcoord
      · simp only [π, Function.update_of_ne hij] at hcoord ⊢
        exact eq_of_zmod_cast_eq_of_abs_lt (by omega) (by omega) hcoord
    exact mem_coe.mpr (hxi_eq_up ▸ hxiA)
  have hh0 : h = 0 := hfree.eq_zero hcorner
  rw [← hcast_h, hh0, Int.cast_zero]

/-- **Multidimensional Corners Theorem in Natural-Number Boxes `[0, N) ^ d`**: for every `d ≥ 1`
and `ε > 0`, there exists `N₀ ≥ 1` such that every subset `A ⊆ [0, N) ^ d ⊆ (Fin d → ℕ)` (`N ≥ N₀`)
of cardinality `#A ≥ ε * N ^ d` contains a corner `(x, h)` with `1 ≤ h`. -/
theorem solymosi_corners_nat {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ (A : Finset (Fin d → ℕ)),
          (∀ x ∈ A, ∀ i : Fin d, x i < N) →
          ε * (N : ℝ) ^ d ≤ (#A : ℝ) →
          ∃ (x : Fin d → ℕ) (h : ℕ),
            1 ≤ h ∧ x ∈ A ∧ ∀ i : Fin d, Function.update x i (x i + h) ∈ A := by
  -- Step 1: Apply `solymosi_corners_int` in dimension `2 * d` at density `ε / 4 ^ d`.
  have hε2 : 0 < ε / (4 : ℝ) ^ d := div_pos hε (by positivity)
  obtain ⟨M₀, _, hint⟩ := solymosi_corners_int (d := 2 * d) (by omega) hε2
  refine ⟨max 1 M₀, le_max_left _ _, fun N hN A hbox hA ↦ ?_⟩
  have hM0_le : M₀ ≤ 2 * N := by
    have : M₀ ≤ N := (le_max_right _ _).trans hN
    omega
  -- Step 2: Embed `A × [0, N) ^ d` into `[0, 2 * N) ^ (2 * d) ⊆ (Fin (2 * d) → ℤ)`.
  let fstIdx (i : Fin d) : Fin (2 * d) := ⟨i.1, by omega⟩
  let sndIdx (i : Fin d) : Fin (2 * d) := ⟨d + i.1, by omega⟩
  have hfst_ne_snd : ∀ i j : Fin d, fstIdx i ≠ sndIdx j := fun i j h ↦ by
    have := congrArg Fin.val h
    dsimp only [fstIdx, sndIdx] at this
    omega
  have hfst_inj : ∀ {i j : Fin d}, fstIdx i = fstIdx j → i = j := fun h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp only [fstIdx] at this; exact this)
  have hsnd_inj : ∀ {i j : Fin d}, sndIdx i = sndIdx j → i = j := fun h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp only [sndIdx] at this; omega)
  let embed : (Fin d → ℕ) × (Fin d → ℕ) → (Fin (2 * d) → ℤ) := fun p k ↦
    if hk : k.1 < d then (p.1 ⟨k.1, hk⟩ : ℤ) + (p.2 ⟨k.1, hk⟩ : ℤ)
    else (p.2 ⟨k.1 - d, by omega⟩ : ℤ)
  have hembed_fst : ∀ (p : (Fin d → ℕ) × (Fin d → ℕ)) (i : Fin d),
      embed p (fstIdx i) = (p.1 i : ℤ) + (p.2 i : ℤ) := fun p i ↦ by
    dsimp only [embed, fstIdx]
    simp only [i.isLt, ↓reduceDIte]
  have hembed_snd : ∀ (p : (Fin d → ℕ) × (Fin d → ℕ)) (i : Fin d),
      embed p (sndIdx i) = (p.2 i : ℤ) := fun p i ↦ by
    dsimp only [embed, sndIdx]
    have hnot : ¬ (d + i.1 < d) := by omega
    simp only [hnot, ↓reduceDIte]
    have hidx : (⟨d + i.1 - d, by omega⟩ : Fin d) = i := Fin.ext (by dsimp only; omega)
    rw [hidx]
  have hembed_inj : Function.Injective embed := by
    intro ⟨x₁, b₁⟩ ⟨x₂, b₂⟩ heq
    have hb : b₁ = b₂ := funext fun i ↦ by
      have hc := congrFun heq (sndIdx i)
      rw [hembed_snd, hembed_snd] at hc
      exact_mod_cast hc
    have hx : x₁ = x₂ := funext fun i ↦ by
      have hc := congrFun heq (fstIdx i)
      rw [hembed_fst, hembed_fst, hb] at hc
      exact_mod_cast add_right_cancel hc
    exact Prod.ext hx hb
  let dom : Finset ((Fin d → ℕ) × (Fin d → ℕ)) :=
    A ×ˢ Fintype.piFinset fun _ : Fin d ↦ range N
  let T : Finset (Fin (2 * d) → ℤ) := dom.image embed
  have hT_box : ∀ z ∈ T, ∀ k : Fin (2 * d), 0 ≤ z k ∧ z k < (2 * N : ℕ) := by
    intro z hz k
    rcases mem_image.mp hz with ⟨⟨x, b⟩, hxb, rfl⟩
    rcases mem_product.mp hxb with ⟨hxA, hbN⟩
    have hb_lt : ∀ i : Fin d, b i < N := fun i ↦ mem_range.mp (Fintype.mem_piFinset.mp hbN i)
    dsimp only [embed]
    split_ifs with hk
    · have h1 := hbox x hxA ⟨k.1, hk⟩
      have h2 := hb_lt ⟨k.1, hk⟩
      omega
    · have h2 := hb_lt ⟨k.1 - d, by omega⟩
      omega
  have hT_card : #T = #A * N ^ d := by
    rw [card_image_of_injective _ hembed_inj]
    simp only [dom, card_product, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
      card_range]
  have hT_dens : (ε / (4 : ℝ) ^ d) * ((2 * N : ℕ) : ℝ) ^ (2 * d) ≤ (#T : ℝ) := by
    rw [hT_card]
    push_cast
    have hpow : (2 * (N : ℝ)) ^ (2 * d) = (4 : ℝ) ^ d * ((N : ℝ) ^ d * (N : ℝ) ^ d) := by
      rw [mul_pow, pow_mul, pow_mul, pow_right_comm (N : ℝ) 2 d, sq ((N : ℝ) ^ d)]
      norm_num
    calc (ε / (4 : ℝ) ^ d) * (2 * (N : ℝ)) ^ (2 * d)
        = (ε / (4 : ℝ) ^ d) * ((4 : ℝ) ^ d * ((N : ℝ) ^ d * (N : ℝ) ^ d)) := by rw [hpow]
      _ = (ε * (N : ℝ) ^ d) * (N : ℝ) ^ d := by field_simp
      _ ≤ (#A : ℝ) * (N : ℝ) ^ d := mul_le_mul_of_nonneg_right hA (by positivity)
  -- Step 3: Extract a nontrivial integer corner `(z, h)` in `T` with `z = embed (x, b)`.
  have hnotfree := hint (2 * N) hM0_le T hT_box hT_dens
  rw [PaperLib.Set.isMultidimCornerFree_iff] at hnotfree
  simp_rw [PaperLib.Set.isMultidimCorner_iff] at hnotfree
  push Not at hnotfree
  rcases hnotfree with ⟨z, h, ⟨hzT, hzu⟩, hhne⟩
  rcases mem_image.mp (mem_coe.mp hzT) with ⟨⟨x, b⟩, hxb, rfl⟩
  have hxA : x ∈ A := (mem_product.mp hxb).1
  -- Step 4: Recover a positive natural-number corner in `A` according to the sign of `h`.
  rcases lt_or_gt_of_ne hhne with hneg | hpos
  · refine ⟨x, (-h).toNat, by omega, hxA, fun i ↦ ?_⟩
    rcases mem_image.mp (mem_coe.mp (hzu (sndIdx i))) with ⟨⟨x', b'⟩, hx'b', hup⟩
    have hx'A : x' ∈ A := (mem_product.mp hx'b').1
    have htoNat : ((-h).toNat : ℤ) = -h := Int.toNat_of_nonneg (by omega)
    have hx'eq : x' = Function.update x i (x i + (-h).toNat) := by
      ext j
      have hc1 := congrFun hup (fstIdx j)
      rw [Function.update_of_ne (hfst_ne_snd j i), hembed_fst, hembed_fst] at hc1
      by_cases hij : j = i
      · subst hij
        have hc2 := congrFun hup (sndIdx j)
        rw [Function.update_self, hembed_snd, hembed_snd] at hc2
        have hsum : (x' j : ℤ) = (x j : ℤ) + ((-h).toNat : ℤ) := by
          dsimp only at hc1 hc2; omega
        have hnat : x' j = x j + (-h).toNat := by exact_mod_cast hsum
        rwa [Function.update_self]
      · have hc2 := congrFun hup (sndIdx j)
        rw [Function.update_of_ne (fun heq ↦ hij (hsnd_inj heq)), hembed_snd, hembed_snd] at hc2
        have hsum : (x' j : ℤ) = (x j : ℤ) := by dsimp only at hc1 hc2; omega
        have hnat : x' j = x j := by exact_mod_cast hsum
        rwa [Function.update_of_ne hij]
    rwa [hx'eq] at hx'A
  · refine ⟨x, h.toNat, by omega, hxA, fun i ↦ ?_⟩
    rcases mem_image.mp (mem_coe.mp (hzu (fstIdx i))) with ⟨⟨x', b'⟩, hx'b', hup⟩
    have hx'A : x' ∈ A := (mem_product.mp hx'b').1
    have htoNat : (h.toNat : ℤ) = h := Int.toNat_of_nonneg (by omega)
    have hx'eq : x' = Function.update x i (x i + h.toNat) := by
      ext j
      have hc2 := congrFun hup (sndIdx j)
      rw [Function.update_of_ne (hfst_ne_snd i j).symm, hembed_snd, hembed_snd] at hc2
      by_cases hij : j = i
      · subst hij
        have hc1 := congrFun hup (fstIdx j)
        rw [Function.update_self, hembed_fst, hembed_fst] at hc1
        have hsum : (x' j : ℤ) = (x j : ℤ) + (h.toNat : ℤ) := by
          dsimp only at hc1 hc2; omega
        have hnat : x' j = x j + h.toNat := by exact_mod_cast hsum
        rwa [Function.update_self]
      · have hc1 := congrFun hup (fstIdx j)
        rw [Function.update_of_ne (fun heq ↦ hij (hfst_inj heq)), hembed_fst, hembed_fst] at hc1
        have hsum : (x' j : ℤ) = (x j : ℤ) := by dsimp only at hc1 hc2; omega
        have hnat : x' j = x j := by exact_mod_cast hsum
        rwa [Function.update_of_ne hij]
    rwa [hx'eq] at hx'A

end Finset

/-! ### Szemerédi's theorem from multidimensional corners -/

namespace Nat

open _root_.Finset

/-- **Szemerédi's `k`-Term Arithmetic Progression Theorem** derived from
`PaperLib.Finset.solymosi_corners_nat`: for every `k ≥ 3` and every `η > 0`, there exists `M₀ ≥ 1`
such that every subset `B ⊆ Finset.range M` (`M ≥ M₀`) of cardinality `#B ≥ η * M` contains a
nontrivial `k`-term arithmetic progression `b, b + Δ, ..., b + (k - 1) * Δ` with `1 ≤ Δ`. -/
theorem szemeredi_arithProg_of_multidimCorners {k : ℕ} (hk : 3 ≤ k) {η : ℝ} (hη : 0 < η) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧
      ∀ (M : ℕ), M₀ ≤ M →
        ∀ (B : Finset ℕ), B ⊆ Finset.range M → η * (M : ℝ) ≤ (#B : ℝ) →
          ∃ b Δ : ℕ, 1 ≤ Δ ∧ ∀ t < k, b + t * Δ ∈ B := by
  -- Step 1: Set `d = k - 1`, `S = ∑ i < d, (i + 1)`, and apply `solymosi_corners_nat`.
  let d : ℕ := k - 1
  have hd1 : 1 ≤ d := by omega
  let S : ℕ := ∑ i : Fin d, (i.1 + 1)
  have hS_pos : 0 < S := by
    let i0 : Fin d := ⟨0, hd1⟩
    have hi0 : 0 < i0.1 + 1 := by omega
    exact lt_of_lt_of_le hi0 (single_le_sum (f := fun i : Fin d ↦ i.1 + 1)
      (fun _ _ ↦ Nat.zero_le _) (mem_univ i0))
  obtain ⟨N₀, hN₀, hnat⟩ := PaperLib.Finset.solymosi_corners_nat hd1 (half_pos hη)
  refine ⟨max 1 ⌈(2 * (S : ℝ) * (N₀ : ℝ)) / η⌉₊, le_max_left _ _, fun M hM B hB hdens ↦ ?_⟩
  have hM1 : 1 ≤ M := (le_max_left _ _).trans hM
  let N : ℕ := Nat.floor ((η / (2 * (S : ℝ))) * (M : ℝ))
  have hS_real : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS_pos
  have hM_bound : (2 * (S : ℝ) * (N₀ : ℝ)) / η ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hM)
  have hN0_le_N : N₀ ≤ N := by
    refine Nat.le_floor ?_
    have h1 : 2 * (S : ℝ) * (N₀ : ℝ) ≤ η * (M : ℝ) := (div_le_iff₀' hη).mp hM_bound
    exact (le_div_iff₀' (mul_pos zero_lt_two hS_real)).mpr h1 |>.trans_eq (by ring)
  have hN1 : 1 ≤ N := hN₀.trans hN0_le_N
  have hSN_le : (S : ℝ) * (N : ℝ) ≤ (η / 2) * (M : ℝ) := by
    have hfl : (N : ℝ) ≤ (η / (2 * (S : ℝ))) * (M : ℝ) :=
      Nat.floor_le (by positivity)
    calc (S : ℝ) * (N : ℝ)
        ≤ (S : ℝ) * ((η / (2 * (S : ℝ))) * (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hfl (le_of_lt hS_real)
      _ = (η / 2) * (M : ℝ) := by field_simp
  -- Step 2: Bound the linear-form slice `A t := {x ∈ [0, N)^d | t + lf x ∈ B}` by double counting.
  let lf : (Fin d → ℕ) → ℕ := fun x ↦ ∑ i : Fin d, (i.1 + 1) * x i
  let P : Finset (Fin d → ℕ) := Fintype.piFinset fun _ : Fin d ↦ range N
  have hP_card : #P = N ^ d := by
    simp only [P, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, card_range]
  have hlf_le : ∀ x ∈ P, lf x ≤ S * N := fun x hx ↦ by
    dsimp only [lf, S]
    rw [Finset.sum_mul]
    exact sum_le_sum fun i _ ↦
      Nat.mul_le_mul_left _ (mem_range.mp (Fintype.mem_piFinset.mp hx i)).le
  let Bgood : Finset ℕ := B.filter fun b ↦ S * N ≤ b
  have hBgood_card : (η / 2) * (M : ℝ) ≤ (#Bgood : ℝ) := by
    have hsub : B ⊆ range (S * N) ∪ Bgood := fun b hb ↦ by
      by_cases hle : S * N ≤ b
      · exact mem_union_right _ (mem_filter.mpr ⟨hb, hle⟩)
      · exact mem_union_left _ (mem_range.mpr (by omega))
    have hle : #B ≤ S * N + #Bgood :=
      (card_le_card hsub).trans ((card_union_le _ _).trans (by rw [card_range]))
    have hle_real : (#B : ℝ) ≤ (S : ℝ) * (N : ℝ) + (#Bgood : ℝ) := by exact_mod_cast hle
    linarith
  let A : ℕ → Finset (Fin d → ℕ) := fun t ↦ P.filter fun x ↦ t + lf x ∈ B
  have hsum_eq : ∑ t ∈ range M, #(A t) =
      ∑ x ∈ P, #(B.filter fun b ↦ lf x ≤ b ∧ b - lf x < M) := by
    have h1 : ∀ t, #(A t) = ∑ x ∈ P, if t + lf x ∈ B then 1 else 0 := fun t ↦ by
      dsimp only [A]
      rw [card_filter]
    have h2 : ∀ x, #(B.filter fun b ↦ lf x ≤ b ∧ b - lf x < M) =
        ∑ t ∈ range M, if t + lf x ∈ B then 1 else 0 := fun x ↦ by
      rw [← card_filter]
      refine card_bij (fun b _ ↦ b - lf x) ?_ ?_ ?_
      · intro b hb
        rcases mem_filter.mp hb with ⟨hbB, hle, hlt⟩
        refine mem_filter.mpr ⟨mem_range.mpr hlt, ?_⟩
        rwa [Nat.sub_add_cancel hle]
      · intro b₁ hb₁ b₂ hb₂ heq
        have h1' := (mem_filter.mp hb₁).2.1
        have h2' := (mem_filter.mp hb₂).2.1
        omega
      · intro t ht
        rcases mem_filter.mp ht with ⟨htM, hmem⟩
        refine ⟨t + lf x, mem_filter.mpr ⟨hmem, by omega, ?_⟩, by omega⟩
        rw [Nat.add_sub_cancel]
        exact mem_range.mp htM
    simp_rw [h1, h2]
    exact Finset.sum_comm
  have hsum_low : #P * #Bgood ≤ ∑ t ∈ range M, #(A t) := by
    rw [hsum_eq, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun x hx ↦ card_le_card fun b hb ↦ ?_
    rcases mem_filter.mp hb with ⟨hbB, hbSN⟩
    have hbM : b < M := mem_range.mp (hB hbB)
    have hlfx : lf x ≤ S * N := hlf_le x hx
    exact mem_filter.mpr ⟨hbB, hlfx.trans hbSN, by omega⟩
  have hsum_real : (M : ℝ) * ((η / 2) * (N : ℝ) ^ d) ≤ ∑ t ∈ range M, (#(A t) : ℝ) := by
    have hnat_real : (#P : ℝ) * (#Bgood : ℝ) ≤ ∑ t ∈ range M, (#(A t) : ℝ) := by
      exact_mod_cast hsum_low
    calc (M : ℝ) * ((η / 2) * (N : ℝ) ^ d)
        = (N : ℝ) ^ d * ((η / 2) * (M : ℝ)) := by ring
      _ ≤ (#P : ℝ) * (#Bgood : ℝ) := by
          rw [hP_card, Nat.cast_pow]
          exact mul_le_mul_of_nonneg_left hBgood_card (by positivity)
      _ ≤ ∑ t ∈ range M, (#(A t) : ℝ) := hnat_real
  -- Step 3: Average over `t < M` to find a dense slice `A t` and extract a corner `(x, Δ)`.
  have hex_t : ∃ t ∈ range M, (η / 2) * (N : ℝ) ^ d ≤ (#(A t) : ℝ) := by
    by_contra hall
    push Not at hall
    have hstrict : ∑ t ∈ range M, (#(A t) : ℝ) <
        ∑ _t ∈ range M, (η / 2) * (N : ℝ) ^ d :=
      sum_lt_sum_of_nonempty ⟨0, mem_range.mpr hM1⟩ fun t ht ↦ hall t ht
    rw [sum_const, card_range, nsmul_eq_mul] at hstrict
    linarith
  rcases hex_t with ⟨t, _, hAt⟩
  have hAt_box : ∀ x ∈ A t, ∀ i : Fin d, x i < N := fun x hx i ↦
    mem_range.mp (Fintype.mem_piFinset.mp (mem_filter.mp hx).1 i)
  obtain ⟨x, Δ, hΔ, hxAt, hx_up⟩ := hnat N hN0_le_N (A t) hAt_box hAt
  -- Step 4: Recover a `k`-term arithmetic progression `t + lf x + s * Δ ∈ B` for `s < k`.
  refine ⟨t + lf x, Δ, hΔ, fun s hs ↦ ?_⟩
  rcases eq_zero_or_pos s with rfl | hspos
  · simpa only [zero_mul, add_zero] using (mem_filter.mp hxAt).2
  · let i : Fin d := ⟨s - 1, by omega⟩
    have hi_mem : t + lf (Function.update x i (x i + Δ)) ∈ B := (mem_filter.mp (hx_up i)).2
    have hlf_up : lf (Function.update x i (x i + Δ)) = lf x + (i.1 + 1) * Δ := by
      dsimp only [lf]
      rw [← add_sum_erase univ _ (mem_univ i),
        ← add_sum_erase univ (fun j : Fin d ↦ (j.1 + 1) * x j) (mem_univ i)]
      have herase : ∑ j ∈ univ.erase i, (j.1 + 1) * Function.update x i (x i + Δ) j =
          ∑ j ∈ univ.erase i, (j.1 + 1) * x j :=
        sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (mem_erase.mp hj).1]
      rw [herase, Function.update_self, mul_add]
      ring
    have his : i.1 + 1 = s := by dsimp [i]; omega
    rwa [hlf_up, his, ← add_assoc] at hi_mem

end Nat

end PaperLib
