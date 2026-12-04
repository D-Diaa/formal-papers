/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Grid.EmptyPairInvolution

/-!
# Classification of Two-Step Empty Annulus Loops and Unit-Marking Corollaries

This module classifies all composable two-step empty toroidal rectangle loops (`p.dst = p.src`) on
the $n \times n$ discrete torus into the $2n$ thin vertical column annuli and thin horizontal row
annuli, constructs the canonical bijection `PaperLib.Combinatorics.Grid.emptyLoopEquiv`
(`Fin n ⊕ Fin n ≃ ...`) and cardinality formula `(emptyRectPairsBetween x x).card = 2 * n`, proves
that every empty loop has combined marking count `1` for any marking permutation, and parameterizes
the two unit-$X$-marking loops at column `k` via `PaperLib.Combinatorics.Grid.unitMarkingLoopEquiv`
(`Bool ≃ ...`). All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Combinatorics.Grid.IsThinColPair`, `PaperLib.Combinatorics.Grid.IsThinRowPair`:
  predicates for width-`1` vertical column annuli and height-`1` horizontal row annuli.
- `PaperLib.Combinatorics.Grid.thinColLoop`, `PaperLib.Combinatorics.Grid.thinRowLoop`: canonical
  constructors for vertical column and horizontal row annulus loops.
- `PaperLib.Combinatorics.Grid.emptyLoopEquiv`: canonical `Fin n ⊕ Fin n` bijection parameterizing
  composable two-step empty loops from `x` to `x`.
- `PaperLib.Combinatorics.Grid.HasUnitMarkingAt`,
  `PaperLib.Combinatorics.Grid.unitMarkingLoopEquiv`: predicate and two-element parameterization
  (`Bool ≃ ...`) of empty loops from `x` to `x` whose `X`-marking intersection is `(k, X k)`.

## Main results

- `PaperLib.Combinatorics.Grid.isThinColPair_iff`, `PaperLib.Combinatorics.Grid.isThinRowPair_iff`,
  `PaperLib.Combinatorics.Grid.isThinRowPair_iff_transpose`,
  `PaperLib.Combinatorics.Grid.isThinColPair_iff_transpose`,
  `PaperLib.Combinatorics.Grid.not_isThinColPair_and_isThinRowPair`: characterizations, transpose
  duality, and mutual exclusivity of thin column and thin row annulus loops.
- `PaperLib.Combinatorics.Grid.pairSquareMult_of_isThinColPair`,
  `PaperLib.Combinatorics.Grid.pairSquareMult_of_isThinRowPair`,
  `PaperLib.Combinatorics.Grid.loop_classification`,
  `PaperLib.Combinatorics.Grid.eq_thinColLoop_of_isThinColPair`,
  `PaperLib.Combinatorics.Grid.eq_thinRowLoop_of_isThinRowPair`,
  `PaperLib.Combinatorics.Grid.card_emptyRectPairsBetween_self`: square multiplicities, exhaustive
  disjoint classification, canonical normal forms, and `2 * n` cardinality for empty loops.
- `PaperLib.Combinatorics.Grid.pairMarkingCount_eq_one_of_dst_eq_src`,
  `PaperLib.Combinatorics.Grid.not_markingCount_eq_zero_of_loop`: every two-step empty loop has
  combined marking count `1` for any marking permutation, so no empty loop avoids a full
  permutation `X`.
- `PaperLib.Combinatorics.Grid.hasUnitMarkingAt_emptyPairInvolution`,
  `PaperLib.Combinatorics.Grid.pairSquareMult_thinColLoop_marking`,
  `PaperLib.Combinatorics.Grid.pairSquareMult_thinRowLoop_marking`,
  `PaperLib.Combinatorics.Grid.symm_apply_ne_self_of_disjoint`,
  `PaperLib.Combinatorics.Grid.nontrivial_emptyRectPair`: involution invariance, explicit
  `O`-marking profiles, column distinctness for disjoint markings, and nontriviality for `2 ≤ n`.

## References

- P. Ozsváth, A. Stipsicz, and Z. Szabó, *Grid Homology for Knots and Links*, Mathematical
  Surveys and Monographs **208**, American Mathematical Society, Providence, RI, 2015,
  Sections 4.6 and 5.1, doi:10.1090/surv/208.
- C. Manolescu, P. Ozsváth, and S. Sarkar, *A combinatorial description of knot Floer homology*,
  Ann. of Math. (2) **169** (2009), Lemma 2.5.
- C. Manolescu, P. Ozsváth, Z. Szabó, and D. Thurston, *On combinatorial link Floer homology*,
  Geom. Topol. **11** (2007), Section 3.1.

## Tags

grid homology, toroidal rectangle, annulus loop, marking count, permutation
-/

public section

open Combinatorics.Grid

namespace PaperLib.Combinatorics.Grid

section EmptyLoopClassification

/-! ### Thin vertical column and horizontal row annulus predicates -/

/-- A two-step empty rectangle pair `p` is a thin vertical column annulus if `p.dst = p.src`,
`p.snd.west = p.fst.west`, `p.snd.east = p.fst.east`, and `p.fst.east = finRotate n p.fst.west`. -/
def IsThinColPair {n : ℕ} (p : EmptyRectPair n) : Prop :=
  p.dst = p.src ∧ p.snd.west = p.fst.west ∧ p.snd.east = p.fst.east ∧
    p.fst.east = finRotate n p.fst.west

/-- Characterization of `PaperLib.Combinatorics.Grid.IsThinColPair`. -/
lemma isThinColPair_iff {n : ℕ} {p : EmptyRectPair n} :
    IsThinColPair p ↔
      p.dst = p.src ∧ p.snd.west = p.fst.west ∧ p.snd.east = p.fst.east ∧
        p.fst.east = finRotate n p.fst.west :=
  Iff.rfl

/-- A thin vertical column annulus satisfies `p.dst = p.src`. -/
lemma IsThinColPair.dst_eq_src {n : ℕ} {p : EmptyRectPair n} (hp : IsThinColPair p) :
    p.dst = p.src :=
  hp.1

/-- The second rectangle of a thin vertical column annulus shares the western column of the first.
-/
lemma IsThinColPair.snd_west {n : ℕ} {p : EmptyRectPair n} (hp : IsThinColPair p) :
    p.snd.west = p.fst.west :=
  hp.2.1

/-- The second rectangle of a thin vertical column annulus shares the eastern column of the first.
-/
lemma IsThinColPair.snd_east {n : ℕ} {p : EmptyRectPair n} (hp : IsThinColPair p) :
    p.snd.east = p.fst.east :=
  hp.2.2.1

/-- The eastern column of a thin vertical column annulus is `finRotate n p.fst.west`. -/
lemma IsThinColPair.fst_east {n : ℕ} {p : EmptyRectPair n} (hp : IsThinColPair p) :
    p.fst.east = finRotate n p.fst.west :=
  hp.2.2.2

/-- Decidability of `PaperLib.Combinatorics.Grid.IsThinColPair`. -/
instance instDecidableIsThinColPair {n : ℕ} (p : EmptyRectPair n) :
    Decidable (IsThinColPair p) :=
  decidable_of_iff' _ isThinColPair_iff

/-- A two-step empty rectangle pair `p` is a thin horizontal row annulus if `p.dst = p.src`,
`p.snd.west = p.fst.east`, `p.snd.east = p.fst.west`, and
`p.fst.north = finRotate n p.fst.south`. -/
def IsThinRowPair {n : ℕ} (p : EmptyRectPair n) : Prop :=
  p.dst = p.src ∧ p.snd.west = p.fst.east ∧ p.snd.east = p.fst.west ∧
    p.fst.north = finRotate n p.fst.south

/-- Characterization of `PaperLib.Combinatorics.Grid.IsThinRowPair`. -/
lemma isThinRowPair_iff {n : ℕ} {p : EmptyRectPair n} :
    IsThinRowPair p ↔
      p.dst = p.src ∧ p.snd.west = p.fst.east ∧ p.snd.east = p.fst.west ∧
        p.fst.north = finRotate n p.fst.south :=
  Iff.rfl

/-- A thin horizontal row annulus satisfies `p.dst = p.src`. -/
lemma IsThinRowPair.dst_eq_src {n : ℕ} {p : EmptyRectPair n} (hp : IsThinRowPair p) :
    p.dst = p.src :=
  hp.1

/-- The second rectangle of a thin horizontal row annulus has western boundary `p.fst.east`. -/
lemma IsThinRowPair.snd_west {n : ℕ} {p : EmptyRectPair n} (hp : IsThinRowPair p) :
    p.snd.west = p.fst.east :=
  hp.2.1

/-- The second rectangle of a thin horizontal row annulus has eastern boundary `p.fst.west`. -/
lemma IsThinRowPair.snd_east {n : ℕ} {p : EmptyRectPair n} (hp : IsThinRowPair p) :
    p.snd.east = p.fst.west :=
  hp.2.2.1

/-- The northern row of a thin horizontal row annulus is `finRotate n p.fst.south`. -/
lemma IsThinRowPair.fst_north {n : ℕ} {p : EmptyRectPair n} (hp : IsThinRowPair p) :
    p.fst.north = finRotate n p.fst.south :=
  hp.2.2.2

/-- Decidability of `PaperLib.Combinatorics.Grid.IsThinRowPair`. -/
instance instDecidableIsThinRowPair {n : ℕ} (p : EmptyRectPair n) :
    Decidable (IsThinRowPair p) :=
  decidable_of_iff' _ isThinRowPair_iff

/-- Coordinate transpose exchanges `PaperLib.Combinatorics.Grid.IsThinRowPair` with
`PaperLib.Combinatorics.Grid.IsThinColPair`. -/
lemma isThinRowPair_iff_transpose {n : ℕ} {p : EmptyRectPair n} :
    IsThinRowPair p ↔ IsThinColPair p.transpose := by
  simp only [isThinRowPair_iff, isThinColPair_iff, EmptyRectPair.dst_eq, EmptyRectPair.src_eq,
    EmptyRectPair.transpose_fst, EmptyRectPair.transpose_snd, ToroidalRect.transpose_dst,
    ToroidalRect.transpose_src, ToroidalRect.transpose_west, ToroidalRect.transpose_east,
    ToroidalRect.south_eq, ToroidalRect.north_eq, p.snd_src]
  constructor
  · rintro ⟨hd, hw, he, hn⟩
    refine ⟨congrArg Equiv.symm hd, ?_, ?_, hn⟩
    · rw [hw, p.fst.dst_east, ToroidalRect.south_eq]
    · rw [he, p.fst.dst_west, ToroidalRect.north_eq]
  · rintro ⟨hd, hw, he, hn⟩
    refine ⟨by simpa only [Equiv.symm_symm] using congrArg Equiv.symm hd, ?_, ?_, hn⟩
    · exact p.fst.dst.injective (by rwa [p.fst.dst_east, ToroidalRect.south_eq])
    · exact p.fst.dst.injective (by rwa [p.fst.dst_west, ToroidalRect.north_eq])

/-- Coordinate transpose exchanges `PaperLib.Combinatorics.Grid.IsThinColPair` with
`PaperLib.Combinatorics.Grid.IsThinRowPair`. -/
lemma isThinColPair_iff_transpose {n : ℕ} {p : EmptyRectPair n} :
    IsThinColPair p ↔ IsThinRowPair p.transpose := by
  rw [isThinRowPair_iff_transpose, p.transpose_transpose]

/-- Thin vertical column annuli and thin horizontal row annuli are mutually exclusive. -/
lemma not_isThinColPair_and_isThinRowPair {n : ℕ} (p : EmptyRectPair n) :
    ¬ (IsThinColPair p ∧ IsThinRowPair p) :=
  fun ⟨hc, hr⟩ ↦ p.fst.west_ne_east (hc.snd_west.symm.trans hr.snd_west)

/-- A thin vertical column annulus cannot also be a thin horizontal row annulus. -/
lemma IsThinColPair.not_isThinRowPair {n : ℕ} {p : EmptyRectPair n} (hp : IsThinColPair p) :
    ¬ IsThinRowPair p :=
  fun hr ↦ not_isThinColPair_and_isThinRowPair p ⟨hp, hr⟩

/-- A thin horizontal row annulus cannot also be a thin vertical column annulus. -/
lemma IsThinRowPair.not_isThinColPair {n : ℕ} {p : EmptyRectPair n} (hp : IsThinRowPair p) :
    ¬ IsThinColPair p :=
  fun hc ↦ not_isThinColPair_and_isThinRowPair p ⟨hc, hp⟩

/-! ### Canonical thin column and thin row annulus loops -/

/-- Any width-`1` toroidal rectangle spanning columns `w` and `finRotate n w` has empty interior. -/
lemma isEmpty_mkOfEndpoints_finRotate {n : ℕ} (hn : 2 ≤ n) (x : Equiv.Perm (Fin n)) (w : Fin n) :
    (ToroidalRect.mkOfEndpoints x (finRotate_ne_self hn w).symm).IsEmpty := by
  rw [ToroidalRect.isEmpty_iff_forall]
  intro c hc
  rw [ToroidalRect.containsInterior_iff, ToroidalRect.mkOfEndpoints_west,
    ToroidalRect.mkOfEndpoints_east,
    (cyclicIoo_eq_empty_iff (finRotate_ne_self hn w).symm).mpr rfl] at hc
  exact Finset.notMem_empty c hc.1

/-- Canonical width-`1` vertical column annulus loop at column `w` from `x` to `x`. -/
def thinColLoop {n : ℕ} (hn : 2 ≤ n) (x : Equiv.Perm (Fin n)) (w : Fin n) : EmptyRectPair n where
  fst := ToroidalRect.mkOfEndpoints x (finRotate_ne_self hn w).symm
  snd := ToroidalRect.mkOfEndpoints
    (ToroidalRect.mkOfEndpoints x (finRotate_ne_self hn w).symm).dst
    (finRotate_ne_self hn w).symm
  snd_src := rfl
  fst_isEmpty := isEmpty_mkOfEndpoints_finRotate hn x w
  snd_isEmpty := isEmpty_mkOfEndpoints_finRotate hn _ w

/-- Canonical height-`1` horizontal row annulus loop at row `s` from `x` to `x`. -/
def thinRowLoop {n : ℕ} (hn : 2 ≤ n) (x : Equiv.Perm (Fin n)) (s : Fin n) : EmptyRectPair n :=
  (thinColLoop hn x.symm s).transpose

/-- Coordinate transpose sends `thinRowLoop hn x s` to `thinColLoop hn x.symm s`. -/
@[simp, grind =] lemma thinRowLoop_transpose {n : ℕ} (hn : 2 ≤ n) (x : Equiv.Perm (Fin n))
    (s : Fin n) :
    (thinRowLoop hn x s).transpose = thinColLoop hn x.symm s := by
  rw [thinRowLoop, EmptyRectPair.transpose_transpose]

/-- Source state of the first rectangle in `thinColLoop hn x w`. -/
@[simp, grind =] lemma thinColLoop_fst_src {n : ℕ} (hn : 2 ≤ n) (x : Equiv.Perm (Fin n))
    (w : Fin n) :
    (thinColLoop hn x w).fst.src = x := by
  unfold thinColLoop
  rfl

/-- Destination state of the first rectangle in `thinColLoop hn x w`. -/
@[simp, grind =] lemma thinColLoop_fst_dst {n : ℕ} (hn : 2 ≤ n) (x : Equiv.Perm (Fin n))
    (w : Fin n) :
    (thinColLoop hn x w).fst.dst = x * Equiv.swap w (finRotate n w) := by
  unfold thinColLoop
  rfl

/-- Source state of the second rectangle in `thinColLoop hn x w`. -/
@[simp, grind =] lemma thinColLoop_snd_src {n : ℕ} (hn : 2 ≤ n) (x : Equiv.Perm (Fin n))
    (w : Fin n) :
    (thinColLoop hn x w).snd.src = x * Equiv.swap w (finRotate n w) := by
  unfold thinColLoop
  rfl

/-- Destination state of the second rectangle in `thinColLoop hn x w`. -/
@[simp, grind =] lemma thinColLoop_snd_dst {n : ℕ} (hn : 2 ≤ n) (x : Equiv.Perm (Fin n))
    (w : Fin n) :
    (thinColLoop hn x w).snd.dst = x := by
  simp only [thinColLoop, ToroidalRect.mkOfEndpoints_dst, mul_assoc, Equiv.swap_mul_self, mul_one]

/-- Source state of `thinColLoop hn x w` is `x`. -/
@[simp, grind =] lemma thinColLoop_src {n : ℕ} (hn : 2 ≤ n) (x : Equiv.Perm (Fin n)) (w : Fin n) :
    (thinColLoop hn x w).src = x := by
  rw [EmptyRectPair.src_eq, thinColLoop_fst_src]

/-- Destination state of `thinColLoop hn x w` is `x`. -/
@[simp, grind =] lemma thinColLoop_dst {n : ℕ} (hn : 2 ≤ n) (x : Equiv.Perm (Fin n)) (w : Fin n) :
    (thinColLoop hn x w).dst = x :=
  thinColLoop_snd_dst hn x w

/-- Western column of the first rectangle in `thinColLoop hn x w` is `w`. -/
@[simp, grind =] lemma thinColLoop_fst_west {n : ℕ} (hn : 2 ≤ n) (x : Equiv.Perm (Fin n))
    (w : Fin n) :
    (thinColLoop hn x w).fst.west = w := by
  unfold thinColLoop
  rfl

/-- Eastern column of the first rectangle in `thinColLoop hn x w` is `finRotate n w`. -/
@[simp, grind =] lemma thinColLoop_fst_east {n : ℕ} (hn : 2 ≤ n) (x : Equiv.Perm (Fin n))
    (w : Fin n) :
    (thinColLoop hn x w).fst.east = finRotate n w := by
  unfold thinColLoop
  rfl

/-- Western column of the second rectangle in `thinColLoop hn x w` is `w`. -/
@[simp, grind =] lemma thinColLoop_snd_west {n : ℕ} (hn : 2 ≤ n) (x : Equiv.Perm (Fin n))
    (w : Fin n) :
    (thinColLoop hn x w).snd.west = w := by
  unfold thinColLoop
  rfl

/-- Eastern column of the second rectangle in `thinColLoop hn x w` is `finRotate n w`. -/
@[simp, grind =] lemma thinColLoop_snd_east {n : ℕ} (hn : 2 ≤ n) (x : Equiv.Perm (Fin n))
    (w : Fin n) :
    (thinColLoop hn x w).snd.east = finRotate n w := by
  unfold thinColLoop
  rfl

/-- Every `PaperLib.Combinatorics.Grid.thinColLoop` satisfies
`PaperLib.Combinatorics.Grid.IsThinColPair`. -/
lemma isThinColPair_thinColLoop {n : ℕ} (hn : 2 ≤ n) (x : Equiv.Perm (Fin n)) (w : Fin n) :
    IsThinColPair (thinColLoop hn x w) :=
  ⟨thinColLoop_dst hn x w, by rw [thinColLoop_snd_west, thinColLoop_fst_west],
    by rw [thinColLoop_snd_east, thinColLoop_fst_east],
    by rw [thinColLoop_fst_east, thinColLoop_fst_west]⟩

/-- Source state of the first rectangle in `thinRowLoop hn x s`. -/
@[simp, grind =] lemma thinRowLoop_fst_src {n : ℕ} (hn : 2 ≤ n) (x : Equiv.Perm (Fin n))
    (s : Fin n) :
    (thinRowLoop hn x s).fst.src = x := by
  simp only [thinRowLoop, EmptyRectPair.transpose_fst, ToroidalRect.transpose_src,
    thinColLoop_fst_src, Equiv.symm_symm]

/-- Destination state of the second rectangle in `thinRowLoop hn x s`. -/
@[simp, grind =] lemma thinRowLoop_snd_dst {n : ℕ} (hn : 2 ≤ n) (x : Equiv.Perm (Fin n))
    (s : Fin n) :
    (thinRowLoop hn x s).snd.dst = x := by
  simp only [thinRowLoop, EmptyRectPair.transpose_snd, ToroidalRect.transpose_dst,
    thinColLoop_snd_dst, Equiv.symm_symm]

/-- Source state of `thinRowLoop hn x s` is `x`. -/
@[simp, grind =] lemma thinRowLoop_src {n : ℕ} (hn : 2 ≤ n) (x : Equiv.Perm (Fin n)) (s : Fin n) :
    (thinRowLoop hn x s).src = x :=
  thinRowLoop_fst_src hn x s

/-- Destination state of `thinRowLoop hn x s` is `x`. -/
@[simp, grind =] lemma thinRowLoop_dst {n : ℕ} (hn : 2 ≤ n) (x : Equiv.Perm (Fin n)) (s : Fin n) :
    (thinRowLoop hn x s).dst = x :=
  thinRowLoop_snd_dst hn x s

/-- Western column of the first rectangle in `thinRowLoop hn x s` is `x.symm s`. -/
@[simp, grind =] lemma thinRowLoop_fst_west {n : ℕ} (hn : 2 ≤ n) (x : Equiv.Perm (Fin n))
    (s : Fin n) :
    (thinRowLoop hn x s).fst.west = x.symm s := by
  rw [thinRowLoop, EmptyRectPair.transpose_fst, ToroidalRect.transpose_west,
    ToroidalRect.south_eq, thinColLoop_fst_src, thinColLoop_fst_west]

/-- Eastern column of the first rectangle in `thinRowLoop hn x s` is `x.symm (finRotate n s)`. -/
@[simp, grind =] lemma thinRowLoop_fst_east {n : ℕ} (hn : 2 ≤ n) (x : Equiv.Perm (Fin n))
    (s : Fin n) :
    (thinRowLoop hn x s).fst.east = x.symm (finRotate n s) := by
  rw [thinRowLoop, EmptyRectPair.transpose_fst, ToroidalRect.transpose_east,
    ToroidalRect.north_eq, thinColLoop_fst_src, thinColLoop_fst_east]

/-- Western column of the second rectangle in `thinRowLoop hn x s` is `x.symm (finRotate n s)`. -/
@[simp, grind =] lemma thinRowLoop_snd_west {n : ℕ} (hn : 2 ≤ n) (x : Equiv.Perm (Fin n))
    (s : Fin n) :
    (thinRowLoop hn x s).snd.west = x.symm (finRotate n s) := by
  rw [thinRowLoop, EmptyRectPair.transpose_snd, ToroidalRect.transpose_west,
    ToroidalRect.south_eq, EmptyRectPair.snd_src, thinColLoop_fst_dst, thinColLoop_snd_west,
    Equiv.Perm.mul_apply, Equiv.swap_apply_left]

/-- Eastern column of the second rectangle in `thinRowLoop hn x s` is `x.symm s`. -/
@[simp, grind =] lemma thinRowLoop_snd_east {n : ℕ} (hn : 2 ≤ n) (x : Equiv.Perm (Fin n))
    (s : Fin n) :
    (thinRowLoop hn x s).snd.east = x.symm s := by
  rw [thinRowLoop, EmptyRectPair.transpose_snd, ToroidalRect.transpose_east,
    ToroidalRect.north_eq, EmptyRectPair.snd_src, thinColLoop_fst_dst, thinColLoop_snd_east,
    Equiv.Perm.mul_apply, Equiv.swap_apply_right]

/-- Southern row of the first rectangle in `thinRowLoop hn x s` is `s`. -/
@[grind =] lemma thinRowLoop_fst_south {n : ℕ} (hn : 2 ≤ n) (x : Equiv.Perm (Fin n)) (s : Fin n) :
    (thinRowLoop hn x s).fst.south = s := by
  rw [ToroidalRect.south_eq, thinRowLoop_fst_src, thinRowLoop_fst_west, Equiv.apply_symm_apply]

/-- Northern row of the first rectangle in `thinRowLoop hn x s` is `finRotate n s`. -/
@[grind =] lemma thinRowLoop_fst_north {n : ℕ} (hn : 2 ≤ n) (x : Equiv.Perm (Fin n)) (s : Fin n) :
    (thinRowLoop hn x s).fst.north = finRotate n s := by
  rw [ToroidalRect.north_eq, thinRowLoop_fst_src, thinRowLoop_fst_east, Equiv.apply_symm_apply]

/-- Southern row of the second rectangle in `thinRowLoop hn x s` is `s`. -/
@[grind =] lemma thinRowLoop_snd_south {n : ℕ} (hn : 2 ≤ n) (x : Equiv.Perm (Fin n)) (s : Fin n) :
    (thinRowLoop hn x s).snd.south = s := by
  rw [thinRowLoop, EmptyRectPair.transpose_snd, ToroidalRect.transpose_south, thinColLoop_snd_west]

/-- Northern row of the second rectangle in `thinRowLoop hn x s` is `finRotate n s`. -/
@[grind =] lemma thinRowLoop_snd_north {n : ℕ} (hn : 2 ≤ n) (x : Equiv.Perm (Fin n)) (s : Fin n) :
    (thinRowLoop hn x s).snd.north = finRotate n s := by
  rw [thinRowLoop, EmptyRectPair.transpose_snd, ToroidalRect.transpose_north, thinColLoop_snd_east]

/-- Every `PaperLib.Combinatorics.Grid.thinRowLoop` satisfies
`PaperLib.Combinatorics.Grid.IsThinRowPair`. -/
lemma isThinRowPair_thinRowLoop {n : ℕ} (hn : 2 ≤ n) (x : Equiv.Perm (Fin n)) (s : Fin n) :
    IsThinRowPair (thinRowLoop hn x s) := by
  rw [isThinRowPair_iff_transpose, thinRowLoop_transpose]
  exact isThinColPair_thinColLoop hn x.symm s

/-! ### Square multiplicities, classification, and loop enumeration -/

/-- A thin vertical column annulus `p` has combined square multiplicity `1` along column
`p.fst.west` and `0` elsewhere. -/
lemma pairSquareMult_of_isThinColPair {n : ℕ} {p : EmptyRectPair n} (hp : IsThinColPair p)
    (col row : Fin n) :
    p.pairSquareMult col row = if col = p.fst.west then 1 else 0 := by
  rcases hp with ⟨_, hw, he, hrot⟩
  have hcol : cyclicIco p.fst.west p.fst.east = {p.fst.west} := by
    rw [hrot]
    exact cyclicIco_eq_singleton_of_finRotate (hrot ▸ p.fst.west_ne_east)
  have hs₂ : p.snd.south = p.fst.north := by
    rw [ToroidalRect.south_eq, p.snd_src, hw, p.fst.dst_west]
  have hn₂ : p.snd.north = p.fst.south := by
    rw [ToroidalRect.north_eq, p.snd_src, he, p.fst.dst_east]
  have hrow_disj := Finset.disjoint_left.mp (disjoint_cyclicIco p.fst.south p.fst.north)
  simp only [EmptyRectPair.pairSquareMult_eq_ite,
    ToroidalRect.containsSquare_iff, hw, he, hcol, hs₂, hn₂, Finset.mem_singleton]
  by_cases hc : col = p.fst.west
  · subst hc
    by_cases hr : row ∈ cyclicIco p.fst.south p.fst.north
    · simp only [hr, hrow_disj hr, true_and, ↓reduceIte]
    · have hr' : row ∈ cyclicIco p.fst.north p.fst.south :=
        (mem_cyclicIco_symm_iff p.fst.south_ne_north).mpr hr
      simp only [hr, hr', true_and, ↓reduceIte]
  · simp only [hc, false_and, ↓reduceIte]

/-- A thin horizontal row annulus `p` has combined square multiplicity `1` along row
`p.fst.south` and `0` elsewhere. -/
lemma pairSquareMult_of_isThinRowPair {n : ℕ} {p : EmptyRectPair n} (hp : IsThinRowPair p)
    (col row : Fin n) :
    p.pairSquareMult col row = if row = p.fst.south then 1 else 0 := by
  conv_lhs => rw [← p.transpose_transpose, EmptyRectPair.pairSquareMult_transpose]
  rw [pairSquareMult_of_isThinColPair (isThinRowPair_iff_transpose.mp hp)]
  exact if_congr (by rw [EmptyRectPair.transpose_fst, ToroidalRect.transpose_west]) rfl rfl

/-- Any empty loop whose two rectangles share the same ordered vertical boundaries `(west, east)`
is a thin vertical column annulus. -/
lemma isThinColPair_of_same_west_east {n : ℕ} {p : EmptyRectPair n} (hd : p.dst = p.src)
    (hw : p.snd.west = p.fst.west) (he : p.snd.east = p.fst.east) : IsThinColPair p := by
  refine ⟨hd, hw, he, (cyclicIoo_eq_empty_iff p.fst.west_ne_east).mp ?_⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  intro c hc
  have hcw : c ≠ p.fst.west := (mem_cyclicIoo.mp hc).2
  have hce : c ≠ p.fst.east := fun h ↦ right_notMem_cyclicIoo _ _ (h ▸ hc)
  have hcs : p.fst.src c ≠ p.fst.south := p.fst.src.injective.ne hcw
  have hcn : p.fst.src c ≠ p.fst.north := p.fst.src.injective.ne hce
  by_cases hr : p.fst.src c ∈ cyclicIco p.fst.south p.fst.north
  · exact ToroidalRect.isEmpty_iff_forall.mp p.fst_isEmpty c ⟨hc, mem_cyclicIoo.mpr ⟨hr, hcs⟩⟩
  · have hr' : p.fst.src c ∈ cyclicIco p.fst.north p.fst.south :=
      (mem_cyclicIco_symm_iff p.fst.south_ne_north).mpr hr
    have hs₂ : p.snd.south = p.fst.north := by
      rw [ToroidalRect.south_eq, p.snd_src, hw, p.fst.dst_west]
    have hn₂ : p.snd.north = p.fst.south := by
      rw [ToroidalRect.north_eq, p.snd_src, he, p.fst.dst_east]
    have hval : p.snd.src c = p.fst.src c := by rw [p.snd_src, p.fst.dst_apply_of_ne hcw hce]
    exact ToroidalRect.isEmpty_iff_forall.mp p.snd_isEmpty c
      ⟨by rwa [hw, he], by rw [hs₂, hn₂, hval]; exact mem_cyclicIoo.mpr ⟨hr', hcn⟩⟩

/-- Every composable two-step empty loop (`p.dst = p.src`) is either a width-`1` vertical column
annulus or a height-`1` horizontal row annulus. -/
theorem loop_classification {n : ℕ} {p : EmptyRectPair n} (h : p.dst = p.src) :
    IsThinColPair p ∨ IsThinRowPair p := by
  rcases p.dst_eq_src_iff.mp h with ⟨hw, he⟩ | ⟨hw, he⟩
  · exact Or.inl (isThinColPair_of_same_west_east h hw he)
  · refine Or.inr (isThinRowPair_iff_transpose.mpr (isThinColPair_of_same_west_east ?_ ?_ ?_))
    · exact congrArg Equiv.symm h
    · simp only [EmptyRectPair.transpose_snd, EmptyRectPair.transpose_fst,
        ToroidalRect.transpose_west, ToroidalRect.south_eq, p.snd_src, hw, p.fst.dst_east]
    · simp only [EmptyRectPair.transpose_snd, EmptyRectPair.transpose_fst,
        ToroidalRect.transpose_east, ToroidalRect.north_eq, p.snd_src, he, p.fst.dst_west]

/-- Every thin vertical column annulus `p` equals `thinColLoop` at `p.src` and `p.fst.west`. -/
lemma eq_thinColLoop_of_isThinColPair {n : ℕ} {p : EmptyRectPair n} (hp : IsThinColPair p) :
    p = thinColLoop p.fst.grid_two_le p.src p.fst.west := by
  rcases hp with ⟨_, hw, he, hrot⟩
  exact EmptyRectPair.ext_endpoints rfl (by rw [thinColLoop_fst_west])
    (by rw [thinColLoop_fst_east, hrot]) (by rw [thinColLoop_snd_west, hw])
    (by rw [thinColLoop_snd_east, he, hrot])

/-- Every thin horizontal row annulus `p` equals `thinRowLoop` at `p.src` and `p.fst.south`. -/
lemma eq_thinRowLoop_of_isThinRowPair {n : ℕ} {p : EmptyRectPair n} (hp : IsThinRowPair p) :
    p = thinRowLoop p.fst.grid_two_le p.src p.fst.south := by
  have htr := eq_thinColLoop_of_isThinColPair (isThinRowPair_iff_transpose.mp hp)
  rw [EmptyRectPair.transpose_src, EmptyRectPair.transpose_fst,
    ToroidalRect.transpose_west] at htr
  have htr' := congrArg EmptyRectPair.transpose htr
  rw [EmptyRectPair.transpose_transpose] at htr'
  exact htr'

/-- Canonical bijection between `Fin n ⊕ Fin n` (vertical column index or horizontal row index)
and all composable two-step empty loops from `x` to `x`. -/
def emptyLoopEquiv {n : ℕ} (hn : 2 ≤ n) (x : Equiv.Perm (Fin n)) :
    Fin n ⊕ Fin n ≃ {p : EmptyRectPair n // p.src = x ∧ p.dst = x} where
  toFun
    | Sum.inl w => ⟨thinColLoop hn x w, rfl, thinColLoop_dst hn x w⟩
    | Sum.inr s => ⟨thinRowLoop hn x s, thinRowLoop_src hn x s, thinRowLoop_dst hn x s⟩
  invFun p :=
    if IsThinColPair p.1 then Sum.inl p.1.fst.west else Sum.inr p.1.fst.south
  left_inv
    | Sum.inl w => by
      simp only [isThinColPair_thinColLoop hn x w, ↓reduceIte, thinColLoop_fst_west]
    | Sum.inr s => by
      have hnc : ¬ IsThinColPair (thinRowLoop hn x s) :=
        (isThinRowPair_thinRowLoop hn x s).not_isThinColPair
      simp only [hnc, ↓reduceIte, thinRowLoop_fst_south]
  right_inv p := by
    rcases p with ⟨p, hsrc, hdst⟩
    have hloop : p.dst = p.src := hdst.trans hsrc.symm
    rcases loop_classification hloop with hc | hr
    · simp only [hc, ↓reduceIte, Subtype.mk.injEq]
      have heq := eq_thinColLoop_of_isThinColPair hc
      subst hsrc
      exact heq.symm
    · have hnc : ¬ IsThinColPair p := hr.not_isThinColPair
      simp only [hnc, ↓reduceIte, Subtype.mk.injEq]
      have heq := eq_thinRowLoop_of_isThinRowPair hr
      subst hsrc
      exact heq.symm

/-- Forward application of `PaperLib.Combinatorics.Grid.emptyLoopEquiv` on `Sum.inl w`. -/
@[simp, grind =] lemma emptyLoopEquiv_inl {n : ℕ} (hn : 2 ≤ n) (x : Equiv.Perm (Fin n))
    (w : Fin n) :
    (emptyLoopEquiv hn x (Sum.inl w)).1 = thinColLoop hn x w := by
  unfold emptyLoopEquiv
  rfl

/-- Forward application of `PaperLib.Combinatorics.Grid.emptyLoopEquiv` on `Sum.inr s`. -/
@[simp, grind =] lemma emptyLoopEquiv_inr {n : ℕ} (hn : 2 ≤ n) (x : Equiv.Perm (Fin n))
    (s : Fin n) :
    (emptyLoopEquiv hn x (Sum.inr s)).1 = thinRowLoop hn x s := by
  unfold emptyLoopEquiv
  rfl

/-- Inverse application of `PaperLib.Combinatorics.Grid.emptyLoopEquiv`. -/
@[simp, grind =] lemma emptyLoopEquiv_symm_apply {n : ℕ} (hn : 2 ≤ n) (x : Equiv.Perm (Fin n))
    (p : {p : EmptyRectPair n // p.src = x ∧ p.dst = x}) :
    (emptyLoopEquiv hn x).symm p =
      if IsThinColPair p.1 then Sum.inl p.1.fst.west else Sum.inr p.1.fst.south := by
  unfold emptyLoopEquiv
  rfl

/-- For `2 ≤ n` and any grid state `x`, there are `2 * n` composable two-step empty loops in
`emptyRectPairsBetween x x`. -/
@[simp, grind =] theorem card_emptyRectPairsBetween_self {n : ℕ} (hn : 2 ≤ n)
    (x : Equiv.Perm (Fin n)) :
    (emptyRectPairsBetween x x).card = 2 * n := by
  have heq : {p : EmptyRectPair n // p ∈ emptyRectPairsBetween x x} ≃ Fin n ⊕ Fin n :=
    (Equiv.subtypeEquivRight fun p ↦ mem_emptyRectPairsBetween).trans (emptyLoopEquiv hn x).symm
  have hcard := Fintype.card_congr heq
  simp only [Fintype.card_coe, Fintype.card_sum, Fintype.card_fin] at hcard
  omega

/-! ### Marking counts and unit-marking loops -/

/-- Every composable two-step empty loop has combined marking count equal to `1` for any marking
permutation `P`. -/
theorem pairMarkingCount_eq_one_of_dst_eq_src {n : ℕ} {p : EmptyRectPair n} (h : p.dst = p.src)
    (P : Equiv.Perm (Fin n)) : p.pairMarkingCount P = 1 := by
  rw [EmptyRectPair.pairMarkingCount_eq_sum]
  rcases loop_classification h with hc | hr
  · simp_rw [pairSquareMult_of_isThinColPair hc]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp_rw [pairSquareMult_of_isThinRowPair hr]
    rw [Equiv.sum_comp P (fun r ↦ if r = p.fst.south then (1 : ℕ) else 0)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- No composable two-step empty loop avoids a full marking permutation `X`. -/
theorem not_markingCount_eq_zero_of_loop {n : ℕ} {p : EmptyRectPair n} (h : p.dst = p.src)
    (X : Equiv.Perm (Fin n)) : ¬ (p.fst.markingCount X = 0 ∧ p.snd.markingCount X = 0) := by
  rintro ⟨h1, h2⟩
  have hone := pairMarkingCount_eq_one_of_dst_eq_src h X
  rw [EmptyRectPair.pairMarkingCount_def, h1, h2] at hone
  omega

/-- Predicate asserting that a two-step empty rectangle pair `p` intersects the marking
permutation `X` in the single square `(k, X k)` with multiplicity `1` and avoids all other `X`
markings. -/
def HasUnitMarkingAt {n : ℕ} (X : Equiv.Perm (Fin n)) (k : Fin n) (p : EmptyRectPair n) : Prop :=
  ∀ c : Fin n, p.pairSquareMult c (X c) = if c = k then 1 else 0

/-- Characterization of `PaperLib.Combinatorics.Grid.HasUnitMarkingAt`. -/
lemma hasUnitMarkingAt_iff {n : ℕ} {X : Equiv.Perm (Fin n)} {k : Fin n}
    {p : EmptyRectPair n} :
    HasUnitMarkingAt X k p ↔ ∀ c : Fin n, p.pairSquareMult c (X c) = if c = k then 1 else 0 :=
  Iff.rfl

/-- Combined square multiplicity of `(c, X c)` for a pair satisfying `HasUnitMarkingAt X k p`. -/
lemma HasUnitMarkingAt.pairSquareMult_eq {n : ℕ} {X : Equiv.Perm (Fin n)} {k : Fin n}
    {p : EmptyRectPair n} (hp : HasUnitMarkingAt X k p) (c : Fin n) :
    p.pairSquareMult c (X c) = if c = k then 1 else 0 :=
  hp c

/-- A pair satisfying `HasUnitMarkingAt X k` covers the marked square `(k, X k)` with
multiplicity `1`. -/
lemma HasUnitMarkingAt.pairSquareMult_self {n : ℕ} {X : Equiv.Perm (Fin n)} {k : Fin n}
    {p : EmptyRectPair n} (hp : HasUnitMarkingAt X k p) :
    p.pairSquareMult k (X k) = 1 := by
  simp only [hp.pairSquareMult_eq, ↓reduceIte]

/-- A pair satisfying `HasUnitMarkingAt X k` has multiplicity `0` at `(c, X c)` whenever
`c ≠ k`. -/
lemma HasUnitMarkingAt.pairSquareMult_of_ne {n : ℕ} {X : Equiv.Perm (Fin n)} {k : Fin n}
    {p : EmptyRectPair n} (hp : HasUnitMarkingAt X k p) {c : Fin n} (hc : c ≠ k) :
    p.pairSquareMult c (X c) = 0 := by
  simp only [hp.pairSquareMult_eq, hc, ↓reduceIte]

/-- Any pair satisfying `HasUnitMarkingAt X k` has total marking count `1` for `X`. -/
lemma HasUnitMarkingAt.pairMarkingCount_eq_one {n : ℕ} {X : Equiv.Perm (Fin n)} {k : Fin n}
    {p : EmptyRectPair n} (hp : HasUnitMarkingAt X k p) :
    p.pairMarkingCount X = 1 := by
  rw [EmptyRectPair.pairMarkingCount_eq_sum]
  simp_rw [hp.pairSquareMult_eq]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Decidability of `PaperLib.Combinatorics.Grid.HasUnitMarkingAt`. -/
instance instDecidableHasUnitMarkingAt {n : ℕ} (X : Equiv.Perm (Fin n)) (k : Fin n)
    (p : EmptyRectPair n) : Decidable (HasUnitMarkingAt X k p) :=
  decidable_of_iff' _ hasUnitMarkingAt_iff

/-- `HasUnitMarkingAt X k` is preserved by `emptyPairInvolution`. -/
lemma hasUnitMarkingAt_emptyPairInvolution {n : ℕ} (X : Equiv.Perm (Fin n)) (k : Fin n)
    (p : EmptyRectPair n) :
    HasUnitMarkingAt X k (emptyPairInvolution p) ↔ HasUnitMarkingAt X k p := by
  simp_rw [hasUnitMarkingAt_iff, pairSquareMult_emptyPairInvolution]

/-- Evaluation of `pairSquareMult` of `thinColLoop hn x k` along any marking permutation `O`. -/
lemma pairSquareMult_thinColLoop_marking {n : ℕ} (hn : 2 ≤ n) (x O : Equiv.Perm (Fin n))
    (k c : Fin n) :
    (thinColLoop hn x k).pairSquareMult c (O c) = if c = k then 1 else 0 := by
  rw [pairSquareMult_of_isThinColPair (isThinColPair_thinColLoop hn x k) c (O c),
    thinColLoop_fst_west]

/-- Evaluation of `pairSquareMult` of `thinRowLoop hn x s` along any marking permutation `O`. -/
lemma pairSquareMult_thinRowLoop_marking {n : ℕ} (hn : 2 ≤ n) (x O : Equiv.Perm (Fin n))
    (s c : Fin n) :
    (thinRowLoop hn x s).pairSquareMult c (O c) = if c = O.symm s then 1 else 0 := by
  rw [pairSquareMult_of_isThinRowPair (isThinRowPair_thinRowLoop hn x s), thinRowLoop_fst_south]
  simp only [← Equiv.eq_symm_apply]

/-- A thin vertical column loop `thinColLoop hn x w` has unit `X`-marking at `k` iff `w = k`. -/
lemma hasUnitMarkingAt_thinColLoop_iff {n : ℕ} (hn : 2 ≤ n) (x X : Equiv.Perm (Fin n))
    (w k : Fin n) :
    HasUnitMarkingAt X k (thinColLoop hn x w) ↔ w = k := by
  rw [hasUnitMarkingAt_iff]
  constructor
  · intro h
    have hk := h k
    rw [pairSquareMult_thinColLoop_marking] at hk
    by_contra hne
    simp only [↓reduceIte, Ne.symm hne] at hk
    omega
  · rintro rfl c
    exact pairSquareMult_thinColLoop_marking hn x X w c

/-- A thin horizontal row loop `thinRowLoop hn x s` has unit `X`-marking at `k` iff `s = X k`. -/
lemma hasUnitMarkingAt_thinRowLoop_iff {n : ℕ} (hn : 2 ≤ n) (x X : Equiv.Perm (Fin n))
    (s k : Fin n) :
    HasUnitMarkingAt X k (thinRowLoop hn x s) ↔ s = X k := by
  rw [hasUnitMarkingAt_iff]
  constructor
  · intro h
    have hk := h k
    rw [pairSquareMult_thinRowLoop_marking] at hk
    by_contra hne
    have hk' : k ≠ X.symm s := fun heq ↦ hne (by rw [heq, Equiv.apply_symm_apply])
    simp only [↓reduceIte, hk'] at hk
    omega
  · rintro rfl c
    rw [pairSquareMult_thinRowLoop_marking, Equiv.symm_apply_apply]

/-- Canonical two-element parameterization (`Bool ≃ ...`) of composable two-step empty loops from
`x` to `x` satisfying `HasUnitMarkingAt X k`, sending `false` to the column-`k` vertical annulus
and `true` to the row-`(X k)` horizontal annulus. -/
def unitMarkingLoopEquiv {n : ℕ} (hn : 2 ≤ n) (x X : Equiv.Perm (Fin n)) (k : Fin n) :
    Bool ≃ {p : EmptyRectPair n // p.src = x ∧ p.dst = x ∧ HasUnitMarkingAt X k p} where
  toFun
    | false => ⟨thinColLoop hn x k, rfl, thinColLoop_dst hn x k,
        (hasUnitMarkingAt_thinColLoop_iff hn x X k k).mpr rfl⟩
    | true => ⟨thinRowLoop hn x (X k), thinRowLoop_src hn x (X k), thinRowLoop_dst hn x (X k),
        (hasUnitMarkingAt_thinRowLoop_iff hn x X (X k) k).mpr rfl⟩
  invFun p := !decide (IsThinColPair p.1)
  left_inv
    | false => by simp only [decide_eq_true (isThinColPair_thinColLoop hn x k), Bool.not_true]
    | true => by
      have hnc : ¬ IsThinColPair (thinRowLoop hn x (X k)) :=
        (isThinRowPair_thinRowLoop hn x (X k)).not_isThinColPair
      simp only [decide_eq_false hnc, Bool.not_false]
  right_inv p := by
    rcases p with ⟨p, hsrc, hdst, hunit⟩
    have hloop : p.dst = p.src := hdst.trans hsrc.symm
    rcases loop_classification hloop with hc | hr
    · simp only [decide_eq_true hc, Bool.not_true, Subtype.mk.injEq]
      have hp_eq : p = thinColLoop hn x p.fst.west := by
        have := eq_thinColLoop_of_isThinColPair hc
        subst hsrc
        exact this
      rw [hp_eq] at hunit
      have hw : p.fst.west = k := (hasUnitMarkingAt_thinColLoop_iff hn x X p.fst.west k).mp hunit
      rw [← hw]
      exact hp_eq.symm
    · have hnc : ¬ IsThinColPair p := hr.not_isThinColPair
      simp only [decide_eq_false hnc, Bool.not_false, Subtype.mk.injEq]
      have hp_eq : p = thinRowLoop hn x p.fst.south := by
        have := eq_thinRowLoop_of_isThinRowPair hr
        subst hsrc
        exact this
      rw [hp_eq] at hunit
      have hs : p.fst.south = X k :=
        (hasUnitMarkingAt_thinRowLoop_iff hn x X p.fst.south k).mp hunit
      rw [← hs]
      exact hp_eq.symm

/-- Forward application of `PaperLib.Combinatorics.Grid.unitMarkingLoopEquiv` at `false`. -/
@[simp, grind =] lemma unitMarkingLoopEquiv_false {n : ℕ} (hn : 2 ≤ n) (x X : Equiv.Perm (Fin n))
    (k : Fin n) :
    (unitMarkingLoopEquiv hn x X k false).1 = thinColLoop hn x k := by
  unfold unitMarkingLoopEquiv
  rfl

/-- Forward application of `PaperLib.Combinatorics.Grid.unitMarkingLoopEquiv` at `true`. -/
@[simp, grind =] lemma unitMarkingLoopEquiv_true {n : ℕ} (hn : 2 ≤ n) (x X : Equiv.Perm (Fin n))
    (k : Fin n) :
    (unitMarkingLoopEquiv hn x X k true).1 = thinRowLoop hn x (X k) := by
  unfold unitMarkingLoopEquiv
  rfl

/-- Inverse application of `PaperLib.Combinatorics.Grid.unitMarkingLoopEquiv`. -/
@[simp, grind =] lemma unitMarkingLoopEquiv_symm_apply {n : ℕ} (hn : 2 ≤ n)
    (x X : Equiv.Perm (Fin n)) (k : Fin n)
    (p : {p : EmptyRectPair n // p.src = x ∧ p.dst = x ∧ HasUnitMarkingAt X k p}) :
    (unitMarkingLoopEquiv hn x X k).symm p = !decide (IsThinColPair p.1) := by
  unfold unitMarkingLoopEquiv
  rfl

/-- Characterization of when the inverse of `unitMarkingLoopEquiv` returns `false` (thin column
annulus). -/
lemma unitMarkingLoopEquiv_symm_eq_false_iff {n : ℕ} (hn : 2 ≤ n) (x X : Equiv.Perm (Fin n))
    (k : Fin n) (p : {p : EmptyRectPair n // p.src = x ∧ p.dst = x ∧ HasUnitMarkingAt X k p}) :
    (unitMarkingLoopEquiv hn x X k).symm p = false ↔ IsThinColPair p.1 := by
  simp only [unitMarkingLoopEquiv_symm_apply, Bool.not_eq_false', decide_eq_true_eq]

/-- Characterization of when the inverse of `unitMarkingLoopEquiv` returns `true` (thin row
annulus). -/
lemma unitMarkingLoopEquiv_symm_eq_true_iff {n : ℕ} (hn : 2 ≤ n) (x X : Equiv.Perm (Fin n))
    (k : Fin n) (p : {p : EmptyRectPair n // p.src = x ∧ p.dst = x ∧ HasUnitMarkingAt X k p}) :
    (unitMarkingLoopEquiv hn x X k).symm p = true ↔ IsThinRowPair p.1 := by
  rw [unitMarkingLoopEquiv_symm_apply, Bool.not_eq_true', decide_eq_false_iff_not]
  refine ⟨fun hnc ↦ ?_, IsThinRowPair.not_isThinColPair⟩
  exact (loop_classification (p.2.2.1.trans p.2.1.symm)).resolve_left hnc

/-- When the `X` and `O` marking permutations are disjoint (`∀ c, X c ≠ O c`), the column index
`O.symm (X k)` of the unique `O` marking in row `X k` is distinct from `k`. -/
lemma symm_apply_ne_self_of_disjoint {n : ℕ} {X O : Equiv.Perm (Fin n)}
    (hdisj : ∀ c : Fin n, X c ≠ O c) (k : Fin n) : O.symm (X k) ≠ k :=
  (Equiv.symm_apply_eq O).not.mpr (hdisj k)

/-- For `2 ≤ n`, `EmptyRectPair n` is nontrivial, witnessed by distinct thin column and thin row
annulus loops. -/
theorem nontrivial_emptyRectPair {n : ℕ} (hn : 2 ≤ n) : Nontrivial (EmptyRectPair n) :=
  let z : Fin n := ⟨0, by omega⟩
  ⟨⟨thinColLoop hn 1 z, thinRowLoop hn 1 z, fun h ↦
    (isThinColPair_thinColLoop hn 1 z).not_isThinRowPair
      (h ▸ isThinRowPair_thinRowLoop hn 1 z)⟩⟩

-- Non-vacuity and non-tautology sanity checks on the nontrivial carrier `EmptyRectPair 3`.
example : Nontrivial (EmptyRectPair 3) ∧ ∃ p : EmptyRectPair 3, IsThinColPair p :=
  ⟨nontrivial_emptyRectPair (by decide), thinColLoop (by decide) 1 0,
    isThinColPair_thinColLoop (by decide) 1 0⟩

example : ∃ p : EmptyRectPair 3, ¬ IsThinColPair p :=
  ⟨thinRowLoop (by decide) 1 0, (isThinRowPair_thinRowLoop (by decide) 1 0).not_isThinColPair⟩

example : Nontrivial (EmptyRectPair 3) ∧ ∃ p : EmptyRectPair 3, IsThinRowPair p :=
  ⟨nontrivial_emptyRectPair (by decide), thinRowLoop (by decide) 1 0,
    isThinRowPair_thinRowLoop (by decide) 1 0⟩

example : ∃ p : EmptyRectPair 3, ¬ IsThinRowPair p :=
  ⟨thinColLoop (by decide) 1 0, (isThinColPair_thinColLoop (by decide) 1 0).not_isThinRowPair⟩

example : Nontrivial (EmptyRectPair 3) ∧ ∃ p : EmptyRectPair 3, HasUnitMarkingAt 1 0 p :=
  ⟨nontrivial_emptyRectPair (by decide), thinColLoop (by decide) 1 0,
    (hasUnitMarkingAt_thinColLoop_iff (by decide) 1 1 0 0).mpr rfl⟩

example : ∃ p : EmptyRectPair 3, ¬ HasUnitMarkingAt 1 0 p :=
  ⟨thinColLoop (by decide) 1 1, by rw [hasUnitMarkingAt_thinColLoop_iff]; decide⟩

end EmptyLoopClassification

end PaperLib.Combinatorics.Grid

end
