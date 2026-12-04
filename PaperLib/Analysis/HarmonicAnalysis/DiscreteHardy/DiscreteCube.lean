/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Group.Int

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Axis-Aligned Discrete Cubes and $\ell^\infty$ Geometry on $\mathbb{Z}^N$

This module defines the lattice $\ell^\infty$ norm and distance on $\mathbb{Z}^N$ together with
axis-aligned discrete cubes `DiscreteCube N`, their cardinality, translations, dilations, centered
cubes, and enclosing cubes, proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.DiscreteHardy.ellInfNorm`, `PaperLib.DiscreteHardy.ellInfDist`: the $\ell^\infty$
  norm and distance on $\mathbb{Z}^N$.
* `PaperLib.DiscreteHardy.DiscreteCube`: axis-aligned discrete cubes in $\mathbb{Z}^N$ with
  positive side length.

## Main results

* `PaperLib.DiscreteHardy.DiscreteCube.card_eq_side_pow`: cardinality $|Q| = \mathrm{side}(Q)^N$.
* `PaperLib.DiscreteHardy.DiscreteCube.subset_dilate`,
  `PaperLib.DiscreteHardy.DiscreteCube.subset_enclosing_left`,
  `PaperLib.DiscreteHardy.DiscreteCube.subset_enclosing_right`: containment lemmas for dilations
  and enclosing cubes.

## References

* [S. Boza and M. J. Carro, *Discrete Hardy spaces*, Studia Math. **129** (1998), 31--50]
* [E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton Univ. Press, 1993, Chapter III]

## Tags

discrete cube, lattice norm, discrete harmonic analysis
-/

public section

open Finset

namespace PaperLib.DiscreteHardy

/-! ### Lattice norm and discrete cubes -/

/-- The $\ell^\infty$ norm on $\mathbb{Z}^N$. -/
@[expose]
def ellInfNorm {N : ℕ} (k : Fin N → ℤ) : ℕ :=
  Finset.univ.sup fun i => (k i).natAbs

lemma ellInfNorm_eq_sup {N : ℕ} (k : Fin N → ℤ) :
    ellInfNorm k = Finset.univ.sup fun i => (k i).natAbs := rfl

@[simp]
lemma ellInfNorm_zero (N : ℕ) : ellInfNorm (0 : Fin N → ℤ) = 0 := by
  simp [ellInfNorm]

@[simp]
lemma ellInfNorm_neg {N : ℕ} (k : Fin N → ℤ) : ellInfNorm (-k) = ellInfNorm k := by
  simp [ellInfNorm, Int.natAbs_neg]

lemma natAbs_le_ellInfNorm {N : ℕ} (k : Fin N → ℤ) (i : Fin N) :
    (k i).natAbs ≤ ellInfNorm k :=
  Finset.le_sup (f := fun j => (k j).natAbs) (Finset.mem_univ i)

lemma ellInfNorm_add_le {N : ℕ} (k m : Fin N → ℤ) :
    ellInfNorm (k + m) ≤ ellInfNorm k + ellInfNorm m := by
  refine Finset.sup_le fun i _ => ?_
  calc
    (k i + m i).natAbs ≤ (k i).natAbs + (m i).natAbs := Int.natAbs_add_le (k i) (m i)
    _ ≤ ellInfNorm k + ellInfNorm m :=
      add_le_add (natAbs_le_ellInfNorm k i) (natAbs_le_ellInfNorm m i)

/-- The $\ell^\infty$ distance between two lattice points in $\mathbb{Z}^N$. -/
@[expose]
def ellInfDist {N : ℕ} (k m : Fin N → ℤ) : ℕ :=
  ellInfNorm (k - m)

lemma ellInfDist_eq_ellInfNorm {N : ℕ} (k m : Fin N → ℤ) :
    ellInfDist k m = ellInfNorm (k - m) := rfl

lemma ellInfDist_eq_sup {N : ℕ} (k m : Fin N → ℤ) :
    ellInfDist k m = Finset.univ.sup fun i => (k i - m i).natAbs := rfl

@[simp]
lemma ellInfDist_sub_zero {N : ℕ} (k m : Fin N → ℤ) :
    ellInfDist (k - m) 0 = ellInfDist k m := by
  simp [ellInfDist]

lemma natAbs_sub_le_ellInfDist {N : ℕ} (k m : Fin N → ℤ) (i : Fin N) :
    (k i - m i).natAbs ≤ ellInfDist k m :=
  natAbs_le_ellInfNorm (k - m) i

lemma ellInfDist_fin1_eq_natAbs (k m : Fin 1 → ℤ) :
    ellInfDist k m = (k 0 - m 0).natAbs := by
  simp [ellInfDist, ellInfNorm]

@[simp]
lemma ellInfDist_self {N : ℕ} (k : Fin N → ℤ) : ellInfDist k k = 0 := by
  simp [ellInfDist]

lemma ellInfDist_comm {N : ℕ} (k m : Fin N → ℤ) : ellInfDist k m = ellInfDist m k := by
  simpa [ellInfDist, neg_sub] using ellInfNorm_neg (m - k)

lemma ellInfDist_triangle {N : ℕ} (k m n : Fin N → ℤ) :
    ellInfDist k n ≤ ellInfDist k m + ellInfDist m n := by
  simpa [ellInfDist, sub_add_sub_cancel] using ellInfNorm_add_le (k - m) (m - n)

/-- An axis-aligned discrete cube in $\mathbb{Z}^N$ with corner `corner` and positive side
length `side`. -/
@[ext]
structure DiscreteCube (N : ℕ) where
  /-- Minimum coordinate in each axis. -/
  corner : Fin N → ℤ
  /-- Number of lattice points along each axis. -/
  side : ℕ
  /-- Every discrete cube is nonempty (`side ≥ 1`). -/
  side_pos : 0 < side

namespace DiscreteCube

variable {N : ℕ}

/-- The underlying finite set of lattice points of a discrete cube. -/
@[expose]
def toFinset (Q : DiscreteCube N) : Finset (Fin N → ℤ) :=
  Fintype.piFinset fun i => Finset.Ico (Q.corner i) (Q.corner i + Q.side)

instance : Membership (Fin N → ℤ) (DiscreteCube N) where
  mem Q k := k ∈ Q.toFinset

lemma mem_iff {Q : DiscreteCube N} {k : Fin N → ℤ} :
    k ∈ Q ↔ ∀ i, Q.corner i ≤ k i ∧ k i < Q.corner i + Q.side := by
  change k ∈ Q.toFinset ↔ _
  simp [toFinset, Fintype.mem_piFinset, Finset.mem_Ico]

@[simp]
lemma mem_toFinset {Q : DiscreteCube N} {k : Fin N → ℤ} :
    k ∈ Q.toFinset ↔ k ∈ Q :=
  Iff.rfl

/-- Cardinality $|Q| = \mathrm{side}(Q)^N$. -/
@[expose]
def card (Q : DiscreteCube N) : ℕ :=
  Q.toFinset.card

lemma card_eq_finset_card (Q : DiscreteCube N) : Q.card = Q.toFinset.card := rfl

lemma card_eq_side_pow (Q : DiscreteCube N) : Q.card = Q.side ^ N := by
  simp [card, toFinset, Fintype.card_piFinset, Int.card_Ico]

lemma card_pos (Q : DiscreteCube N) : 0 < Q.card := by
  rw [card_eq_side_pow]
  exact pow_pos Q.side_pos N

lemma nonempty (Q : DiscreteCube N) : Q.toFinset.Nonempty :=
  Finset.card_pos.mp Q.card_pos

/-- The standard discrete cube $\{0, \dots, L - 1\}^N$. -/
@[expose]
def std (N L : ℕ) (hL : 0 < L) : DiscreteCube N where
  corner := 0
  side := L
  side_pos := hL

@[simp]
lemma std_corner (N L : ℕ) (hL : 0 < L) : (std N L hL).corner = 0 := rfl

@[simp]
lemma std_side (N L : ℕ) (hL : 0 < L) : (std N L hL).side = L := rfl

lemma mem_std_iff {L : ℕ} {hL : 0 < L} {k : Fin N → ℤ} :
    k ∈ std N L hL ↔ ∀ i, 0 ≤ k i ∧ k i < L := by
  simp [mem_iff]

/-- Translate a discrete cube by a lattice vector `v`. -/
@[expose]
def translate (Q : DiscreteCube N) (v : Fin N → ℤ) : DiscreteCube N where
  corner := Q.corner + v
  side := Q.side
  side_pos := Q.side_pos

@[simp]
lemma translate_corner (Q : DiscreteCube N) (v : Fin N → ℤ) :
    (Q.translate v).corner = Q.corner + v := rfl

@[simp]
lemma translate_side (Q : DiscreteCube N) (v : Fin N → ℤ) :
    (Q.translate v).side = Q.side := rfl

lemma mem_translate_iff {Q : DiscreteCube N} {v k : Fin N → ℤ} :
    k ∈ Q.translate v ↔ k - v ∈ Q := by
  simp only [mem_iff, translate, Pi.add_apply, Pi.sub_apply]
  constructor <;> intro h i <;> have hi := h i <;> omega

lemma card_translate (Q : DiscreteCube N) (v : Fin N → ℤ) :
    (Q.translate v).card = Q.card := by
  simp [card_eq_side_pow, translate]

/-- Symmetric dilation of a discrete cube by factor `2 * c + 1`. -/
@[expose]
def dilate (Q : DiscreteCube N) (c : ℕ) : DiscreteCube N where
  corner i := Q.corner i - (c : ℤ) * Q.side
  side := (2 * c + 1) * Q.side
  side_pos := Nat.mul_pos (Nat.succ_pos _) Q.side_pos

lemma subset_dilate (Q : DiscreteCube N) (c : ℕ) : Q.toFinset ⊆ (Q.dilate c).toFinset := by
  intro k hk
  rw [mem_toFinset, mem_iff] at hk ⊢
  intro i
  have h1 := (hk i).1
  have h2 := (hk i).2
  dsimp [dilate]
  constructor
  · have hnonneg : (0 : ℤ) ≤ (c : ℤ) * Q.side := by positivity
    linarith
  · nlinarith [Int.natCast_nonneg c, Int.natCast_nonneg Q.side]

/-- Cube centered at `k₀` of $\ell^\infty$-radius `r` (`side = 2 * r + 1`). -/
@[expose]
def centered (k₀ : Fin N → ℤ) (r : ℕ) : DiscreteCube N where
  corner i := k₀ i - r
  side := 2 * r + 1
  side_pos := Nat.succ_pos _

@[simp]
lemma centered_corner (k₀ : Fin N → ℤ) (r : ℕ) :
    (centered k₀ r).corner = fun i => k₀ i - r := rfl

@[simp]
lemma centered_side (k₀ : Fin N → ℤ) (r : ℕ) :
    (centered k₀ r).side = 2 * r + 1 := rfl

lemma mem_centered_iff {k₀ k : Fin N → ℤ} {r : ℕ} :
    k ∈ centered k₀ r ↔ ellInfDist k k₀ ≤ r := by
  rw [mem_iff, ellInfDist, ellInfNorm]
  simp only [centered, Pi.sub_apply, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]
  constructor
  · intro h i
    have hi := h i
    omega
  · intro h i
    have hi := h i
    omega

/-- An explicit enclosing discrete cube containing both `Q` and `R`. -/
@[expose]
def enclosing (Q R : DiscreteCube N) : DiscreteCube N where
  corner i := min (Q.corner i) (R.corner i)
  side :=
    max 1 <|
      Finset.univ.sup fun i =>
        (max (Q.corner i + Q.side) (R.corner i + R.side) -
          min (Q.corner i) (R.corner i)).toNat
  side_pos := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

lemma subset_enclosing_left (Q R : DiscreteCube N) :
    Q.toFinset ⊆ (Q.enclosing R).toFinset := by
  intro k hk
  rw [mem_toFinset, mem_iff] at hk ⊢
  intro i
  have h1 := (hk i).1
  have h2 := (hk i).2
  dsimp [enclosing]
  refine ⟨le_trans (min_le_left _ _) h1, ?_⟩
  have hle :
      (max (Q.corner i + Q.side) (R.corner i + R.side) -
        min (Q.corner i) (R.corner i)).toNat ≤
      max 1 (Finset.univ.sup fun j =>
        (max (Q.corner j + Q.side) (R.corner j + R.side) -
          min (Q.corner j) (R.corner j)).toNat) :=
    le_trans (Finset.le_sup (f := fun j =>
      (max (Q.corner j + Q.side) (R.corner j + R.side) -
        min (Q.corner j) (R.corner j)).toNat) (Finset.mem_univ i)) (le_max_right _ _)
  have hdiff : 0 ≤ max (Q.corner i + Q.side) (R.corner i + R.side) -
      min (Q.corner i) (R.corner i) := by
    have := Q.side_pos
    omega
  have hcast :
      max (Q.corner i + Q.side) (R.corner i + R.side) - min (Q.corner i) (R.corner i) ≤
        ((max 1 (Finset.univ.sup fun j =>
          (max (Q.corner j + Q.side) (R.corner j + R.side) -
            min (Q.corner j) (R.corner j)).toNat) : ℕ) : ℤ) := by
    have := Int.ofNat_le.mpr hle
    rwa [Int.toNat_of_nonneg hdiff] at this
  omega

lemma subset_enclosing_right (Q R : DiscreteCube N) :
    R.toFinset ⊆ (Q.enclosing R).toFinset := by
  intro k hk
  rw [mem_toFinset, mem_iff] at hk ⊢
  intro i
  have h1 := (hk i).1
  have h2 := (hk i).2
  dsimp [enclosing]
  refine ⟨le_trans (min_le_right _ _) h1, ?_⟩
  have hle :
      (max (Q.corner i + Q.side) (R.corner i + R.side) -
        min (Q.corner i) (R.corner i)).toNat ≤
      max 1 (Finset.univ.sup fun j =>
        (max (Q.corner j + Q.side) (R.corner j + R.side) -
          min (Q.corner j) (R.corner j)).toNat) :=
    le_trans (Finset.le_sup (f := fun j =>
      (max (Q.corner j + Q.side) (R.corner j + R.side) -
        min (Q.corner j) (R.corner j)).toNat) (Finset.mem_univ i)) (le_max_right _ _)
  have hdiff : 0 ≤ max (Q.corner i + Q.side) (R.corner i + R.side) -
      min (Q.corner i) (R.corner i) := by
    have := R.side_pos
    omega
  have hcast :
      max (Q.corner i + Q.side) (R.corner i + R.side) - min (Q.corner i) (R.corner i) ≤
        ((max 1 (Finset.univ.sup fun j =>
          (max (Q.corner j + Q.side) (R.corner j + R.side) -
            min (Q.corner j) (R.corner j)).toNat) : ℕ) : ℤ) := by
    have := Int.ofNat_le.mpr hle
    rwa [Int.toNat_of_nonneg hdiff] at this
  omega

end DiscreteCube

end PaperLib.DiscreteHardy
