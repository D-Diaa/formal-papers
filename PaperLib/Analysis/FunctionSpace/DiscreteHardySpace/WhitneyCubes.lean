/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DiscreteHardySpace.Atoms

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Discrete Whitney Covering

Constructs the discrete dyadic Whitney covering on `ℤ^n` (`n ≥ 1`) used in the discrete
Calderón–Zygmund atomic decomposition, together with its neighbor structure and rescaled
monomial helpers.

For any finite set `Ω : Finset (Fin n → ℤ)` and moment order `d : ℕ`, this file builds a `1`-cube
base-scale buffer `bufferedSet d Ω ⊇ Ω` (with base scale `baseScale d = 4 * (d + 1)`) and covers
it by pairwise disjoint dyadic cubes `Q = (q, s) ∈ whitneyCubes d Ω` satisfying volume bounds,
proximity to `Ωᶜ`, nested/adjacent level bounds, and uniformly bounded neighbor counts.

## Main definitions

* `dyadicCube`, `dyadicSide`, `dyadicCenter`: discrete dyadic cubes, side lengths, and centers.
* `bufferedBase`, `bufferedSet`: `1`-cube base-scale buffer containing `Ω`.
* `whitneyCubes`, `isExtCube`: discrete Whitney covering of `bufferedSet d Ω` and exterior cubes.
* `allNeighborCubes`: local neighbor cubes in `whitneyCubes d Ω` and exterior cubes.
* `supportCenter`, `supportCube`: discrete symmetric cube around a dyadic cube's center.
* `rescaledMonomial`, `polyIndexSet`: rescaled monomials and multi-indices of degree `≤ d`.

## Main results

* `subset_bufferedSet`, `card_bufferedSet_le`: `Ω ⊆ bufferedSet d Ω` and cardinality bound
  `(bufferedSet d Ω).card ≤ (3 * baseScale d) ^ n * Ω.card`.
* `whitneyCubes_disjoint`, `sum_card_whitneyCubes_le`: pairwise disjointness of Whitney cubes and
  total cardinality bound.
* `exists_outside_near_whitneyCube`: every Whitney cube has a lattice point outside `Ω` within
  `ℓ^∞`-distance `10 * dyadicSide d Q.2` of its center.
* `whitney_nested_level_le`: nested level comparison `Q₁.2 ≤ Q₂.2 + 1` when `(3/2)`-dilates meet.
* `mem_allNeighborCubes_of_dilates_meet`, `card_allNeighborCubes_le`: cubes with intersecting
  `(3/2)`-dilates belong to `allNeighborCubes`, which has cardinality at most `3 * 11 ^ n`.
* `exists_cube_containing_point`: every point in `EuclideanSpace ℝ (Fin n)` lies in the closed box
  of some Whitney or exterior cube.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Metric Set Finset

namespace PaperLib

/-! ### 1. Dyadic Cubes and Discrete Whitney Decomposition -/

public section

/-- Base side length `L₀ = 4 * (d + 1)` for discrete Whitney cubes of moment order `d`. -/
def baseScale (d : ℕ) : ℕ := 4 * (d + 1)

/-- Side length `L(s) = (4 * (d + 1)) * 2 ^ s` of a level-`s` dyadic cube. -/
def dyadicSide (d s : ℕ) : ℕ := baseScale d * 2 ^ s

/-- Discrete level-`s` dyadic cube `[q l * L, (q l + 1) * L) ∩ ℤ` in each coordinate. -/
def dyadicCube {n : ℕ} (d : ℕ) (q : Fin n → ℤ) (s : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun l : Fin n ↦
    Finset.Ico (q l * (dyadicSide d s : ℤ)) ((q l + 1) * (dyadicSide d s : ℤ))

/-- Euclidean center `c(q, s) l = q l * L + L / 2` of the dyadic cube `(q, s)`. -/
noncomputable def dyadicCenter {n : ℕ} (d : ℕ) (q : Fin n → ℤ) (s : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun l : Fin n ↦
    (q l : ℝ) * (dyadicSide d s : ℝ) + (dyadicSide d s : ℝ) / 2

/-- Parent grid index `(fun l ↦ q l / 2)` under floor (Euclidean) division by `2`. -/
def dyadicParent {n : ℕ} (q : Fin n → ℤ) : Fin n → ℤ := fun l ↦ q l / 2

/-- `k`-th dyadic ancestor of grid index `q`. -/
def dyadicAncestor {n : ℕ} (q : Fin n → ℤ) : ℕ → Fin n → ℤ
  | 0 => q
  | k + 1 => dyadicParent (dyadicAncestor q k)

@[simp]
theorem dyadicAncestor_zero {n : ℕ} (q : Fin n → ℤ) : dyadicAncestor q 0 = q := by rfl

/-- Base-level grid index of a lattice site `j : Fin n → ℤ`. -/
def gridIndex {n : ℕ} (d : ℕ) (j : Fin n → ℤ) : Fin n → ℤ :=
  fun l ↦ j l / (baseScale d : ℤ)

/-- Base-level grid index of a Euclidean point `x : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def euclidBaseIndex {n : ℕ} (d : ℕ) (x : EuclideanSpace ℝ (Fin n)) : Fin n → ℤ :=
  fun l ↦ ⌊x.ofLp l / (baseScale d : ℝ)⌋

/-- `1`-cube base-scale buffer of base indices intersecting `Ω`. -/
def bufferedBase {n : ℕ} (d : ℕ) (Ω : Finset (Fin n → ℤ)) : Finset (Fin n → ℤ) :=
  (Ω.image (gridIndex d)).biUnion fun q₀ ↦ MeasureTheory.discreteSymmCube q₀ 1

/-- Lattice points covered by the base-scale buffer `bufferedBase d Ω`. -/
def bufferedSet {n : ℕ} (d : ℕ) (Ω : Finset (Fin n → ℤ)) : Finset (Fin n → ℤ) :=
  (bufferedBase d Ω).biUnion fun q ↦ dyadicCube d q 0

/-- A dyadic cube `(q, s)` is safe if its `4`-cube neighborhood lies in `bufferedSet d Ω`. -/
def isSafeCube {n : ℕ} (d : ℕ) (Ω : Finset (Fin n → ℤ)) (q : Fin n → ℤ) (s : ℕ) : Prop :=
  ∀ q' ∈ MeasureTheory.discreteSymmCube q 4, dyadicCube d q' s ⊆ bufferedSet d Ω

instance instDecidableIsSafeCube {n : ℕ} (d : ℕ) (Ω : Finset (Fin n → ℤ))
    (q : Fin n → ℤ) (s : ℕ) : Decidable (isSafeCube d Ω q s) :=
  inferInstanceAs (Decidable
    (∀ q' ∈ MeasureTheory.discreteSymmCube q 4, dyadicCube d q' s ⊆ bufferedSet d Ω))

/-- Maximal safe dyadic level of a base index `q₀` (`0` if even level `0` is unsafe). -/
def whitneyLevel {n : ℕ} (d : ℕ) (Ω : Finset (Fin n → ℤ)) (q₀ : Fin n → ℤ) : ℕ :=
  ((Finset.range ((bufferedSet d Ω).card + 2)).filter
    fun s ↦ isSafeCube d Ω (dyadicAncestor q₀ s) s).sup id

/-- Finite discrete Whitney covering `W(Ω)` of `bufferedSet d Ω`. -/
def whitneyCubes {n : ℕ} (d : ℕ) (Ω : Finset (Fin n → ℤ)) : Finset ((Fin n → ℤ) × ℕ) :=
  (bufferedBase d Ω).image fun q₀ ↦
    (dyadicAncestor q₀ (whitneyLevel d Ω q₀), whitneyLevel d Ω q₀)

/-- Predicate for exterior base-level cubes outside `bufferedBase d Ω`. -/
def isExtCube {n : ℕ} (d : ℕ) (Ω : Finset (Fin n → ℤ)) (Q : (Fin n → ℤ) × ℕ) : Prop :=
  Q.2 = 0 ∧ Q.1 ∉ bufferedBase d Ω

instance instDecidableIsExtCube {n : ℕ} (d : ℕ) (Ω : Finset (Fin n → ℤ))
    (Q : (Fin n → ℤ) × ℕ) : Decidable (isExtCube d Ω Q) :=
  inferInstanceAs (Decidable (Q.2 = 0 ∧ Q.1 ∉ bufferedBase d Ω))

/-- Candidate neighbor cubes around `(q, s)` at levels `s - 1, s, s + 1`. -/
def candNeighbors {n : ℕ} (q : Fin n → ℤ) (s : ℕ) : Finset ((Fin n → ℤ) × ℕ) :=
  ((MeasureTheory.discreteSymmCube q 2).image (fun q' ↦ (q', s))) ∪
  ((MeasureTheory.discreteSymmCube (dyadicParent q) 2).image (fun q' ↦ (q', s + 1))) ∪
  (if s = 0 then ∅
   else (MeasureTheory.discreteSymmCube (fun l ↦ 2 * q l) 5).image (fun q' ↦ (q', s - 1)))

/-- Local neighbor set in `W(Ω) ∪ W_ext(Ω)` around a dyadic cube `Q`. -/
def allNeighborCubes {n : ℕ} (d : ℕ) (Ω : Finset (Fin n → ℤ))
    (Q : (Fin n → ℤ) × ℕ) : Finset ((Fin n → ℤ) × ℕ) :=
  (candNeighbors Q.1 Q.2).filter fun Q' ↦ Q' ∈ whitneyCubes d Ω ∨ isExtCube d Ω Q'

/-- Lattice symmetric cube containing the support of `η_Q` (`c_int = q * L + L / 2`, rad `L`). -/
def supportCenter {n : ℕ} (d : ℕ) (Q : (Fin n → ℤ) × ℕ) : Fin n → ℤ :=
  fun l ↦ Q.1 l * (dyadicSide d Q.2 : ℤ) + ((dyadicSide d Q.2 / 2 : ℕ) : ℤ)

/-- Discrete symmetric cube of radius `dyadicSide d Q.2` around `supportCenter d Q`. -/
def supportCube {n : ℕ} (d : ℕ) (Q : (Fin n → ℤ) × ℕ) : Finset (Fin n → ℤ) :=
  MeasureTheory.discreteSymmCube (supportCenter d Q) (dyadicSide d Q.2)

/-- Rescaled real monomial `e_β^Q(j) = ∏ l, ((j l - c_Q l) / L_Q)^{β l}`. -/
noncomputable def rescaledMonomial {n : ℕ} (d : ℕ) (Q : (Fin n → ℤ) × ℕ)
    (β : Fin n → ℕ) (j : Fin n → ℤ) : ℝ :=
  ∏ l : Fin n, (((j l : ℝ) - (dyadicCenter d Q.1 Q.2).ofLp l) / (dyadicSide d Q.2 : ℝ)) ^ β l

/-- Finite set of multi-indices `β : Fin n → ℕ` with total degree `∑ l, β l ≤ d`. -/
def polyIndexSet (n d : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (d + 1)).filter fun β ↦ ∑ l : Fin n, β l ≤ d

end

/-! ### 1b. Basic Properties of Dyadic Cubes and `whitneyCubes` -/

section DyadicProps

public theorem baseScale_pos (d : ℕ) : 4 ≤ baseScale d := by
  unfold baseScale; omega

public theorem dyadicSide_pos (d s : ℕ) : 4 ≤ dyadicSide d s := by
  unfold dyadicSide
  have h1 : 4 ≤ baseScale d := baseScale_pos d
  have h2 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  nlinarith

public theorem dyadicSide_succ (d s : ℕ) : dyadicSide d (s + 1) = 2 * dyadicSide d s := by
  unfold dyadicSide; ring

public theorem mem_dyadicCube_iff {n : ℕ} (d : ℕ) (q : Fin n → ℤ) (s : ℕ) (j : Fin n → ℤ) :
    j ∈ dyadicCube d q s ↔
      ∀ l : Fin n, q l * (dyadicSide d s : ℤ) ≤ j l ∧ j l < (q l + 1) * (dyadicSide d s : ℤ) := by
  simp [dyadicCube, Fintype.mem_piFinset, Finset.mem_Ico]

public theorem card_dyadicCube {n : ℕ} (d : ℕ) (q : Fin n → ℤ) (s : ℕ) :
    (dyadicCube d q s).card = dyadicSide d s ^ n := by
  unfold dyadicCube
  rw [Fintype.card_piFinset]
  have hcard : ∀ l : Fin n,
      (Finset.Ico (q l * (dyadicSide d s : ℤ)) ((q l + 1) * (dyadicSide d s : ℤ))).card =
        dyadicSide d s := fun l ↦ by
    rw [Int.card_Ico]
    have hdiff : (q l + 1) * (dyadicSide d s : ℤ) - q l * (dyadicSide d s : ℤ) =
        (dyadicSide d s : ℤ) := by ring
    rw [hdiff, Int.toNat_natCast]
  simp [hcard]

public theorem dyadicCenter_apply {n : ℕ} (d : ℕ) (q : Fin n → ℤ) (s : ℕ) (l : Fin n) :
    (dyadicCenter d q s).ofLp l = (q l : ℝ) * (dyadicSide d s : ℝ) + (dyadicSide d s : ℝ) / 2 := by
  unfold dyadicCenter; rfl

private lemma dyadicCube_subset_parent {n : ℕ} (d : ℕ) (q : Fin n → ℤ) (s : ℕ) :
    dyadicCube d q s ⊆ dyadicCube d (dyadicParent q) (s + 1) := by
  intro j hj
  rw [mem_dyadicCube_iff] at hj ⊢
  intro l
  have hjl := hj l
  have hL : (dyadicSide d (s + 1) : ℤ) = 2 * (dyadicSide d s : ℤ) := by
    exact_mod_cast dyadicSide_succ d s
  have hpos : (0 : ℤ) < (dyadicSide d s : ℤ) := by exact_mod_cast (by linarith [dyadicSide_pos d s])
  have hdiv : 2 * (q l / 2) ≤ q l ∧ q l ≤ 2 * (q l / 2) + 1 := by omega
  dsimp only [dyadicParent]
  rw [hL]
  constructor <;> nlinarith

public theorem dyadicCube_subset_ancestor {n : ℕ} (d : ℕ) (q : Fin n → ℤ) (s k : ℕ) :
    dyadicCube d q s ⊆ dyadicCube d (dyadicAncestor q k) (s + k) := by
  induction k with
  | zero => simp [dyadicAncestor]
  | succ k ih =>
    simpa [dyadicAncestor, Nat.add_assoc] using
      ih.trans (dyadicCube_subset_parent d (dyadicAncestor q k) (s + k))

private lemma dyadicAncestor_add {n : ℕ} (q : Fin n → ℤ) (a b : ℕ) :
    dyadicAncestor q (a + b) = dyadicAncestor (dyadicAncestor q a) b := by
  induction b with
  | zero => rfl
  | succ b ih => simp [dyadicAncestor, ih]

private lemma dyadicCube_eq_of_mem {n : ℕ} (d : ℕ) {q₁ q₂ : Fin n → ℤ} {s : ℕ} {j : Fin n → ℤ}
    (h₁ : j ∈ dyadicCube d q₁ s) (h₂ : j ∈ dyadicCube d q₂ s) : q₁ = q₂ := by
  rw [mem_dyadicCube_iff] at h₁ h₂
  funext l
  have hL : (0 : ℤ) < (dyadicSide d s : ℤ) := by exact_mod_cast (by linarith [dyadicSide_pos d s])
  have a₁ := h₁ l; have a₂ := h₂ l
  have hlt1 : q₁ l * (dyadicSide d s : ℤ) < (q₂ l + 1) * (dyadicSide d s : ℤ) := by linarith
  have hlt2 : q₂ l * (dyadicSide d s : ℤ) < (q₁ l + 1) * (dyadicSide d s : ℤ) := by linarith
  have h1 : q₁ l < q₂ l + 1 := by nlinarith
  have h2 : q₂ l < q₁ l + 1 := by nlinarith
  omega

public theorem mem_dyadicCube_gridIndex {n : ℕ} (d : ℕ) (j : Fin n → ℤ) :
    j ∈ dyadicCube d (gridIndex d j) 0 := by
  rw [mem_dyadicCube_iff]
  intro l
  have hside : (dyadicSide d 0 : ℤ) = (baseScale d : ℤ) := by simp [dyadicSide]
  have hpos : (0 : ℤ) < (baseScale d : ℤ) := by exact_mod_cast (by linarith [baseScale_pos d])
  rw [hside]
  dsimp only [gridIndex]
  have hmod := Int.mul_ediv_add_emod (j l) (baseScale d : ℤ)
  have hnn := Int.emod_nonneg (j l) hpos.ne'
  have hlt := Int.emod_lt_of_pos (j l) hpos
  constructor <;> nlinarith

public theorem subset_bufferedSet {n : ℕ} (d : ℕ) (Ω : Finset (Fin n → ℤ)) :
    Ω ⊆ bufferedSet d Ω := by
  intro j hj
  refine Finset.mem_biUnion.mpr ⟨gridIndex d j, ?_, mem_dyadicCube_gridIndex d j⟩
  exact Finset.mem_biUnion.mpr ⟨gridIndex d j, Finset.mem_image_of_mem _ hj,
    MeasureTheory.self_mem_discreteSymmCube _ 1⟩

public theorem card_bufferedSet_le {n : ℕ} (d : ℕ) (Ω : Finset (Fin n → ℤ)) :
    (bufferedSet d Ω).card ≤ (3 * baseScale d) ^ n * Ω.card := by
  have h1 : (bufferedBase d Ω).card ≤ 3 ^ n * Ω.card := by
    calc
      (bufferedBase d Ω).card
        ≤ ∑ q₀ ∈ Ω.image (gridIndex d), (MeasureTheory.discreteSymmCube q₀ 1).card :=
          Finset.card_biUnion_le
      _ = ∑ _q₀ ∈ Ω.image (gridIndex d), 3 ^ n := by
          refine Finset.sum_congr rfl fun q₀ _ ↦ ?_
          rw [MeasureTheory.card_discreteSymmCube]
      _ = (Ω.image (gridIndex d)).card * 3 ^ n := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Ω.card * 3 ^ n := Nat.mul_le_mul_right _ Finset.card_image_le
      _ = 3 ^ n * Ω.card := Nat.mul_comm _ _
  calc
    (bufferedSet d Ω).card
      ≤ ∑ q ∈ bufferedBase d Ω, (dyadicCube d q 0).card := Finset.card_biUnion_le
    _ = ∑ _q ∈ bufferedBase d Ω, baseScale d ^ n := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [card_dyadicCube]; simp [dyadicSide]
    _ = (bufferedBase d Ω).card * baseScale d ^ n := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (3 ^ n * Ω.card) * baseScale d ^ n := Nat.mul_le_mul_right _ h1
    _ = (3 * baseScale d) ^ n * Ω.card := by rw [mul_pow]; ring

private lemma isSafeCube_of_parent {n : ℕ} (d : ℕ) (Ω : Finset (Fin n → ℤ))
    {q : Fin n → ℤ} {s : ℕ} (h : isSafeCube d Ω (dyadicParent q) (s + 1)) :
    isSafeCube d Ω q s := by
  intro q' hq'
  have hp : dyadicParent q' ∈ MeasureTheory.discreteSymmCube (dyadicParent q) 4 := by
    rw [MeasureTheory.mem_discreteSymmCube_iff_abs] at hq' ⊢
    intro l; have hl := abs_le.mp (hq' l); rw [abs_le]; dsimp only [dyadicParent]; omega
  exact (dyadicCube_subset_parent d q' s).trans (h _ hp)

private lemma not_isSafeCube_large {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (Ω : Finset (Fin n → ℤ))
    (q : Fin n → ℤ) {s : ℕ} (hs : (bufferedSet d Ω).card + 1 ≤ s) :
    ¬ isSafeCube d Ω q s := by
  intro hsafe
  have hsub := hsafe q (MeasureTheory.self_mem_discreteSymmCube q 4)
  have hcard := Finset.card_le_card hsub
  rw [card_dyadicCube] at hcard
  have h2s : (bufferedSet d Ω).card + 1 < dyadicSide d s := by
    have h1 : s < 2 ^ s := Nat.lt_two_pow_self
    have h2 : 4 ≤ baseScale d := baseScale_pos d
    unfold dyadicSide; nlinarith
  have hpow : dyadicSide d s ≤ dyadicSide d s ^ n := by
    calc
      dyadicSide d s = dyadicSide d s ^ 1 := (pow_one _).symm
      _ ≤ dyadicSide d s ^ n := Nat.pow_le_pow_right (by linarith [dyadicSide_pos d s]) hn
  omega

private lemma isSafeCube_of_whitneyLevel_pos {n : ℕ} (d : ℕ) (Ω : Finset (Fin n → ℤ))
    (q₀ : Fin n → ℤ) (hpos : 0 < whitneyLevel d Ω q₀) :
    isSafeCube d Ω (dyadicAncestor q₀ (whitneyLevel d Ω q₀)) (whitneyLevel d Ω q₀) := by
  let S := (Finset.range ((bufferedSet d Ω).card + 2)).filter
    fun s ↦ isSafeCube d Ω (dyadicAncestor q₀ s) s
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : whitneyLevel d Ω q₀ = 0 := by simp [whitneyLevel, S, hemp]
    omega
  obtain ⟨m, hm_mem, hm_eq⟩ := Finset.exists_mem_eq_sup S hne id
  have hEq : whitneyLevel d Ω q₀ = m := hm_eq
  rw [hEq]
  exact (Finset.mem_filter.mp hm_mem).2

private lemma not_isSafeCube_whitneyLevel_succ {n : ℕ} (hn : 1 ≤ n) (d : ℕ)
    (Ω : Finset (Fin n → ℤ)) (q₀ : Fin n → ℤ) :
    ¬ isSafeCube d Ω (dyadicAncestor q₀ (whitneyLevel d Ω q₀ + 1))
      (whitneyLevel d Ω q₀ + 1) := by
  intro hsafe
  let s := whitneyLevel d Ω q₀
  have hlt : s + 1 < (bufferedSet d Ω).card + 2 := by
    by_contra hge
    exact not_isSafeCube_large hn d Ω (dyadicAncestor q₀ (s + 1)) (by omega) hsafe
  have hmem : s + 1 ∈ (Finset.range ((bufferedSet d Ω).card + 2)).filter
      fun t ↦ isSafeCube d Ω (dyadicAncestor q₀ t) t :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hsafe⟩
  have hle : s + 1 ≤ whitneyLevel d Ω q₀ := Finset.le_sup (f := id) hmem
  omega

private lemma isSafeCube_le_whitneyLevel {n : ℕ} (hn : 1 ≤ n) (d : ℕ)
    (Ω : Finset (Fin n → ℤ)) (q₀ : Fin n → ℤ) {s : ℕ}
    (hs : isSafeCube d Ω (dyadicAncestor q₀ s) s) : s ≤ whitneyLevel d Ω q₀ := by
  have hlt : s < (bufferedSet d Ω).card + 2 := by
    by_contra hge
    exact not_isSafeCube_large hn d Ω (dyadicAncestor q₀ s) (by omega) hs
  have hmem : s ∈ (Finset.range ((bufferedSet d Ω).card + 2)).filter
      fun t ↦ isSafeCube d Ω (dyadicAncestor q₀ t) t :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hs⟩
  exact Finset.le_sup (f := id) hmem

public theorem whitneyCube_subset_bufferedSet {n : ℕ} (d : ℕ) (Ω : Finset (Fin n → ℤ))
    {Q : (Fin n → ℤ) × ℕ} (hQ : Q ∈ whitneyCubes d Ω) :
    dyadicCube d Q.1 Q.2 ⊆ bufferedSet d Ω := by
  rcases Finset.mem_image.mp hQ with ⟨q₀, hq₀, rfl⟩
  dsimp only
  rcases Nat.eq_zero_or_pos (whitneyLevel d Ω q₀) with h0 | hpos
  · rw [h0]; simp only [dyadicAncestor]
    intro j hj; exact Finset.mem_biUnion.mpr ⟨q₀, hq₀, hj⟩
  · exact isSafeCube_of_whitneyLevel_pos d Ω q₀ hpos _
      (MeasureTheory.self_mem_discreteSymmCube _ 4)

public theorem isSafeCube_of_mem_whitneyCubes {n : ℕ} (d : ℕ) (Ω : Finset (Fin n → ℤ))
    {Q : (Fin n → ℤ) × ℕ} (hQ : Q ∈ whitneyCubes d Ω) (hpos : 0 < Q.2) :
    isSafeCube d Ω Q.1 Q.2 := by
  rcases Finset.mem_image.mp hQ with ⟨q₀, _, rfl⟩
  exact isSafeCube_of_whitneyLevel_pos d Ω q₀ hpos

public theorem not_isSafeCube_parent_of_mem_whitneyCubes {n : ℕ} (hn : 1 ≤ n) (d : ℕ)
    (Ω : Finset (Fin n → ℤ)) {Q : (Fin n → ℤ) × ℕ} (hQ : Q ∈ whitneyCubes d Ω) :
    ¬ isSafeCube d Ω (dyadicParent Q.1) (Q.2 + 1) := by
  rcases Finset.mem_image.mp hQ with ⟨q₀, _, rfl⟩
  exact not_isSafeCube_whitneyLevel_succ hn d Ω q₀

private lemma not_isSafeCube_parent_of_isExtCube {n : ℕ} (d : ℕ) (Ω : Finset (Fin n → ℤ))
    {Q : (Fin n → ℤ) × ℕ} (hQ : isExtCube d Ω Q) :
    ¬ isSafeCube d Ω (dyadicParent Q.1) (Q.2 + 1) := by
  intro hsafe
  rw [hQ.1] at hsafe
  have hsub := (dyadicCube_subset_parent d Q.1 0).trans
    (hsafe (dyadicParent Q.1) (MeasureTheory.self_mem_discreteSymmCube _ 4))
  let j₀ : Fin n → ℤ := fun l ↦ Q.1 l * (baseScale d : ℤ)
  have hj₀ : j₀ ∈ dyadicCube d Q.1 0 := by
    rw [mem_dyadicCube_iff]; intro l
    have hside : (dyadicSide d 0 : ℤ) = (baseScale d : ℤ) := by simp [dyadicSide]
    have hpos : (0 : ℤ) < (baseScale d : ℤ) := by exact_mod_cast (by linarith [baseScale_pos d])
    rw [hside]; dsimp only [j₀]; constructor <;> nlinarith
  have hmem := hsub hj₀
  rcases Finset.mem_biUnion.mp hmem with ⟨q', hq', hjq'⟩
  have hEq : Q.1 = q' := dyadicCube_eq_of_mem d hj₀ hjq'
  exact hQ.2 (hEq ▸ hq')

public theorem whitneyCubes_disjoint {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (Ω : Finset (Fin n → ℤ))
    {Q₁ Q₂ : (Fin n → ℤ) × ℕ} (h₁ : Q₁ ∈ whitneyCubes d Ω) (h₂ : Q₂ ∈ whitneyCubes d Ω)
    (hne : Q₁ ≠ Q₂) : Disjoint (dyadicCube d Q₁.1 Q₁.2) (dyadicCube d Q₂.1 Q₂.2) := by
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  rcases Finset.mem_image.mp h₁ with ⟨q₁, hq₁, rfl⟩
  rcases Finset.mem_image.mp h₂ with ⟨q₂, hq₂, rfl⟩
  dsimp only at hj₁ hj₂
  have hj_base : j ∈ dyadicCube d (gridIndex d j) 0 := mem_dyadicCube_gridIndex d j
  have heq₁ : dyadicAncestor (gridIndex d j) (whitneyLevel d Ω q₁) =
      dyadicAncestor q₁ (whitneyLevel d Ω q₁) :=
    dyadicCube_eq_of_mem d (by simpa using dyadicCube_subset_ancestor d (gridIndex d j) 0 _ hj_base)
      hj₁
  have heq₂ : dyadicAncestor (gridIndex d j) (whitneyLevel d Ω q₂) =
      dyadicAncestor q₂ (whitneyLevel d Ω q₂) :=
    dyadicCube_eq_of_mem d (by simpa using dyadicCube_subset_ancestor d (gridIndex d j) 0 _ hj_base)
      hj₂
  rcases lt_trichotomy (whitneyLevel d Ω q₁) (whitneyLevel d Ω q₂) with hlt | heq | hgt
  · have hsafe₂ : isSafeCube d Ω (dyadicAncestor (gridIndex d j) (whitneyLevel d Ω q₂))
        (whitneyLevel d Ω q₂) := by
      rw [heq₂]; exact isSafeCube_of_whitneyLevel_pos d Ω q₂ (by omega)
    have hanc : dyadicAncestor q₁ (whitneyLevel d Ω q₂) =
        dyadicAncestor (gridIndex d j) (whitneyLevel d Ω q₂) := by
      have hdiff : whitneyLevel d Ω q₂ = whitneyLevel d Ω q₁ +
          (whitneyLevel d Ω q₂ - whitneyLevel d Ω q₁) := by omega
      rw [hdiff, dyadicAncestor_add, dyadicAncestor_add, heq₁]
    have hle := isSafeCube_le_whitneyLevel hn d Ω q₁ (hanc ▸ hsafe₂)
    omega
  · apply hne
    have hEq1 : dyadicAncestor q₁ (whitneyLevel d Ω q₁) =
        dyadicAncestor q₂ (whitneyLevel d Ω q₂) := by rw [← heq₁, heq, heq₂]
    exact Prod.ext hEq1 heq
  · have hsafe₁ : isSafeCube d Ω (dyadicAncestor (gridIndex d j) (whitneyLevel d Ω q₁))
        (whitneyLevel d Ω q₁) := by
      rw [heq₁]; exact isSafeCube_of_whitneyLevel_pos d Ω q₁ (by omega)
    have hanc : dyadicAncestor q₂ (whitneyLevel d Ω q₁) =
        dyadicAncestor (gridIndex d j) (whitneyLevel d Ω q₁) := by
      have hdiff : whitneyLevel d Ω q₁ = whitneyLevel d Ω q₂ +
          (whitneyLevel d Ω q₁ - whitneyLevel d Ω q₂) := by omega
      rw [hdiff, dyadicAncestor_add, dyadicAncestor_add, heq₂]
    have hle := isSafeCube_le_whitneyLevel hn d Ω q₂ (hanc ▸ hsafe₁)
    omega

public theorem sum_card_whitneyCubes_le {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (Ω : Finset (Fin n → ℤ)) :
    ∑ Q ∈ whitneyCubes d Ω, (dyadicCube d Q.1 Q.2).card ≤
      (3 * baseScale d) ^ n * Ω.card := by
  have hsub : (whitneyCubes d Ω).biUnion (fun Q ↦ dyadicCube d Q.1 Q.2) ⊆ bufferedSet d Ω := by
    intro j hj
    rcases Finset.mem_biUnion.mp hj with ⟨Q, hQ, hjQ⟩
    exact whitneyCube_subset_bufferedSet d Ω hQ hjQ
  have hcard_eq : ((whitneyCubes d Ω).biUnion (fun Q ↦ dyadicCube d Q.1 Q.2)).card =
      ∑ Q ∈ whitneyCubes d Ω, (dyadicCube d Q.1 Q.2).card :=
    Finset.card_biUnion fun Q₁ h₁ Q₂ h₂ hne ↦ whitneyCubes_disjoint hn d Ω h₁ h₂ hne
  exact (hcard_eq ▸ Finset.card_le_card hsub).trans (card_bufferedSet_le d Ω)

/-- Every Whitney cube `Q ∈ W(Ω)` has a lattice point `u ∉ Ω` within `ℓ^∞`-distance `10 * L(Q)`. -/
public theorem exists_outside_near_whitneyCube {n : ℕ} (hn : 1 ≤ n) (d : ℕ)
    (Ω : Finset (Fin n → ℤ)) {Q : (Fin n → ℤ) × ℕ} (hQ : Q ∈ whitneyCubes d Ω) :
    ∃ u : Fin n → ℤ, u ∉ Ω ∧
      ∀ l : Fin n, |(u l : ℝ) - (dyadicCenter d Q.1 Q.2).ofLp l| ≤ 10 * (dyadicSide d Q.2 : ℝ) := by
  have hnot := not_isSafeCube_parent_of_mem_whitneyCubes hn d Ω hQ
  unfold isSafeCube at hnot
  push Not at hnot
  obtain ⟨q', hq', hnot_sub⟩ := hnot
  rw [Finset.not_subset] at hnot_sub
  obtain ⟨u, hu_mem, hu_not⟩ := hnot_sub
  refine ⟨u, fun huΩ ↦ hu_not (subset_bufferedSet d Ω huΩ), fun l ↦ ?_⟩
  rw [mem_dyadicCube_iff] at hu_mem
  have hul := hu_mem l
  have hq'l := MeasureTheory.mem_discreteSymmCube_iff_abs.mp hq' l
  have hL : (dyadicSide d (Q.2 + 1) : ℤ) = 2 * (dyadicSide d Q.2 : ℤ) := by
    exact_mod_cast dyadicSide_succ d Q.2
  rw [hL] at hul
  have hdiv : 2 * (Q.1 l / 2) ≤ Q.1 l ∧ Q.1 l ≤ 2 * (Q.1 l / 2) + 1 := by omega
  have hq'_bd : -4 ≤ q' l - Q.1 l / 2 ∧ q' l - Q.1 l / 2 ≤ 4 := abs_le.mp hq'l
  have hL_pos : (0 : ℝ) < (dyadicSide d Q.2 : ℝ) := by
    exact_mod_cast (by linarith [dyadicSide_pos d Q.2])
  have hul_r : (q' l : ℝ) * (2 * (dyadicSide d Q.2 : ℝ)) ≤ (u l : ℝ) ∧
      (u l : ℝ) < ((q' l : ℝ) + 1) * (2 * (dyadicSide d Q.2 : ℝ)) := by
    constructor <;> exact_mod_cast (by first | exact hul.1 | exact hul.2)
  have hdiv_r : 2 * ((Q.1 l / 2 : ℤ) : ℝ) ≤ (Q.1 l : ℝ) ∧
      (Q.1 l : ℝ) ≤ 2 * ((Q.1 l / 2 : ℤ) : ℝ) + 1 := by
    constructor <;> exact_mod_cast (by first | exact hdiv.1 | exact hdiv.2)
  have hq'_r : (-4 : ℝ) ≤ (q' l : ℝ) - ((Q.1 l / 2 : ℤ) : ℝ) ∧
      (q' l : ℝ) - ((Q.1 l / 2 : ℤ) : ℝ) ≤ 4 := by
    constructor <;> exact_mod_cast (by first | exact hq'_bd.1 | exact hq'_bd.2)
  rw [dyadicCenter_apply, abs_le]
  constructor <;> nlinarith

/-- Core Whitney level-comparison inequality: if `Q₁` is safe and `Q₂`'s parent is unsafe,
and their `(3/2)`-dilates intersect, then `Q₁.2 ≤ Q₂.2 + 1`. -/
private lemma level_le_succ_of_dilates_meet {n : ℕ} (d : ℕ) {Ω₁ Ω₂ : Finset (Fin n → ℤ)}
    (hsub : Ω₁ ⊆ Ω₂) {Q₁ Q₂ : (Fin n → ℤ) × ℕ}
    (hsafe₁ : isSafeCube d Ω₁ Q₁.1 Q₁.2)
    (hunsafe₂ : ¬ isSafeCube d Ω₂ (dyadicParent Q₂.1) (Q₂.2 + 1))
    {x : EuclideanSpace ℝ (Fin n)}
    (hx₁ : ∀ l : Fin n, |x.ofLp l - (dyadicCenter d Q₁.1 Q₁.2).ofLp l| ≤
      (3 / 4 : ℝ) * (dyadicSide d Q₁.2 : ℝ))
    (hx₂ : ∀ l : Fin n, |x.ofLp l - (dyadicCenter d Q₂.1 Q₂.2).ofLp l| ≤
      (3 / 4 : ℝ) * (dyadicSide d Q₂.2 : ℝ)) :
    Q₁.2 ≤ Q₂.2 + 1 := by
  by_contra hgt
  have hge : Q₂.2 + 2 ≤ Q₁.2 := by omega
  apply hunsafe₂
  intro q' hq' j hj
  have hL1_pos : (0 : ℝ) < (dyadicSide d Q₁.2 : ℝ) := by
    exact_mod_cast (by linarith [dyadicSide_pos d Q₁.2])
  have hL2_le : 4 * (dyadicSide d Q₂.2 : ℝ) ≤ (dyadicSide d Q₁.2 : ℝ) := by
    have hnat : 4 * dyadicSide d Q₂.2 ≤ dyadicSide d Q₁.2 := by
      unfold dyadicSide
      have h2 : 4 * 2 ^ Q₂.2 ≤ 2 ^ Q₁.2 := by
        calc
          4 * 2 ^ Q₂.2 = 2 ^ (Q₂.2 + 2) := by ring
          _ ≤ 2 ^ Q₁.2 := Nat.pow_le_pow_right (by norm_num) hge
      nlinarith
    exact_mod_cast hnat
  let q'' : Fin n → ℤ := fun l ↦ j l / (dyadicSide d Q₁.2 : ℤ)
  have hj_in : j ∈ dyadicCube d q'' Q₁.2 := by
    rw [mem_dyadicCube_iff]; intro l
    have hpos : (0 : ℤ) < (dyadicSide d Q₁.2 : ℤ) := by
      exact_mod_cast (by linarith [dyadicSide_pos d Q₁.2])
    have hmod := Int.mul_ediv_add_emod (j l) (dyadicSide d Q₁.2 : ℤ)
    have hnn := Int.emod_nonneg (j l) hpos.ne'
    have hlt := Int.emod_lt_of_pos (j l) hpos
    dsimp only [q'']; constructor <;> nlinarith
  have hq''_mem : q'' ∈ MeasureTheory.discreteSymmCube Q₁.1 4 := by
    rw [MeasureTheory.mem_discreteSymmCube_iff_abs]; intro l
    rw [mem_dyadicCube_iff] at hj
    have hjl := hj l
    have hL2s : (dyadicSide d (Q₂.2 + 1) : ℤ) = 2 * (dyadicSide d Q₂.2 : ℤ) := by
      exact_mod_cast dyadicSide_succ d Q₂.2
    rw [hL2s] at hjl
    have hq'l := abs_le.mp (MeasureTheory.mem_discreteSymmCube_iff_abs.mp hq' l)
    have hdiv : 2 * (Q₂.1 l / 2) ≤ Q₂.1 l ∧ Q₂.1 l ≤ 2 * (Q₂.1 l / 2) + 1 := by omega
    have hjl_r : (q' l : ℝ) * (2 * (dyadicSide d Q₂.2 : ℝ)) ≤ (j l : ℝ) ∧
        (j l : ℝ) < ((q' l : ℝ) + 1) * (2 * (dyadicSide d Q₂.2 : ℝ)) := by
      constructor <;> exact_mod_cast (by first | exact hjl.1 | exact hjl.2)
    have hq'r : (-4 : ℝ) ≤ (q' l : ℝ) - ((Q₂.1 l / 2 : ℤ) : ℝ) ∧
        (q' l : ℝ) - ((Q₂.1 l / 2 : ℤ) : ℝ) ≤ 4 := by
      constructor <;> exact_mod_cast (by first | exact hq'l.1 | exact hq'l.2)
    have hdiv_r : 2 * ((Q₂.1 l / 2 : ℤ) : ℝ) ≤ (Q₂.1 l : ℝ) ∧
        (Q₂.1 l : ℝ) ≤ 2 * ((Q₂.1 l / 2 : ℤ) : ℝ) + 1 := by
      constructor <;> exact_mod_cast (by first | exact hdiv.1 | exact hdiv.2)
    have h1 := abs_le.mp (hx₁ l)
    have h2 := abs_le.mp (hx₂ l)
    rw [dyadicCenter_apply] at h1 h2
    have hj_in_l := (mem_dyadicCube_iff d q'' Q₁.2 j).mp hj_in l
    have hj_in_r : (q'' l : ℝ) * (dyadicSide d Q₁.2 : ℝ) ≤ (j l : ℝ) ∧
        (j l : ℝ) < ((q'' l : ℝ) + 1) * (dyadicSide d Q₁.2 : ℝ) := by
      constructor <;> exact_mod_cast (by first | exact hj_in_l.1 | exact hj_in_l.2)
    have hlow : ((Q₁.1 l : ℝ) - 4) * (dyadicSide d Q₁.2 : ℝ) <
        ((q'' l : ℝ) + 1) * (dyadicSide d Q₁.2 : ℝ) := by nlinarith
    have hhi : (q'' l : ℝ) * (dyadicSide d Q₁.2 : ℝ) <
        ((Q₁.1 l : ℝ) + 5) * (dyadicSide d Q₁.2 : ℝ) := by nlinarith
    have hlt1 : (Q₁.1 l : ℝ) - 4 < (q'' l : ℝ) + 1 := by nlinarith
    have hlt2 : (q'' l : ℝ) < (Q₁.1 l : ℝ) + 5 := by nlinarith
    have hi1 : Q₁.1 l - 4 < q'' l + 1 := by exact_mod_cast hlt1
    have hi2 : q'' l < Q₁.1 l + 5 := by exact_mod_cast hlt2
    rw [abs_le]; omega
  have hbuf_sub : bufferedSet d Ω₁ ⊆ bufferedSet d Ω₂ := by
    intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨qb, hqb, hub⟩
    refine Finset.mem_biUnion.mpr ⟨qb, ?_, hub⟩
    rcases Finset.mem_biUnion.mp hqb with ⟨q0, hq0, hqb0⟩
    rcases Finset.mem_image.mp hq0 with ⟨w, hw, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨gridIndex d w, Finset.mem_image_of_mem _ (hsub hw), hqb0⟩
  exact hbuf_sub (hsafe₁ q'' hq''_mem hj_in)

/-- Nested level bound: if `Ω₁ ⊆ Ω₂`, `Q₁ ∈ W(Ω₁)`, `Q₂ ∈ W(Ω₂)` have `(3/2)`-dilates meeting,
then `Q₁.2 ≤ Q₂.2 + 1`. -/
public theorem whitney_nested_level_le {n : ℕ} (hn : 1 ≤ n) (d : ℕ)
    {Ω₁ Ω₂ : Finset (Fin n → ℤ)} (hsub : Ω₁ ⊆ Ω₂)
    {Q₁ Q₂ : (Fin n → ℤ) × ℕ} (h₁ : Q₁ ∈ whitneyCubes d Ω₁) (h₂ : Q₂ ∈ whitneyCubes d Ω₂)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx₁ : ∀ l : Fin n, |x.ofLp l - (dyadicCenter d Q₁.1 Q₁.2).ofLp l| ≤
      (3 / 4 : ℝ) * (dyadicSide d Q₁.2 : ℝ))
    (hx₂ : ∀ l : Fin n, |x.ofLp l - (dyadicCenter d Q₂.1 Q₂.2).ofLp l| ≤
      (3 / 4 : ℝ) * (dyadicSide d Q₂.2 : ℝ)) :
    Q₁.2 ≤ Q₂.2 + 1 := by
  rcases Nat.eq_zero_or_pos Q₁.2 with h0 | hpos
  · omega
  · exact level_le_succ_of_dilates_meet d hsub
      (isSafeCube_of_mem_whitneyCubes d Ω₁ h₁ hpos)
      (not_isSafeCube_parent_of_mem_whitneyCubes hn d Ω₂ h₂) hx₁ hx₂

/-- Any cube `Q' ∈ W(Ω) ∪ W_ext(Ω)` whose `(3/2)`-dilate meets the `(3/2)`-dilate of `Q`
belongs to `allNeighborCubes d Ω Q`. -/
public theorem mem_allNeighborCubes_of_dilates_meet {n : ℕ} (hn : 1 ≤ n) (d : ℕ)
    (Ω : Finset (Fin n → ℤ)) {Q Q' : (Fin n → ℤ) × ℕ}
    (hQ : Q ∈ whitneyCubes d Ω ∨ isExtCube d Ω Q)
    (hQ' : Q' ∈ whitneyCubes d Ω ∨ isExtCube d Ω Q')
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ l : Fin n, |x.ofLp l - (dyadicCenter d Q.1 Q.2).ofLp l| ≤
      (3 / 4 : ℝ) * (dyadicSide d Q.2 : ℝ))
    (hx' : ∀ l : Fin n, |x.ofLp l - (dyadicCenter d Q'.1 Q'.2).ofLp l| ≤
      (3 / 4 : ℝ) * (dyadicSide d Q'.2 : ℝ)) :
    Q' ∈ allNeighborCubes d Ω Q := by
  have hunsafe : ∀ R : (Fin n → ℤ) × ℕ, (R ∈ whitneyCubes d Ω ∨ isExtCube d Ω R) →
      ¬ isSafeCube d Ω (dyadicParent R.1) (R.2 + 1) := fun R hR ↦ by
    rcases hR with hW | hE
    · exact not_isSafeCube_parent_of_mem_whitneyCubes hn d Ω hW
    · exact not_isSafeCube_parent_of_isExtCube d Ω hE
  have hle1 : Q.2 ≤ Q'.2 + 1 := by
    rcases Nat.eq_zero_or_pos Q.2 with h0 | hpos
    · omega
    · rcases hQ with hW | hE
      · exact level_le_succ_of_dilates_meet d Finset.Subset.rfl
          (isSafeCube_of_mem_whitneyCubes d Ω hW hpos) (hunsafe Q' hQ') hx hx'
      · exact absurd hE.1 hpos.ne'
  have hle2 : Q'.2 ≤ Q.2 + 1 := by
    rcases Nat.eq_zero_or_pos Q'.2 with h0 | hpos
    · omega
    · rcases hQ' with hW | hE
      · exact level_le_succ_of_dilates_meet d Finset.Subset.rfl
          (isSafeCube_of_mem_whitneyCubes d Ω hW hpos) (hunsafe Q hQ) hx' hx
      · exact absurd hE.1 hpos.ne'
  refine Finset.mem_filter.mpr ⟨?_, hQ'⟩
  have hcdiff : ∀ l : Fin n, |(dyadicCenter d Q'.1 Q'.2).ofLp l -
      (dyadicCenter d Q.1 Q.2).ofLp l| ≤
      (3 / 4 : ℝ) * (dyadicSide d Q.2 : ℝ) + (3 / 4 : ℝ) * (dyadicSide d Q'.2 : ℝ) := fun l ↦ by
    have h1 := abs_le.mp (hx l); have h2 := abs_le.mp (hx' l)
    rw [abs_le]; constructor <;> linarith
  have hL_pos : (0 : ℝ) < (dyadicSide d Q.2 : ℝ) := by
    exact_mod_cast (by linarith [dyadicSide_pos d Q.2])
  unfold candNeighbors
  rcases Nat.lt_trichotomy Q'.2 Q.2 with hlt | heq | hgt
  · -- Q'.2 = Q.2 - 1, so Q.2 ≥ 1
    have hQpos : Q.2 ≠ 0 := by omega
    have hs' : Q'.2 = Q.2 - 1 := by omega
    refine Finset.mem_union_right _ ?_
    simp only [hQpos, ↓reduceIte]
    refine Finset.mem_image.mpr ⟨Q'.1, ?_, by ext <;> simp [hs']⟩
    rw [MeasureTheory.mem_discreteSymmCube_iff_abs]; intro l
    have hL2 : (dyadicSide d Q.2 : ℝ) = 2 * (dyadicSide d Q'.2 : ℝ) := by
      have : Q.2 = Q'.2 + 1 := by omega
      rw [this]; exact_mod_cast dyadicSide_succ d Q'.2
    have hL'_pos : (0 : ℝ) < (dyadicSide d Q'.2 : ℝ) := by
      exact_mod_cast (by linarith [dyadicSide_pos d Q'.2])
    have hcd := abs_le.mp (hcdiff l)
    rw [dyadicCenter_apply, dyadicCenter_apply, hL2] at hcd
    have hlt1 : (-5 : ℝ) < (Q'.1 l : ℝ) - 2 * (Q.1 l : ℝ) := by nlinarith
    have hlt2 : (Q'.1 l : ℝ) - 2 * (Q.1 l : ℝ) < 5 := by nlinarith
    have hi1 : (-5 : ℤ) < Q'.1 l - 2 * Q.1 l := by exact_mod_cast hlt1
    have hi2 : Q'.1 l - 2 * Q.1 l < 5 := by exact_mod_cast hlt2
    rw [abs_le]; omega
  · -- Q'.2 = Q.2
    refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
    refine Finset.mem_image.mpr ⟨Q'.1, ?_, by ext <;> simp [heq]⟩
    rw [MeasureTheory.mem_discreteSymmCube_iff_abs]; intro l
    have hcd := abs_le.mp (hcdiff l)
    rw [dyadicCenter_apply, dyadicCenter_apply, heq] at hcd
    have hlt1 : (-3 : ℝ) < (Q'.1 l : ℝ) - (Q.1 l : ℝ) := by nlinarith
    have hlt2 : (Q'.1 l : ℝ) - (Q.1 l : ℝ) < 3 := by nlinarith
    have hi1 : (-3 : ℤ) < Q'.1 l - Q.1 l := by exact_mod_cast hlt1
    have hi2 : Q'.1 l - Q.1 l < 3 := by exact_mod_cast hlt2
    rw [abs_le]; omega
  · -- Q'.2 = Q.2 + 1
    have hs' : Q'.2 = Q.2 + 1 := by omega
    refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
    refine Finset.mem_image.mpr ⟨Q'.1, ?_, by ext <;> simp [hs']⟩
    rw [MeasureTheory.mem_discreteSymmCube_iff_abs]; intro l
    have hL' : (dyadicSide d Q'.2 : ℝ) = 2 * (dyadicSide d Q.2 : ℝ) := by
      rw [hs']; exact_mod_cast dyadicSide_succ d Q.2
    have hcd := abs_le.mp (hcdiff l)
    rw [dyadicCenter_apply, dyadicCenter_apply, hL'] at hcd
    have hdiv : 2 * (Q.1 l / 2) ≤ Q.1 l ∧ Q.1 l ≤ 2 * (Q.1 l / 2) + 1 := by omega
    have hdiv_r : 2 * ((Q.1 l / 2 : ℤ) : ℝ) ≤ (Q.1 l : ℝ) ∧
        (Q.1 l : ℝ) ≤ 2 * ((Q.1 l / 2 : ℤ) : ℝ) + 1 := by
      constructor <;> exact_mod_cast (by first | exact hdiv.1 | exact hdiv.2)
    have hlt1 : (-3 : ℝ) < (Q'.1 l : ℝ) - ((Q.1 l / 2 : ℤ) : ℝ) := by nlinarith
    have hlt2 : (Q'.1 l : ℝ) - ((Q.1 l / 2 : ℤ) : ℝ) < 3 := by nlinarith
    have hi1 : (-3 : ℤ) < Q'.1 l - Q.1 l / 2 := by exact_mod_cast hlt1
    have hi2 : Q'.1 l - Q.1 l / 2 < 3 := by exact_mod_cast hlt2
    dsimp only [dyadicParent]; rw [abs_le]; omega

public theorem card_allNeighborCubes_le {n : ℕ} (d : ℕ) (Ω : Finset (Fin n → ℤ))
    (Q : (Fin n → ℤ) × ℕ) : (allNeighborCubes d Ω Q).card ≤ 3 * 11 ^ n := by
  have h1 : (allNeighborCubes d Ω Q).card ≤ (candNeighbors Q.1 Q.2).card :=
    Finset.card_filter_le _ _
  have h2 : (candNeighbors Q.1 Q.2).card ≤ 5 ^ n + 5 ^ n + 11 ^ n := by
    unfold candNeighbors
    refine (Finset.card_union_le _ _).trans ?_
    refine Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) ?_
    · exact Finset.card_image_le.trans (by rw [MeasureTheory.card_discreteSymmCube])
    · exact Finset.card_image_le.trans (by rw [MeasureTheory.card_discreteSymmCube])
    · split_ifs
      · simp
      · exact Finset.card_image_le.trans (by rw [MeasureTheory.card_discreteSymmCube])
  have h5 : 5 ^ n ≤ 11 ^ n := Nat.pow_le_pow_left (by norm_num) n
  omega

/-- Every point `x : EuclideanSpace ℝ (Fin n)` lies in the closed box `[c - L/2, c + L/2]^n`
of some cube `Q_x ∈ W(Ω) ∪ W_ext(Ω)`. -/
public theorem exists_cube_containing_point {n : ℕ} (d : ℕ) (Ω : Finset (Fin n → ℤ))
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ Q : (Fin n → ℤ) × ℕ, (Q ∈ whitneyCubes d Ω ∨ isExtCube d Ω Q) ∧
      ∀ l : Fin n, |x.ofLp l - (dyadicCenter d Q.1 Q.2).ofLp l| ≤
        (1 / 2 : ℝ) * (dyadicSide d Q.2 : ℝ) := by
  let q₀ := euclidBaseIndex d x
  have hbase_bd : ∀ l : Fin n,
      (q₀ l : ℝ) * (baseScale d : ℝ) ≤ x.ofLp l ∧
        x.ofLp l < ((q₀ l : ℝ) + 1) * (baseScale d : ℝ) := fun l ↦ by
    have hpos : (0 : ℝ) < (baseScale d : ℝ) := by exact_mod_cast (by linarith [baseScale_pos d])
    dsimp only [q₀, euclidBaseIndex]
    have hfl := Int.floor_le (x.ofLp l / (baseScale d : ℝ))
    have hlt := Int.lt_floor_add_one (x.ofLp l / (baseScale d : ℝ))
    exact ⟨(le_div_iff₀ hpos).mp hfl, (div_lt_iff₀ hpos).mp hlt⟩
  have hanc_bd : ∀ (k : ℕ) (l : Fin n),
      (dyadicAncestor q₀ k l : ℝ) * (dyadicSide d k : ℝ) ≤ x.ofLp l ∧
        x.ofLp l < ((dyadicAncestor q₀ k l : ℝ) + 1) * (dyadicSide d k : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro l; simpa [dyadicAncestor, dyadicSide] using hbase_bd l
    | succ k ih =>
      intro l
      have hih := ih l
      have hL : (dyadicSide d (k + 1) : ℝ) = 2 * (dyadicSide d k : ℝ) := by
        exact_mod_cast dyadicSide_succ d k
      have hpos : (0 : ℝ) < (dyadicSide d k : ℝ) := by
        exact_mod_cast (by linarith [dyadicSide_pos d k])
      have hdiv : 2 * (dyadicAncestor q₀ k l / 2) ≤ dyadicAncestor q₀ k l ∧
          dyadicAncestor q₀ k l ≤ 2 * (dyadicAncestor q₀ k l / 2) + 1 := by omega
      have hdiv_r : 2 * ((dyadicAncestor q₀ k l / 2 : ℤ) : ℝ) ≤ (dyadicAncestor q₀ k l : ℝ) ∧
          (dyadicAncestor q₀ k l : ℝ) ≤ 2 * ((dyadicAncestor q₀ k l / 2 : ℤ) : ℝ) + 1 := by
        constructor <;> exact_mod_cast (by first | exact hdiv.1 | exact hdiv.2)
      simp only [dyadicAncestor, dyadicParent, hL]
      constructor <;> nlinarith
  by_cases hq₀ : q₀ ∈ bufferedBase d Ω
  · let s := whitneyLevel d Ω q₀
    refine ⟨(dyadicAncestor q₀ s, s), Or.inl (Finset.mem_image_of_mem _ hq₀), fun l ↦ ?_⟩
    have hb := hanc_bd s l
    rw [dyadicCenter_apply, abs_le]; constructor <;> linarith
  · refine ⟨(q₀, 0), Or.inr ⟨rfl, hq₀⟩, fun l ↦ ?_⟩
    have hb := hanc_bd 0 l
    simp only [dyadicAncestor] at hb
    rw [dyadicCenter_apply, abs_le]; constructor <;> linarith

public theorem baseScale_def (d : ℕ) : baseScale d = 4 * (d + 1) := by rfl

public theorem dyadicSide_def (d s : ℕ) : dyadicSide d s = baseScale d * 2 ^ s := by rfl

public theorem dyadicSide_zero (d : ℕ) : dyadicSide d 0 = baseScale d := by
  simp [dyadicSide]

public theorem dyadicSide_even (d s : ℕ) : 2 * (dyadicSide d s / 2) = dyadicSide d s := by
  unfold dyadicSide baseScale
  have h : 4 * (d + 1) * 2 ^ s = 2 * (2 * (d + 1) * 2 ^ s) := by ring
  rw [h, Nat.mul_div_cancel_left _ (by omega)]

public theorem supportCenter_apply {n : ℕ} (d : ℕ) (Q : (Fin n → ℤ) × ℕ) (l : Fin n) :
    supportCenter d Q l = Q.1 l * (dyadicSide d Q.2 : ℤ) + ((dyadicSide d Q.2 / 2 : ℕ) : ℤ) := by
  rfl

public theorem supportCube_def {n : ℕ} (d : ℕ) (Q : (Fin n → ℤ) × ℕ) :
    supportCube d Q = MeasureTheory.discreteSymmCube (supportCenter d Q) (dyadicSide d Q.2) := by
  rfl

public theorem isExtCube_iff {n : ℕ} (d : ℕ) (Ω : Finset (Fin n → ℤ)) (Q : (Fin n → ℤ) × ℕ) :
    isExtCube d Ω Q ↔ Q.2 = 0 ∧ Q.1 ∉ bufferedBase d Ω := by rfl

public theorem mem_bufferedBase_of_mem_symm {n : ℕ} (d : ℕ) {Ω : Finset (Fin n → ℤ)}
    {j q : Fin n → ℤ} (hj : j ∈ Ω) (hq : q ∈ MeasureTheory.discreteSymmCube (gridIndex d j) 1) :
    q ∈ bufferedBase d Ω := by
  exact Finset.mem_biUnion.mpr ⟨gridIndex d j, Finset.mem_image_of_mem _ hj, hq⟩

public theorem mem_allNeighborCubes_imp {n : ℕ} (d : ℕ) (Ω : Finset (Fin n → ℤ))
    {Q Q' : (Fin n → ℤ) × ℕ} (hQ' : Q' ∈ allNeighborCubes d Ω Q) :
    Q' ∈ whitneyCubes d Ω ∨ isExtCube d Ω Q' := by
  exact (Finset.mem_filter.mp hQ').2

public theorem dyadicSide_le_two_mul_of_mem_allNeighborCubes {n : ℕ} (d : ℕ)
    (Ω : Finset (Fin n → ℤ)) {Q Q' : (Fin n → ℤ) × ℕ} (hQ' : Q' ∈ allNeighborCubes d Ω Q) :
    dyadicSide d Q.2 ≤ 2 * dyadicSide d Q'.2 := by
  have hcand := (Finset.mem_filter.mp hQ').1
  have hs_le : Q.2 ≤ Q'.2 + 1 := by
    unfold candNeighbors at hcand
    rcases Finset.mem_union.mp hcand with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨_, _, hEq⟩; cases hEq; omega
      · rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩; cases hEq; omega
    · split_ifs at h3 with h0
      · simp at h3
      · rcases Finset.mem_image.mp h3 with ⟨_, _, hEq⟩; cases hEq; omega
  unfold dyadicSide
  have : 2 ^ Q.2 ≤ 2 * 2 ^ Q'.2 := by
    calc
      2 ^ Q.2 ≤ 2 ^ (Q'.2 + 1) := Nat.pow_le_pow_right (by norm_num) hs_le
      _ = 2 * 2 ^ Q'.2 := by ring
  nlinarith

public theorem rescaledMonomial_def {n : ℕ} (d : ℕ) (Q : (Fin n → ℤ) × ℕ)
    (β : Fin n → ℕ) (j : Fin n → ℤ) :
    rescaledMonomial d Q β j =
      ∏ l : Fin n,
        (((j l : ℝ) - (dyadicCenter d Q.1 Q.2).ofLp l) / (dyadicSide d Q.2 : ℝ)) ^ β l := by rfl

public theorem mem_polyIndexSet_iff {n d : ℕ} {β : Fin n → ℕ} :
    β ∈ polyIndexSet n d ↔ ∑ l : Fin n, β l ≤ d := by
  simp only [polyIndexSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun l ↦ ?_, h⟩⟩
  have hl : β l ≤ ∑ i : Fin n, β i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
  omega

end DyadicProps

end PaperLib
