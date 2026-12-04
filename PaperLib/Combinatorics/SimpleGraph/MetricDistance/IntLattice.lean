module

public import PaperLib.Combinatorics.SimpleGraph.MetricDistance.Basic

import Mathlib.Algebra.Order.Floor.Ring

/-!
# Integer-Lattice Distance Graphs, Realized Lattice Distances, and Translation Symmetries

This module specializes metric distance graphs and realized distances to the standard integer
lattices `PaperLib.EuclideanSpace.intLattice n` in `EuclideanSpace ℝ (Fin n)`, with particular
focus on dimensions `1` and `2`, under standard Lean axioms:

1. **Integer lattices and coordinate equivalences**: `PaperLib.EuclideanSpace.intLattice n`,
   `PaperLib.EuclideanSpace.intLatticeEquiv n`, `PaperLib.EuclideanSpace.intLatticeTwoEquiv`,
   membership/closure lemmas, forward/inverse coordinate evaluations, and the exact squared
   Euclidean distance formula `PaperLib.EuclideanSpace.dist_intLatticeEquiv_sq`.
2. **Integer squared-distance graphs**: `PaperLib.SimpleGraph.intSqDistGraph n r` on `Fin n → ℤ`
   and `PaperLib.SimpleGraph.intSqDistGraphTwo r` on `ℤ × ℤ`, with adjacency APIs,
   `PaperLib.SimpleGraph.intSqDistGraphTwoIso`, and canonical graph isomorphisms
   `PaperLib.SimpleGraph.metricDistGraphIntLatticeIso` and
   `PaperLib.SimpleGraph.metricDistGraphIntLatticeTwoIso` identifying
   `metricDistGraph (intLattice n) (Real.sqrt r)` with `intSqDistGraph n r`.
3. **Realized distance sets of integer lattices**: exact characterizations
   `PaperLib.EuclideanSpace.isRealizedDist_intLattice_iff`,
   `PaperLib.EuclideanSpace.isRealizedDist_intLattice_one_iff`, and
   `PaperLib.EuclideanSpace.isRealizedDist_intLattice_two_iff` (positive integers in 1D and square
   roots of positive sums of two integer squares in 2D).
4. **Lattice translation automorphisms**: `PaperLib.SimpleGraph.intSqDistGraphTwo.translateIso` and
   `PaperLib.SimpleGraph.metricDistGraphIntLatticeTwo.translateIso`.

## Main definitions

- `PaperLib.EuclideanSpace.intLattice`: standard integer lattice `ℤⁿ` inside
  `EuclideanSpace ℝ (Fin n)`.
- `PaperLib.EuclideanSpace.intLatticeEquiv`, `PaperLib.EuclideanSpace.intLatticeTwoEquiv`:
  canonical coordinate bijections for `intLattice n` and `intLattice 2`.
- `PaperLib.SimpleGraph.intSqDistGraph`, `PaperLib.SimpleGraph.intSqDistGraphTwo`: integer
  squared-distance graphs on `Fin n → ℤ` and `ℤ × ℤ`.
- `PaperLib.SimpleGraph.intSqDistGraphTwoIso`, `PaperLib.SimpleGraph.metricDistGraphIntLatticeIso`,
  `PaperLib.SimpleGraph.metricDistGraphIntLatticeTwoIso`: canonical graph isomorphisms between
  integer squared-distance graphs and Euclidean lattice distance graphs.
- `PaperLib.SimpleGraph.intSqDistGraphTwo.translateIso`,
  `PaperLib.SimpleGraph.metricDistGraphIntLatticeTwo.translateIso`: planar lattice translation
  automorphisms.

## Main results

- `PaperLib.EuclideanSpace.intLattice_def`, `PaperLib.EuclideanSpace.mem_intLattice_iff`,
  `PaperLib.EuclideanSpace.zero_mem_intLattice`, `PaperLib.EuclideanSpace.add_mem_intLattice`,
  `PaperLib.EuclideanSpace.neg_mem_intLattice`, `PaperLib.EuclideanSpace.sub_mem_intLattice`,
  `PaperLib.EuclideanSpace.intCast_floor_of_mem_intLattice`,
  `PaperLib.EuclideanSpace.coe_intLatticeEquiv`,
  `PaperLib.EuclideanSpace.intLatticeEquiv_apply_apply`,
  `PaperLib.EuclideanSpace.intLatticeEquiv_symm_apply`,
  `PaperLib.EuclideanSpace.intCast_intLatticeEquiv_symm`,
  `PaperLib.EuclideanSpace.coe_intLatticeTwoEquiv`,
  `PaperLib.EuclideanSpace.intLatticeTwoEquiv_apply_zero`,
  `PaperLib.EuclideanSpace.intLatticeTwoEquiv_apply_one`,
  `PaperLib.EuclideanSpace.intLatticeTwoEquiv_symm_apply`,
  `PaperLib.EuclideanSpace.intLatticeTwoEquiv_symm_fst`,
  `PaperLib.EuclideanSpace.intLatticeTwoEquiv_symm_snd`,
  `PaperLib.EuclideanSpace.dist_intLatticeEquiv_sq`,
  `PaperLib.EuclideanSpace.dist_intLatticeTwoEquiv_sq`
- `PaperLib.SimpleGraph.intSqDistGraph_def`, `PaperLib.SimpleGraph.intSqDistGraph_adj`,
  `PaperLib.SimpleGraph.intSqDistGraph_adj_of_pos`, `PaperLib.SimpleGraph.intSqDistGraph_zero`,
  `PaperLib.SimpleGraph.intSqDistGraphTwo_def`, `PaperLib.SimpleGraph.intSqDistGraphTwo_adj`,
  `PaperLib.SimpleGraph.intSqDistGraphTwo_adj_of_pos`,
  `PaperLib.SimpleGraph.intSqDistGraphTwo_zero`,
  `PaperLib.SimpleGraph.intSqDistGraphTwoIso_apply`,
  `PaperLib.SimpleGraph.intSqDistGraphTwoIso_symm_apply`,
  `PaperLib.SimpleGraph.metricDistGraphIntLatticeIso_apply`,
  `PaperLib.SimpleGraph.metricDistGraphIntLatticeIso_symm_apply`,
  `PaperLib.SimpleGraph.metricDistGraphIntLatticeTwoIso_apply`,
  `PaperLib.SimpleGraph.metricDistGraphIntLatticeTwoIso_symm_apply`
- `PaperLib.EuclideanSpace.isRealizedDist_intLattice_iff`,
  `PaperLib.EuclideanSpace.isRealizedDist_intLattice_one_iff`,
  `PaperLib.EuclideanSpace.isRealizedDist_intLattice_two_iff`
- `PaperLib.SimpleGraph.intSqDistGraphTwo.translateIso_apply`,
  `PaperLib.SimpleGraph.intSqDistGraphTwo.translateIso_symm_apply`,
  `PaperLib.SimpleGraph.metricDistGraphIntLatticeTwo.coe_translateIso_apply`,
  `PaperLib.SimpleGraph.metricDistGraphIntLatticeTwo.coe_translateIso_symm_apply`,
  `PaperLib.SimpleGraph.metricDistGraphIntLatticeTwo.translateIso_intLatticeTwoEquiv`

## References

- J. Matoušek, *Lectures on Discrete Geometry*, Springer, 2002,
  DOI: `10.1007/978-1-4613-0039-7`.
- P. Brass, W. O. J. Moser, and J. Pach, *Research Problems in Discrete Geometry*, Springer, 2005,
  DOI: `10.1007/0-387-29929-7`.
- P. Erdős, *On Sets of Distances of n Points*, Amer. Math. Monthly **53**(5) (1946), 248–250,
  DOI: `10.2307/2305092`.
- S. Klavžar and G. Rus, *The general position number of integer lattices*, Appl. Math. Comput.
  **390** (2021), 125664, DOI: `10.1016/j.amc.2020.125664`.
-/

public section

namespace PaperLib

namespace EuclideanSpace

/-! ### Integer lattices in `EuclideanSpace ℝ (Fin n)` -/

section IntLattice

/-- The standard integer lattice `ℤⁿ` inside `EuclideanSpace ℝ (Fin n)`. -/
def intLattice (n : ℕ) : _root_.Set (_root_.EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, ∃ k : ℤ, x i = k}

/-- Definitional expansion of `PaperLib.EuclideanSpace.intLattice`. -/
theorem intLattice_def (n : ℕ) :
    intLattice n = {x : _root_.EuclideanSpace ℝ (Fin n) | ∀ i, ∃ k : ℤ, x i = k} := by
  rfl

/-- Membership characterization of `PaperLib.EuclideanSpace.intLattice`. -/
@[grind =]
theorem mem_intLattice_iff {n : ℕ} {x : _root_.EuclideanSpace ℝ (Fin n)} :
    x ∈ intLattice n ↔ ∀ i, ∃ k : ℤ, x i = k :=
  Iff.rfl

/-- The origin belongs to `PaperLib.EuclideanSpace.intLattice n`. -/
theorem zero_mem_intLattice (n : ℕ) : (0 : _root_.EuclideanSpace ℝ (Fin n)) ∈ intLattice n :=
  fun _ ↦ ⟨0, by simp⟩

/-- `PaperLib.EuclideanSpace.intLattice n` is closed under addition. -/
theorem add_mem_intLattice {n : ℕ} {x y : _root_.EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ intLattice n) (hy : y ∈ intLattice n) : x + y ∈ intLattice n := by
  intro i
  obtain ⟨a, ha⟩ := hx i
  obtain ⟨b, hb⟩ := hy i
  exact ⟨a + b, by simp [ha, hb]⟩

/-- `PaperLib.EuclideanSpace.intLattice n` is closed under negation. -/
theorem neg_mem_intLattice {n : ℕ} {x : _root_.EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ intLattice n) : -x ∈ intLattice n := by
  intro i
  obtain ⟨a, ha⟩ := hx i
  exact ⟨-a, by simp [ha]⟩

/-- `PaperLib.EuclideanSpace.intLattice n` is closed under subtraction. -/
theorem sub_mem_intLattice {n : ℕ} {x y : _root_.EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ intLattice n) (hy : y ∈ intLattice n) : x - y ∈ intLattice n := by
  rw [sub_eq_add_neg]
  exact add_mem_intLattice hx (neg_mem_intLattice hy)

/-- Taking the integer floor of a coordinate of a point in `PaperLib.EuclideanSpace.intLattice n`
recovers that coordinate exactly upon casting back to `ℝ`. -/
@[simp]
theorem intCast_floor_of_mem_intLattice {n : ℕ} {x : _root_.EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ intLattice n) (i : Fin n) :
    ((Int.floor (x i) : ℤ) : ℝ) = x i := by
  obtain ⟨k, hk⟩ := hx i
  rw [hk, Int.floor_intCast]

/-- Canonical bijection between `Fin n → ℤ` and `PaperLib.EuclideanSpace.intLattice n`. -/
noncomputable def intLatticeEquiv (n : ℕ) : (Fin n → ℤ) ≃ intLattice n where
  toFun x := ⟨WithLp.toLp 2 (fun i ↦ (x i : ℝ)), fun i ↦ ⟨x i, rfl⟩⟩
  invFun u := fun i ↦ Int.floor (u.1 i)
  left_inv x := by
    ext i
    simp
  right_inv u := by
    ext i
    exact intCast_floor_of_mem_intLattice u.2 i

/-- Ambient Euclidean coordinates of `PaperLib.EuclideanSpace.intLatticeEquiv n x`. -/
@[simp, grind =]
theorem coe_intLatticeEquiv {n : ℕ} (x : Fin n → ℤ) :
    (intLatticeEquiv n x : _root_.EuclideanSpace ℝ (Fin n)) =
      WithLp.toLp 2 (fun i ↦ (x i : ℝ)) := by
  rfl

/-- Coordinate evaluation of `PaperLib.EuclideanSpace.intLatticeEquiv n x`. -/
theorem intLatticeEquiv_apply_apply {n : ℕ} (x : Fin n → ℤ) (i : Fin n) :
    (intLatticeEquiv n x : _root_.EuclideanSpace ℝ (Fin n)) i = x i := by
  rfl

/-- Coordinate evaluation of `(PaperLib.EuclideanSpace.intLatticeEquiv n).symm u`. -/
@[simp, grind =]
theorem intLatticeEquiv_symm_apply {n : ℕ} (u : intLattice n) (i : Fin n) :
    (intLatticeEquiv n).symm u i = Int.floor ((u : _root_.EuclideanSpace ℝ (Fin n)) i) := by
  rfl

/-- Casting `(PaperLib.EuclideanSpace.intLatticeEquiv n).symm u i` back to `ℝ` recovers the `i`-th
coordinate of `u`. -/
theorem intCast_intLatticeEquiv_symm {n : ℕ} (u : intLattice n) (i : Fin n) :
    (((intLatticeEquiv n).symm u i : ℤ) : ℝ) = (u : _root_.EuclideanSpace ℝ (Fin n)) i :=
  intCast_floor_of_mem_intLattice u.2 i

/-- Canonical bijection between `ℤ × ℤ` and `PaperLib.EuclideanSpace.intLattice 2`. -/
noncomputable def intLatticeTwoEquiv : (ℤ × ℤ) ≃ intLattice 2 where
  toFun p :=
    ⟨WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)], fun i ↦ by
      fin_cases i
      · exact ⟨p.1, rfl⟩
      · exact ⟨p.2, rfl⟩⟩
  invFun u := (Int.floor (u.1 0), Int.floor (u.1 1))
  left_inv p := by
    ext <;> simp
  right_inv u := by
    ext i
    fin_cases i
    · exact intCast_floor_of_mem_intLattice u.2 0
    · exact intCast_floor_of_mem_intLattice u.2 1

/-- Ambient Euclidean coordinates of `PaperLib.EuclideanSpace.intLatticeTwoEquiv p`. -/
@[simp, grind =]
theorem coe_intLatticeTwoEquiv (p : ℤ × ℤ) :
    (intLatticeTwoEquiv p : _root_.EuclideanSpace ℝ (Fin 2)) =
      WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)] := by
  rfl

/-- Zeroth coordinate of `PaperLib.EuclideanSpace.intLatticeTwoEquiv p`. -/
theorem intLatticeTwoEquiv_apply_zero (p : ℤ × ℤ) :
    (intLatticeTwoEquiv p : _root_.EuclideanSpace ℝ (Fin 2)) 0 = p.1 := by
  rfl

/-- First coordinate of `PaperLib.EuclideanSpace.intLatticeTwoEquiv p`. -/
theorem intLatticeTwoEquiv_apply_one (p : ℤ × ℤ) :
    (intLatticeTwoEquiv p : _root_.EuclideanSpace ℝ (Fin 2)) 1 = p.2 := by
  rfl

/-- Inverse evaluation of `PaperLib.EuclideanSpace.intLatticeTwoEquiv`. -/
@[simp, grind =]
theorem intLatticeTwoEquiv_symm_apply (u : intLattice 2) :
    intLatticeTwoEquiv.symm u =
      (Int.floor ((u : _root_.EuclideanSpace ℝ (Fin 2)) 0),
       Int.floor ((u : _root_.EuclideanSpace ℝ (Fin 2)) 1)) := by
  rfl

/-- First component of `PaperLib.EuclideanSpace.intLatticeTwoEquiv.symm u`. -/
theorem intLatticeTwoEquiv_symm_fst (u : intLattice 2) :
    (intLatticeTwoEquiv.symm u).1 = Int.floor ((u : _root_.EuclideanSpace ℝ (Fin 2)) 0) := by
  rfl

/-- Second component of `PaperLib.EuclideanSpace.intLatticeTwoEquiv.symm u`. -/
theorem intLatticeTwoEquiv_symm_snd (u : intLattice 2) :
    (intLatticeTwoEquiv.symm u).2 = Int.floor ((u : _root_.EuclideanSpace ℝ (Fin 2)) 1) := by
  rfl

/-- Exact squared Euclidean distance formula between two points of
`PaperLib.EuclideanSpace.intLattice n`. -/
theorem dist_intLatticeEquiv_sq {n : ℕ} (x y : Fin n → ℤ) :
    dist (intLatticeEquiv n x).1 (intLatticeEquiv n y).1 ^ 2 =
      ∑ i, ((x i - y i : ℤ) : ℝ) ^ 2 := by
  rw [_root_.EuclideanSpace.dist_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.dist_eq, sq_abs]

/-- Exact squared Euclidean distance formula between two points of
`PaperLib.EuclideanSpace.intLattice 2`. -/
theorem dist_intLatticeTwoEquiv_sq (x y : ℤ × ℤ) :
    dist (intLatticeTwoEquiv x).1 (intLatticeTwoEquiv y).1 ^ 2 =
      ((x.1 - y.1 : ℤ) : ℝ) ^ 2 + ((x.2 - y.2 : ℤ) : ℝ) ^ 2 := by
  rw [_root_.EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

end IntLattice

end EuclideanSpace

/-! ### Integer squared-distance graphs and lattice isomorphisms -/

namespace SimpleGraph

open _root_.SimpleGraph

section IntSqDistGraph

/-- The squared-distance-`r` graph on `Fin n → ℤ`, joining distinct integer vectors `x ≠ y` whose
coordinatewise squared difference sums to `r`. -/
def intSqDistGraph (n r : ℕ) : _root_.SimpleGraph (Fin n → ℤ) where
  Adj x y := x ≠ y ∧ ∑ i, (x i - y i) ^ 2 = (r : ℤ)
  symm.symm _ _ h := ⟨h.1.symm, by simpa only [sub_sq_comm] using h.2⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional expansion of `PaperLib.SimpleGraph.intSqDistGraph`. -/
theorem intSqDistGraph_def (n r : ℕ) :
    intSqDistGraph n r =
      _root_.SimpleGraph.mk (fun x y : Fin n → ℤ ↦ x ≠ y ∧ ∑ i, (x i - y i) ^ 2 = (r : ℤ))
        ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa only [sub_sq_comm] using h.2⟩⟩
        ⟨fun _ h ↦ h.1 rfl⟩ := by
  rfl

/-- Adjacency characterization for `PaperLib.SimpleGraph.intSqDistGraph`. -/
@[simp, grind =]
theorem intSqDistGraph_adj {n r : ℕ} {x y : Fin n → ℤ} :
    (intSqDistGraph n r).Adj x y ↔ x ≠ y ∧ ∑ i, (x i - y i) ^ 2 = (r : ℤ) :=
  Iff.rfl

/-- For positive `r`, distinctness in `PaperLib.SimpleGraph.intSqDistGraph n r` is automatic from
the squared-distance equation. -/
theorem intSqDistGraph_adj_of_pos {n r : ℕ} (hr : 0 < r) {x y : Fin n → ℤ} :
    (intSqDistGraph n r).Adj x y ↔ ∑ i, (x i - y i) ^ 2 = (r : ℤ) := by
  rw [intSqDistGraph_adj, and_iff_right_iff_imp]
  intro h hxy
  subst hxy
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero] at h
  exact hr.ne (Int.ofNat.inj h)

/-- At `r = 0`, `PaperLib.SimpleGraph.intSqDistGraph n 0` is the edgeless graph `⊥`. -/
@[simp]
theorem intSqDistGraph_zero (n : ℕ) : intSqDistGraph n 0 = ⊥ := by
  rw [eq_bot_iff_forall_not_adj]
  intro x y ⟨hne, hsum⟩
  simp only [Nat.cast_zero] at hsum
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (x i - y i))] at hsum
  apply hne
  ext i
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hsum i (Finset.mem_univ i)))

/-- The squared-distance-`r` graph on `ℤ × ℤ`, joining distinct planar integer pairs `x ≠ y` with
`(x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 = r`. -/
def intSqDistGraphTwo (r : ℕ) : _root_.SimpleGraph (ℤ × ℤ) where
  Adj x y := x ≠ y ∧ (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 = (r : ℤ)
  symm.symm _ _ h := ⟨h.1.symm, by simpa only [sub_sq_comm] using h.2⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional expansion of `PaperLib.SimpleGraph.intSqDistGraphTwo`. -/
theorem intSqDistGraphTwo_def (r : ℕ) :
    intSqDistGraphTwo r =
      _root_.SimpleGraph.mk
        (fun x y : ℤ × ℤ ↦ x ≠ y ∧ (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 = (r : ℤ))
        ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa only [sub_sq_comm] using h.2⟩⟩
        ⟨fun _ h ↦ h.1 rfl⟩ := by
  rfl

/-- Adjacency characterization for `PaperLib.SimpleGraph.intSqDistGraphTwo`. -/
@[simp, grind =]
theorem intSqDistGraphTwo_adj {r : ℕ} {x y : ℤ × ℤ} :
    (intSqDistGraphTwo r).Adj x y ↔ x ≠ y ∧ (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 = (r : ℤ) :=
  Iff.rfl

/-- For positive `r`, distinctness in `PaperLib.SimpleGraph.intSqDistGraphTwo r` is automatic from
the sum-of-two-squares equation. -/
theorem intSqDistGraphTwo_adj_of_pos {r : ℕ} (hr : 0 < r) {x y : ℤ × ℤ} :
    (intSqDistGraphTwo r).Adj x y ↔ (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 = (r : ℤ) := by
  rw [intSqDistGraphTwo_adj, and_iff_right_iff_imp]
  intro h hxy
  subst hxy
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h
  exact hr.ne (Int.ofNat.inj h)

/-- At `r = 0`, `PaperLib.SimpleGraph.intSqDistGraphTwo 0` is the edgeless graph `⊥`. -/
@[simp]
theorem intSqDistGraphTwo_zero : intSqDistGraphTwo 0 = ⊥ := by
  rw [eq_bot_iff_forall_not_adj]
  intro x y ⟨hne, hsum⟩
  simp only [Nat.cast_zero] at hsum
  have h1 : (x.1 - y.1) ^ 2 = 0 :=
    le_antisymm (le_add_of_nonneg_right (sq_nonneg (x.2 - y.2)) |>.trans_eq hsum) (sq_nonneg _)
  have h2 : (x.2 - y.2) ^ 2 = 0 :=
    le_antisymm (le_add_of_nonneg_left (sq_nonneg (x.1 - y.1)) |>.trans_eq hsum) (sq_nonneg _)
  apply hne
  ext
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h2)

/-- Canonical graph isomorphism between `PaperLib.SimpleGraph.intSqDistGraph 2 r` and
`PaperLib.SimpleGraph.intSqDistGraphTwo r`. -/
def intSqDistGraphTwoIso {r : ℕ} : intSqDistGraph 2 r ≃g intSqDistGraphTwo r where
  toFun x := (x 0, x 1)
  invFun p := ![p.1, p.2]
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv p := by
    ext <;> rfl
  map_rel_iff' {x y} := by
    simp only [intSqDistGraphTwo_adj, intSqDistGraph_adj, Fin.sum_univ_two, ne_eq]
    refine and_congr ?_ Iff.rfl
    rw [not_iff_not]
    constructor
    · intro h
      ext i
      fin_cases i
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    · rintro rfl
      rfl

@[simp]
theorem intSqDistGraphTwoIso_apply {r : ℕ} (x : Fin 2 → ℤ) :
    intSqDistGraphTwoIso (r := r) x = (x 0, x 1) := by
  rfl

@[simp]
theorem intSqDistGraphTwoIso_symm_apply {r : ℕ} (p : ℤ × ℤ) :
    (intSqDistGraphTwoIso (r := r)).symm p = ![p.1, p.2] := by
  rfl

/-- Canonical graph isomorphism identifying the distance-`√r` graph on
`PaperLib.EuclideanSpace.intLattice n` with `PaperLib.SimpleGraph.intSqDistGraph n r`. -/
noncomputable def metricDistGraphIntLatticeIso (n r : ℕ) :
    metricDistGraph (PaperLib.EuclideanSpace.intLattice n) (Real.sqrt r) ≃g
      intSqDistGraph n r where
  toEquiv := (PaperLib.EuclideanSpace.intLatticeEquiv n).symm
  map_rel_iff' {u w} := by
    obtain ⟨x, rfl⟩ := (PaperLib.EuclideanSpace.intLatticeEquiv n).surjective u
    obtain ⟨y, rfl⟩ := (PaperLib.EuclideanSpace.intLatticeEquiv n).surjective w
    simp only [Equiv.symm_apply_apply, intSqDistGraph_adj, metricDistGraph_adj, ne_eq,
      EmbeddingLike.apply_eq_iff_eq]
    refine and_congr Iff.rfl ?_
    rw [← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _),
      PaperLib.EuclideanSpace.dist_intLatticeEquiv_sq, Real.sq_sqrt (Nat.cast_nonneg r)]
    exact_mod_cast Iff.rfl

@[simp]
theorem metricDistGraphIntLatticeIso_apply (n r : ℕ)
    (u : PaperLib.EuclideanSpace.intLattice n) :
    metricDistGraphIntLatticeIso n r u = (PaperLib.EuclideanSpace.intLatticeEquiv n).symm u := by
  rfl

@[simp]
theorem metricDistGraphIntLatticeIso_symm_apply (n r : ℕ) (x : Fin n → ℤ) :
    (metricDistGraphIntLatticeIso n r).symm x = PaperLib.EuclideanSpace.intLatticeEquiv n x := by
  rfl

/-- Canonical graph isomorphism identifying the distance-`√r` graph on
`PaperLib.EuclideanSpace.intLattice 2` with `PaperLib.SimpleGraph.intSqDistGraphTwo r`. -/
noncomputable def metricDistGraphIntLatticeTwoIso (r : ℕ) :
    metricDistGraph (PaperLib.EuclideanSpace.intLattice 2) (Real.sqrt r) ≃g
      intSqDistGraphTwo r where
  toEquiv := PaperLib.EuclideanSpace.intLatticeTwoEquiv.symm
  map_rel_iff' {u w} := by
    obtain ⟨x, rfl⟩ := PaperLib.EuclideanSpace.intLatticeTwoEquiv.surjective u
    obtain ⟨y, rfl⟩ := PaperLib.EuclideanSpace.intLatticeTwoEquiv.surjective w
    simp only [Equiv.symm_apply_apply, intSqDistGraphTwo_adj, metricDistGraph_adj, ne_eq,
      EmbeddingLike.apply_eq_iff_eq]
    refine and_congr Iff.rfl ?_
    rw [← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _),
      PaperLib.EuclideanSpace.dist_intLatticeTwoEquiv_sq, Real.sq_sqrt (Nat.cast_nonneg r)]
    exact_mod_cast Iff.rfl

@[simp]
theorem metricDistGraphIntLatticeTwoIso_apply (r : ℕ)
    (u : PaperLib.EuclideanSpace.intLattice 2) :
    metricDistGraphIntLatticeTwoIso r u = PaperLib.EuclideanSpace.intLatticeTwoEquiv.symm u := by
  rfl

@[simp]
theorem metricDistGraphIntLatticeTwoIso_symm_apply (r : ℕ) (p : ℤ × ℤ) :
    (metricDistGraphIntLatticeTwoIso r).symm p = PaperLib.EuclideanSpace.intLatticeTwoEquiv p := by
  rfl

end IntSqDistGraph

end SimpleGraph

/-! ### Realized distances of integer lattices -/

namespace EuclideanSpace

section RealizedIntLattice

/-- A real number `d` is a realized distance of `PaperLib.EuclideanSpace.intLattice n` iff `d = √r`
for some positive integer `r` representable as a sum of `n` integer squares. -/
theorem isRealizedDist_intLattice_iff {n : ℕ} {d : ℝ} :
    PaperLib.Set.IsRealizedDist (intLattice n) d ↔
      ∃ r : ℕ, 0 < r ∧ (∃ v : Fin n → ℤ, (r : ℤ) = ∑ i, v i ^ 2) ∧ d = Real.sqrt r := by
  rw [PaperLib.Set.isRealizedDist_iff]
  constructor
  · rintro ⟨u, w, hne, hdist⟩
    set x := (intLatticeEquiv n).symm u
    set y := (intLatticeEquiv n).symm w
    have hxy : x ≠ y := fun h ↦ hne ((intLatticeEquiv n).symm.injective h)
    have hpos_int : (0 : ℤ) < ∑ i, (x i - y i) ^ 2 := by
      have hne_sub : ∃ i, x i - y i ≠ 0 := by
        by_contra! hzero
        exact hxy (funext fun i ↦ sub_eq_zero.mp (hzero i))
      obtain ⟨i₀, hi₀⟩ := hne_sub
      have hsq_pos : (0 : ℤ) < (x i₀ - y i₀) ^ 2 := sq_pos_of_ne_zero hi₀
      exact lt_of_lt_of_le hsq_pos
        (Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i - y i)) (Finset.mem_univ i₀))
    refine ⟨(∑ i, (x i - y i) ^ 2).toNat, Int.lt_toNat.mpr hpos_int, ⟨x - y, ?_⟩, ?_⟩
    · simp only [Pi.sub_apply]
      exact Int.toNat_of_nonneg hpos_int.le
    · have hsq : d ^ 2 = ((∑ i, (x i - y i) ^ 2).toNat : ℝ) := by
        rw [← hdist]
        have hu : (intLatticeEquiv n x).1 = u.1 :=
          congrArg Subtype.val ((intLatticeEquiv n).apply_symm_apply u)
        have hw : (intLatticeEquiv n y).1 = w.1 :=
          congrArg Subtype.val ((intLatticeEquiv n).apply_symm_apply w)
        rw [← hu, ← hw, dist_intLatticeEquiv_sq]
        have hcast : ((∑ i, (x i - y i) ^ 2 : ℤ) : ℝ) =
            (((∑ i, (x i - y i) ^ 2).toNat : ℤ) : ℝ) :=
          congrArg Int.cast (Int.toNat_of_nonneg hpos_int.le).symm
        push_cast at hcast ⊢
        exact hcast
      have hd_nonneg : 0 ≤ d := hdist ▸ dist_nonneg
      rw [← Real.sqrt_sq hd_nonneg, hsq]
  · rintro ⟨r, hr, ⟨v, hv⟩, rfl⟩
    have hv_ne : v ≠ 0 := by
      rintro rfl
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero] at hv
      exact hr.ne (Int.ofNat.inj hv.symm)
    refine ⟨intLatticeEquiv n v, intLatticeEquiv n 0,
      fun h ↦ hv_ne ((intLatticeEquiv n).injective h), ?_⟩
    rw [← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _), dist_intLatticeEquiv_sq,
      Real.sq_sqrt (Nat.cast_nonneg r)]
    have hcast : ((∑ i, (v i - (0 : Fin n → ℤ) i) ^ 2 : ℤ) : ℝ) = ((r : ℤ) : ℝ) := by
      simp only [Pi.zero_apply, sub_zero]
      exact congrArg Int.cast hv.symm
    push_cast at hcast ⊢
    exact hcast

/-- In dimension `1`, the realized distances of `PaperLib.EuclideanSpace.intLattice 1` are
precisely the positive integers. -/
theorem isRealizedDist_intLattice_one_iff {d : ℝ} :
    PaperLib.Set.IsRealizedDist (intLattice 1) d ↔ ∃ k : ℕ, 0 < k ∧ d = k := by
  rw [isRealizedDist_intLattice_iff]
  constructor
  · rintro ⟨r, hr, ⟨v, hv⟩, rfl⟩
    simp only [Fin.sum_univ_one] at hv
    have hk_pos : 0 < (v 0).natAbs := by
      rw [Int.natAbs_pos]
      rintro h0
      rw [h0] at hv
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hv
      exact hr.ne (Int.ofNat.inj hv.symm)
    have hr_eq : r = (v 0).natAbs ^ 2 := by
      zify
      rw [hv, sq_abs]
    refine ⟨(v 0).natAbs, hk_pos, ?_⟩
    rw [hr_eq, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)]
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k ^ 2, Nat.pow_pos hk, ⟨fun _ ↦ (k : ℤ), ?_⟩, ?_⟩
    · simp
    · rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)]

/-- In dimension `2`, the realized distances of `PaperLib.EuclideanSpace.intLattice 2` are
precisely the square roots `√r` of positive integers `r` that are sums of two integer squares. -/
theorem isRealizedDist_intLattice_two_iff {d : ℝ} :
    PaperLib.Set.IsRealizedDist (intLattice 2) d ↔
      ∃ r : ℕ, 0 < r ∧ (∃ a b : ℤ, (r : ℤ) = a ^ 2 + b ^ 2) ∧ d = Real.sqrt r := by
  rw [isRealizedDist_intLattice_iff]
  refine exists_congr fun r ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v 0, v 1, by simpa [Fin.sum_univ_two] using hv⟩
  · rintro ⟨a, b, hab⟩
    exact ⟨![a, b], by simpa [Fin.sum_univ_two] using hab⟩

end RealizedIntLattice

end EuclideanSpace

/-! ### Translation automorphisms of planar integer lattice graphs -/

namespace SimpleGraph

open _root_.SimpleGraph

namespace intSqDistGraphTwo

/-- Translation by `v : ℤ × ℤ` is a graph automorphism of
`PaperLib.SimpleGraph.intSqDistGraphTwo r`. -/
def translateIso {r : ℕ} (v : ℤ × ℤ) : intSqDistGraphTwo r ≃g intSqDistGraphTwo r where
  toFun x := (x.1 + v.1, x.2 + v.2)
  invFun y := (y.1 - v.1, y.2 - v.2)
  left_inv x := by
    ext <;> simp
  right_inv y := by
    ext <;> simp
  map_rel_iff' {x y} := by
    simp only [intSqDistGraphTwo_adj, ne_eq, Prod.ext_iff]
    change ¬(x.1 + v.1 = y.1 + v.1 ∧ x.2 + v.2 = y.2 + v.2) ∧
        (x.1 + v.1 - (y.1 + v.1)) ^ 2 + (x.2 + v.2 - (y.2 + v.2)) ^ 2 = (r : ℤ) ↔
      ¬(x.1 = y.1 ∧ x.2 = y.2) ∧ (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 = (r : ℤ)
    have h1 : x.1 + v.1 - (y.1 + v.1) = x.1 - y.1 := by ring
    have h2 : x.2 + v.2 - (y.2 + v.2) = x.2 - y.2 := by ring
    simp only [add_left_inj, h1, h2]

@[simp]
theorem translateIso_apply {r : ℕ} (v x : ℤ × ℤ) :
    translateIso (r := r) v x = (x.1 + v.1, x.2 + v.2) := by
  rfl

@[simp]
theorem translateIso_symm_apply {r : ℕ} (v y : ℤ × ℤ) :
    (translateIso (r := r) v).symm y = (y.1 - v.1, y.2 - v.2) := by
  rfl

end intSqDistGraphTwo

namespace metricDistGraphIntLatticeTwo

/-- Translation by an integer vector `v : ℤ × ℤ` is a graph automorphism of
`PaperLib.SimpleGraph.metricDistGraph (PaperLib.EuclideanSpace.intLattice 2) d`. -/
noncomputable def translateIso {d : ℝ} (v : ℤ × ℤ) :
    metricDistGraph (PaperLib.EuclideanSpace.intLattice 2) d ≃g
      metricDistGraph (PaperLib.EuclideanSpace.intLattice 2) d where
  toFun u := ⟨u.1 + (PaperLib.EuclideanSpace.intLatticeTwoEquiv v).1,
    PaperLib.EuclideanSpace.add_mem_intLattice u.2
      (PaperLib.EuclideanSpace.intLatticeTwoEquiv v).2⟩
  invFun u := ⟨u.1 - (PaperLib.EuclideanSpace.intLatticeTwoEquiv v).1,
    PaperLib.EuclideanSpace.sub_mem_intLattice u.2
      (PaperLib.EuclideanSpace.intLatticeTwoEquiv v).2⟩
  left_inv u := Subtype.ext (add_sub_cancel_right u.1 _)
  right_inv u := Subtype.ext (sub_add_cancel u.1 _)
  map_rel_iff' {u w} := by
    simp only [metricDistGraph_adj, ne_eq, Subtype.ext_iff]
    change ¬(u.1 + (PaperLib.EuclideanSpace.intLatticeTwoEquiv v).1 =
          w.1 + (PaperLib.EuclideanSpace.intLatticeTwoEquiv v).1) ∧
        dist (u.1 + (PaperLib.EuclideanSpace.intLatticeTwoEquiv v).1)
          (w.1 + (PaperLib.EuclideanSpace.intLatticeTwoEquiv v).1) = d ↔
      ¬(u.1 = w.1) ∧ dist u.1 w.1 = d
    simp only [add_left_inj, dist_add_right]

@[simp]
theorem coe_translateIso_apply {d : ℝ} (v : ℤ × ℤ)
    (u : PaperLib.EuclideanSpace.intLattice 2) :
    (translateIso (d := d) v u : _root_.EuclideanSpace ℝ (Fin 2)) =
      u.1 + (PaperLib.EuclideanSpace.intLatticeTwoEquiv v).1 := by
  rfl

@[simp]
theorem coe_translateIso_symm_apply {d : ℝ} (v : ℤ × ℤ)
    (u : PaperLib.EuclideanSpace.intLattice 2) :
    ((translateIso (d := d) v).symm u : _root_.EuclideanSpace ℝ (Fin 2)) =
      u.1 - (PaperLib.EuclideanSpace.intLatticeTwoEquiv v).1 := by
  rfl

theorem translateIso_intLatticeTwoEquiv {d : ℝ} (v x : ℤ × ℤ) :
    translateIso (d := d) v (PaperLib.EuclideanSpace.intLatticeTwoEquiv x) =
      PaperLib.EuclideanSpace.intLatticeTwoEquiv (x.1 + v.1, x.2 + v.2) := by
  ext i
  fin_cases i <;> simp

end metricDistGraphIntLatticeTwo

end SimpleGraph

end PaperLib
