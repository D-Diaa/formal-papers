module

public import PaperLib.Optimization.IntegerProgramming.DifferenceConstraints
public import PaperLib.Optimization.IntegerProgramming.GraverEdges

import Mathlib.Topology.MetricSpace.Bounded

/-!
# Axial Transportation Polytopes, Total Unimodularity, and 3D North-West-Up Monge Sequences

This module formalizes 2-way and 3-way axial transportation polytopes on finite index sets,
two-way total unimodularity, and the generalized 3-way North-West-Up greedy algorithm:

1. **2-way transportation polytopes and total unimodularity**: `Matrix.twoWaySumMatrix` encodes
   row and column sums of `l × m` tables; negating its column-sum rows and transposing places it
   in `isTotallyUnimodular_of_single_sub_single`, proving
   `Matrix.isTotallyUnimodular_twoWaySumMatrix` and integrality of vertices of integer-marginal
   2-way transportation polytopes
   `Matrix.extremePoints_twoWayTransportationPolytope_subset_intPoints`.
2. **3-way axial transportation polytopes**: `Matrix.threeWaySumMatrix` and
   `Matrix.threeWayTransportationPolytope` formalize 3-way tables with fixed 1-marginals, along with
   convexity, closedness, and compactness.
3. **Generalized 3D North-West-Up algorithm**: `Matrix.northWestUp` processes any complete
   `Nodup` ordering `seq : List (l × m × n)` greedily, producing a feasible solution in
   `threeWayTransportationPolytope` whenever `0 ≤ a₁, a₂, a₃` and `∑ a₁ = ∑ a₂ = ∑ a₃`, and
   preserving integrality (`Matrix.northWestUp_int_mem`).

## Main declarations

- `Matrix.twoWaySumMatrix`, `Matrix.twoWayTransportationPolytope`,
  `Matrix.isTotallyUnimodular_twoWaySumMatrix`,
  `Matrix.extremePoints_twoWayTransportationPolytope_subset_intPoints`: 2-way transportation
  polytopes, total unimodularity, and integral extreme points.
- `Matrix.threeWaySumMatrix`, `Matrix.threeWayTransportationPolytope`,
  `Matrix.isCompact_threeWayTransportationPolytope`: 3-way axial transportation polytopes.
- `Matrix.northWestUp`, `Matrix.northWestUp_eq_zero_of_notMem`,
  `Matrix.northWestUp_cons_of_notMem`, `Matrix.northWestUp_append_of_min_eq_zero`,
  `Matrix.northWestUp_mem_threeWayTransportationPolytope_of_nodup`,
  `Matrix.northWestUp_mem_threeWayTransportationPolytope`,
  `Matrix.northWestUp_int_mem_of_nodup`, `Matrix.northWestUp_int_mem`: generalized 3D
  North-West-Up algorithm, prefix/sublist properties, real feasibility, and integrality.
-/

@[expose] public section

namespace Matrix

/-! ### 1. 2-way transportation polytopes and total unimodularity -/

section TwoWay

variable {l m : Type*}

/-- The `0/1` incidence matrix computing row sums (`Sum.inl`) and column sums (`Sum.inr`) of an
`l × m` table. -/
def twoWaySumMatrix (l m : Type*) [DecidableEq l] [DecidableEq m] : Matrix (l ⊕ m) (l × m) ℤ :=
  Matrix.of fun r c ↦ match r with
    | Sum.inl i => if c.1 = i then 1 else 0
    | Sum.inr j => if c.2 = j then 1 else 0

/-- Definitional unfolding of `Matrix.twoWaySumMatrix`. -/
lemma twoWaySumMatrix_def [DecidableEq l] [DecidableEq m] :
    twoWaySumMatrix l m = Matrix.of fun r c ↦ match r with
      | Sum.inl i => if c.1 = i then 1 else 0
      | Sum.inr j => if c.2 = j then 1 else 0 :=
  rfl

@[simp]
lemma twoWaySumMatrix_inl [DecidableEq l] [DecidableEq m] (i : l) (c : l × m) :
    twoWaySumMatrix l m (Sum.inl i) c = if c.1 = i then 1 else 0 :=
  rfl

@[simp]
lemma twoWaySumMatrix_inr [DecidableEq l] [DecidableEq m] (j : m) (c : l × m) :
    twoWaySumMatrix l m (Sum.inr j) c = if c.2 = j then 1 else 0 :=
  rfl

/-- Evaluation of `twoWaySumMatrix l m *ᵥ x` at `Sum.inl i` and `Sum.inr j`. -/
@[simp]
theorem twoWaySumMatrix_mulVec_inl [Fintype l] [Fintype m] [DecidableEq l] [DecidableEq m]
    {R : Type*} [CommRing R] (f : ℤ →+* R) (x : l × m → R) (i : l) :
    ((twoWaySumMatrix l m).map f *ᵥ x) (Sum.inl i) = ∑ j : m, x (i, j) := by
  classical
  change ∑ c : l × m, ((twoWaySumMatrix l m).map f) (Sum.inl i) c * x c = ∑ j : m, x (i, j)
  rw [Fintype.sum_prod_type]
  simp only [twoWaySumMatrix_def, map_apply, of_apply]
  calc ∑ a : l, ∑ b : m, f (if a = i then 1 else 0) * x (a, b)
      = ∑ a : l, (if a = i then ∑ b : m, x (a, b) else 0) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases ha : a = i <;> simp [ha]
    _ = ∑ j : m, x (i, j) := by simp

@[simp]
theorem twoWaySumMatrix_mulVec_inr [Fintype l] [Fintype m] [DecidableEq l] [DecidableEq m]
    {R : Type*} [CommRing R] (f : ℤ →+* R) (x : l × m → R) (j : m) :
    ((twoWaySumMatrix l m).map f *ᵥ x) (Sum.inr j) = ∑ i : l, x (i, j) := by
  classical
  change ∑ c : l × m, ((twoWaySumMatrix l m).map f) (Sum.inr j) c * x c = ∑ i : l, x (i, j)
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [twoWaySumMatrix_def, map_apply, of_apply]
  calc ∑ b : m, ∑ a : l, f (if b = j then 1 else 0) * x (a, b)
      = ∑ b : m, (if b = j then ∑ a : l, x (a, b) else 0) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases hb : b = j <;> simp [hb]
    _ = ∑ i : l, x (i, j) := by simp

/-- The 2-way transportation polytope with row sums `a : l → ℝ` and column sums `b : m → ℝ`. -/
def twoWayTransportationPolytope [Fintype l] [Fintype m] (a : l → ℝ) (b : m → ℝ) :
    Set (l × m → ℝ) :=
  {x | (∀ p, 0 ≤ x p) ∧ (∀ i, ∑ j, x (i, j) = a i) ∧ (∀ j, ∑ i, x (i, j) = b j)}

/-- Definitional unfolding of `Matrix.twoWayTransportationPolytope`. -/
lemma twoWayTransportationPolytope_def [Fintype l] [Fintype m] (a : l → ℝ) (b : m → ℝ) :
    twoWayTransportationPolytope a b =
      {x | (∀ p, 0 ≤ x p) ∧ (∀ i, ∑ j, x (i, j) = a i) ∧ (∀ j, ∑ i, x (i, j) = b j)} :=
  rfl

/-- Membership characterization for `Matrix.twoWayTransportationPolytope`. -/
@[simp, grind =]
lemma mem_twoWayTransportationPolytope_iff [Fintype l] [Fintype m] {a : l → ℝ} {b : m → ℝ}
    {x : l × m → ℝ} :
    x ∈ twoWayTransportationPolytope a b ↔
      (∀ p, 0 ≤ x p) ∧ (∀ i, ∑ j, x (i, j) = a i) ∧ (∀ j, ∑ i, x (i, j) = b j) :=
  Iff.rfl

/-- `twoWayTransportationPolytope a b` equals the standard-form polyhedron of
`twoWaySumMatrix l m`. -/
theorem twoWayTransportationPolytope_eq_standardPolyhedron [Fintype l] [Fintype m]
    [DecidableEq l] [DecidableEq m] (a : l → ℝ) (b : m → ℝ) :
    twoWayTransportationPolytope a b =
      ((twoWaySumMatrix l m).map (Int.cast : ℤ → ℝ)).standardPolyhedron (Sum.elim a b) := by
  ext x
  rw [mem_twoWayTransportationPolytope_iff, mem_standardPolyhedron_iff]
  have hcast : (twoWaySumMatrix l m).map (Int.cast : ℤ → ℝ) =
      (twoWaySumMatrix l m).map (Int.castRingHom ℝ) := rfl
  rw [hcast]
  constructor
  · rintro ⟨hx0, hrow, hcol⟩
    refine ⟨?_, hx0⟩
    ext (i | j)
    · exact (twoWaySumMatrix_mulVec_inl (Int.castRingHom ℝ) x i).trans (hrow i)
    · exact (twoWaySumMatrix_mulVec_inr (Int.castRingHom ℝ) x j).trans (hcol j)
  · rintro ⟨hmv, hx0⟩
    refine ⟨hx0, fun i ↦ ?_, fun j ↦ ?_⟩
    · exact (twoWaySumMatrix_mulVec_inl (Int.castRingHom ℝ) x i).symm.trans
        (congrFun hmv (Sum.inl i))
    · exact (twoWaySumMatrix_mulVec_inr (Int.castRingHom ℝ) x j).symm.trans
        (congrFun hmv (Sum.inr j))

/-- **2-way transportation total unimodularity.** The row/column incidence matrix
`twoWaySumMatrix l m` is totally unimodular. -/
theorem isTotallyUnimodular_twoWaySumMatrix (l m : Type*) [DecidableEq l] [DecidableEq m] :
    (twoWaySumMatrix l m).IsTotallyUnimodular := by
  let s : l ⊕ m → SignType := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  have hdiff :
      (Matrix.of fun (c : l × m) (r : l ⊕ m) ↦
        (s r : ℤ) * (twoWaySumMatrix l m)ᵀ c r).IsTotallyUnimodular := by
    have heq :
        (Matrix.of fun (c : l × m) (r : l ⊕ m) ↦ (s r : ℤ) * (twoWaySumMatrix l m)ᵀ c r) =
          Matrix.of fun (c : l × m) (r : l ⊕ m) ↦
            Pi.single (M := fun _ ↦ ℤ) (Sum.inl c.1) 1 r -
              Pi.single (M := fun _ ↦ ℤ) (Sum.inr c.2) 1 r := by
      ext ⟨i, j⟩ (i' | j')
      · by_cases hi : i = i' <;> simp [s, Pi.single_apply, hi, eq_comm]
      · by_cases hj : j = j' <;> simp [s, Pi.single_apply, hj, eq_comm]
    rw [heq]
    exact Matrix.isTotallyUnimodular_of_single_sub_single (fun (c : l × m) ↦ Sum.inl c.1)
      (fun (c : l × m) ↦ Sum.inr c.2)
  have hsigned :
      (Matrix.of fun (c : l × m) (r : l ⊕ m) ↦ (twoWaySumMatrix l m)ᵀ c r).IsTotallyUnimodular := by
    have heq : (Matrix.of fun (c : l × m) (r : l ⊕ m) ↦ (twoWaySumMatrix l m)ᵀ c r) =
        Matrix.of fun (c : l × m) (r : l ⊕ m) ↦
          (Matrix.of fun (c' : l × m) (r' : l ⊕ m) ↦
            (s r' : ℤ) * (twoWaySumMatrix l m)ᵀ c' r') c r * (s r : ℤ) := by
      ext c (i | j)
      · simp [s]
      · simp [s]; split_ifs <;> rfl
    rw [heq]
    exact hdiff.mul_col_sign s
  have htr : (Matrix.of fun (c : l × m) (r : l ⊕ m) ↦ (twoWaySumMatrix l m)ᵀ c r) =
      (twoWaySumMatrix l m)ᵀ := by
    ext c r
    rfl
  rw [htr] at hsigned
  exact (Matrix.transpose_isTotallyUnimodular_iff _).1 hsigned

/-- Every extreme point of an integer-marginal 2-way transportation polytope is an integer
table. -/
theorem extremePoints_twoWayTransportationPolytope_subset_intPoints [Fintype l] [Fintype m]
    (a : l → ℤ) (b : m → ℤ) :
    Set.extremePoints ℝ
        (twoWayTransportationPolytope (fun i ↦ (a i : ℝ)) (fun j ↦ (b j : ℝ))) ⊆
      intPoints (l × m) := by
  classical
  rw [twoWayTransportationPolytope_eq_standardPolyhedron]
  have hcast : Sum.elim (fun i ↦ (a i : ℝ)) (fun j ↦ (b j : ℝ)) =
      fun r ↦ ((Sum.elim a b r : ℤ) : ℝ) := by
    ext (i | j) <;> rfl
  rw [hcast]
  exact (isTotallyUnimodular_twoWaySumMatrix l m).extremePoints_standardPolyhedron_subset_intPoints
    (Sum.elim a b)

end TwoWay

/-! ### 2. 3-way axial transportation polytopes -/

section ThreeWay

variable {l m n : Type*}

/-- The `0/1` incidence matrix computing the three 1-marginal sums (`i`, `j`, `k`) of an
`l × m × n` 3-way array. -/
def threeWaySumMatrix (l m n : Type*) [DecidableEq l] [DecidableEq m] [DecidableEq n] :
    Matrix (l ⊕ m ⊕ n) (l × m × n) ℤ :=
  Matrix.of fun r c ↦ match r with
    | Sum.inl i => if c.1 = i then 1 else 0
    | Sum.inr (Sum.inl j) => if c.2.1 = j then 1 else 0
    | Sum.inr (Sum.inr k) => if c.2.2 = k then 1 else 0

/-- Definitional unfolding of `Matrix.threeWaySumMatrix`. -/
lemma threeWaySumMatrix_def [DecidableEq l] [DecidableEq m] [DecidableEq n] :
    threeWaySumMatrix l m n = Matrix.of fun r c ↦ match r with
      | Sum.inl i => if c.1 = i then 1 else 0
      | Sum.inr (Sum.inl j) => if c.2.1 = j then 1 else 0
      | Sum.inr (Sum.inr k) => if c.2.2 = k then 1 else 0 :=
  rfl

/-- Evaluation of `threeWaySumMatrix l m n *ᵥ x` on each axis. -/
@[simp]
theorem threeWaySumMatrix_mulVec_inl [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq l] [DecidableEq m] [DecidableEq n] {R : Type*} [CommRing R] (f : ℤ →+* R)
    (x : l × m × n → R) (i : l) :
    ((threeWaySumMatrix l m n).map f *ᵥ x) (Sum.inl i) = ∑ j : m, ∑ k : n, x (i, j, k) := by
  classical
  change ∑ c : l × m × n, ((threeWaySumMatrix l m n).map f) (Sum.inl i) c * x c =
    ∑ j : m, ∑ k : n, x (i, j, k)
  rw [Fintype.sum_prod_type]
  simp only [threeWaySumMatrix_def, map_apply, of_apply]
  calc ∑ a : l, ∑ bc : m × n, f (if a = i then 1 else 0) * x (a, bc)
      = ∑ a : l, (if a = i then ∑ bc : m × n, x (a, bc) else 0) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases ha : a = i <;> simp [ha]
    _ = ∑ bc : m × n, x (i, bc) := by simp
    _ = ∑ j : m, ∑ k : n, x (i, j, k) := Fintype.sum_prod_type _

@[simp]
theorem threeWaySumMatrix_mulVec_inr_inl [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq l] [DecidableEq m] [DecidableEq n] {R : Type*} [CommRing R] (f : ℤ →+* R)
    (x : l × m × n → R) (j : m) :
    ((threeWaySumMatrix l m n).map f *ᵥ x) (Sum.inr (Sum.inl j)) =
      ∑ i : l, ∑ k : n, x (i, j, k) := by
  classical
  change ∑ c : l × m × n, ((threeWaySumMatrix l m n).map f) (Sum.inr (Sum.inl j)) c * x c =
    ∑ i : l, ∑ k : n, x (i, j, k)
  rw [Fintype.sum_prod_type]
  simp only [threeWaySumMatrix_def, map_apply, of_apply]
  calc ∑ a : l, ∑ bc : m × n, f (if bc.1 = j then 1 else 0) * x (a, bc)
      = ∑ a : l, ∑ b : m, ∑ c : n, (if b = j then (1 : R) else 0) * x (a, b, c) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> simp
    _ = ∑ a : l, ∑ c : n, x (a, j, c) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        calc ∑ b : m, ∑ c : n, (if b = j then (1 : R) else 0) * x (a, b, c)
            = ∑ b : m, (if b = j then ∑ c : n, x (a, b, c) else 0) := by
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              split_ifs <;> simp
          _ = ∑ c : n, x (a, j, c) := by simp

@[simp]
theorem threeWaySumMatrix_mulVec_inr_inr [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq l] [DecidableEq m] [DecidableEq n] {R : Type*} [CommRing R] (f : ℤ →+* R)
    (x : l × m × n → R) (k : n) :
    ((threeWaySumMatrix l m n).map f *ᵥ x) (Sum.inr (Sum.inr k)) =
      ∑ i : l, ∑ j : m, x (i, j, k) := by
  classical
  change ∑ c : l × m × n, ((threeWaySumMatrix l m n).map f) (Sum.inr (Sum.inr k)) c * x c =
    ∑ i : l, ∑ j : m, x (i, j, k)
  rw [Fintype.sum_prod_type]
  simp only [threeWaySumMatrix_def, map_apply, of_apply]
  calc ∑ a : l, ∑ bc : m × n, f (if bc.2 = k then 1 else 0) * x (a, bc)
      = ∑ a : l, ∑ b : m, ∑ c : n, (if c = k then (1 : R) else 0) * x (a, b, c) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> simp
    _ = ∑ a : l, ∑ b : m, x (a, b, k) := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        simp [ite_mul]

/-- The 3-way axial transportation polytope with 1-marginals `a₁ : l → ℝ`, `a₂ : m → ℝ`, and
`a₃ : n → ℝ`. -/
def threeWayTransportationPolytope [Fintype l] [Fintype m] [Fintype n]
    (a₁ : l → ℝ) (a₂ : m → ℝ) (a₃ : n → ℝ) : Set (l × m × n → ℝ) :=
  {x | (∀ p, 0 ≤ x p) ∧
    (∀ i, ∑ j : m, ∑ k : n, x (i, j, k) = a₁ i) ∧
    (∀ j, ∑ i : l, ∑ k : n, x (i, j, k) = a₂ j) ∧
    (∀ k, ∑ i : l, ∑ j : m, x (i, j, k) = a₃ k)}

/-- Definitional unfolding of `Matrix.threeWayTransportationPolytope`. -/
lemma threeWayTransportationPolytope_def [Fintype l] [Fintype m] [Fintype n]
    (a₁ : l → ℝ) (a₂ : m → ℝ) (a₃ : n → ℝ) :
    threeWayTransportationPolytope a₁ a₂ a₃ =
      {x | (∀ p, 0 ≤ x p) ∧
        (∀ i, ∑ j : m, ∑ k : n, x (i, j, k) = a₁ i) ∧
        (∀ j, ∑ i : l, ∑ k : n, x (i, j, k) = a₂ j) ∧
        (∀ k, ∑ i : l, ∑ j : m, x (i, j, k) = a₃ k)} :=
  rfl

/-- Membership characterization for `Matrix.threeWayTransportationPolytope`. -/
@[simp, grind =]
lemma mem_threeWayTransportationPolytope_iff [Fintype l] [Fintype m] [Fintype n]
    {a₁ : l → ℝ} {a₂ : m → ℝ} {a₃ : n → ℝ} {x : l × m × n → ℝ} :
    x ∈ threeWayTransportationPolytope a₁ a₂ a₃ ↔
      (∀ p, 0 ≤ x p) ∧
      (∀ i, ∑ j : m, ∑ k : n, x (i, j, k) = a₁ i) ∧
      (∀ j, ∑ i : l, ∑ k : n, x (i, j, k) = a₂ j) ∧
      (∀ k, ∑ i : l, ∑ j : m, x (i, j, k) = a₃ k) :=
  Iff.rfl

/-- Every 3-way axial transportation polytope is convex. -/
theorem convex_threeWayTransportationPolytope [Fintype l] [Fintype m] [Fintype n]
    (a₁ : l → ℝ) (a₂ : m → ℝ) (a₃ : n → ℝ) :
    Convex ℝ (threeWayTransportationPolytope a₁ a₂ a₃) := by
  classical
  let b : l ⊕ m ⊕ n → ℝ := Sum.elim a₁ (Sum.elim a₂ a₃)
  have heq : threeWayTransportationPolytope a₁ a₂ a₃ =
      ((threeWaySumMatrix l m n).map (Int.castRingHom ℝ)).standardPolyhedron b := by
    ext x
    rw [mem_threeWayTransportationPolytope_iff, mem_standardPolyhedron_iff]
    constructor
    · rintro ⟨hx0, h1, h2, h3⟩
      refine ⟨?_, hx0⟩
      ext (i | j | k)
      · exact (threeWaySumMatrix_mulVec_inl (Int.castRingHom ℝ) x i).trans (h1 i)
      · exact (threeWaySumMatrix_mulVec_inr_inl (Int.castRingHom ℝ) x j).trans (h2 j)
      · exact (threeWaySumMatrix_mulVec_inr_inr (Int.castRingHom ℝ) x k).trans (h3 k)
    · rintro ⟨hmv, hx0⟩
      refine ⟨hx0, fun i ↦ ?_, fun j ↦ ?_, fun k ↦ ?_⟩
      · exact (threeWaySumMatrix_mulVec_inl (Int.castRingHom ℝ) x i).symm.trans
          (congrFun hmv (Sum.inl i))
      · exact (threeWaySumMatrix_mulVec_inr_inl (Int.castRingHom ℝ) x j).symm.trans
          (congrFun hmv (Sum.inr (Sum.inl j)))
      · exact (threeWaySumMatrix_mulVec_inr_inr (Int.castRingHom ℝ) x k).symm.trans
          (congrFun hmv (Sum.inr (Sum.inr k)))
  rw [heq]
  exact Matrix.convex_standardPolyhedron _ _

/-- Every 3-way axial transportation polytope is bounded (`0 ≤ x p ≤ a₁ p.1`). -/
theorem isBounded_threeWayTransportationPolytope [Fintype l] [Fintype m] [Fintype n]
    (a₁ : l → ℝ) (a₂ : m → ℝ) (a₃ : n → ℝ) :
    Bornology.IsBounded (threeWayTransportationPolytope a₁ a₂ a₃) := by
  let U : ℝ := ∑ i : l, |a₁ i|
  rw [Metric.isBounded_iff_subset_closedBall (0 : l × m × n → ℝ)]
  refine ⟨U, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Finset.sum_nonneg
    fun _ _ ↦ abs_nonneg _)]
  intro ⟨i, j, k⟩
  have hx0 := hx.1 (i, j, k)
  have hsum := hx.2.1 i
  have hle_j : x (i, j, k) ≤ ∑ k' : n, x (i, j, k') :=
    Finset.single_le_sum (fun k' _ ↦ hx.1 (i, j, k')) (Finset.mem_univ k)
  have hle_i : ∑ k' : n, x (i, j, k') ≤ ∑ j' : m, ∑ k' : n, x (i, j', k') :=
    Finset.single_le_sum (fun j' _ ↦ Finset.sum_nonneg fun k' _ ↦ hx.1 (i, j', k'))
      (Finset.mem_univ j)
  have hxi : x (i, j, k) ≤ a₁ i := (hle_j.trans hle_i).trans_eq hsum
  have hai : a₁ i ≤ U :=
    (le_abs_self (a₁ i)).trans
      (Finset.single_le_sum (fun i' _ ↦ abs_nonneg (a₁ i')) (Finset.mem_univ i))
  rw [Real.norm_eq_abs, abs_of_nonneg hx0]
  exact hxi.trans hai

private lemma continuous_sum_univ {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous fun x ↦ ∑ i : ι, f i x := by
  classical
  have aux : ∀ s : Finset ι, Continuous fun x ↦ ∑ i ∈ s, f i x := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a).add ih
  exact aux Finset.univ

/-- Every 3-way axial transportation polytope is closed. -/
theorem isClosed_threeWayTransportationPolytope [Fintype l] [Fintype m] [Fintype n]
    (a₁ : l → ℝ) (a₂ : m → ℝ) (a₃ : n → ℝ) :
    IsClosed (threeWayTransportationPolytope a₁ a₂ a₃) := by
  have heq : threeWayTransportationPolytope a₁ a₂ a₃ =
      (⋂ p : l × m × n, {x : l × m × n → ℝ | 0 ≤ x p}) ∩
      (⋂ i : l, {x : l × m × n → ℝ | ∑ j : m, ∑ k : n, x (i, j, k) = a₁ i}) ∩
      (⋂ j : m, {x : l × m × n → ℝ | ∑ i : l, ∑ k : n, x (i, j, k) = a₂ j}) ∩
      (⋂ k : n, {x : l × m × n → ℝ | ∑ i : l, ∑ j : m, x (i, j, k) = a₃ k}) := by
    ext x
    simp [Set.mem_iInter]
    tauto
  rw [heq]
  refine (((IsClosed.inter
      (isClosed_iInter fun p ↦ isClosed_le continuous_const (continuous_apply p))
    (isClosed_iInter fun i ↦ isClosed_eq
      (continuous_sum_univ fun j ↦ continuous_sum_univ fun k ↦
        continuous_apply (i, j, k)) continuous_const)).inter
    (isClosed_iInter fun j ↦ isClosed_eq
      (continuous_sum_univ fun i ↦ continuous_sum_univ fun k ↦
        continuous_apply (i, j, k)) continuous_const)).inter
    (isClosed_iInter fun k ↦ isClosed_eq
      (continuous_sum_univ fun i ↦ continuous_sum_univ fun j ↦
        continuous_apply (i, j, k)) continuous_const))

/-- Every 3-way axial transportation polytope is compact. -/
theorem isCompact_threeWayTransportationPolytope [Fintype l] [Fintype m] [Fintype n]
    (a₁ : l → ℝ) (a₂ : m → ℝ) (a₃ : n → ℝ) :
    IsCompact (threeWayTransportationPolytope a₁ a₂ a₃) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_threeWayTransportationPolytope a₁ a₂ a₃)
    (isBounded_threeWayTransportationPolytope a₁ a₂ a₃)

end ThreeWay

/-! ### 3. Generalized 3D North-West-Up greedy algorithm -/

section NorthWestUp

variable {l m n α : Type*}

/-- State carried by one step of the generalized 3D North-West-Up greedy algorithm. -/
structure NWState (l m n α : Type*) where
  /-- Current partial 3-way table. -/
  x : l × m × n → α
  /-- Remaining `l`-marginal capacities. -/
  r₁ : l → α
  /-- Remaining `m`-marginal capacities. -/
  r₂ : m → α
  /-- Remaining `n`-marginal capacities. -/
  r₃ : n → α

/-- Single greedy step at index triple `p = (i, j, k)` in the generalized 3D North-West-Up
algorithm. -/
def northWestUpStep [DecidableEq l] [DecidableEq m] [DecidableEq n]
    [Sub α] [LinearOrder α] (st : NWState l m n α) (p : l × m × n) : NWState l m n α :=
  let d := min (st.r₁ p.1) (min (st.r₂ p.2.1) (st.r₃ p.2.2))
  { x := Function.update st.x p d
    r₁ := Function.update st.r₁ p.1 (st.r₁ p.1 - d)
    r₂ := Function.update st.r₂ p.2.1 (st.r₂ p.2.1 - d)
    r₃ := Function.update st.r₃ p.2.2 (st.r₃ p.2.2 - d) }

/-- Intermediate state of the generalized 3D North-West-Up algorithm along `seq`. -/
def northWestUpState [DecidableEq l] [DecidableEq m] [DecidableEq n]
    [Zero α] [Sub α] [LinearOrder α]
    (seq : List (l × m × n)) (a₁ : l → α) (a₂ : m → α) (a₃ : n → α) : NWState l m n α :=
  seq.foldl northWestUpStep { x := 0, r₁ := a₁, r₂ := a₂, r₃ := a₃ }

/-- The 3-way table produced by the generalized North-West-Up greedy algorithm along `seq`. -/
def northWestUp [DecidableEq l] [DecidableEq m] [DecidableEq n]
    [Zero α] [Sub α] [LinearOrder α]
    (seq : List (l × m × n)) (a₁ : l → α) (a₂ : m → α) (a₃ : n → α) : l × m × n → α :=
  (northWestUpState seq a₁ a₂ a₃).x

/-- Definitional unfolding of `Matrix.northWestUp`. -/
lemma northWestUp_def [DecidableEq l] [DecidableEq m] [DecidableEq n]
    [Zero α] [Sub α] [LinearOrder α]
    (seq : List (l × m × n)) (a₁ : l → α) (a₂ : m → α) (a₃ : n → α) :
    northWestUp seq a₁ a₂ a₃ =
      (seq.foldl northWestUpStep { x := 0, r₁ := a₁, r₂ := a₂, r₃ := a₃ }).x :=
  rfl

/-- Integer coercion commutes with `northWestUp`: running North-West-Up on cast integer vectors
produces the cast of the integer North-West-Up output. -/
theorem northWestUp_map_intCast [DecidableEq l] [DecidableEq m] [DecidableEq n]
    (seq : List (l × m × n)) (a₁ : l → ℤ) (a₂ : m → ℤ) (a₃ : n → ℤ) :
    northWestUp seq (fun i ↦ (a₁ i : ℝ)) (fun j ↦ (a₂ j : ℝ)) (fun k ↦ (a₃ k : ℝ)) =
      fun p ↦ (northWestUp (α := ℤ) seq a₁ a₂ a₃ p : ℝ) := by
  let mapSt (st : NWState l m n ℤ) : NWState l m n ℝ :=
    { x := fun p ↦ (st.x p : ℝ)
      r₁ := fun i ↦ (st.r₁ i : ℝ)
      r₂ := fun j ↦ (st.r₂ j : ℝ)
      r₃ := fun k ↦ (st.r₃ k : ℝ) }
  have hstep (st : NWState l m n ℤ) (p : l × m × n) :
      northWestUpStep (mapSt st) p = mapSt (northWestUpStep st p) := by
    dsimp [northWestUpStep, mapSt]
    have hd : min (st.r₁ p.1 : ℝ) (min (st.r₂ p.2.1 : ℝ) (st.r₃ p.2.2 : ℝ)) =
        ((min (st.r₁ p.1) (min (st.r₂ p.2.1) (st.r₃ p.2.2)) : ℤ) : ℝ) := by
      simp [Int.cast_min]
    congr 1
    · funext q
      by_cases hq : q = p
      · subst hq; rw [Function.update_self, Function.update_self, hd]
      · rw [Function.update_of_ne hq, Function.update_of_ne hq]
    · funext i
      by_cases hi : i = p.1
      · subst hi; rw [Function.update_self, Function.update_self, hd, Int.cast_sub]
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]
    · funext j
      by_cases hj : j = p.2.1
      · subst hj; rw [Function.update_self, Function.update_self, hd, Int.cast_sub]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    · funext k
      by_cases hk : k = p.2.2
      · subst hk; rw [Function.update_self, Function.update_self, hd, Int.cast_sub]
      · rw [Function.update_of_ne hk, Function.update_of_ne hk]
  have hfold : ∀ (s : List (l × m × n)) (st : NWState l m n ℤ),
      s.foldl northWestUpStep (mapSt st) = mapSt (s.foldl northWestUpStep st) := by
    intro s
    induction s with
    | nil => intro st; rfl
    | cons p ps ih =>
      intro st
      simp only [List.foldl_cons, hstep, ih]
  have hres := congrArg NWState.x (hfold seq { x := 0, r₁ := a₁, r₂ := a₂, r₃ := a₃ })
  have hinit : mapSt { x := 0, r₁ := a₁, r₂ := a₂, r₃ := a₃ } =
      { x := 0, r₁ := fun i ↦ (a₁ i : ℝ), r₂ := fun j ↦ (a₂ j : ℝ),
        r₃ := fun k ↦ (a₃ k : ℝ) } := by
    dsimp [mapSt]
    congr 1
    funext _
    exact Int.cast_zero
  rw [hinit] at hres
  exact hres

private lemma foldl_northWestUpStep_r [DecidableEq l] [DecidableEq m] [DecidableEq n]
    [Sub α] [LinearOrder α] (ps : List (l × m × n)) (x₁ x₂ : l × m × n → α)
    (r₁ : l → α) (r₂ : m → α) (r₃ : n → α) :
    (ps.foldl northWestUpStep { x := x₁, r₁ := r₁, r₂ := r₂, r₃ := r₃ }).r₁ =
        (ps.foldl northWestUpStep { x := x₂, r₁ := r₁, r₂ := r₂, r₃ := r₃ }).r₁ ∧
      (ps.foldl northWestUpStep { x := x₁, r₁ := r₁, r₂ := r₂, r₃ := r₃ }).r₂ =
        (ps.foldl northWestUpStep { x := x₂, r₁ := r₁, r₂ := r₂, r₃ := r₃ }).r₂ ∧
      (ps.foldl northWestUpStep { x := x₁, r₁ := r₁, r₂ := r₂, r₃ := r₃ }).r₃ =
        (ps.foldl northWestUpStep { x := x₂, r₁ := r₁, r₂ := r₂, r₃ := r₃ }).r₃ := by
  induction ps generalizing x₁ x₂ r₁ r₂ r₃ with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.foldl_cons, northWestUpStep]
    exact ih _ _ _ _ _

private lemma foldl_northWestUpStep_x_of_notMem [DecidableEq l] [DecidableEq m] [DecidableEq n]
    [Sub α] [LinearOrder α] (ps : List (l × m × n)) (st : NWState l m n α)
    {q : l × m × n} (hq : q ∉ ps) :
    (ps.foldl northWestUpStep st).x q = st.x q := by
  induction ps generalizing st with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.mem_cons, not_or] at hq
    rw [List.foldl_cons, ih _ hq.2]
    dsimp [northWestUpStep]
    rw [Function.update_of_ne hq.1]

private lemma foldl_northWestUpStep_x_of_mem [DecidableEq l] [DecidableEq m] [DecidableEq n]
    [Sub α] [LinearOrder α] (ps : List (l × m × n)) (x₁ x₂ : l × m × n → α)
    (r₁ : l → α) (r₂ : m → α) (r₃ : n → α) {q : l × m × n} (hq : q ∈ ps) :
    (ps.foldl northWestUpStep { x := x₁, r₁ := r₁, r₂ := r₂, r₃ := r₃ }).x q =
      (ps.foldl northWestUpStep { x := x₂, r₁ := r₁, r₂ := r₂, r₃ := r₃ }).x q := by
  induction ps generalizing x₁ x₂ r₁ r₂ r₃ with
  | nil => simp at hq
  | cons p ps ih =>
    rw [List.foldl_cons, List.foldl_cons]
    by_cases hq_ps : q ∈ ps
    · exact ih _ _ _ _ _ hq_ps
    · have hqp : q = p := (List.mem_cons.1 hq).resolve_right hq_ps
      subst hqp
      rw [foldl_northWestUpStep_x_of_notMem ps _ hq_ps,
        foldl_northWestUpStep_x_of_notMem ps _ hq_ps]
      simp [northWestUpStep]

/-- Any index triple omitted from `seq` receives value `0` under `northWestUp seq`. -/
theorem northWestUp_eq_zero_of_notMem [DecidableEq l] [DecidableEq m] [DecidableEq n]
    [Zero α] [Sub α] [LinearOrder α] (seq : List (l × m × n)) (a₁ : l → α) (a₂ : m → α)
    (a₃ : n → α) {q : l × m × n} (hq : q ∉ seq) :
    northWestUp seq a₁ a₂ a₃ q = 0 :=
  foldl_northWestUpStep_x_of_notMem seq { x := 0, r₁ := a₁, r₂ := a₂, r₃ := a₃ } hq

/-- Peeling off the head element `p ∉ ps` of a `northWestUp` sequence updates the entry at `p` to
`min (a₁ p.1) (min (a₂ p.2.1) (a₃ p.2.2))` and delegates the rest to `northWestUp ps` on the
updated marginals. -/
theorem northWestUp_cons_of_notMem [DecidableEq l] [DecidableEq m] [DecidableEq n]
    [Zero α] [Sub α] [LinearOrder α] {p : l × m × n} {ps : List (l × m × n)} (hp : p ∉ ps)
    (a₁ : l → α) (a₂ : m → α) (a₃ : n → α) (q : l × m × n) :
    let d := min (a₁ p.1) (min (a₂ p.2.1) (a₃ p.2.2))
    northWestUp (p :: ps) a₁ a₂ a₃ q =
      if q = p then d else
        northWestUp ps (Function.update a₁ p.1 (a₁ p.1 - d))
          (Function.update a₂ p.2.1 (a₂ p.2.1 - d))
          (Function.update a₃ p.2.2 (a₃ p.2.2 - d)) q := by
  intro d
  dsimp only [northWestUp, northWestUpState, List.foldl_cons, northWestUpStep]
  by_cases hqp : q = p
  · subst hqp
    rw [ite_eq_left rfl, foldl_northWestUpStep_x_of_notMem ps _ hp]
    dsimp only
    rw [Function.update_self]
  · rw [ite_eq_right hqp]
    by_cases hq_ps : q ∈ ps
    · exact foldl_northWestUpStep_x_of_mem ps _ 0 _ _ _ hq_ps
    · rw [foldl_northWestUpStep_x_of_notMem ps _ hq_ps,
        foldl_northWestUpStep_x_of_notMem ps _ hq_ps]
      dsimp only
      rw [Function.update_of_ne hqp]

/-- Prepending triples whose minimum initial marginal vanishes leaves `northWestUp` unchanged. -/
theorem northWestUp_append_of_min_eq_zero [DecidableEq l] [DecidableEq m] [DecidableEq n]
    [AddGroup α] [LinearOrder α] (pref tail : List (l × m × n))
    (a₁ : l → α) (a₂ : m → α) (a₃ : n → α)
    (hmin : ∀ q ∈ pref, min (a₁ q.1) (min (a₂ q.2.1) (a₃ q.2.2)) = 0) :
    northWestUp (pref ++ tail) a₁ a₂ a₃ = northWestUp tail a₁ a₂ a₃ := by
  dsimp [northWestUp, northWestUpState]
  rw [List.foldl_append]
  have hpref : pref.foldl northWestUpStep { x := 0, r₁ := a₁, r₂ := a₂, r₃ := a₃ } =
      { x := 0, r₁ := a₁, r₂ := a₂, r₃ := a₃ } := by
    induction pref with
    | nil => rfl
    | cons p ps ih =>
      rw [List.foldl_cons]
      have hp0 := hmin p (List.mem_cons_self)
      have hstep : northWestUpStep { x := (0 : l × m × n → α), r₁ := a₁, r₂ := a₂, r₃ := a₃ } p =
          { x := 0, r₁ := a₁, r₂ := a₂, r₃ := a₃ } := by
        dsimp [northWestUpStep]
        rw [hp0]
        congr 1
        · funext q; by_cases hq : q = p <;> simp [hq]
        · funext i; by_cases hi : i = p.1 <;> simp [hi]
        · funext j; by_cases hj : j = p.2.1 <;> simp [hj]
        · funext k; by_cases hk : k = p.2.2 <;> simp [hk]
      rw [hstep]
      exact ih fun q hq ↦ hmin q (List.mem_cons_of_mem p hq)
  rw [hpref]

section Feasibility

variable [Fintype l] [Fintype m] [Fintype n] [DecidableEq l] [DecidableEq m] [DecidableEq n]

private structure NWInv (pref : List (l × m × n)) (a₁ : l → ℝ) (a₂ : m → ℝ) (a₃ : n → ℝ)
    (st : NWState l m n ℝ) : Prop where
  x_nonneg : ∀ p, 0 ≤ st.x p
  x_zero_outside : ∀ p, p ∉ pref → st.x p = 0
  r₁_nonneg : ∀ i, 0 ≤ st.r₁ i
  r₂_nonneg : ∀ j, 0 ≤ st.r₂ j
  r₃_nonneg : ∀ k, 0 ≤ st.r₃ k
  r₁_le : ∀ i, st.r₁ i ≤ a₁ i
  r₂_le : ∀ j, st.r₂ j ≤ a₂ j
  r₃_le : ∀ k, st.r₃ k ≤ a₃ k
  sum_r₁ : ∀ i, (∑ p ∈ pref.toFinset with p.1 = i, st.x p) + st.r₁ i = a₁ i
  sum_r₂ : ∀ j, (∑ p ∈ pref.toFinset with p.2.1 = j, st.x p) + st.r₂ j = a₂ j
  sum_r₃ : ∀ k, (∑ p ∈ pref.toFinset with p.2.2 = k, st.x p) + st.r₃ k = a₃ k
  min_zero : ∀ p ∈ pref, min (st.r₁ p.1) (min (st.r₂ p.2.1) (st.r₃ p.2.2)) = 0

omit [Fintype l] [Fintype m] [Fintype n] in
private lemma nwInv_nil {a₁ : l → ℝ} {a₂ : m → ℝ} {a₃ : n → ℝ}
    (ha₁ : ∀ i, 0 ≤ a₁ i) (ha₂ : ∀ j, 0 ≤ a₂ j) (ha₃ : ∀ k, 0 ≤ a₃ k) :
    NWInv ([] : List (l × m × n)) a₁ a₂ a₃ { x := 0, r₁ := a₁, r₂ := a₂, r₃ := a₃ } where
  x_nonneg _ := le_rfl
  x_zero_outside _ _ := rfl
  r₁_nonneg := ha₁
  r₂_nonneg := ha₂
  r₃_nonneg := ha₃
  r₁_le _ := le_rfl
  r₂_le _ := le_rfl
  r₃_le _ := le_rfl
  sum_r₁ i := by simp
  sum_r₂ j := by simp
  sum_r₃ k := by simp
  min_zero _ hp := by simp at hp

omit [Fintype l] [Fintype m] [Fintype n] in
private lemma nwInv_step {pref : List (l × m × n)} {p : l × m × n}
    (hp_not : p ∉ pref) {a₁ : l → ℝ} {a₂ : m → ℝ} {a₃ : n → ℝ} {st : NWState l m n ℝ}
    (h : NWInv pref a₁ a₂ a₃ st) :
    NWInv (pref ++ [p]) a₁ a₂ a₃ (northWestUpStep st p) := by
  let d := min (st.r₁ p.1) (min (st.r₂ p.2.1) (st.r₃ p.2.2))
  have hd0 : 0 ≤ d := le_min (h.r₁_nonneg p.1) (le_min (h.r₂_nonneg p.2.1) (h.r₃_nonneg p.2.2))
  have hd1 : d ≤ st.r₁ p.1 := min_le_left _ _
  have hd2 : d ≤ st.r₂ p.2.1 := (min_le_right _ _).trans (min_le_left _ _)
  have hd3 : d ≤ st.r₃ p.2.2 := (min_le_right _ _).trans (min_le_right _ _)
  have hfin : (pref ++ [p]).toFinset = insert p pref.toFinset := by
    ext q
    simp
  have hp_fin : p ∉ pref.toFinset := by simpa using hp_not
  refine
    { x_nonneg := fun q ↦ by
        dsimp [northWestUpStep]
        rw [Function.update_apply]
        split_ifs
        · exact hd0
        · exact h.x_nonneg q
      x_zero_outside := fun q hq ↦ by
        dsimp [northWestUpStep]
        rw [Function.update_apply, ite_eq_right (fun hqp ↦ hq (by simp [hqp]))]
        exact h.x_zero_outside q (fun hqp ↦ hq (by simp [hqp]))
      r₁_nonneg := fun i ↦ by
        dsimp [northWestUpStep]
        rw [Function.update_apply]
        split_ifs
        · exact sub_nonneg.mpr hd1
        · exact h.r₁_nonneg i
      r₂_nonneg := fun j ↦ by
        dsimp [northWestUpStep]
        rw [Function.update_apply]
        split_ifs
        · exact sub_nonneg.mpr hd2
        · exact h.r₂_nonneg j
      r₃_nonneg := fun k ↦ by
        dsimp [northWestUpStep]
        rw [Function.update_apply]
        split_ifs
        · exact sub_nonneg.mpr hd3
        · exact h.r₃_nonneg k
      r₁_le := fun i ↦ by
        dsimp [northWestUpStep]
        rw [Function.update_apply]
        split_ifs with hi
        · subst hi; exact (sub_le_self _ hd0).trans (h.r₁_le _)
        · exact h.r₁_le i
      r₂_le := fun j ↦ by
        dsimp [northWestUpStep]
        rw [Function.update_apply]
        split_ifs with hj
        · subst hj; exact (sub_le_self _ hd0).trans (h.r₂_le _)
        · exact h.r₂_le j
      r₃_le := fun k ↦ by
        dsimp [northWestUpStep]
        rw [Function.update_apply]
        split_ifs with hk
        · subst hk; exact (sub_le_self _ hd0).trans (h.r₃_le _)
        · exact h.r₃_le k
      sum_r₁ := fun i ↦ ?_
      sum_r₂ := fun j ↦ ?_
      sum_r₃ := fun k ↦ ?_
      min_zero := fun q hq ↦ ?_ }
  · dsimp [northWestUpStep]
    rw [hfin]
    have hsum_upd :
        ∑ q ∈ (insert p pref.toFinset).filter (·.1 = i), Function.update st.x p d q =
          (∑ q ∈ pref.toFinset.filter (·.1 = i), st.x q) + if p.1 = i then d else 0 := by
      by_cases hi : p.1 = i
      · rw [ite_eq_left hi, Finset.filter_insert, ite_eq_left hi,
          Finset.sum_insert (by simp [hp_fin]), Function.update_self]
        have hcong : ∑ q ∈ pref.toFinset.filter (·.1 = i), Function.update st.x p d q =
            ∑ q ∈ pref.toFinset.filter (·.1 = i), st.x q := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          have hqp : q ≠ p := fun hqe ↦ hp_fin (hqe ▸ (Finset.mem_filter.1 hq).1)
          rw [Function.update_of_ne hqp]
        rw [hcong, add_comm]
      · rw [ite_eq_right hi, add_zero, Finset.filter_insert, ite_eq_right hi]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hqp : q ≠ p := fun hqe ↦ hp_fin (hqe ▸ (Finset.mem_filter.1 hq).1)
        rw [Function.update_of_ne hqp]
    rw [hsum_upd]
    by_cases hi : i = p.1
    · subst hi
      rw [ite_eq_left rfl, Function.update_self]
      linarith [h.sum_r₁ p.1]
    · rw [ite_eq_right (Ne.symm hi), add_zero, Function.update_of_ne hi]
      exact h.sum_r₁ i
  · dsimp [northWestUpStep]
    rw [hfin]
    have hsum_upd :
        ∑ q ∈ (insert p pref.toFinset).filter (·.2.1 = j), Function.update st.x p d q =
          (∑ q ∈ pref.toFinset.filter (·.2.1 = j), st.x q) + if p.2.1 = j then d else 0 := by
      by_cases hj : p.2.1 = j
      · rw [ite_eq_left hj, Finset.filter_insert, ite_eq_left hj,
          Finset.sum_insert (by simp [hp_fin]), Function.update_self]
        have hcong : ∑ q ∈ pref.toFinset.filter (·.2.1 = j), Function.update st.x p d q =
            ∑ q ∈ pref.toFinset.filter (·.2.1 = j), st.x q := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          have hqp : q ≠ p := fun hqe ↦ hp_fin (hqe ▸ (Finset.mem_filter.1 hq).1)
          rw [Function.update_of_ne hqp]
        rw [hcong, add_comm]
      · rw [ite_eq_right hj, add_zero, Finset.filter_insert, ite_eq_right hj]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hqp : q ≠ p := fun hqe ↦ hp_fin (hqe ▸ (Finset.mem_filter.1 hq).1)
        rw [Function.update_of_ne hqp]
    rw [hsum_upd]
    by_cases hj : j = p.2.1
    · subst hj
      rw [ite_eq_left rfl, Function.update_self]
      linarith [h.sum_r₂ p.2.1]
    · rw [ite_eq_right (Ne.symm hj), add_zero, Function.update_of_ne hj]
      exact h.sum_r₂ j
  · dsimp [northWestUpStep]
    rw [hfin]
    have hsum_upd :
        ∑ q ∈ (insert p pref.toFinset).filter (·.2.2 = k), Function.update st.x p d q =
          (∑ q ∈ pref.toFinset.filter (·.2.2 = k), st.x q) + if p.2.2 = k then d else 0 := by
      by_cases hk : p.2.2 = k
      · rw [ite_eq_left hk, Finset.filter_insert, ite_eq_left hk,
          Finset.sum_insert (by simp [hp_fin]), Function.update_self]
        have hcong : ∑ q ∈ pref.toFinset.filter (·.2.2 = k), Function.update st.x p d q =
            ∑ q ∈ pref.toFinset.filter (·.2.2 = k), st.x q := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          have hqp : q ≠ p := fun hqe ↦ hp_fin (hqe ▸ (Finset.mem_filter.1 hq).1)
          rw [Function.update_of_ne hqp]
        rw [hcong, add_comm]
      · rw [ite_eq_right hk, add_zero, Finset.filter_insert, ite_eq_right hk]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hqp : q ≠ p := fun hqe ↦ hp_fin (hqe ▸ (Finset.mem_filter.1 hq).1)
        rw [Function.update_of_ne hqp]
    rw [hsum_upd]
    by_cases hk : k = p.2.2
    · subst hk
      rw [ite_eq_left rfl, Function.update_self]
      linarith [h.sum_r₃ p.2.2]
    · rw [ite_eq_right (Ne.symm hk), add_zero, Function.update_of_ne hk]
      exact h.sum_r₃ k
  · have hle1 : ∀ i, (northWestUpStep st p).r₁ i ≤ st.r₁ i := fun i ↦ by
      dsimp [northWestUpStep]
      by_cases hi : i = p.1
      · subst hi; rw [Function.update_self]; exact sub_le_self _ hd0
      · rw [Function.update_of_ne hi]
    have hle2 : ∀ j, (northWestUpStep st p).r₂ j ≤ st.r₂ j := fun j ↦ by
      dsimp [northWestUpStep]
      by_cases hj : j = p.2.1
      · subst hj; rw [Function.update_self]; exact sub_le_self _ hd0
      · rw [Function.update_of_ne hj]
    have hle3 : ∀ k, (northWestUpStep st p).r₃ k ≤ st.r₃ k := fun k ↦ by
      dsimp [northWestUpStep]
      by_cases hk : k = p.2.2
      · subst hk; rw [Function.update_self]; exact sub_le_self _ hd0
      · rw [Function.update_of_ne hk]
    have hnonneg : 0 ≤ min ((northWestUpStep st p).r₁ q.1)
        (min ((northWestUpStep st p).r₂ q.2.1) ((northWestUpStep st p).r₃ q.2.2)) := by
      dsimp [northWestUpStep]
      refine le_min ?_ (le_min ?_ ?_)
      · rw [Function.update_apply]; split_ifs
        · exact sub_nonneg.mpr hd1
        · exact h.r₁_nonneg _
      · rw [Function.update_apply]; split_ifs
        · exact sub_nonneg.mpr hd2
        · exact h.r₂_nonneg _
      · rw [Function.update_apply]; split_ifs
        · exact sub_nonneg.mpr hd3
        · exact h.r₃_nonneg _
    rw [List.mem_append, List.mem_singleton] at hq
    rcases hq with hq_pref | rfl
    · have hmin_le :
          min ((northWestUpStep st p).r₁ q.1)
            (min ((northWestUpStep st p).r₂ q.2.1) ((northWestUpStep st p).r₃ q.2.2)) ≤
              min (st.r₁ q.1) (min (st.r₂ q.2.1) (st.r₃ q.2.2)) :=
        min_le_min (hle1 q.1) (min_le_min (hle2 q.2.1) (hle3 q.2.2))
      exact le_antisymm (hmin_le.trans_eq (h.min_zero q hq_pref)) hnonneg
    · dsimp [northWestUpStep]
      simp only [Function.update_self]
      set d' := min (st.r₁ q.1) (min (st.r₂ q.2.1) (st.r₃ q.2.2))
      have hd1' : d' ≤ st.r₁ q.1 := min_le_left _ _
      have hd2' : d' ≤ st.r₂ q.2.1 := (min_le_right _ _).trans (min_le_left _ _)
      have hd3' : d' ≤ st.r₃ q.2.2 := (min_le_right _ _).trans (min_le_right _ _)
      rcases le_total (st.r₁ q.1) (min (st.r₂ q.2.1) (st.r₃ q.2.2)) with h1 | h23
      · have hd_eq : d' = st.r₁ q.1 := min_eq_left h1
        rw [hd_eq, sub_self]
        exact le_antisymm (min_le_left _ _) (le_min le_rfl (le_min (sub_nonneg.mpr (hd_eq ▸ hd2'))
          (sub_nonneg.mpr (hd_eq ▸ hd3'))))
      · rcases le_total (st.r₂ q.2.1) (st.r₃ q.2.2) with h2 | h3
        · have hd_eq : d' = st.r₂ q.2.1 := by dsimp [d']; rw [min_eq_right h23, min_eq_left h2]
          rw [hd_eq, sub_self]
          exact le_antisymm ((min_le_right _ _).trans (min_le_left _ _))
            (le_min (sub_nonneg.mpr (hd_eq ▸ hd1'))
              (le_min le_rfl (sub_nonneg.mpr (hd_eq ▸ hd3'))))
        · have hd_eq : d' = st.r₃ q.2.2 := by dsimp [d']; rw [min_eq_right h23, min_eq_right h3]
          rw [hd_eq, sub_self]
          exact le_antisymm ((min_le_right _ _).trans (min_le_right _ _))
            (le_min (sub_nonneg.mpr (hd_eq ▸ hd1'))
              (le_min (sub_nonneg.mpr (hd_eq ▸ hd2')) le_rfl))

omit [Fintype l] [Fintype m] [Fintype n] in
private lemma nwInv_foldl {a₁ : l → ℝ} {a₂ : m → ℝ} {a₃ : n → ℝ}
    (pref seq : List (l × m × n)) (hnodup : (pref ++ seq).Nodup)
    {st : NWState l m n ℝ} (h : NWInv pref a₁ a₂ a₃ st) :
    NWInv (pref ++ seq) a₁ a₂ a₃ (seq.foldl northWestUpStep st) := by
  induction seq generalizing pref st with
  | nil => simpa using h
  | cons p ps ih =>
    rw [List.foldl_cons]
    have hp_not : p ∉ pref := by
      rw [List.nodup_append] at hnodup
      exact fun hp ↦ hnodup.2.2 p hp p (by simp) rfl
    have h1 := nwInv_step hp_not h
    have hnodup' : ((pref ++ [p]) ++ ps).Nodup := by simpa [List.append_assoc] using hnodup
    simpa [List.append_assoc] using ih (pref ++ [p]) hnodup' h1

/-- **Generalized 3D North-West-Up feasibility on active sublists.** For any duplicate-free list
`seq : List (l × m × n)` such that every triple outside `seq` has minimum initial marginal `0`,
and nonnegative marginals `a₁, a₂, a₃` of equal total sum, `northWestUp seq a₁ a₂ a₃` lies in
`threeWayTransportationPolytope a₁ a₂ a₃`. -/
theorem northWestUp_mem_threeWayTransportationPolytope_of_nodup
    (seq : List (l × m × n)) (hnodup : seq.Nodup)
    {a₁ : l → ℝ} {a₂ : m → ℝ} {a₃ : n → ℝ}
    (ha₁ : ∀ i, 0 ≤ a₁ i) (ha₂ : ∀ j, 0 ≤ a₂ j) (ha₃ : ∀ k, 0 ≤ a₃ k)
    (hsum12 : ∑ i, a₁ i = ∑ j, a₂ j) (hsum13 : ∑ i, a₁ i = ∑ k, a₃ k)
    (hmiss : ∀ p, p ∉ seq → min (a₁ p.1) (min (a₂ p.2.1) (a₃ p.2.2)) = 0) :
    northWestUp seq a₁ a₂ a₃ ∈ threeWayTransportationPolytope a₁ a₂ a₃ := by
  have hinv : NWInv seq a₁ a₂ a₃ (northWestUpState seq a₁ a₂ a₃) := by
    simpa [northWestUpState] using
      nwInv_foldl [] seq (by simpa using hnodup) (nwInv_nil ha₁ ha₂ ha₃)
  have hsum_x1 : ∑ i : l, ∑ p ∈ seq.toFinset with p.1 = i, (northWestUpState seq a₁ a₂ a₃).x p =
      ∑ p : l × m × n, (northWestUpState seq a₁ a₂ a₃).x p := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (l × m × n)) Prod.fst]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_subset
      (Finset.filter_subset_filter _ (Finset.subset_univ _)) fun p hp1 hp2 ↦ ?_
    have hp_not : p ∉ seq := fun hmem ↦ hp2 (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hmem,
      (Finset.mem_filter.1 hp1).2⟩)
    exact hinv.x_zero_outside p hp_not
  have hsum_x2 : ∑ j : m, ∑ p ∈ seq.toFinset with p.2.1 = j, (northWestUpState seq a₁ a₂ a₃).x p =
      ∑ p : l × m × n, (northWestUpState seq a₁ a₂ a₃).x p := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (l × m × n)) (fun p ↦ p.2.1)]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_subset
      (Finset.filter_subset_filter _ (Finset.subset_univ _)) fun p hp1 hp2 ↦ ?_
    have hp_not : p ∉ seq := fun hmem ↦ hp2 (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hmem,
      (Finset.mem_filter.1 hp1).2⟩)
    exact hinv.x_zero_outside p hp_not
  have hsum_x3 : ∑ k : n, ∑ p ∈ seq.toFinset with p.2.2 = k, (northWestUpState seq a₁ a₂ a₃).x p =
      ∑ p : l × m × n, (northWestUpState seq a₁ a₂ a₃).x p := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (l × m × n)) (fun p ↦ p.2.2)]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_subset
      (Finset.filter_subset_filter _ (Finset.subset_univ _)) fun p hp1 hp2 ↦ ?_
    have hp_not : p ∉ seq := fun hmem ↦ hp2 (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hmem,
      (Finset.mem_filter.1 hp1).2⟩)
    exact hinv.x_zero_outside p hp_not
  have hsr1 : ∑ i : l, (northWestUpState seq a₁ a₂ a₃).r₁ i =
      ∑ j : m, (northWestUpState seq a₁ a₂ a₃).r₂ j := by
    have h1 : (∑ p, (northWestUpState seq a₁ a₂ a₃).x p) +
        ∑ i : l, (northWestUpState seq a₁ a₂ a₃).r₁ i = ∑ i : l, a₁ i := by
      rw [← hsum_x1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hinv.sum_r₁ i
    have h2 : (∑ p, (northWestUpState seq a₁ a₂ a₃).x p) +
        ∑ j : m, (northWestUpState seq a₁ a₂ a₃).r₂ j = ∑ j : m, a₂ j := by
      rw [← hsum_x2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ hinv.sum_r₂ j
    linarith
  have hsr3 : ∑ i : l, (northWestUpState seq a₁ a₂ a₃).r₁ i =
      ∑ k : n, (northWestUpState seq a₁ a₂ a₃).r₃ k := by
    have h1 : (∑ p, (northWestUpState seq a₁ a₂ a₃).x p) +
        ∑ i : l, (northWestUpState seq a₁ a₂ a₃).r₁ i = ∑ i : l, a₁ i := by
      rw [← hsum_x1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hinv.sum_r₁ i
    have h3 : (∑ p, (northWestUpState seq a₁ a₂ a₃).x p) +
        ∑ k : n, (northWestUpState seq a₁ a₂ a₃).r₃ k = ∑ k : n, a₃ k := by
      rw [← hsum_x3, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ hinv.sum_r₃ k
    linarith
  have hr1_0 : ∀ i, (northWestUpState seq a₁ a₂ a₃).r₁ i = 0 := by
    intro i
    by_contra hi0
    have hi_pos : 0 < (northWestUpState seq a₁ a₂ a₃).r₁ i :=
      lt_of_le_of_ne (hinv.r₁_nonneg i) (Ne.symm hi0)
    have hsum2_pos : 0 < ∑ j : m, (northWestUpState seq a₁ a₂ a₃).r₂ j := by
      calc 0 < (northWestUpState seq a₁ a₂ a₃).r₁ i := hi_pos
        _ ≤ ∑ i' : l, (northWestUpState seq a₁ a₂ a₃).r₁ i' :=
          Finset.single_le_sum (fun i' _ ↦ hinv.r₁_nonneg i') (Finset.mem_univ i)
        _ = ∑ j : m, (northWestUpState seq a₁ a₂ a₃).r₂ j := hsr1
    have ⟨j, hj_pos⟩ : ∃ j : m, 0 < (northWestUpState seq a₁ a₂ a₃).r₂ j := by
      by_contra hall
      push Not at hall
      have hle : ∑ j : m, (northWestUpState seq a₁ a₂ a₃).r₂ j ≤ 0 :=
        Finset.sum_nonpos fun j _ ↦ hall j
      linarith
    have hsum3_pos : 0 < ∑ k : n, (northWestUpState seq a₁ a₂ a₃).r₃ k := by
      calc 0 < (northWestUpState seq a₁ a₂ a₃).r₁ i := hi_pos
        _ ≤ ∑ i' : l, (northWestUpState seq a₁ a₂ a₃).r₁ i' :=
          Finset.single_le_sum (fun i' _ ↦ hinv.r₁_nonneg i') (Finset.mem_univ i)
        _ = ∑ k : n, (northWestUpState seq a₁ a₂ a₃).r₃ k := hsr3
    have ⟨k, hk_pos⟩ : ∃ k : n, 0 < (northWestUpState seq a₁ a₂ a₃).r₃ k := by
      by_contra hall
      push Not at hall
      have hle : ∑ k : n, (northWestUpState seq a₁ a₂ a₃).r₃ k ≤ 0 :=
        Finset.sum_nonpos fun k _ ↦ hall k
      linarith
    have hmin_pos : 0 < min ((northWestUpState seq a₁ a₂ a₃).r₁ i)
        (min ((northWestUpState seq a₁ a₂ a₃).r₂ j) ((northWestUpState seq a₁ a₂ a₃).r₃ k)) :=
      lt_min hi_pos (lt_min hj_pos hk_pos)
    by_cases hijk : (i, j, k) ∈ seq
    · linarith [hinv.min_zero (i, j, k) hijk]
    · have hmin_le :
          min ((northWestUpState seq a₁ a₂ a₃).r₁ i)
            (min ((northWestUpState seq a₁ a₂ a₃).r₂ j) ((northWestUpState seq a₁ a₂ a₃).r₃ k)) ≤
              min (a₁ i) (min (a₂ j) (a₃ k)) :=
        min_le_min (hinv.r₁_le i) (min_le_min (hinv.r₂_le j) (hinv.r₃_le k))
      linarith [hmiss (i, j, k) hijk]
  have hr2_0 : ∀ j, (northWestUpState seq a₁ a₂ a₃).r₂ j = 0 := fun j ↦ by
    have hsum0 : ∑ j' : m, (northWestUpState seq a₁ a₂ a₃).r₂ j' = 0 := by
      rw [← hsr1]
      exact Finset.sum_eq_zero fun i _ ↦ hr1_0 i
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hinv.r₂_nonneg j').1 hsum0 j
      (Finset.mem_univ j)
  have hr3_0 : ∀ k, (northWestUpState seq a₁ a₂ a₃).r₃ k = 0 := fun k ↦ by
    have hsum0 : ∑ k' : n, (northWestUpState seq a₁ a₂ a₃).r₃ k' = 0 := by
      rw [← hsr3]
      exact Finset.sum_eq_zero fun i _ ↦ hr1_0 i
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦ hinv.r₃_nonneg k').1 hsum0 k
      (Finset.mem_univ k)
  refine ⟨hinv.x_nonneg, fun i ↦ ?_, fun j ↦ ?_, fun k ↦ ?_⟩
  · have hi := hinv.sum_r₁ i
    rw [hr1_0 i, add_zero] at hi
    rw [← hi]
    calc ∑ j : m, ∑ k : n, (northWestUpState seq a₁ a₂ a₃).x (i, j, k)
        = ∑ bc : m × n, (northWestUpState seq a₁ a₂ a₃).x (i, bc) :=
          (Fintype.sum_prod_type fun bc : m × n ↦ (northWestUpState seq a₁ a₂ a₃).x (i, bc)).symm
      _ = ∑ p ∈ Finset.univ with p.1 = i, (northWestUpState seq a₁ a₂ a₃).x p := by
        symm
        refine Finset.sum_bij (fun p _ ↦ p.2) (fun p _ ↦ Finset.mem_univ _)
          (fun p₁ hp₁ p₂ hp₂ heq ↦ Prod.ext ((Finset.mem_filter.1 hp₁).2.trans
            (Finset.mem_filter.1 hp₂).2.symm) heq)
          (fun bc _ ↦ ⟨(i, bc), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
          (fun p hp ↦ by rw [← (Finset.mem_filter.1 hp).2])
      _ = ∑ p ∈ seq.toFinset with p.1 = i, (northWestUpState seq a₁ a₂ a₃).x p := by
        symm
        refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_univ _))
          fun p hp1 hp2 ↦ hinv.x_zero_outside p fun hmem ↦
            hp2 (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hmem, (Finset.mem_filter.1 hp1).2⟩)
  · have hj := hinv.sum_r₂ j
    rw [hr2_0 j, add_zero] at hj
    rw [← hj]
    calc ∑ i : l, ∑ k : n, (northWestUpState seq a₁ a₂ a₃).x (i, j, k)
        = ∑ ac : l × n, (northWestUpState seq a₁ a₂ a₃).x (ac.1, j, ac.2) :=
          (Fintype.sum_prod_type fun ac : l × n ↦
            (northWestUpState seq a₁ a₂ a₃).x (ac.1, j, ac.2)).symm
      _ = ∑ p ∈ Finset.univ with p.2.1 = j, (northWestUpState seq a₁ a₂ a₃).x p := by
        symm
        refine Finset.sum_bij (fun p _ ↦ (p.1, p.2.2)) (fun p _ ↦ Finset.mem_univ _)
          (fun p₁ hp₁ p₂ hp₂ heq ↦ by
            obtain ⟨h1, h2⟩ := Prod.mk.inj heq
            exact Prod.ext h1 (Prod.ext ((Finset.mem_filter.1 hp₁).2.trans
              (Finset.mem_filter.1 hp₂).2.symm) h2))
          (fun ac _ ↦ ⟨(ac.1, j, ac.2), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
          (fun p hp ↦ by rw [← (Finset.mem_filter.1 hp).2])
      _ = ∑ p ∈ seq.toFinset with p.2.1 = j, (northWestUpState seq a₁ a₂ a₃).x p := by
        symm
        refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_univ _))
          fun p hp1 hp2 ↦ hinv.x_zero_outside p fun hmem ↦
            hp2 (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hmem, (Finset.mem_filter.1 hp1).2⟩)
  · have hk := hinv.sum_r₃ k
    rw [hr3_0 k, add_zero] at hk
    rw [← hk]
    calc ∑ i : l, ∑ j : m, (northWestUpState seq a₁ a₂ a₃).x (i, j, k)
        = ∑ ab : l × m, (northWestUpState seq a₁ a₂ a₃).x (ab.1, ab.2, k) :=
          (Fintype.sum_prod_type fun ab : l × m ↦
            (northWestUpState seq a₁ a₂ a₃).x (ab.1, ab.2, k)).symm
      _ = ∑ p ∈ Finset.univ with p.2.2 = k, (northWestUpState seq a₁ a₂ a₃).x p := by
        symm
        refine Finset.sum_bij (fun p _ ↦ (p.1, p.2.1)) (fun p _ ↦ Finset.mem_univ _)
          (fun p₁ hp₁ p₂ hp₂ heq ↦ by
            obtain ⟨h1, h2⟩ := Prod.mk.inj heq
            exact Prod.ext h1 (Prod.ext h2 ((Finset.mem_filter.1 hp₁).2.trans
              (Finset.mem_filter.1 hp₂).2.symm)))
          (fun ab _ ↦ ⟨(ab.1, ab.2, k), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
          (fun p hp ↦ by rw [← (Finset.mem_filter.1 hp).2])
      _ = ∑ p ∈ seq.toFinset with p.2.2 = k, (northWestUpState seq a₁ a₂ a₃).x p := by
        symm
        refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_univ _))
          fun p hp1 hp2 ↦ hinv.x_zero_outside p fun hmem ↦
            hp2 (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hmem, (Finset.mem_filter.1 hp1).2⟩)

/-- **Generalized 3D North-West-Up feasibility.** For any complete duplicate-free enumeration
`seq` of `l × m × n` and any nonnegative marginals `a₁, a₂, a₃` of equal total sum,
`northWestUp seq a₁ a₂ a₃` lies in `threeWayTransportationPolytope a₁ a₂ a₃`. -/
theorem northWestUp_mem_threeWayTransportationPolytope
    (seq : List (l × m × n)) (hnodup : seq.Nodup) (hmem : ∀ p, p ∈ seq)
    {a₁ : l → ℝ} {a₂ : m → ℝ} {a₃ : n → ℝ}
    (ha₁ : ∀ i, 0 ≤ a₁ i) (ha₂ : ∀ j, 0 ≤ a₂ j) (ha₃ : ∀ k, 0 ≤ a₃ k)
    (hsum12 : ∑ i, a₁ i = ∑ j, a₂ j) (hsum13 : ∑ i, a₁ i = ∑ k, a₃ k) :
    northWestUp seq a₁ a₂ a₃ ∈ threeWayTransportationPolytope a₁ a₂ a₃ :=
  northWestUp_mem_threeWayTransportationPolytope_of_nodup seq hnodup ha₁ ha₂ ha₃ hsum12 hsum13
    fun p hp ↦ absurd (hmem p) hp

/-- **Integrality of the generalized 3D North-West-Up algorithm on active sublists.** -/
theorem northWestUp_int_mem_of_nodup (seq : List (l × m × n)) (hnodup : seq.Nodup)
    {a₁ : l → ℤ} {a₂ : m → ℤ} {a₃ : n → ℤ}
    (ha₁ : ∀ i, 0 ≤ a₁ i) (ha₂ : ∀ j, 0 ≤ a₂ j) (ha₃ : ∀ k, 0 ≤ a₃ k)
    (hsum12 : ∑ i, a₁ i = ∑ j, a₂ j) (hsum13 : ∑ i, a₁ i = ∑ k, a₃ k)
    (hmiss : ∀ p, p ∉ seq → min (a₁ p.1) (min (a₂ p.2.1) (a₃ p.2.2)) = 0) :
    let x := northWestUp seq (fun i ↦ (a₁ i : ℝ)) (fun j ↦ (a₂ j : ℝ)) (fun k ↦ (a₃ k : ℝ))
    x ∈ threeWayTransportationPolytope (fun i ↦ (a₁ i : ℝ)) (fun j ↦ (a₂ j : ℝ))
        (fun k ↦ (a₃ k : ℝ)) ∧
      x ∈ intPoints (l × m × n) := by
  refine ⟨northWestUp_mem_threeWayTransportationPolytope_of_nodup seq hnodup
    (fun i ↦ Int.cast_nonneg (ha₁ i)) (fun j ↦ Int.cast_nonneg (ha₂ j))
    (fun k ↦ Int.cast_nonneg (ha₃ k))
    (by exact_mod_cast hsum12) (by exact_mod_cast hsum13) fun p hp ↦ ?_, ?_⟩
  · have hm := hmiss p hp
    exact_mod_cast (show min (a₁ p.1 : ℝ) (min (a₂ p.2.1 : ℝ) (a₃ p.2.2 : ℝ)) = 0 by
      simpa [Int.cast_min] using congrArg (Int.cast : ℤ → ℝ) hm)
  · rw [northWestUp_map_intCast]
    exact intCast_mem_intPoints _

/-- **Integrality of the generalized 3D North-West-Up algorithm.** When `a₁, a₂, a₃` are
nonnegative integer vectors with equal total sum, the real North-West-Up solution belongs to
`intPoints (l × m × n)` and equals the cast of the integer North-West-Up output. -/
theorem northWestUp_int_mem (seq : List (l × m × n)) (hnodup : seq.Nodup) (hmem : ∀ p, p ∈ seq)
    {a₁ : l → ℤ} {a₂ : m → ℤ} {a₃ : n → ℤ}
    (ha₁ : ∀ i, 0 ≤ a₁ i) (ha₂ : ∀ j, 0 ≤ a₂ j) (ha₃ : ∀ k, 0 ≤ a₃ k)
    (hsum12 : ∑ i, a₁ i = ∑ j, a₂ j) (hsum13 : ∑ i, a₁ i = ∑ k, a₃ k) :
    let x := northWestUp seq (fun i ↦ (a₁ i : ℝ)) (fun j ↦ (a₂ j : ℝ)) (fun k ↦ (a₃ k : ℝ))
    x ∈ threeWayTransportationPolytope (fun i ↦ (a₁ i : ℝ)) (fun j ↦ (a₂ j : ℝ))
        (fun k ↦ (a₃ k : ℝ)) ∧
      x ∈ intPoints (l × m × n) :=
  northWestUp_int_mem_of_nodup seq hnodup ha₁ ha₂ ha₃ hsum12 hsum13
    fun p hp ↦ absurd (hmem p) hp

end Feasibility

end NorthWestUp

end Matrix
