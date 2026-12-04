module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Directed Matrix Sparsity Graphs, Geodesic Distance, and Probing Recovery

Numerical linear algebra infrastructure for directed sparsity graphs of square matrices
`Matrix (Fin n) (Fin n) R` and graph-coloring probing estimators:

1. **Directed sparsity graph and geodesic distance**: `Matrix.sparsityAdj`,
   `Matrix.HasDirectedWalkOfLength`, and extended geodesic distance `Matrix.geodesicDist : ℕ∞`,
   satisfying reflexivity, the edge bound, the triangle inequality, symmetry under symmetric
   sparsity patterns (including `IsSymm` and `IsHermitian`), and exact vanishing of `(A ^ d) i j`
   and `(Polynomial.aeval A p) i j` below `A.geodesicDist i j`.
2. **Node and graph-distance partitions**: `Matrix.IsNodePartition` and
   `Matrix.IsGraphDistancePartition`, with unique part membership and sum/cardinality
   decomposition lemmas.
3. **Probing vectors, embedded probing vectors, and exact polynomial recovery**:
   `Matrix.probingVec`, `Matrix.embeddedProbingVec` (with exact quadratic-form compression
   `dotProduct_embeddedProbingVec_mulVec`), and `Matrix.probingMatrixApprox`, proving exact
   trace recovery (`IsGraphDistancePartition.sum_probingVec_aeval_eq_trace`) and exact pointwise
   and global polynomial matrix recovery (`probingMatrixApprox_aeval_apply_of_mem`,
   `IsGraphDistancePartition.probingMatrixApprox_aeval_eq`).
4. **Non-vacuity and sharpness witnesses** on `Fin 3`.

## Main declarations

- `Matrix.sparsityAdj`, `Matrix.HasDirectedWalkOfLength`, `Matrix.geodesicDist`,
  `Matrix.geodesicDist_self`, `Matrix.geodesicDist_le_one_of_ne_zero`,
  `Matrix.geodesicDist_triangle`, `Matrix.geodesicDist_symm`.
- `Matrix.pow_apply_eq_zero_of_not_hasDirectedWalkOfLength`,
  `Matrix.pow_apply_eq_zero_of_lt_geodesicDist`,
  `Matrix.aeval_apply_eq_zero_of_natDegree_lt_geodesicDist`,
  `Matrix.aeval_apply_eq_zero_of_mem_degreeLE`.
- `Matrix.IsNodePartition`, `Matrix.IsGraphDistancePartition`.
- `Matrix.probingVec`, `Matrix.embeddedProbingVec`, `Matrix.dotProduct_embeddedProbingVec_mulVec`,
  `Matrix.probingMatrixApprox`, `Matrix.mulVec_probingVec_apply`,
  `Matrix.sum_probingVec_quadratic_eq_trace_of_disjoint`,
  `Matrix.IsGraphDistancePartition.sum_probingVec_aeval_eq_trace`,
  `Matrix.probingMatrixApprox_aeval_apply_of_mem`,
  `Matrix.IsGraphDistancePartition.probingMatrixApprox_aeval_eq`.
-/

@[expose] public section

namespace Matrix

/-! ### Directed sparsity graph, walks, and geodesic distance -/

section SparsityGraph

variable {R : Type*}

/-- Directed adjacency relation of the sparsity graph of `A`: `i → j` iff `A i j ≠ 0`. -/
def sparsityAdj [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) : Prop :=
  A i j ≠ 0

theorem sparsityAdj_def [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    A.sparsityAdj i j ↔ A i j ≠ 0 := Iff.rfl

@[simp, grind =]
theorem sparsityAdj_iff [Zero R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R} {i j : Fin n} :
    A.sparsityAdj i j ↔ A i j ≠ 0 := Iff.rfl

/-- Existence of a directed walk of exact length `d` from `i` to `j` in the sparsity graph of
`A`. -/
def HasDirectedWalkOfLength [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    ℕ → Fin n → Fin n → Prop
  | 0, i, j => i = j
  | d + 1, i, j => ∃ w : Fin n, HasDirectedWalkOfLength A d i w ∧ A w j ≠ 0

@[simp, grind =]
theorem hasDirectedWalkOfLength_zero_iff [Zero R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    {i j : Fin n} : A.HasDirectedWalkOfLength 0 i j ↔ i = j := Iff.rfl

@[simp, grind =]
theorem hasDirectedWalkOfLength_succ_iff [Zero R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    {d : ℕ} {i j : Fin n} :
    A.HasDirectedWalkOfLength (d + 1) i j ↔
      ∃ w : Fin n, A.HasDirectedWalkOfLength d i w ∧ A w j ≠ 0 := Iff.rfl

theorem hasDirectedWalkOfLength_one_iff [Zero R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    {i j : Fin n} : A.HasDirectedWalkOfLength 1 i j ↔ A i j ≠ 0 := by simp

/-- Concatenating directed walks of lengths `d₁` and `d₂` yields a walk of length `d₁ + d₂`. -/
theorem HasDirectedWalkOfLength.trans [Zero R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    {d₁ d₂ : ℕ} {i j k : Fin n} (h₁ : A.HasDirectedWalkOfLength d₁ i j)
    (h₂ : A.HasDirectedWalkOfLength d₂ j k) : A.HasDirectedWalkOfLength (d₁ + d₂) i k := by
  induction d₂ generalizing k with
  | zero =>
    have hjk : j = k := h₂
    subst hjk
    simpa using h₁
  | succ d₂ ih =>
    rcases h₂ with ⟨w, hw, hwk⟩
    exact ⟨w, ih hw, hwk⟩

/-- Prepending a directed edge `i → w` to a walk of length `d` from `w` to `j`. -/
theorem HasDirectedWalkOfLength.cons [Zero R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    {d : ℕ} {i w j : Fin n} (h₁ : A i w ≠ 0) (h₂ : A.HasDirectedWalkOfLength d w j) :
    A.HasDirectedWalkOfLength (d + 1) i j := by
  have h1 : A.HasDirectedWalkOfLength 1 i w := hasDirectedWalkOfLength_one_iff.mpr h₁
  simpa [Nat.add_comm] using h1.trans h₂

/-- Reversing a directed walk under a symmetric sparsity pattern preserves walk length. -/
theorem HasDirectedWalkOfLength.symm [Zero R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hSymm : ∀ u v : Fin n, A u v ≠ 0 ↔ A v u ≠ 0) {d : ℕ} {i j : Fin n}
    (h : A.HasDirectedWalkOfLength d i j) : A.HasDirectedWalkOfLength d j i := by
  induction d generalizing j with
  | zero => exact Eq.symm h
  | succ d ih =>
    rcases h with ⟨w, hw, hwj⟩
    exact (ih hw).cons ((hSymm w j).mp hwj)

/-- Extended directed geodesic distance $\mathrm{dist}_A(i, j) \in \mathbb{N} \cup \{\infty\}$ in
the sparsity graph of `A`, taking value `⊤` when no directed walk from `i` to `j` exists. -/
noncomputable def geodesicDist [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) : ℕ∞ :=
  ⨅ (d : ℕ) (_ : A.HasDirectedWalkOfLength d i j), (d : ℕ∞)

theorem geodesicDist_def [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    A.geodesicDist i j = ⨅ (d : ℕ) (_ : A.HasDirectedWalkOfLength d i j), (d : ℕ∞) := rfl

/-- Any directed walk of length `d` from `i` to `j` upper-bounds `A.geodesicDist i j` by `d`. -/
theorem geodesicDist_le_of_hasDirectedWalkOfLength [Zero R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} {d : ℕ} {i j : Fin n}
    (h : A.HasDirectedWalkOfLength d i j) : A.geodesicDist i j ≤ (d : ℕ∞) :=
  iInf₂_le d h

@[simp]
theorem geodesicDist_self [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    A.geodesicDist i i = 0 :=
  le_antisymm (geodesicDist_le_of_hasDirectedWalkOfLength (d := 0) rfl) bot_le

/-- If `A.geodesicDist i j = (d : ℕ∞)`, there is a directed walk of exact length `d`. -/
theorem exists_hasDirectedWalkOfLength_of_geodesicDist_eq [Zero R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} {d : ℕ} {i j : Fin n}
    (h : A.geodesicDist i j = (d : ℕ∞)) : A.HasDirectedWalkOfLength d i j := by
  by_contra hnot
  have hle : ((d + 1 : ℕ) : ℕ∞) ≤ A.geodesicDist i j := by
    refine le_iInf₂ fun k hk ↦ ?_
    have hdk : d ≤ k := Nat.cast_le.mp (h ▸ geodesicDist_le_of_hasDirectedWalkOfLength hk)
    have hne : k ≠ d := fun hkd ↦ hnot (hkd ▸ hk)
    exact Nat.cast_le.mpr (by omega)
  rw [h] at hle
  have : d + 1 ≤ d := Nat.cast_le.mp hle
  omega

@[simp]
theorem geodesicDist_eq_zero_iff [Zero R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R} {i j : Fin n} :
    A.geodesicDist i j = 0 ↔ i = j :=
  ⟨fun h ↦ exists_hasDirectedWalkOfLength_of_geodesicDist_eq (d := 0) h,
    fun h ↦ h ▸ geodesicDist_self A i⟩

/-- A nonzero entry `A i j ≠ 0` bounds `A.geodesicDist i j` by `1`. -/
theorem geodesicDist_le_one_of_ne_zero [Zero R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    {i j : Fin n} (h : A i j ≠ 0) : A.geodesicDist i j ≤ 1 := by
  simpa using geodesicDist_le_of_hasDirectedWalkOfLength (hasDirectedWalkOfLength_one_iff.mpr h)

/-- An off-diagonal nonzero entry `A i j ≠ 0` (`i ≠ j`) gives exact geodesic distance `1`. -/
theorem geodesicDist_eq_one_of_ne_of_ne_zero [Zero R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    {i j : Fin n} (hij : i ≠ j) (h : A i j ≠ 0) : A.geodesicDist i j = 1 := by
  refine le_antisymm (geodesicDist_le_one_of_ne_zero h) (le_iInf₂ fun k hk ↦ ?_)
  cases k with
  | zero => exact (hij hk).elim
  | succ k => exact Nat.cast_le.mpr (Nat.succ_le_succ (Nat.zero_le k))

theorem geodesicDist_le_coe_iff [Zero R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R} {d : ℕ}
    {i j : Fin n} :
    A.geodesicDist i j ≤ (d : ℕ∞) ↔ ∃ k ≤ d, A.HasDirectedWalkOfLength k i j := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hkd, hk⟩ ↦
    (geodesicDist_le_of_hasDirectedWalkOfLength hk).trans (Nat.cast_le.mpr hkd)⟩
  rcases ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top d) h) with ⟨k, hk⟩
  exact ⟨k, Nat.cast_le.mp (hk.symm ▸ h), exists_hasDirectedWalkOfLength_of_geodesicDist_eq hk.symm⟩

theorem lt_geodesicDist_iff [Zero R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R} {d : ℕ}
    {i j : Fin n} :
    (d : ℕ∞) < A.geodesicDist i j ↔ ∀ k ≤ d, ¬ A.HasDirectedWalkOfLength k i j := by
  rw [← not_le, geodesicDist_le_coe_iff]
  push Not
  rfl

/-- Directed geodesic distance satisfies the triangle inequality in `ℕ∞`. -/
theorem geodesicDist_triangle [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i j k : Fin n) :
    A.geodesicDist i k ≤ A.geodesicDist i j + A.geodesicDist j k := by
  cases hij : A.geodesicDist i j with
  | top => simp
  | coe d₁ =>
    cases hjk : A.geodesicDist j k with
    | top => simp
    | coe d₂ =>
      have hw := (exists_hasDirectedWalkOfLength_of_geodesicDist_eq hij).trans
        (exists_hasDirectedWalkOfLength_of_geodesicDist_eq hjk)
      simpa [Nat.cast_add] using geodesicDist_le_of_hasDirectedWalkOfLength hw

/-- Under a symmetric sparsity pattern, directed geodesic distance is symmetric. -/
theorem geodesicDist_symm [Zero R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hSymm : ∀ u v : Fin n, A u v ≠ 0 ↔ A v u ≠ 0) (i j : Fin n) :
    A.geodesicDist i j = A.geodesicDist j i :=
  le_antisymm (le_iInf₂ fun _ hd ↦ geodesicDist_le_of_hasDirectedWalkOfLength (hd.symm hSymm))
    (le_iInf₂ fun _ hd ↦ geodesicDist_le_of_hasDirectedWalkOfLength (hd.symm hSymm))

/-- A symmetric matrix has symmetric geodesic distance. -/
theorem IsSymm.geodesicDist_symm [Zero R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsSymm) (i j : Fin n) : A.geodesicDist i j = A.geodesicDist j i :=
  Matrix.geodesicDist_symm (fun u v ↦ by rw [hA.apply v u]) i j

/-- A Hermitian matrix has symmetric geodesic distance. -/
theorem IsHermitian.geodesicDist_symm [AddMonoid R] [StarAddMonoid R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsHermitian) (i j : Fin n) :
    A.geodesicDist i j = A.geodesicDist j i :=
  Matrix.geodesicDist_symm (fun u v ↦ by
    have h := hA.apply v u
    simp only [← h, ne_eq, star_eq_zero]) i j

/-- If there is no directed walk of length `d` from `i` to `j`, then `(A ^ d) i j = 0`. -/
theorem pow_apply_eq_zero_of_not_hasDirectedWalkOfLength [Semiring R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} {d : ℕ} {i j : Fin n}
    (h : ¬ A.HasDirectedWalkOfLength d i j) : (A ^ d) i j = 0 := by
  induction d generalizing j with
  | zero => rw [pow_zero]; exact one_apply_ne h
  | succ d ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hw : A w j = 0
    · simp [hw]
    · simp [ih fun hwalk ↦ h ⟨w, hwalk, hw⟩]

/-- If `d < A.geodesicDist i j`, then `(A ^ d) i j = 0`. -/
theorem pow_apply_eq_zero_of_lt_geodesicDist [Semiring R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} {d : ℕ} {i j : Fin n}
    (h : (d : ℕ∞) < A.geodesicDist i j) : (A ^ d) i j = 0 :=
  pow_apply_eq_zero_of_not_hasDirectedWalkOfLength ((lt_geodesicDist_iff.mp h) d le_rfl)

/-- If `(p.natDegree : ℕ∞) < A.geodesicDist i j`, then `(Polynomial.aeval A p) i j = 0`. -/
theorem aeval_apply_eq_zero_of_natDegree_lt_geodesicDist [CommSemiring R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} {p : Polynomial R} {i j : Fin n}
    (h : (p.natDegree : ℕ∞) < A.geodesicDist i j) : Polynomial.aeval A p i j = 0 := by
  rw [Polynomial.aeval_eq_sum_range, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hle : m ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hlt : (m : ℕ∞) < A.geodesicDist i j := lt_of_le_of_lt (Nat.cast_le.mpr hle) h
  simp [Matrix.smul_apply, pow_apply_eq_zero_of_lt_geodesicDist hlt]

/-- Degree-submodule variant: if `p ∈ Polynomial.degreeLE R k` and `k < A.geodesicDist i j`, then
`(Polynomial.aeval A p) i j = 0`. -/
theorem aeval_apply_eq_zero_of_mem_degreeLE [CommSemiring R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} {k : ℕ} {p : Polynomial R}
    (hp : p ∈ Polynomial.degreeLE R k) {i j : Fin n}
    (h : (k : ℕ∞) < A.geodesicDist i j) : Polynomial.aeval A p i j = 0 :=
  aeval_apply_eq_zero_of_natDegree_lt_geodesicDist
    (lt_of_le_of_lt (Nat.cast_le.mpr
      (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hp))) h)

end SparsityGraph

/-! ### Node partitions and graph-distance partitions -/

section Partitions

variable {R : Type*}

/-- A family `P : Fin m → Finset (Fin n)` is a node partition of `Fin n` if every block is
nonempty, distinct blocks are pairwise disjoint, and their union is `Finset.univ`. -/
def IsNodePartition {m n : ℕ} (P : Fin m → Finset (Fin n)) : Prop :=
  (∀ l, (P l).Nonempty) ∧ Pairwise (fun l l' ↦ Disjoint (P l) (P l')) ∧
    Finset.univ.biUnion P = Finset.univ

theorem isNodePartition_def {m n : ℕ} (P : Fin m → Finset (Fin n)) :
    IsNodePartition P ↔
      (∀ l, (P l).Nonempty) ∧ Pairwise (fun l l' ↦ Disjoint (P l) (P l')) ∧
        Finset.univ.biUnion P = Finset.univ := Iff.rfl

theorem IsNodePartition.nonempty {m n : ℕ} {P : Fin m → Finset (Fin n)}
    (hP : IsNodePartition P) (l : Fin m) : (P l).Nonempty := hP.1 l

theorem IsNodePartition.pairwise_disjoint {m n : ℕ} {P : Fin m → Finset (Fin n)}
    (hP : IsNodePartition P) : Pairwise (fun l l' ↦ Disjoint (P l) (P l')) := hP.2.1

theorem IsNodePartition.biUnion_eq_univ {m n : ℕ} {P : Fin m → Finset (Fin n)}
    (hP : IsNodePartition P) : Finset.univ.biUnion P = Finset.univ := hP.2.2

/-- Every node `i : Fin n` belongs to a unique block of a node partition `P`. -/
theorem IsNodePartition.exists_unique_mem {m n : ℕ} {P : Fin m → Finset (Fin n)}
    (hP : IsNodePartition P) (i : Fin n) : ∃! l : Fin m, i ∈ P l := by
  have hi : i ∈ Finset.univ.biUnion P := by rw [hP.biUnion_eq_univ]; exact Finset.mem_univ i
  rcases Finset.mem_biUnion.mp hi with ⟨l, -, hl⟩
  refine ⟨l, hl, fun l' hl' ↦ by_contra fun hne ↦
    Finset.disjoint_left.mp (hP.pairwise_disjoint hne) hl' hl⟩

/-- Summing a function over the blocks of a node partition equals summing over all nodes. -/
theorem IsNodePartition.sum_eq_sum_univ {M : Type*} [AddCommMonoid M] {m n : ℕ}
    {P : Fin m → Finset (Fin n)} (hP : IsNodePartition P) (f : Fin n → M) :
    ∑ l : Fin m, ∑ i ∈ P l, f i = ∑ i : Fin n, f i := by
  rw [← Finset.sum_biUnion (fun a _ b _ hab ↦ hP.pairwise_disjoint hab), hP.biUnion_eq_univ]

/-- The block cardinalities of a node partition of `Fin n` sum to `n`. -/
theorem IsNodePartition.sum_card {m n : ℕ} {P : Fin m → Finset (Fin n)}
    (hP : IsNodePartition P) : ∑ l : Fin m, (P l).card = n := by
  simpa using hP.sum_eq_sum_univ (fun _ : Fin n ↦ (1 : ℕ))

/-- A distance-`d` graph partition of `A` is a node partition `P` whose distinct nodes within any
single block `P l` satisfy `(d : ℕ∞) < A.geodesicDist i j`. -/
def IsGraphDistancePartition [Zero R] {m n : ℕ} (A : Matrix (Fin n) (Fin n) R) (d : ℕ)
    (P : Fin m → Finset (Fin n)) : Prop :=
  IsNodePartition P ∧
    ∀ l : Fin m, ∀ i ∈ P l, ∀ j ∈ P l, i ≠ j → (d : ℕ∞) < A.geodesicDist i j

theorem isGraphDistancePartition_def [Zero R] {m n : ℕ} (A : Matrix (Fin n) (Fin n) R) (d : ℕ)
    (P : Fin m → Finset (Fin n)) :
    A.IsGraphDistancePartition d P ↔
      IsNodePartition P ∧
        ∀ l : Fin m, ∀ i ∈ P l, ∀ j ∈ P l, i ≠ j → (d : ℕ∞) < A.geodesicDist i j := Iff.rfl

theorem IsGraphDistancePartition.isNodePartition [Zero R] {m n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} {d : ℕ} {P : Fin m → Finset (Fin n)}
    (hP : A.IsGraphDistancePartition d P) : IsNodePartition P := hP.1

theorem IsGraphDistancePartition.lt_geodesicDist [Zero R] {m n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} {d : ℕ} {P : Fin m → Finset (Fin n)}
    (hP : A.IsGraphDistancePartition d P) {l : Fin m} {i j : Fin n}
    (hi : i ∈ P l) (hj : j ∈ P l) (hij : i ≠ j) : (d : ℕ∞) < A.geodesicDist i j :=
  hP.2 l i hi j hj hij

theorem IsGraphDistancePartition.mono [Zero R] {m n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    {d₁ d₂ : ℕ} {P : Fin m → Finset (Fin n)} (hP : A.IsGraphDistancePartition d₂ P)
    (hd : d₁ ≤ d₂) : A.IsGraphDistancePartition d₁ P :=
  ⟨hP.1, fun l i hi j hj hij ↦ lt_of_le_of_lt (Nat.cast_le.mpr hd) (hP.2 l i hi j hj hij)⟩

end Partitions

/-! ### Probing vectors, embedded probing vectors, and probing matrix approximations -/

section Probing

variable {R : Type*}

/-- The binary probing vector `v_S = ∑_{i ∈ S} e_i` supported on `S ⊆ Fin n`. -/
def probingVec [Zero R] [One R] {n : ℕ} (S : Finset (Fin n)) : Fin n → R :=
  fun i ↦ if i ∈ S then 1 else 0

theorem probingVec_def [Zero R] [One R] {n : ℕ} (S : Finset (Fin n)) :
    probingVec (R := R) S = fun i ↦ if i ∈ S then 1 else 0 := rfl

@[simp, grind =]
theorem probingVec_apply [Zero R] [One R] {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    probingVec (R := R) S i = if i ∈ S then 1 else 0 := rfl

theorem probingVec_apply_of_mem [Zero R] [One R] {n : ℕ} {S : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ S) : probingVec (R := R) S i = 1 := by simp [probingVec, hi]

theorem probingVec_apply_of_notMem [Zero R] [One R] {n : ℕ} {S : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ S) : probingVec (R := R) S i = 0 := by simp [probingVec, hi]

@[simp]
theorem probingVec_empty [Zero R] [One R] (n : ℕ) :
    probingVec (R := R) (∅ : Finset (Fin n)) = 0 := by funext i; simp [probingVec]

/-- Zero-extension of `x : α → R` along an injection `e : α ↪ β`: takes value `x a` at `e a` and
`0` outside `Set.range e`. -/
def embeddedProbingVec [Zero R] {α β : Type*} [Fintype α] [DecidableEq β]
    (e : α ↪ β) (x : α → R) (b : β) : R :=
  if h : ∃ a : α, e a = b then
    x (Finset.univ.choose (fun a ↦ e a = b) (by
      rcases h with ⟨a, ha⟩
      exact ⟨a, ⟨Finset.mem_univ a, ha⟩, fun a' ⟨_, ha'⟩ ↦ e.injective (ha'.trans ha.symm)⟩))
  else 0

theorem embeddedProbingVec_def [Zero R] {α β : Type*} [Fintype α] [DecidableEq β]
    (e : α ↪ β) (x : α → R) (b : β) :
    embeddedProbingVec e x b =
      if h : ∃ a : α, e a = b then
        x (Finset.univ.choose (fun a ↦ e a = b) (by
          rcases h with ⟨a, ha⟩
          exact ⟨a, ⟨Finset.mem_univ a, ha⟩, fun a' ⟨_, ha'⟩ ↦ e.injective (ha'.trans ha.symm)⟩))
      else 0 := rfl

@[simp, grind =]
theorem embeddedProbingVec_apply_emb [Zero R] {α β : Type*} [Fintype α] [DecidableEq β]
    (e : α ↪ β) (x : α → R) (a : α) : embeddedProbingVec e x (e a) = x a := by
  have h : ∃ a' : α, e a' = e a := ⟨a, rfl⟩
  simp only [embeddedProbingVec, h, ↓reduceDIte]
  congr 1
  exact (Finset.choose_eq_iff _ _ _).mpr ⟨Finset.mem_univ a, rfl⟩

theorem embeddedProbingVec_apply_of_notMem_range [Zero R] {α β : Type*} [Fintype α]
    [DecidableEq β] (e : α ↪ β) (x : α → R) {b : β} (hb : b ∉ Set.range e) :
    embeddedProbingVec e x b = 0 := by
  have h : ¬ ∃ a : α, e a = b := hb
  simp [embeddedProbingVec, h]

private theorem sum_eq_sum_emb_of_zero_outside {M : Type*} [AddCommMonoid M] {α β : Type*}
    [Fintype α] [Fintype β] (e : α ↪ β) (f : β → M)
    (hf : ∀ b, b ∉ Set.range e → f b = 0) : ∑ b : β, f b = ∑ a : α, f (e a) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) (fun b _ hb ↦
    hf b fun ⟨a, ha⟩ ↦ hb (Finset.mem_map.mpr ⟨a, Finset.mem_univ a, ha⟩)), Finset.sum_map]

/-- Compressing a matrix-vector product with an embedded probing vector reduces the quadratic form
to the principal submatrix `M.submatrix e e`. -/
theorem dotProduct_embeddedProbingVec_mulVec [Semiring R] {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (M : Matrix β β R) (e : α ↪ β) (x : α → R) :
    dotProduct (embeddedProbingVec e x) (M *ᵥ embeddedProbingVec e x) =
      dotProduct x ((M.submatrix e e) *ᵥ x) := by
  simp only [dotProduct, mulVec]
  rw [sum_eq_sum_emb_of_zero_outside e _ (fun b hb ↦ by
    simp [embeddedProbingVec_apply_of_notMem_range e x hb])]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [embeddedProbingVec_apply_emb]
  congr 1
  rw [sum_eq_sum_emb_of_zero_outside e _ (fun b hb ↦ by
    simp [embeddedProbingVec_apply_of_notMem_range e x hb])]
  simp [embeddedProbingVec_apply_emb]

/-- Star-quadratic form compression for `embeddedProbingVec` over a star semiring. -/
theorem dotProduct_star_embeddedProbingVec_mulVec [Semiring R] [StarRing R] {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq β] (M : Matrix β β R) (e : α ↪ β) (x : α → R) :
    dotProduct (star (embeddedProbingVec e x)) (M *ᵥ embeddedProbingVec e x) =
      dotProduct (star x) ((M.submatrix e e) *ᵥ x) := by
  have hstar : star (embeddedProbingVec e x) = embeddedProbingVec e (star x) := by
    funext b
    by_cases h : ∃ a : α, e a = b
    · rcases h with ⟨a, rfl⟩; simp [embeddedProbingVec_apply_emb]
    · simp [embeddedProbingVec_apply_of_notMem_range e _ h]
  rw [hstar]
  simp only [dotProduct, mulVec]
  rw [sum_eq_sum_emb_of_zero_outside e _ (fun b hb ↦ by
    simp [embeddedProbingVec_apply_of_notMem_range e (star x) hb])]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [embeddedProbingVec_apply_emb]
  congr 1
  rw [sum_eq_sum_emb_of_zero_outside e _ (fun b hb ↦ by
    simp [embeddedProbingVec_apply_of_notMem_range e x hb])]
  simp [embeddedProbingVec_apply_emb]

/-- Action of a matrix on a probing vector sums the columns indexed by `S`. -/
theorem mulVec_probingVec_apply [Semiring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (S : Finset (Fin n)) (i : Fin n) :
    (M *ᵥ probingVec S) i = ∑ j ∈ S, M i j := by
  simp only [mulVec, dotProduct, probingVec_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- Quadratic form of `M` on `probingVec S` equals the double sum `∑ i ∈ S, ∑ j ∈ S, M i j`. -/
theorem dotProduct_probingVec_mulVec [Semiring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (S : Finset (Fin n)) :
    dotProduct (probingVec S) (M *ᵥ probingVec S) = ∑ i ∈ S, ∑ j ∈ S, M i j := by
  simp only [dotProduct, mulVec_probingVec_apply, probingVec_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- Exact trace recovery by probing vectors: if `P` is a node partition of `Fin n` such that `M`
vanishes on off-diagonal pairs `(i, j)` within each block `P l`, then the sum of probing quadratic
forms equals `M.trace`. -/
theorem sum_probingVec_quadratic_eq_trace_of_disjoint [Semiring R] {m n : ℕ}
    {M : Matrix (Fin n) (Fin n) R} {P : Fin m → Finset (Fin n)} (hP : IsNodePartition P)
    (hoff : ∀ l : Fin m, ∀ i ∈ P l, ∀ j ∈ P l, i ≠ j → M i j = 0) :
    ∑ l : Fin m, dotProduct (probingVec (P l)) (M *ᵥ probingVec (P l)) = M.trace := by
  have hpart : ∀ l : Fin m,
      dotProduct (probingVec (P l)) (M *ᵥ probingVec (P l)) = ∑ i ∈ P l, M i i := fun l ↦ by
    rw [dotProduct_probingVec_mulVec]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_eq_single i
      (fun j hj hji ↦ hoff l i hi j hj hji.symm) (fun hni ↦ (hni hi).elim)
  simp only [hpart]
  rw [hP.sum_eq_sum_univ (fun i ↦ M i i)]
  rfl

/-- Exact polynomial trace recovery: for any distance-`d` graph partition `P` of `A` and any
polynomial `p` with `p.natDegree ≤ d`, the probing trace estimator recovers
`(Polynomial.aeval A p).trace` exactly. -/
theorem IsGraphDistancePartition.sum_probingVec_aeval_eq_trace [CommSemiring R] {m n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} {d : ℕ} {P : Fin m → Finset (Fin n)}
    (hP : A.IsGraphDistancePartition d P) {p : Polynomial R} (hp : p.natDegree ≤ d) :
    ∑ l : Fin m,
        dotProduct (probingVec (P l)) ((Polynomial.aeval A p) *ᵥ probingVec (P l)) =
      (Polynomial.aeval A p).trace :=
  sum_probingVec_quadratic_eq_trace_of_disjoint hP.isNodePartition fun _ _ hi _ hj hij ↦
    aeval_apply_eq_zero_of_natDegree_lt_geodesicDist
      (lt_of_le_of_lt (Nat.cast_le.mpr hp) (hP.lt_geodesicDist hi hj hij))

/-- Degree-submodule variant of `IsGraphDistancePartition.sum_probingVec_aeval_eq_trace`. -/
theorem IsGraphDistancePartition.sum_probingVec_aeval_eq_trace_of_mem_degreeLE [CommSemiring R]
    {m n : ℕ} {A : Matrix (Fin n) (Fin n) R} {d : ℕ} {P : Fin m → Finset (Fin n)}
    (hP : A.IsGraphDistancePartition d P) {p : Polynomial R}
    (hp : p ∈ Polynomial.degreeLE R d) :
    ∑ l : Fin m,
        dotProduct (probingVec (P l)) ((Polynomial.aeval A p) *ᵥ probingVec (P l)) =
      (Polynomial.aeval A p).trace :=
  hP.sum_probingVec_aeval_eq_trace
    (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hp))

/-- Sparse probing approximation $\widetilde{F}$ of `F` relative to the sparsity graph of `A`,
cutoff radius `k`, and node partition `P`. -/
noncomputable def probingMatrixApprox [Semiring R] {m n : ℕ}
    (A F : Matrix (Fin n) (Fin n) R) (k : ℕ) (P : Fin m → Finset (Fin n)) :
    Matrix (Fin n) (Fin n) R := by
  classical
  exact of fun i j ↦
    if A.geodesicDist i j ≤ (k : ℕ∞) then
      if h : ∃ l : Fin m, j ∈ P l then (F *ᵥ probingVec (P h.choose)) i else 0
    else 0

theorem probingMatrixApprox_def [Semiring R] {m n : ℕ}
    (A F : Matrix (Fin n) (Fin n) R) (k : ℕ) (P : Fin m → Finset (Fin n)) :
    probingMatrixApprox A F k P = of fun i j ↦
      @ite _ (A.geodesicDist i j ≤ (k : ℕ∞)) (Classical.dec _)
        (@dite _ (∃ l : Fin m, j ∈ P l) (Classical.dec _)
          (fun h ↦ (F *ᵥ probingVec (P h.choose)) i) (fun _ ↦ 0)) 0 := by
  ext i j
  by_cases hd : A.geodesicDist i j ≤ (k : ℕ∞) <;>
    by_cases hex : ∃ l : Fin m, j ∈ P l <;>
    simp [probingMatrixApprox, hd, hex]

/-- Evaluation of `probingMatrixApprox` within cutoff distance `k` for a node partition `P` with
`j ∈ P l`. -/
theorem probingMatrixApprox_apply_of_mem [Semiring R] {m n : ℕ}
    {A F : Matrix (Fin n) (Fin n) R} {k : ℕ} {P : Fin m → Finset (Fin n)}
    (hP : IsNodePartition P) {i j : Fin n} {l : Fin m}
    (hj : j ∈ P l) (hd : A.geodesicDist i j ≤ (k : ℕ∞)) :
    probingMatrixApprox A F k P i j = (F *ᵥ probingVec (P l)) i := by
  classical
  have hex : ∃ l' : Fin m, j ∈ P l' := ⟨l, hj⟩
  have hchoose : hex.choose = l := (hP.exists_unique_mem j).unique hex.choose_spec hj
  simp [probingMatrixApprox, hd, hex, hchoose]

/-- Entries beyond cutoff distance `k` vanish in `probingMatrixApprox`. -/
theorem probingMatrixApprox_apply_of_gt [Semiring R] {m n : ℕ}
    {A F : Matrix (Fin n) (Fin n) R} {k : ℕ} {P : Fin m → Finset (Fin n)}
    {i j : Fin n} (hd : (k : ℕ∞) < A.geodesicDist i j) :
    probingMatrixApprox A F k P i j = 0 := by
  classical
  simp [probingMatrixApprox, not_le.mpr hd]

/-- Exact pointwise recovery of `Polynomial.aeval A p` (`p.natDegree ≤ k`) by `probingMatrixApprox`
when `j ∈ P l`, `A.geodesicDist i j ≤ k`, and every other `j' ∈ P l` satisfies
`k < A.geodesicDist i j'`. -/
theorem probingMatrixApprox_aeval_apply_of_mem [CommSemiring R] {m n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} {k : ℕ} {P : Fin m → Finset (Fin n)}
    (hP : IsNodePartition P) {p : Polynomial R} (hp : p.natDegree ≤ k)
    {i j : Fin n} {l : Fin m} (hj : j ∈ P l) (hd : A.geodesicDist i j ≤ (k : ℕ∞))
    (hsep : ∀ j' ∈ P l, j' ≠ j → (k : ℕ∞) < A.geodesicDist i j') :
    probingMatrixApprox A (Polynomial.aeval A p) k P i j = Polynomial.aeval A p i j := by
  rw [probingMatrixApprox_apply_of_mem hP hj hd, mulVec_probingVec_apply]
  refine Finset.sum_eq_single j (fun j' hj' hne ↦ ?_) (fun hnot ↦ (hnot hj).elim)
  exact aeval_apply_eq_zero_of_natDegree_lt_geodesicDist
    (lt_of_le_of_lt (Nat.cast_le.mpr hp) (hsep j' hj' hne))

/-- Global exact recovery of `Polynomial.aeval A p` (`p.natDegree ≤ k`) by `probingMatrixApprox`
for a distance-`2k` graph partition of a matrix with symmetric sparsity pattern. -/
theorem IsGraphDistancePartition.probingMatrixApprox_aeval_eq [CommSemiring R] {m n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} {k : ℕ} {P : Fin m → Finset (Fin n)}
    (hSymm : ∀ u v : Fin n, A u v ≠ 0 ↔ A v u ≠ 0)
    (hP : A.IsGraphDistancePartition (2 * k) P) {p : Polynomial R} (hp : p.natDegree ≤ k) :
    probingMatrixApprox A (Polynomial.aeval A p) k P = Polynomial.aeval A p := by
  ext i j
  by_cases hd : A.geodesicDist i j ≤ (k : ℕ∞)
  · rcases (hP.isNodePartition.exists_unique_mem j).exists with ⟨l, hj⟩
    refine probingMatrixApprox_aeval_apply_of_mem hP.isNodePartition hp hj hd ?_
    intro j' hj' hne
    have h2k : ((2 * k : ℕ) : ℕ∞) < A.geodesicDist j j' := hP.lt_geodesicDist hj hj' hne.symm
    have htri : A.geodesicDist j j' ≤ A.geodesicDist j i + A.geodesicDist i j' :=
      geodesicDist_triangle A j i j'
    rw [Matrix.geodesicDist_symm hSymm j i] at htri
    have hsum : ((2 * k : ℕ) : ℕ∞) < (k : ℕ∞) + A.geodesicDist i j' :=
      lt_of_lt_of_le h2k (htri.trans (add_le_add hd le_rfl))
    cases hdist : A.geodesicDist i j' with
    | top => simp
    | coe d =>
      rw [hdist] at hsum
      have hnat : 2 * k < k + d :=
        Nat.cast_lt.mp (by simpa [Nat.cast_add] using hsum :
          ((2 * k : ℕ) : ℕ∞) < ((k + d : ℕ) : ℕ∞))
      exact Nat.cast_lt.mpr (by omega)
  · have hgt : (k : ℕ∞) < A.geodesicDist i j := not_le.mp hd
    rw [probingMatrixApprox_apply_of_gt hgt,
      aeval_apply_eq_zero_of_natDegree_lt_geodesicDist (lt_of_le_of_lt (Nat.cast_le.mpr hp) hgt)]

end Probing

/-! ### Non-vacuity, separation, and sharpness witnesses -/

section Witnesses

/-- Concrete `Fin 3` directed path witness: for the upper shift `0 → 1 → 2`, we have
`geodesicDist 0 2 = 2` and `geodesicDist 2 0 = ⊤`. -/
theorem geodesicDist_path_fin_three :
    ∃ A : Matrix (Fin 3) (Fin 3) ℤ, A.geodesicDist 0 2 = 2 ∧ A.geodesicDist 2 0 = ⊤ := by
  let A : Matrix (Fin 3) (Fin 3) ℤ := of fun i j ↦ if i.val + 1 = j.val then 1 else 0
  refine ⟨A, le_antisymm ?_ (le_iInf₂ fun d hd ↦ ?_), eq_top_iff.mpr (le_iInf₂ fun d hd ↦ ?_)⟩
  · have hwalk : A.HasDirectedWalkOfLength 2 0 2 :=
      ⟨1, hasDirectedWalkOfLength_one_iff.mpr (by simp [A]), by simp [A]⟩
    exact geodesicDist_le_of_hasDirectedWalkOfLength hwalk
  · match d with
    | 0 => exact ((show (0 : Fin 3) ≠ 2 by decide) hd).elim
    | 1 =>
      have h02 : A 0 2 ≠ 0 := hasDirectedWalkOfLength_one_iff.mp hd
      simp [A] at h02
    | d + 2 => exact Nat.cast_le.mpr (show 2 ≤ d + 2 by omega)
  · exfalso
    have hmono : ∀ k (i j : Fin 3), A.HasDirectedWalkOfLength k i j → i.val + k = j.val := by
      intro k
      induction k with
      | zero => intro i j h; have hij : i = j := h; subst hij; simp
      | succ k ih =>
        intro i j ⟨w, hw, hwj⟩
        have hstep : w.val + 1 = j.val := by_contra fun hne ↦ hwj (by simp [A, hne])
        have := ih i w hw
        omega
    have := hmono d 2 0 hd
    omega

/-- Positive witness for `Matrix.IsNodePartition` on `Fin 3`. -/
theorem exists_isNodePartition_fin_three :
    ∃ P : Fin 2 → Finset (Fin 3), IsNodePartition P := by
  let P : Fin 2 → Finset (Fin 3) := fun l ↦ if l = 0 then {0, 2} else {1}
  refine ⟨P, fun l ↦ by fin_cases l <;> simp [P],
    fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp [P] at hab ⊢,
    by ext i; fin_cases i <;> simp [P]⟩

/-- Negative witness for `Matrix.IsNodePartition` on `Fin 3`: overlapping blocks fail pairwise
disjointness. -/
theorem exists_not_isNodePartition_fin_three :
    ∃ P : Fin 2 → Finset (Fin 3), ¬ IsNodePartition P := by
  let P : Fin 2 → Finset (Fin 3) := fun _ ↦ Finset.univ
  refine ⟨P, fun hP ↦ ?_⟩
  have hdisj : Disjoint (P 0) (P 1) := hP.pairwise_disjoint (show (0 : Fin 2) ≠ 1 by decide)
  exact Finset.disjoint_left.mp hdisj (Finset.mem_univ (0 : Fin 3)) (Finset.mem_univ 0)

/-- Positive witness for `Matrix.IsGraphDistancePartition` on `Fin 3`: in the undirected path
`0 — 1 — 2`, `{0, 2}, {1}` is a distance-1 partition. -/
theorem exists_isGraphDistancePartition_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℤ) (P : Fin 2 → Finset (Fin 3)),
      A.IsGraphDistancePartition 1 P := by
  let A : Matrix (Fin 3) (Fin 3) ℤ :=
    of fun i j ↦ if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0
  let P : Fin 2 → Finset (Fin 3) := fun l ↦ if l = 0 then {0, 2} else {1}
  refine ⟨A, P, ⟨fun l ↦ by fin_cases l <;> simp [P],
    fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp [P] at hab ⊢,
    by ext i; fin_cases i <;> simp [P]⟩, fun l i hi j hj hij ↦ ?_⟩
  rw [lt_geodesicDist_iff]
  intro k hk hwalk
  fin_cases l
  · have hi' : i = 0 ∨ i = 2 := by simpa [P] using hi
    have hj' : j = 0 ∨ j = 2 := by simpa [P] using hj
    match k with
    | 0 => exact hij hwalk
    | 1 =>
      have hne : A i j ≠ 0 := hasDirectedWalkOfLength_one_iff.mp hwalk
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
      · exact hij rfl
      · simp [A] at hne
      · simp [A] at hne
      · exact hij rfl
    | k + 2 => omega
  · have hi' : i = 1 := by simpa [P] using hi
    have hj' : j = 1 := by simpa [P] using hj
    exact hij (hi'.trans hj'.symm)

/-- Negative witness for `Matrix.IsGraphDistancePartition` on `Fin 3`: grouping adjacent vertices
`0` and `1` violates distance-1 separation. -/
theorem exists_not_isGraphDistancePartition_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℤ) (P : Fin 2 → Finset (Fin 3)),
      IsNodePartition P ∧ ¬ A.IsGraphDistancePartition 1 P := by
  let A : Matrix (Fin 3) (Fin 3) ℤ := of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let P : Fin 2 → Finset (Fin 3) := fun l ↦ if l = 0 then {0, 1} else {2}
  refine ⟨A, P, ⟨fun l ↦ by fin_cases l <;> simp [P],
    fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp [P] at hab ⊢,
    by ext i; fin_cases i <;> simp [P]⟩, fun hP ↦ ?_⟩
  have hgt : (1 : ℕ∞) < A.geodesicDist 0 1 :=
    hP.lt_geodesicDist (l := 0) (by simp [P]) (by simp [P]) (by decide)
  exact not_lt_of_ge (geodesicDist_le_one_of_ne_zero (by simp [A])) hgt

/-- Sharpness witness for `probingMatrixApprox_aeval_eq`: for the directed out-star
`0 → 1, 0 → 2`, `{{0}, {1, 2}}` is a directed distance-2 partition, yet degree-1 probing fails to
recover `A` because symmetry of the sparsity pattern is dropped. -/
theorem exists_directed_probingMatrixApprox_ne_of_not_symm :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℤ) (P : Fin 2 → Finset (Fin 3)),
      A.IsGraphDistancePartition 2 P ∧
        probingMatrixApprox A (Polynomial.aeval A (Polynomial.X : Polynomial ℤ)) 1 P ≠
          Polynomial.aeval A (Polynomial.X : Polynomial ℤ) := by
  let A : Matrix (Fin 3) (Fin 3) ℤ := of fun i j ↦ if i = 0 ∧ (j = 1 ∨ j = 2) then 1 else 0
  let P : Fin 2 → Finset (Fin 3) := fun l ↦ if l = 0 then {0} else {1, 2}
  have hnode : IsNodePartition P := ⟨fun l ↦ by fin_cases l <;> simp [P],
    fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp [P] at hab ⊢,
    by ext i; fin_cases i <;> simp [P]⟩
  have hdist : A.IsGraphDistancePartition 2 P := by
    refine ⟨hnode, fun l i hi j hj hij ↦ ?_⟩
    rw [lt_geodesicDist_iff]
    intro k _ hwalk
    fin_cases l
    · have hi' : i = 0 := by simpa [P] using hi
      have hj' : j = 0 := by simpa [P] using hj
      exact hij (hi'.trans hj'.symm)
    · have hi' : i = 1 ∨ i = 2 := by simpa [P] using hi
      have hi0 : i ≠ 0 := by rcases hi' with rfl | rfl <;> decide
      have hstart : ∀ d u, A.HasDirectedWalkOfLength d i u → u = i := by
        intro d
        induction d with
        | zero => intro u hu; exact Eq.symm hu
        | succ d ih =>
          intro u ⟨w, hw, hwu⟩
          have hwi := ih w hw
          subst hwi
          exact (hwu (by simp [A, hi0])).elim
      exact hij (hstart k j hwalk).symm
  refine ⟨A, P, hdist, fun heq ↦ ?_⟩
  have h01 := congrFun (congrFun heq 0) 1
  have hd01 : A.geodesicDist 0 1 ≤ (1 : ℕ∞) := geodesicDist_le_one_of_ne_zero (by simp [A])
  rw [probingMatrixApprox_apply_of_mem hnode (l := 1) (by simp [P]) hd01,
    mulVec_probingVec_apply, Polynomial.aeval_X] at h01
  have hP1 : P 1 = {1, 2} := by simp [P]
  rw [hP1, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] at h01
  have hA1 : A 0 1 = 1 := by simp [A]
  have hA2 : A 0 2 = 1 := by simp [A]
  rw [hA1, hA2] at h01
  norm_num at h01

end Witnesses

end Matrix
