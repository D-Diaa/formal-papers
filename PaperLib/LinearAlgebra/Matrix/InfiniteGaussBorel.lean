module

public import PaperLib.LinearAlgebra.Matrix.FiniteGaussBorel
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Semi-Infinite Nonsymmetric Gauss–Borel Factorization and Truncated Inverses

Support-finite rectangular matrix multiplication (`Matrix.supportMul`), row- and column-support
finiteness (`Matrix.HasFiniteRows`, `Matrix.HasFiniteCols`), three associativity regimes with a
sharpness counterexample over `ℤ`, coherent semi-infinite unitriangular inversion along leading
principal truncations (`Matrix.semiInfTrunc`, `Matrix.semiInfUnitLowerInv`,
`Matrix.semiInfUnitUpperInv`), projective-limit existence and uniqueness of nonsymmetric
semi-infinite Gauss–Borel factorizations (`Matrix.IsSemiInfGaussBorel`), the Aitken–Berg–Collar
padded truncated inverse identity, and explicit tridiagonal and permutation witnesses over `ℚ`.

## Main declarations

* `Matrix.HasFiniteRows`, `Matrix.HasFiniteCols`, `Matrix.supportMul`,
  `Matrix.supportMul_assoc_of_hasFiniteRows_hasFiniteCols`,
  `Matrix.supportMul_assoc_of_hasFiniteRows_left`, `Matrix.supportMul_assoc_of_hasFiniteCols_right`,
  `Matrix.exists_hasFiniteRows_hasFiniteCols_supportMul_not_assoc_int`.
* `Matrix.semiInfTrunc`, `Matrix.semiInfUnitLowerInv`, `Matrix.semiInfUnitUpperInv`,
  `Matrix.IsUnitLowerTriangular.semiInfTrunc_semiInfUnitLowerInv`,
  `Matrix.IsUnitLowerTriangular.supportMul_semiInfUnitLowerInv`,
  `Matrix.IsUnitLowerTriangular.semiInfUnitLowerInv_supportMul`,
  `Matrix.IsUpperUnitriangular.supportMul_semiInfUnitUpperInv`,
  `Matrix.IsUpperUnitriangular.semiInfUnitUpperInv_supportMul`.
* `Matrix.IsSemiInfGaussBorel`, `Matrix.isSemiInfGaussBorel_iff_biorthogonal`,
  `Matrix.IsSemiInfGaussBorel.semiInfTrunc`, `Matrix.IsSemiInfGaussBorel.unique`,
  `Matrix.exists_isSemiInfGaussBorel_iff_forall_isUnit_det_semiInfTrunc`,
  `Matrix.existsUnique_isSemiInfGaussBorel_iff_forall_isUnit_det_semiInfTrunc`,
  `Matrix.semiInfCoordProj`, `Matrix.semiInfZeroPad`, `Matrix.semiInfColTrunc`,
  `Matrix.semiInfRowTrunc`, `Matrix.supportMul_semiInfZeroPad_supportMul`,
  `Matrix.IsSemiInfGaussBorel.abc_truncated_inv`,
  `Matrix.exists_nonsymm_tridiagonal_isSemiInfGaussBorel_rat`,
  `Matrix.supportMul_self_and_not_exists_isSemiInfGaussBorel_swap_one_two_rat`.
-/

public section

namespace Matrix

/-! ### 1. Row/column support finiteness and support-finite rectangular matrix product -/

section SupportFiniteProduct

variable {α β γ R S : Type*}

/-- A rectangular matrix `A : Matrix α β R` *has finite rows* if each row has finite support. -/
@[expose] def HasFiniteRows [Zero R] (A : Matrix α β R) : Prop := ∀ i, {k : β | A i k ≠ 0}.Finite
/-- Definitional unfolding of `Matrix.HasFiniteRows`. -/
theorem hasFiniteRows_def [Zero R] (A : Matrix α β R) :
    A.HasFiniteRows = ∀ i, {k : β | A i k ≠ 0}.Finite := rfl
/-- Logical equivalence unfolding `Matrix.HasFiniteRows`. -/
@[grind =] theorem hasFiniteRows_iff [Zero R] (A : Matrix α β R) :
    A.HasFiniteRows ↔ ∀ i, {k : β | A i k ≠ 0}.Finite := Iff.rfl
/-- A matrix `A : Matrix α β R` *has finite columns* if each column has finite support. -/
@[expose] def HasFiniteCols [Zero R] (A : Matrix α β R) : Prop := ∀ j, {i : α | A i j ≠ 0}.Finite
/-- Definitional unfolding of `Matrix.HasFiniteCols`. -/
theorem hasFiniteCols_def [Zero R] (A : Matrix α β R) :
    A.HasFiniteCols = ∀ j, {i : α | A i j ≠ 0}.Finite := rfl
/-- Logical equivalence unfolding `Matrix.HasFiniteCols`. -/
@[grind =] theorem hasFiniteCols_iff [Zero R] (A : Matrix α β R) :
    A.HasFiniteCols ↔ ∀ j, {i : α | A i j ≠ 0}.Finite := Iff.rfl
/-- Every matrix with finitely many columns has finite rows. -/
theorem hasFiniteRows_of_finite [Zero R] [Finite β] (A : Matrix α β R) : A.HasFiniteRows :=
  fun _ ↦ Set.toFinite _
/-- Every matrix with finitely many rows has finite columns. -/
theorem hasFiniteCols_of_finite [Zero R] [Finite α] (A : Matrix α β R) : A.HasFiniteCols :=
  fun _ ↦ Set.toFinite _
/-- Transposition swaps row-finiteness with column-finiteness. -/
@[simp, grind =] theorem hasFiniteRows_transpose_iff_hasFiniteCols [Zero R] (A : Matrix α β R) :
    Aᵀ.HasFiniteRows ↔ A.HasFiniteCols := Iff.rfl
/-- Transposition swaps column-finiteness with row-finiteness. -/
@[simp, grind =] theorem hasFiniteCols_transpose_iff_hasFiniteRows [Zero R] (A : Matrix α β R) :
    Aᵀ.HasFiniteCols ↔ A.HasFiniteRows := Iff.rfl
/-- The transpose of a row-finite matrix is column-finite. -/
theorem HasFiniteRows.transpose [Zero R] {A : Matrix α β R} (h : A.HasFiniteRows) :
    Aᵀ.HasFiniteCols := h
/-- The transpose of a column-finite matrix is row-finite. -/
theorem HasFiniteCols.transpose [Zero R] {A : Matrix α β R} (h : A.HasFiniteCols) :
    Aᵀ.HasFiniteRows := h
/-- The zero matrix has finite rows. -/
@[simp] theorem hasFiniteRows_zero [Zero R] : (0 : Matrix α β R).HasFiniteRows :=
  fun _ ↦ by simp
/-- The zero matrix has finite columns. -/
@[simp] theorem hasFiniteCols_zero [Zero R] : (0 : Matrix α β R).HasFiniteCols :=
  fun _ ↦ by simp
/-- Every diagonal matrix has finite rows. -/
@[simp] theorem hasFiniteRows_diagonal [DecidableEq α] [Zero R] (d : α → R) :
    (diagonal d).HasFiniteRows := fun i ↦ (Set.finite_singleton i).subset fun _ hk ↦ by
  by_contra h; exact hk (diagonal_apply_ne _ (Ne.symm h))
/-- Every diagonal matrix has finite columns. -/
@[simp] theorem hasFiniteCols_diagonal [DecidableEq α] [Zero R] (d : α → R) :
    (diagonal d).HasFiniteCols := fun j ↦ (Set.finite_singleton j).subset fun _ hi ↦ by
  by_contra h; exact hi (diagonal_apply_ne _ h)
/-- The identity matrix has finite rows. -/
@[simp] theorem hasFiniteRows_one [DecidableEq α] [Zero R] [One R] :
    (1 : Matrix α α R).HasFiniteRows := by rw [← diagonal_one]; exact hasFiniteRows_diagonal _
/-- The identity matrix has finite columns. -/
@[simp] theorem hasFiniteCols_one [DecidableEq α] [Zero R] [One R] :
    (1 : Matrix α α R).HasFiniteCols := by rw [← diagonal_one]; exact hasFiniteCols_diagonal _
/-- Row-finite matrices are closed under addition. -/
theorem HasFiniteRows.add [AddZeroClass R] {A₁ A₂ : Matrix α β R}
    (h₁ : A₁.HasFiniteRows) (h₂ : A₂.HasFiniteRows) : (A₁ + A₂).HasFiniteRows := fun i ↦
  ((h₁ i).union (h₂ i)).subset fun _ hk ↦ by
    by_contra hm
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq] at hm
    push Not at hm; exact hk (by simp [hm.1, hm.2])
/-- Column-finite matrices are closed under addition. -/
theorem HasFiniteCols.add [AddZeroClass R] {A₁ A₂ : Matrix α β R}
    (h₁ : A₁.HasFiniteCols) (h₂ : A₂.HasFiniteCols) : (A₁ + A₂).HasFiniteCols :=
  (h₁.transpose.add h₂.transpose).transpose
/-- Row-finite matrices are closed under negation. -/
theorem HasFiniteRows.neg [NegZeroClass R] {A : Matrix α β R} (h : A.HasFiniteRows) :
    (-A).HasFiniteRows := fun i ↦ (h i).subset fun _ hk h0 ↦ hk (by simp [h0])
/-- Column-finite matrices are closed under negation. -/
theorem HasFiniteCols.neg [NegZeroClass R] {A : Matrix α β R} (h : A.HasFiniteCols) :
    (-A).HasFiniteCols := h.transpose.neg.transpose
/-- Row-finite matrices are closed under subtraction. -/
theorem HasFiniteRows.sub [SubNegZeroMonoid R] {A₁ A₂ : Matrix α β R}
    (h₁ : A₁.HasFiniteRows) (h₂ : A₂.HasFiniteRows) : (A₁ - A₂).HasFiniteRows := fun i ↦
  ((h₁ i).union (h₂ i)).subset fun _ hk ↦ by
    by_contra hm
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq] at hm
    push Not at hm; exact hk (by simp [hm.1, hm.2])
/-- Column-finite matrices are closed under subtraction. -/
theorem HasFiniteCols.sub [SubNegZeroMonoid R] {A₁ A₂ : Matrix α β R}
    (h₁ : A₁.HasFiniteCols) (h₂ : A₂.HasFiniteCols) : (A₁ - A₂).HasFiniteCols :=
  (h₁.transpose.sub h₂.transpose).transpose
/-- Row-finite matrices are closed under zero-preserving scalar multiplication. -/
theorem HasFiniteRows.smul [Zero R] [SMulZeroClass S R] {A : Matrix α β R}
    (h : A.HasFiniteRows) (c : S) : (c • A).HasFiniteRows := fun i ↦
  (h i).subset fun _ hk h0 ↦ hk (by simp [h0])
/-- Column-finite matrices are closed under zero-preserving scalar multiplication. -/
theorem HasFiniteCols.smul [Zero R] [SMulZeroClass S R] {A : Matrix α β R}
    (h : A.HasFiniteCols) (c : S) : (c • A).HasFiniteCols := (h.transpose.smul c).transpose
/-- Applying a zero-preserving map entrywise preserves row-finiteness. -/
theorem HasFiniteRows.map [Zero R] [Zero S] {A : Matrix α β R}
    (h : A.HasFiniteRows) {f : R → S} (hf : f 0 = 0) : (A.map f).HasFiniteRows := fun i ↦
  (h i).subset fun _ hk h0 ↦ hk (by simp [h0, hf])
/-- Applying a zero-preserving map entrywise preserves column-finiteness. -/
theorem HasFiniteCols.map [Zero R] [Zero S] {A : Matrix α β R}
    (h : A.HasFiniteCols) {f : R → S} (hf : f 0 = 0) : (A.map f).HasFiniteCols :=
  (h.transpose.map hf).transpose
/-- The *support-finite matrix product* of `A : Matrix α β R` and `B : Matrix β γ R`. -/
noncomputable def supportMul [AddCommMonoid R] [Mul R]
    (A : Matrix α β R) (B : Matrix β γ R) : Matrix α γ R :=
  Matrix.of fun i j ↦ ∑ᶠ k : β, A i k * B k j
/-- Definitional unfolding of `Matrix.supportMul`. -/
theorem supportMul_def [AddCommMonoid R] [Mul R] (A : Matrix α β R) (B : Matrix β γ R) :
    A.supportMul B = Matrix.of fun i j ↦ ∑ᶠ k : β, A i k * B k j := by rfl
/-- Entrywise formula for `Matrix.supportMul`. -/
@[simp, grind =] theorem supportMul_apply [AddCommMonoid R] [Mul R]
    (A : Matrix α β R) (B : Matrix β γ R) (i : α) (j : γ) :
    (A.supportMul B) i j = ∑ᶠ k : β, A i k * B k j := by rfl
/-- Over a `Fintype` middle index set, `Matrix.supportMul` agrees with `A * B`. -/
theorem supportMul_eq_mul [Fintype β] [AddCommMonoid R] [Mul R]
    (A : Matrix α β R) (B : Matrix β γ R) : A.supportMul B = A * B := by
  ext i j; rw [supportMul_apply, finsum_eq_sum_of_fintype, Matrix.mul_apply]
/-- Left zero annihilation for `Matrix.supportMul`. -/
@[simp] theorem zero_supportMul [NonUnitalNonAssocSemiring R] (B : Matrix β γ R) :
    (0 : Matrix α β R).supportMul B = 0 := by ext i j; simp
/-- Right zero annihilation for `Matrix.supportMul`. -/
@[simp] theorem supportMul_zero [NonUnitalNonAssocSemiring R] (A : Matrix α β R) :
    A.supportMul (0 : Matrix β γ R) = 0 := by ext i j; simp
/-- Left multiplication by a diagonal matrix under `Matrix.supportMul` scales each row. -/
theorem diagonal_supportMul_apply [DecidableEq α] [NonUnitalNonAssocSemiring R]
    (d : α → R) (B : Matrix α γ R) (i : α) (j : γ) :
    ((diagonal d).supportMul B) i j = d i * B i j := by
  rw [supportMul_apply, finsum_eq_single _ i fun _ hki ↦ by
    rw [diagonal_apply_ne _ (Ne.symm hki), zero_mul], diagonal_apply_eq]
/-- Right multiplication by a diagonal matrix under `Matrix.supportMul` scales each column. -/
theorem supportMul_diagonal_apply [DecidableEq β] [NonUnitalNonAssocSemiring R]
    (A : Matrix α β R) (d : β → R) (i : α) (j : β) :
    (A.supportMul (diagonal d)) i j = A i j * d j := by
  rw [supportMul_apply, finsum_eq_single _ j fun _ hkj ↦ by
    rw [diagonal_apply_ne _ hkj, mul_zero], diagonal_apply_eq]
/-- Multiplying two diagonal matrices under `Matrix.supportMul` multiplies their diagonals. -/
@[simp] theorem diagonal_supportMul_diagonal [DecidableEq α] [NonUnitalNonAssocSemiring R]
    (d₁ d₂ : α → R) :
    (diagonal d₁).supportMul (diagonal d₂) = diagonal fun i ↦ d₁ i * d₂ i := by
  ext i j; rw [supportMul_diagonal_apply]; by_cases hij : i = j <;> simp [hij]
/-- Left identity law `1.supportMul B = B`. -/
@[simp] theorem one_supportMul [DecidableEq α] [NonAssocSemiring R] (B : Matrix α γ R) :
    (1 : Matrix α α R).supportMul B = B := by
  ext i j; rw [← diagonal_one, diagonal_supportMul_apply, one_mul]
/-- Right identity law `A.supportMul 1 = A`. -/
@[simp] theorem supportMul_one [DecidableEq β] [NonAssocSemiring R] (A : Matrix α β R) :
    A.supportMul (1 : Matrix β β R) = A := by
  ext i j; rw [← diagonal_one, supportMul_diagonal_apply, mul_one]
/-- Finite-sum reduction of `(A.supportMul B) i j` when row `i` of `A` is supported in `F`. -/
theorem supportMul_apply_eq_sum_of_rowSupport_subset [NonUnitalNonAssocSemiring R]
    {A : Matrix α β R} {B : Matrix β γ R} {i : α} {j : γ} {F : Finset β}
    (hF : {k : β | A i k ≠ 0} ⊆ (F : Set β)) : (A.supportMul B) i j = ∑ k ∈ F, A i k * B k j :=
  finsum_eq_sum_of_support_subset _ fun _ hk ↦
    hF (left_ne_zero_of_mul (Function.mem_support.mp hk))
/-- Finite-sum reduction of `(A.supportMul B) i j` when column `j` of `B` is supported in `F`. -/
theorem supportMul_apply_eq_sum_of_colSupport_subset [NonUnitalNonAssocSemiring R]
    {A : Matrix α β R} {B : Matrix β γ R} {i : α} {j : γ} {F : Finset β}
    (hF : {k : β | B k j ≠ 0} ⊆ (F : Set β)) : (A.supportMul B) i j = ∑ k ∈ F, A i k * B k j :=
  finsum_eq_sum_of_support_subset _ fun _ hk ↦
    hF (right_ne_zero_of_mul (Function.mem_support.mp hk))
/-- Row-finite matrices are closed under `Matrix.supportMul`. -/
theorem HasFiniteRows.supportMul [NonUnitalNonAssocSemiring R]
    {A : Matrix α β R} {B : Matrix β γ R} (hA : A.HasFiniteRows) (hB : B.HasFiniteRows) :
    (A.supportMul B).HasFiniteRows := fun i ↦
  (Set.Finite.biUnion (hA i) fun k _ ↦ hB k).subset fun j hj ↦ by
    have hex : ∃ k, A i k * B k j ≠ 0 := by
      by_contra h0; push Not at h0; exact hj (finsum_eq_zero_of_forall_eq_zero h0)
    obtain ⟨k, hk⟩ := hex
    exact Set.mem_biUnion (left_ne_zero_of_mul hk) (right_ne_zero_of_mul hk)
/-- Column-finite matrices are closed under `Matrix.supportMul`. -/
theorem HasFiniteCols.supportMul [NonUnitalNonAssocSemiring R]
    {A : Matrix α β R} {B : Matrix β γ R} (hA : A.HasFiniteCols) (hB : B.HasFiniteCols) :
    (A.supportMul B).HasFiniteCols := fun j ↦
  (Set.Finite.biUnion (hB j) fun k _ ↦ hA k).subset fun i hi ↦ by
    have hex : ∃ k, A i k * B k j ≠ 0 := by
      by_contra h0; push Not at h0; exact hi (finsum_eq_zero_of_forall_eq_zero h0)
    obtain ⟨k, hk⟩ := hex
    exact Set.mem_biUnion (right_ne_zero_of_mul hk) (left_ne_zero_of_mul hk)
/-- Over a commutative semiring, transposition reverses `Matrix.supportMul`. -/
theorem supportMul_transpose [CommSemiring R] (A : Matrix α β R) (B : Matrix β γ R) :
    (A.supportMul B)ᵀ = Bᵀ.supportMul Aᵀ := by
  ext j i; simp only [transpose_apply, supportMul_apply, mul_comm]
/-- Entrywise non-unital ring homomorphisms preserve `A.supportMul B` when `A` has finite rows. -/
theorem map_supportMul_of_hasFiniteRows {F : Type*}
    [NonUnitalNonAssocSemiring R] [NonUnitalNonAssocSemiring S]
    [FunLike F R S] [NonUnitalRingHomClass F R S] (f : F)
    {A : Matrix α β R} {B : Matrix β γ R} (hA : A.HasFiniteRows) :
    (A.supportMul B).map f = (A.map f).supportMul (B.map f) := by
  ext i j
  have hsubA : {k : β | A i k ≠ 0} ⊆ ((hA i).toFinset : Set β) := by simp
  have hsubAf : {k : β | (A.map f) i k ≠ 0} ⊆ ((hA i).toFinset : Set β) := fun _ hk ↦
    (hA i).mem_toFinset.mpr fun h0 ↦ hk (by simp [h0])
  rw [Matrix.map_apply, supportMul_apply_eq_sum_of_rowSupport_subset hsubA,
    supportMul_apply_eq_sum_of_rowSupport_subset hsubAf, map_sum]; simp
/-- Entrywise non-unital ring homomorphisms preserve `A.supportMul B` for col-finite `B`. -/
theorem map_supportMul_of_hasFiniteCols {F : Type*}
    [NonUnitalNonAssocSemiring R] [NonUnitalNonAssocSemiring S]
    [FunLike F R S] [NonUnitalRingHomClass F R S] (f : F)
    {A : Matrix α β R} {B : Matrix β γ R} (hB : B.HasFiniteCols) :
    (A.supportMul B).map f = (A.map f).supportMul (B.map f) := by
  ext i j
  have hsubB : {k : β | B k j ≠ 0} ⊆ ((hB j).toFinset : Set β) := by simp
  have hsubBf : {k : β | (B.map f) k j ≠ 0} ⊆ ((hB j).toFinset : Set β) := fun _ hk ↦
    (hB j).mem_toFinset.mpr fun h0 ↦ hk (by simp [h0])
  rw [Matrix.map_apply, supportMul_apply_eq_sum_of_colSupport_subset hsubB,
    supportMul_apply_eq_sum_of_colSupport_subset hsubBf, map_sum]; simp

/-! #### Distributivity and scalar linearity -/
private lemma support_add_subset_union_toFinset {ι R : Type*} [AddZeroClass R] {f g : ι → R}
    (hf : {k | f k ≠ 0}.Finite) (hg : {k | g k ≠ 0}.Finite) :
    {k | f k + g k ≠ 0} ⊆ ((hf.union hg).toFinset : Set ι) := fun _ hk ↦ by
  rw [Set.Finite.coe_toFinset, Set.mem_union]
  by_contra hnot; push Not at hnot
  exact hk (by simp [Set.mem_ofPred_eq] at hnot; simp [hnot.1, hnot.2])

section Linearity

variable {α β γ S R : Type*}
private lemma supportMul_neg_left [NonUnitalNonAssocRing R] {A : Matrix α β R} {B : Matrix β γ R}
    (hA : A.HasFiniteRows) : (-A).supportMul B = -(A.supportMul B) := by
  ext i j
  have hsub : {k : β | A i k ≠ 0} ⊆ ((hA i).toFinset : Set β) := by simp
  have hsubN : {k : β | (-A) i k ≠ 0} ⊆ ((hA i).toFinset : Set β) := fun _ hk ↦
    (hA i).mem_toFinset.mpr (by simpa using hk)
  rw [Matrix.neg_apply, supportMul_apply_eq_sum_of_rowSupport_subset hsubN,
    supportMul_apply_eq_sum_of_rowSupport_subset hsub, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ neg_mul _ _
private lemma supportMul_neg_right [NonUnitalNonAssocRing R] {A : Matrix α β R} {B : Matrix β γ R}
    (hB : B.HasFiniteCols) : A.supportMul (-B) = -(A.supportMul B) := by
  ext i j
  have hsub : {k : β | B k j ≠ 0} ⊆ ((hB j).toFinset : Set β) := by simp
  have hsubN : {k : β | (-B) k j ≠ 0} ⊆ ((hB j).toFinset : Set β) := fun _ hk ↦
    (hB j).mem_toFinset.mpr (by simpa using hk)
  rw [Matrix.neg_apply, supportMul_apply_eq_sum_of_colSupport_subset hsubN,
    supportMul_apply_eq_sum_of_colSupport_subset hsub, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_neg _ _
/-- Right distributivity `(A₁ + A₂).supportMul B = A₁.supportMul B + A₂.supportMul B` (row-fin). -/
theorem add_supportMul_of_hasFiniteRows [NonUnitalNonAssocSemiring R]
    {A₁ A₂ : Matrix α β R} {B : Matrix β γ R} (h₁ : A₁.HasFiniteRows) (h₂ : A₂.HasFiniteRows) :
    (A₁ + A₂).supportMul B = A₁.supportMul B + A₂.supportMul B := by
  ext i j; let F := ((h₁ i).union (h₂ i)).toFinset
  have hsub₁ : {k : β | A₁ i k ≠ 0} ⊆ (F : Set β) := fun _ hk ↦ by simp [F, hk]
  have hsub₂ : {k : β | A₂ i k ≠ 0} ⊆ (F : Set β) := fun _ hk ↦ by simp [F, hk]
  rw [Matrix.add_apply, supportMul_apply_eq_sum_of_rowSupport_subset
      (support_add_subset_union_toFinset (h₁ i) (h₂ i)),
    supportMul_apply_eq_sum_of_rowSupport_subset hsub₁,
    supportMul_apply_eq_sum_of_rowSupport_subset hsub₂, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ add_mul _ _ _
/-- Right distributivity `(A₁ + A₂).supportMul B = A₁.supportMul B + A₂.supportMul B` (col-fin). -/
theorem add_supportMul_of_hasFiniteCols [NonUnitalNonAssocSemiring R]
    {A₁ A₂ : Matrix α β R} {B : Matrix β γ R} (hB : B.HasFiniteCols) :
    (A₁ + A₂).supportMul B = A₁.supportMul B + A₂.supportMul B := by
  ext i j; have hsub : {k : β | B k j ≠ 0} ⊆ ((hB j).toFinset : Set β) := by simp
  rw [Matrix.add_apply, supportMul_apply_eq_sum_of_colSupport_subset hsub,
    supportMul_apply_eq_sum_of_colSupport_subset hsub,
    supportMul_apply_eq_sum_of_colSupport_subset hsub, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ add_mul _ _ _
/-- Left distributivity `A.supportMul (B₁ + B₂) = A.supportMul B₁ + A.supportMul B₂` (row-fin). -/
theorem supportMul_add_of_hasFiniteRows [NonUnitalNonAssocSemiring R]
    {A : Matrix α β R} {B₁ B₂ : Matrix β γ R} (hA : A.HasFiniteRows) :
    A.supportMul (B₁ + B₂) = A.supportMul B₁ + A.supportMul B₂ := by
  ext i j; have hsub : {k : β | A i k ≠ 0} ⊆ ((hA i).toFinset : Set β) := by simp
  rw [Matrix.add_apply, supportMul_apply_eq_sum_of_rowSupport_subset hsub,
    supportMul_apply_eq_sum_of_rowSupport_subset hsub,
    supportMul_apply_eq_sum_of_rowSupport_subset hsub, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_add _ _ _
/-- Left distributivity `A.supportMul (B₁ + B₂) = A.supportMul B₁ + A.supportMul B₂` (col-fin). -/
theorem supportMul_add_of_hasFiniteCols [NonUnitalNonAssocSemiring R]
    {A : Matrix α β R} {B₁ B₂ : Matrix β γ R} (h₁ : B₁.HasFiniteCols) (h₂ : B₂.HasFiniteCols) :
    A.supportMul (B₁ + B₂) = A.supportMul B₁ + A.supportMul B₂ := by
  ext i j; let F := ((h₁ j).union (h₂ j)).toFinset
  have hsub₁ : {k : β | B₁ k j ≠ 0} ⊆ (F : Set β) := fun _ hk ↦ by simp [F, hk]
  have hsub₂ : {k : β | B₂ k j ≠ 0} ⊆ (F : Set β) := fun _ hk ↦ by simp [F, hk]
  rw [Matrix.add_apply, supportMul_apply_eq_sum_of_colSupport_subset
      (support_add_subset_union_toFinset (h₁ j) (h₂ j)),
    supportMul_apply_eq_sum_of_colSupport_subset hsub₁,
    supportMul_apply_eq_sum_of_colSupport_subset hsub₂, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_add _ _ _
/-- Right subtraction `(A₁ - A₂).supportMul B = A₁.supportMul B - A₂.supportMul B` (row-finite). -/
theorem sub_supportMul_of_hasFiniteRows [NonUnitalNonAssocRing R]
    {A₁ A₂ : Matrix α β R} {B : Matrix β γ R} (h₁ : A₁.HasFiniteRows) (h₂ : A₂.HasFiniteRows) :
    (A₁ - A₂).supportMul B = A₁.supportMul B - A₂.supportMul B := by
  rw [sub_eq_add_neg, add_supportMul_of_hasFiniteRows h₁ h₂.neg, supportMul_neg_left h₂,
    ← sub_eq_add_neg]
/-- Right subtraction `(A₁ - A₂).supportMul B = A₁.supportMul B - A₂.supportMul B` (col-finite). -/
theorem sub_supportMul_of_hasFiniteCols [NonUnitalNonAssocRing R]
    {A₁ A₂ : Matrix α β R} {B : Matrix β γ R} (hB : B.HasFiniteCols) :
    (A₁ - A₂).supportMul B = A₁.supportMul B - A₂.supportMul B := by
  ext i j; have hsub : {k : β | B k j ≠ 0} ⊆ ((hB j).toFinset : Set β) := by simp
  rw [Matrix.sub_apply, supportMul_apply_eq_sum_of_colSupport_subset hsub,
    supportMul_apply_eq_sum_of_colSupport_subset hsub,
    supportMul_apply_eq_sum_of_colSupport_subset hsub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ sub_mul _ _ _
/-- Left subtraction `A.supportMul (B₁ - B₂) = A.supportMul B₁ - A.supportMul B₂` (row-finite). -/
theorem supportMul_sub_of_hasFiniteRows [NonUnitalNonAssocRing R]
    {A : Matrix α β R} {B₁ B₂ : Matrix β γ R} (hA : A.HasFiniteRows) :
    A.supportMul (B₁ - B₂) = A.supportMul B₁ - A.supportMul B₂ := by
  ext i j; have hsub : {k : β | A i k ≠ 0} ⊆ ((hA i).toFinset : Set β) := by simp
  rw [Matrix.sub_apply, supportMul_apply_eq_sum_of_rowSupport_subset hsub,
    supportMul_apply_eq_sum_of_rowSupport_subset hsub,
    supportMul_apply_eq_sum_of_rowSupport_subset hsub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_sub _ _ _
/-- Left subtraction `A.supportMul (B₁ - B₂) = A.supportMul B₁ - A.supportMul B₂` (col-finite). -/
theorem supportMul_sub_of_hasFiniteCols [NonUnitalNonAssocRing R]
    {A : Matrix α β R} {B₁ B₂ : Matrix β γ R} (h₁ : B₁.HasFiniteCols) (h₂ : B₂.HasFiniteCols) :
    A.supportMul (B₁ - B₂) = A.supportMul B₁ - A.supportMul B₂ := by
  rw [sub_eq_add_neg, supportMul_add_of_hasFiniteCols h₁ h₂.neg, supportMul_neg_right h₂,
    ← sub_eq_add_neg]
/-- Left scalar linearity `(c • A).supportMul B = c • A.supportMul B` for row-finite `A`. -/
theorem smul_supportMul_of_hasFiniteRows [NonUnitalNonAssocSemiring R]
    [DistribSMul S R] [IsScalarTower S R R]
    (c : S) {A : Matrix α β R} {B : Matrix β γ R} (hA : A.HasFiniteRows) :
    (c • A).supportMul B = c • A.supportMul B := by
  ext i j; have hsub : {k : β | A i k ≠ 0} ⊆ ((hA i).toFinset : Set β) := by simp
  have hsubS : {k : β | (c • A) i k ≠ 0} ⊆ ((hA i).toFinset : Set β) := fun _ hk ↦
    (hA i).mem_toFinset.mpr fun h0 ↦ hk (by simp [h0])
  rw [Matrix.smul_apply, supportMul_apply_eq_sum_of_rowSupport_subset hsubS,
    supportMul_apply_eq_sum_of_rowSupport_subset hsub, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_mul_assoc c _ _
/-- Left scalar linearity `(c • A).supportMul B = c • A.supportMul B` for column-finite `B`. -/
theorem smul_supportMul_of_hasFiniteCols [NonUnitalNonAssocSemiring R]
    [DistribSMul S R] [IsScalarTower S R R]
    (c : S) {A : Matrix α β R} {B : Matrix β γ R} (hB : B.HasFiniteCols) :
    (c • A).supportMul B = c • A.supportMul B := by
  ext i j; have hsub : {k : β | B k j ≠ 0} ⊆ ((hB j).toFinset : Set β) := by simp
  rw [Matrix.smul_apply, supportMul_apply_eq_sum_of_colSupport_subset hsub,
    supportMul_apply_eq_sum_of_colSupport_subset hsub, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_mul_assoc c _ _
/-- Right scalar linearity `A.supportMul (c • B) = c • A.supportMul B` for row-finite `A`. -/
theorem supportMul_smul_of_hasFiniteRows [NonUnitalNonAssocSemiring R]
    [DistribSMul S R] [SMulCommClass S R R]
    (c : S) {A : Matrix α β R} {B : Matrix β γ R} (hA : A.HasFiniteRows) :
    A.supportMul (c • B) = c • A.supportMul B := by
  ext i j; have hsub : {k : β | A i k ≠ 0} ⊆ ((hA i).toFinset : Set β) := by simp
  rw [Matrix.smul_apply, supportMul_apply_eq_sum_of_rowSupport_subset hsub,
    supportMul_apply_eq_sum_of_rowSupport_subset hsub, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_smul_comm c _ _
/-- Right scalar linearity `A.supportMul (c • B) = c • A.supportMul B` for column-finite `B`. -/
theorem supportMul_smul_of_hasFiniteCols [NonUnitalNonAssocSemiring R]
    [DistribSMul S R] [SMulCommClass S R R]
    (c : S) {A : Matrix α β R} {B : Matrix β γ R} (hB : B.HasFiniteCols) :
    A.supportMul (c • B) = c • A.supportMul B := by
  ext i j; have hsub : {k : β | B k j ≠ 0} ⊆ ((hB j).toFinset : Set β) := by simp
  have hsubS : {k : β | (c • B) k j ≠ 0} ⊆ ((hB j).toFinset : Set β) := fun _ hk ↦
    (hB j).mem_toFinset.mpr fun h0 ↦ hk (by simp [h0])
  rw [Matrix.smul_apply, supportMul_apply_eq_sum_of_colSupport_subset hsubS,
    supportMul_apply_eq_sum_of_colSupport_subset hsub, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_smul_comm c _ _

end Linearity

/-! #### Three associativity regimes and sharpness over `ℤ` -/

section Associativity

variable {α β γ δ R : Type*}
private lemma supportMul_assoc_entry_of_finset [NonUnitalSemiring R]
    (A : Matrix α β R) (B : Matrix β γ R) (C : Matrix γ δ R)
    (i : α) (l : δ) (P : Finset β) (Q : Finset γ)
    (hL₁ : ∀ q, (A.supportMul B) i q * C q l ≠ 0 → q ∈ Q)
    (hL₂ : ∀ q ∈ Q, ∀ p, A i p * B p q ≠ 0 → p ∈ P)
    (hR₁ : ∀ p, A i p * (B.supportMul C) p l ≠ 0 → p ∈ P)
    (hR₂ : ∀ p ∈ P, ∀ q, B p q * C q l ≠ 0 → q ∈ Q) :
    ((A.supportMul B).supportMul C) i l = (A.supportMul (B.supportMul C)) i l := by
  have hLHS : ((A.supportMul B).supportMul C) i l = ∑ q ∈ Q, (∑ p ∈ P, A i p * B p q) * C q l := by
    rw [supportMul_apply, finsum_eq_sum_of_support_subset _ hL₁]
    exact Finset.sum_congr rfl fun q hq ↦ by
      rw [supportMul_apply, finsum_eq_sum_of_support_subset _ (hL₂ q hq)]
  have hRHS : (A.supportMul (B.supportMul C)) i l = ∑ p ∈ P, A i p * ∑ q ∈ Q, B p q * C q l := by
    rw [supportMul_apply, finsum_eq_sum_of_support_subset _ hR₁]
    exact Finset.sum_congr rfl fun p hp ↦ by
      rw [supportMul_apply, finsum_eq_sum_of_support_subset _ (hR₂ p hp)]
  rw [hLHS, hRHS]; simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
/-- **Outer-support associativity**:
`(A.supportMul B).supportMul C = A.supportMul (B.supportMul C)` whenever `A` has finite rows and `C`
has finite columns (with `B` completely unrestricted). -/
theorem supportMul_assoc_of_hasFiniteRows_hasFiniteCols [NonUnitalSemiring R]
    {A : Matrix α β R} {B : Matrix β γ R} {C : Matrix γ δ R}
    (hA : A.HasFiniteRows) (hC : C.HasFiniteCols) :
    (A.supportMul B).supportMul C = A.supportMul (B.supportMul C) := by
  ext i l; exact supportMul_assoc_entry_of_finset A B C i l (hA i).toFinset (hC l).toFinset
    (fun _ hq ↦ (hC l).mem_toFinset.mpr (right_ne_zero_of_mul hq))
    (fun _ _ _ hp ↦ (hA i).mem_toFinset.mpr (left_ne_zero_of_mul hp))
    (fun _ hp ↦ (hA i).mem_toFinset.mpr (left_ne_zero_of_mul hp))
    (fun _ _ _ hq ↦ (hC l).mem_toFinset.mpr (right_ne_zero_of_mul hq))
/-- **Left row-finite associativity**:
`(A.supportMul B).supportMul C = A.supportMul (B.supportMul C)` whenever `A` and `B` both have
finite rows (with `C` completely unrestricted). -/
theorem supportMul_assoc_of_hasFiniteRows_left [NonUnitalSemiring R]
    {A : Matrix α β R} {B : Matrix β γ R} {C : Matrix γ δ R}
    (hA : A.HasFiniteRows) (hB : B.HasFiniteRows) :
    (A.supportMul B).supportMul C = A.supportMul (B.supportMul C) := by
  ext i l
  have hQfin : (⋃ p ∈ {p : β | A i p ≠ 0}, {q : γ | B p q ≠ 0}).Finite :=
    Set.Finite.biUnion (hA i) fun p _ ↦ hB p
  refine supportMul_assoc_entry_of_finset A B C i l (hA i).toFinset hQfin.toFinset (fun q hq ↦ ?_)
    (fun _ _ _ hp ↦ (hA i).mem_toFinset.mpr (left_ne_zero_of_mul hp))
    (fun _ hp ↦ (hA i).mem_toFinset.mpr (left_ne_zero_of_mul hp))
    (fun _ hp _ hq ↦ hQfin.mem_toFinset.mpr
      (Set.mem_biUnion ((hA i).mem_toFinset.mp hp) (left_ne_zero_of_mul hq)))
  have hAB : (A.supportMul B) i q ≠ 0 := left_ne_zero_of_mul hq
  obtain ⟨p, hp⟩ : ∃ p, A i p * B p q ≠ 0 := by
    by_contra h0; push Not at h0; exact hAB (finsum_eq_zero_of_forall_eq_zero h0)
  exact hQfin.mem_toFinset.mpr
    (Set.mem_biUnion (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp))
/-- **Right column-finite associativity**:
`(A.supportMul B).supportMul C = A.supportMul (B.supportMul C)` whenever `B` and `C` both have
finite columns (with `A` completely unrestricted). -/
theorem supportMul_assoc_of_hasFiniteCols_right [NonUnitalSemiring R]
    {A : Matrix α β R} {B : Matrix β γ R} {C : Matrix γ δ R}
    (hB : B.HasFiniteCols) (hC : C.HasFiniteCols) :
    (A.supportMul B).supportMul C = A.supportMul (B.supportMul C) := by
  ext i l
  have hPfin : (⋃ q ∈ {q : γ | C q l ≠ 0}, {p : β | B p q ≠ 0}).Finite :=
    Set.Finite.biUnion (hC l) fun q _ ↦ hB q
  refine supportMul_assoc_entry_of_finset A B C i l hPfin.toFinset (hC l).toFinset
    (fun _ hq ↦ (hC l).mem_toFinset.mpr (right_ne_zero_of_mul hq))
    (fun _ hq _ hp ↦ hPfin.mem_toFinset.mpr
      (Set.mem_biUnion ((hC l).mem_toFinset.mp hq) (right_ne_zero_of_mul hp)))
    (fun p hp ↦ ?_) (fun _ _ _ hq ↦ (hC l).mem_toFinset.mpr (right_ne_zero_of_mul hq))
  have hBC : (B.supportMul C) p l ≠ 0 := right_ne_zero_of_mul hp
  obtain ⟨q, hq⟩ : ∃ q, B p q * C q l ≠ 0 := by
    by_contra h0; push Not at h0; exact hBC (finsum_eq_zero_of_forall_eq_zero h0)
  exact hPfin.mem_toFinset.mpr
    (Set.mem_biUnion (right_ne_zero_of_mul hq) (left_ne_zero_of_mul hq))

end Associativity

/-- **Sharpness of support-compatibility in `Matrix.supportMul` associativity**: there exist
semi-infinite integer matrices `A, B, C : Matrix ℕ ℕ ℤ` such that `B` has both finite rows and
finite columns and every pairwise summand support in `A.supportMul B` and `B.supportMul C` is
finite, yet `((A.supportMul B).supportMul C) 0 0 = 1` whereas
`(A.supportMul (B.supportMul C)) 0 0 = 0`. -/
theorem exists_hasFiniteRows_hasFiniteCols_supportMul_not_assoc_int : ∃ A B C : Matrix ℕ ℕ ℤ,
      B.HasFiniteRows ∧ B.HasFiniteCols ∧
      (∀ i j, {k | A i k * B k j ≠ 0}.Finite) ∧
      (∀ i j, {k | B i k * C k j ≠ 0}.Finite) ∧
      ((A.supportMul B).supportMul C) 0 0 = 1 ∧
      (A.supportMul (B.supportMul C)) 0 0 = 0 ∧
      (A.supportMul B).supportMul C ≠ A.supportMul (B.supportMul C) := by
  let A : Matrix ℕ ℕ ℤ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let B : Matrix ℕ ℕ ℤ := Matrix.of fun p q ↦
    (if p = q then (1 : ℤ) else 0) - (if p + 1 = q then 1 else 0)
  let C : Matrix ℕ ℕ ℤ := Aᵀ
  have hBrow : B.HasFiniteRows := fun p ↦ ((Set.finite_singleton p).insert (p + 1)).subset
    fun _ hq ↦ by simp only [B, of_apply, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hq ⊢; omega
  have hBcol : B.HasFiniteCols := fun q ↦ ((Set.finite_singleton q).insert (q - 1)).subset
    fun _ hp ↦ by simp only [B, of_apply, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp ⊢; omega
  have hAB0 : ∀ q, (A.supportMul B) 0 q = if q = 0 then 1 else 0 := fun q ↦ by
    rcases q with _ | m
    · rw [supportMul_apply, finsum_eq_single _ 0 fun _ hk ↦ by simp [A, B, hk]]; simp [A, B]
    · have hsub : {k : ℕ | B k (m + 1) ≠ 0} ⊆ ({m, m + 1} : Finset ℕ) := fun _ hk ↦ by
        simp only [B, of_apply, Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hk ⊢; omega
      rw [supportMul_apply_eq_sum_of_colSupport_subset hsub, Finset.sum_pair (by omega : m ≠ m + 1)]
      simp [A, B]
  have hBC : B.supportMul C = 0 := by
    ext p l
    have hsub : {k : ℕ | B p k ≠ 0} ⊆ ({p, p + 1} : Finset ℕ) := fun _ hk ↦ by
      simp only [B, of_apply, Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hk ⊢; omega
    rw [supportMul_apply_eq_sum_of_rowSupport_subset hsub, Finset.sum_pair (by omega : p ≠ p + 1)]
    by_cases hl : l = 0 <;> simp [B, C, A, hl]
  have hLHS : ((A.supportMul B).supportMul C) 0 0 = 1 := by
    rw [supportMul_apply, finsum_eq_single _ 0 fun q hq ↦ by
      rw [hAB0 q, ite_eq_right_iff.mpr fun h ↦ False.elim (hq h), zero_mul], hAB0 0]
    simp [C, A]
  have hRHS : (A.supportMul (B.supportMul C)) 0 0 = 0 := by rw [hBC, supportMul_zero]; rfl
  refine ⟨A, B, C, hBrow, hBcol,
    fun _ j ↦ (hBcol j).subset fun _ hk ↦ right_ne_zero_of_mul hk,
    fun i _ ↦ (hBrow i).subset fun _ hk ↦ left_ne_zero_of_mul hk, hLHS, hRHS, fun hEq ↦ ?_⟩
  have h00 := congrFun (congrFun hEq 0) 0; rw [hLHS, hRHS] at h00; exact absurd h00 (by decide)

end SupportFiniteProduct

/-! ### 2. Leading principal truncations and semi-infinite unitriangular inverses -/

section SemiInfTriangular

variable {α γ R : Type*}
/-- The order-`(n + 1)` leading principal truncation of `M : Matrix ℕ ℕ R`. -/
@[expose] def semiInfTrunc (M : Matrix ℕ ℕ R) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦ M i.1 j.1
/-- Definitional unfolding of `Matrix.semiInfTrunc`. -/
theorem semiInfTrunc_def (M : Matrix ℕ ℕ R) (n : ℕ) :
    M.semiInfTrunc n = Matrix.of fun i j ↦ M i.1 j.1 := rfl
/-- Entrywise formula for `Matrix.semiInfTrunc`. -/
@[simp, grind =] theorem semiInfTrunc_apply (M : Matrix ℕ ℕ R) (n : ℕ) (i j : Fin (n + 1)) :
    M.semiInfTrunc n i j = M i.1 j.1 := rfl
/-- Truncating the semi-infinite identity matrix gives the finite identity matrix. -/
@[simp] theorem semiInfTrunc_one [Zero R] [One R] (n : ℕ) :
    (1 : Matrix ℕ ℕ R).semiInfTrunc n = 1 := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, Fin.val_inj, hij]
/-- Truncating a semi-infinite diagonal matrix restricts its diagonal sequence. -/
@[simp] theorem semiInfTrunc_diagonal [Zero R] (d : ℕ → R) (n : ℕ) :
    (diagonal d).semiInfTrunc n = diagonal fun i : Fin (n + 1) ↦ d i.1 := by
  ext i j; by_cases hij : i = j <;> simp [Fin.val_inj, hij]
/-- Truncation commutes with transposition. -/
@[simp] theorem semiInfTrunc_transpose (M : Matrix ℕ ℕ R) (n : ℕ) :
    Mᵀ.semiInfTrunc n = (M.semiInfTrunc n)ᵀ := rfl
/-- Restricting `M.semiInfTrunc n` to its leading `(m + 1) × (m + 1)` principal submatrix for
`m ≤ n` recovers `M.semiInfTrunc m`. -/
@[simp, grind =]
theorem leadingPrincipalSubmatrix_semiInfTrunc (M : Matrix ℕ ℕ R) {m n : ℕ} (hmn : m ≤ n) :
    (M.semiInfTrunc n).leadingPrincipalSubmatrix (Nat.add_le_add_right hmn 1) =
      M.semiInfTrunc m := by ext i j; rfl
/-- Two semi-infinite matrices over `ℕ` are equal iff all their finite leading truncations
agree. -/
theorem ext_iff_forall_semiInfTrunc_eq {A B : Matrix ℕ ℕ R} :
    A = B ↔ ∀ n, A.semiInfTrunc n = B.semiInfTrunc n :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦ Matrix.ext fun i j ↦
    congrFun (congrFun (h (max i j)) ⟨i, by omega⟩) ⟨j, by omega⟩⟩
/-- Every lower-triangular semi-infinite matrix indexed by `ℕ` has finite rows. -/
theorem IsLowerTriangular.hasFiniteRows_nat [Zero R] {L : Matrix ℕ ℕ R}
    (hL : L.IsLowerTriangular) : L.HasFiniteRows := fun i ↦
  (Finset.range (i + 1)).finite_toSet.subset fun k hk ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra hle; exact hk (hL (by omega : i < k))
/-- Finite-sum formula `(L.supportMul B) i j = ∑ k ∈ Finset.range (i + 1), L i k * B k j` for any
lower-triangular `L : Matrix ℕ ℕ R`. -/
theorem IsLowerTriangular.supportMul_apply_nat [NonUnitalNonAssocSemiring R] {L : Matrix ℕ ℕ R}
    (hL : L.IsLowerTriangular) (B : Matrix ℕ γ R) (i : ℕ) (j : γ) :
    (L.supportMul B) i j = ∑ k ∈ Finset.range (i + 1), L i k * B k j :=
  supportMul_apply_eq_sum_of_rowSupport_subset fun k hk ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra hle; exact hk (hL (by omega : i < k))
/-- Every upper-triangular semi-infinite matrix indexed by `ℕ` has finite columns. -/
theorem IsUpperTriangular.hasFiniteCols_nat [Zero R] {U : Matrix ℕ ℕ R}
    (hU : U.IsUpperTriangular) : U.HasFiniteCols := fun j ↦
  (Finset.range (j + 1)).finite_toSet.subset fun k hk ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra hle; exact hk (hU (by omega : j < k))
/-- Finite-sum formula `(A.supportMul U) i j = ∑ k ∈ Finset.range (j + 1), A i k * U k j` for any
upper-triangular `U : Matrix ℕ ℕ R`. -/
theorem IsUpperTriangular.supportMul_apply_nat [NonUnitalNonAssocSemiring R] {U : Matrix ℕ ℕ R}
    (hU : U.IsUpperTriangular) (A : Matrix α ℕ R) (i : α) (j : ℕ) :
    (A.supportMul U) i j = ∑ k ∈ Finset.range (j + 1), A i k * U k j :=
  supportMul_apply_eq_sum_of_colSupport_subset fun k hk ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra hle; exact hk (hU (by omega : j < k))
/-- Lower-triangular matrices over any linear order are closed under `Matrix.supportMul`. -/
theorem IsLowerTriangular.supportMul [LinearOrder α] [NonUnitalNonAssocSemiring R]
    {L₁ L₂ : Matrix α α R} (h₁ : L₁.IsLowerTriangular) (h₂ : L₂.IsLowerTriangular) :
    (L₁.supportMul L₂).IsLowerTriangular := fun i j hij ↦ by
  have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
  rw [supportMul_apply]; refine finsum_eq_zero_of_forall_eq_zero fun k ↦ ?_
  rcases lt_or_ge i k with hik | hki
  · rw [h₁ (OrderDual.toDual_lt_toDual.mpr hik), zero_mul]
  · rw [h₂ (OrderDual.toDual_lt_toDual.mpr (lt_of_le_of_lt hki hij')), mul_zero]
/-- Upper-triangular matrices over any linear order are closed under `Matrix.supportMul`. -/
theorem IsUpperTriangular.supportMul [LinearOrder α] [NonUnitalNonAssocSemiring R]
    {U₁ U₂ : Matrix α α R} (h₁ : U₁.IsUpperTriangular) (h₂ : U₂.IsUpperTriangular) :
    (U₁.supportMul U₂).IsUpperTriangular := fun i j hji ↦ by
  rw [supportMul_apply]; refine finsum_eq_zero_of_forall_eq_zero fun k ↦ ?_
  rcases lt_or_ge k i with hki | hik
  · rw [h₁ hki, zero_mul]
  · rw [h₂ (lt_of_lt_of_le hji hik), mul_zero]
/-- Unit-lower-triangular matrices over any linear order are closed under `Matrix.supportMul`. -/
theorem IsUnitLowerTriangular.supportMul [LinearOrder α] [NonAssocSemiring R]
    {L₁ L₂ : Matrix α α R} (h₁ : L₁.IsUnitLowerTriangular) (h₂ : L₂.IsUnitLowerTriangular) :
    (L₁.supportMul L₂).IsUnitLowerTriangular := by
  rw [isUnitLowerTriangular_def]
  refine ⟨h₁.isLowerTriangular.supportMul h₂.isLowerTriangular, fun i ↦ ?_⟩
  rw [supportMul_apply, finsum_eq_single _ i fun _ hki ↦ ?_, h₁.apply_diag i, h₂.apply_diag i,
    mul_one]
  rcases lt_or_gt_of_ne hki with hlt | hgt
  · rw [h₂.apply_of_lt hlt, mul_zero]
  · rw [h₁.apply_of_lt hgt, zero_mul]
/-- Upper-unitriangular matrices over any linear order are closed under `Matrix.supportMul`. -/
theorem IsUpperUnitriangular.supportMul [LinearOrder α] [NonAssocSemiring R]
    {U₁ U₂ : Matrix α α R} (h₁ : U₁.IsUpperUnitriangular) (h₂ : U₂.IsUpperUnitriangular) :
    (U₁.supportMul U₂).IsUpperUnitriangular := by
  rw [isUpperUnitriangular_def]
  refine ⟨h₁.isUpperTriangular.supportMul h₂.isUpperTriangular, fun i ↦ ?_⟩
  rw [supportMul_apply, finsum_eq_single _ i fun _ hki ↦ ?_, h₁.apply_diag i, h₂.apply_diag i,
    mul_one]
  rcases lt_or_gt_of_ne hki with hlt | hgt
  · rw [h₁.apply_of_lt hlt, zero_mul]
  · rw [h₂.apply_of_lt hgt, mul_zero]
/-- Leading principal truncation preserves lower triangularity. -/
theorem IsLowerTriangular.semiInfTrunc [Zero R] {L : Matrix ℕ ℕ R}
    (hL : L.IsLowerTriangular) (n : ℕ) : (L.semiInfTrunc n).IsLowerTriangular := fun _ _ hij ↦
  hL (OrderDual.toDual_lt_toDual.mpr (Fin.lt_def.mp (OrderDual.toDual_lt_toDual.mp hij)))
/-- Leading principal truncation preserves upper triangularity. -/
theorem IsUpperTriangular.semiInfTrunc [Zero R] {U : Matrix ℕ ℕ R}
    (hU : U.IsUpperTriangular) (n : ℕ) : (U.semiInfTrunc n).IsUpperTriangular :=
  fun _ _ hji ↦ hU (Fin.lt_def.mp hji)
/-- Leading principal truncation preserves unit lower triangularity. -/
theorem IsUnitLowerTriangular.semiInfTrunc [Zero R] [One R] {L : Matrix ℕ ℕ R}
    (hL : L.IsUnitLowerTriangular) (n : ℕ) : (L.semiInfTrunc n).IsUnitLowerTriangular :=
  (isUnitLowerTriangular_def _).mpr
    ⟨hL.isLowerTriangular.semiInfTrunc n, fun i ↦ hL.apply_diag i.1⟩
/-- Leading principal truncation preserves upper unitriangularity. -/
theorem IsUpperUnitriangular.semiInfTrunc [Zero R] [One R] {U : Matrix ℕ ℕ R}
    (hU : U.IsUpperUnitriangular) (n : ℕ) : (U.semiInfTrunc n).IsUpperUnitriangular :=
  (isUpperUnitriangular_def _).mpr
    ⟨hU.isUpperTriangular.semiInfTrunc n, fun i ↦ hU.apply_diag i.1⟩
/-- Left multiplication by a lower-triangular matrix commutes with `Matrix.semiInfTrunc`. -/
theorem semiInfTrunc_supportMul_of_isLowerTriangular [NonUnitalNonAssocSemiring R]
    {A B : Matrix ℕ ℕ R} (hA : A.IsLowerTriangular) (n : ℕ) :
    (A.supportMul B).semiInfTrunc n = A.semiInfTrunc n * B.semiInfTrunc n := by
  ext i j; rw [semiInfTrunc_apply, hA.supportMul_apply_nat, Matrix.mul_apply]
  simp only [semiInfTrunc_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ A i.1 k * B k j.1) (n + 1)]
  refine Finset.sum_subset (Finset.range_mono (by omega : i.1 + 1 ≤ n + 1)) fun k _ hnot ↦ ?_
  rw [Finset.mem_range] at hnot; rw [hA (by omega : i.1 < k), zero_mul]
/-- Right multiplication by an upper-triangular matrix commutes with `Matrix.semiInfTrunc`. -/
theorem semiInfTrunc_supportMul_of_isUpperTriangular [NonUnitalNonAssocSemiring R]
    {A B : Matrix ℕ ℕ R} (hB : B.IsUpperTriangular) (n : ℕ) :
    (A.supportMul B).semiInfTrunc n = A.semiInfTrunc n * B.semiInfTrunc n := by
  ext i j; rw [semiInfTrunc_apply, hB.supportMul_apply_nat, Matrix.mul_apply]
  simp only [semiInfTrunc_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ A i.1 k * B k j.1) (n + 1)]
  refine Finset.sum_subset (Finset.range_mono (by omega : j.1 + 1 ≤ n + 1)) fun k _ hnot ↦ ?_
  rw [Finset.mem_range] at hnot; rw [hB (by omega : j.1 < k), mul_zero]
/-- The *semi-infinite unit-lower-triangular inverse* candidate of `L : Matrix ℕ ℕ R`. -/
noncomputable def semiInfUnitLowerInv [CommRing R] (L : Matrix ℕ ℕ R) : Matrix ℕ ℕ R :=
  Matrix.of fun i j ↦ (L.semiInfTrunc (max i j))⁻¹ ⟨i, by omega⟩ ⟨j, by omega⟩
/-- Definitional unfolding of `Matrix.semiInfUnitLowerInv`. -/
theorem semiInfUnitLowerInv_def [CommRing R] (L : Matrix ℕ ℕ R) : L.semiInfUnitLowerInv =
      Matrix.of fun i j ↦ (L.semiInfTrunc (max i j))⁻¹ ⟨i, by omega⟩ ⟨j, by omega⟩ := by rfl
/-- Entrywise formula for `Matrix.semiInfUnitLowerInv`. -/
@[simp, grind =] theorem semiInfUnitLowerInv_apply [CommRing R] (L : Matrix ℕ ℕ R) (i j : ℕ) :
    L.semiInfUnitLowerInv i j =
      (L.semiInfTrunc (max i j))⁻¹ ⟨i, by omega⟩ ⟨j, by omega⟩ := by rfl
/-- The *semi-infinite unit-upper-triangular inverse* candidate `(Uᵀ.semiInfUnitLowerInv)ᵀ`. -/
noncomputable def semiInfUnitUpperInv [CommRing R] (U : Matrix ℕ ℕ R) : Matrix ℕ ℕ R :=
  (Uᵀ.semiInfUnitLowerInv)ᵀ
/-- Definitional unfolding of `Matrix.semiInfUnitUpperInv`. -/
theorem semiInfUnitUpperInv_def [CommRing R] (U : Matrix ℕ ℕ R) :
    U.semiInfUnitUpperInv = (Uᵀ.semiInfUnitLowerInv)ᵀ := by rfl
/-- Entrywise formula for `Matrix.semiInfUnitUpperInv`. -/
@[simp, grind =] theorem semiInfUnitUpperInv_apply [CommRing R] (U : Matrix ℕ ℕ R) (i j : ℕ) :
    U.semiInfUnitUpperInv i j = Uᵀ.semiInfUnitLowerInv j i := by rfl
private lemma semiInfTrunc_of_coherent_family (B : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hcoh : ∀ {m n : ℕ} (hmn : m ≤ n),
      (B n).leadingPrincipalSubmatrix (Nat.add_le_add_right hmn 1) = B m) (n : ℕ) :
    (Matrix.of fun i j ↦ B (max i j) ⟨i, by omega⟩ ⟨j, by omega⟩).semiInfTrunc n = B n := by
  ext i j; have hmn : max i.1 j.1 ≤ n := by omega
  have hij := congrFun (congrFun (hcoh hmn) ⟨i.1, by omega⟩) ⟨j.1, by omega⟩
  rw [leadingPrincipalSubmatrix_apply] at hij
  have hi : Fin.castLE (Nat.add_le_add_right hmn 1) ⟨i.1, by omega⟩ = i := Fin.ext rfl
  have hj : Fin.castLE (Nat.add_le_add_right hmn 1) ⟨j.1, by omega⟩ = j := Fin.ext rfl
  rw [hi, hj] at hij; exact hij.symm
private lemma isUnitLowerTriangular_of_semiInfTrunc [Zero R] [One R] {A : Matrix ℕ ℕ R}
    (hA : ∀ n, (A.semiInfTrunc n).IsUnitLowerTriangular) : A.IsUnitLowerTriangular := by
  rw [isUnitLowerTriangular_def]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ (hA (max i i)).apply_diag ⟨i, by omega⟩⟩
  have hij' : (⟨i, by omega⟩ : Fin (max i j + 1)) < ⟨j, by omega⟩ :=
    OrderDual.toDual_lt_toDual.mp hij
  exact (hA (max i j)).apply_of_lt hij'

section CommRing

variable [CommRing R]
/-- **Projective coherence of semi-infinite unit-lower-triangular inversion**: for every `n : ℕ`,
`(L.semiInfUnitLowerInv).semiInfTrunc n = (L.semiInfTrunc n)⁻¹`. -/
theorem IsUnitLowerTriangular.semiInfTrunc_semiInfUnitLowerInv {L : Matrix ℕ ℕ R}
    (hL : L.IsUnitLowerTriangular) (n : ℕ) :
    L.semiInfUnitLowerInv.semiInfTrunc n = (L.semiInfTrunc n)⁻¹ :=
  semiInfTrunc_of_coherent_family (fun k ↦ (L.semiInfTrunc k)⁻¹) (fun hmn ↦ by
    rw [(hL.semiInfTrunc _).leadingPrincipalSubmatrix_inv (Nat.add_le_add_right hmn 1),
      leadingPrincipalSubmatrix_semiInfTrunc L hmn]) n
/-- `L.semiInfUnitLowerInv` is unit lower triangular whenever `L` is. -/
theorem IsUnitLowerTriangular.semiInfUnitLowerInv {L : Matrix ℕ ℕ R}
    (hL : L.IsUnitLowerTriangular) : L.semiInfUnitLowerInv.IsUnitLowerTriangular :=
  isUnitLowerTriangular_of_semiInfTrunc fun n ↦ by
    rw [hL.semiInfTrunc_semiInfUnitLowerInv]; exact (hL.semiInfTrunc n).inv
/-- Right-inverse identity `L.supportMul L.semiInfUnitLowerInv = 1` (unit-lower-triangular `L`). -/
theorem IsUnitLowerTriangular.supportMul_semiInfUnitLowerInv {L : Matrix ℕ ℕ R}
    (hL : L.IsUnitLowerTriangular) : L.supportMul L.semiInfUnitLowerInv = 1 := by
  rw [ext_iff_forall_semiInfTrunc_eq]; intro n
  rw [semiInfTrunc_supportMul_of_isLowerTriangular hL.isLowerTriangular,
    hL.semiInfTrunc_semiInfUnitLowerInv, (hL.semiInfTrunc n).mul_inv, semiInfTrunc_one]
/-- Left-inverse identity `L.semiInfUnitLowerInv.supportMul L = 1` for unit-lower-triangular `L`. -/
theorem IsUnitLowerTriangular.semiInfUnitLowerInv_supportMul {L : Matrix ℕ ℕ R}
    (hL : L.IsUnitLowerTriangular) : L.semiInfUnitLowerInv.supportMul L = 1 := by
  rw [ext_iff_forall_semiInfTrunc_eq]; intro n
  rw [semiInfTrunc_supportMul_of_isLowerTriangular hL.semiInfUnitLowerInv.isLowerTriangular,
    hL.semiInfTrunc_semiInfUnitLowerInv, (hL.semiInfTrunc n).inv_mul, semiInfTrunc_one]
/-- Any unrestricted right inverse `X` (`L.supportMul X = 1`) equals `L.semiInfUnitLowerInv`. -/
theorem IsUnitLowerTriangular.eq_semiInfUnitLowerInv_of_supportMul_eq_one {L X : Matrix ℕ ℕ R}
    (hL : L.IsUnitLowerTriangular) (hX : L.supportMul X = 1) : X = L.semiInfUnitLowerInv := by
  rw [← one_supportMul X, ← hL.semiInfUnitLowerInv_supportMul,
    supportMul_assoc_of_hasFiniteRows_left
      hL.semiInfUnitLowerInv.isLowerTriangular.hasFiniteRows_nat
      hL.isLowerTriangular.hasFiniteRows_nat, hX, supportMul_one]
/-- Any row-finite left inverse `Y` (`Y.supportMul L = 1`) equals `L.semiInfUnitLowerInv`. -/
theorem IsUnitLowerTriangular.eq_semiInfUnitLowerInv_of_eq_one_supportMul {L Y : Matrix ℕ ℕ R}
    (hL : L.IsUnitLowerTriangular) (hY : Y.HasFiniteRows) (hYL : Y.supportMul L = 1) :
    Y = L.semiInfUnitLowerInv := by
  rw [← supportMul_one Y, ← hL.supportMul_semiInfUnitLowerInv,
    ← supportMul_assoc_of_hasFiniteRows_left hY hL.isLowerTriangular.hasFiniteRows_nat, hYL,
    one_supportMul]
/-- Semi-infinite unit-lower-triangular inversion is an involution. -/
@[simp] theorem IsUnitLowerTriangular.semiInfUnitLowerInv_semiInfUnitLowerInv {L : Matrix ℕ ℕ R}
    (hL : L.IsUnitLowerTriangular) : L.semiInfUnitLowerInv.semiInfUnitLowerInv = L :=
  (hL.semiInfUnitLowerInv.eq_semiInfUnitLowerInv_of_supportMul_eq_one
    hL.semiInfUnitLowerInv_supportMul).symm
/-- **Projective coherence of semi-infinite upper-unitriangular inversion**: for every `n : ℕ`,
`(U.semiInfUnitUpperInv).semiInfTrunc n = (U.semiInfTrunc n)⁻¹`. -/
theorem IsUpperUnitriangular.semiInfTrunc_semiInfUnitUpperInv {U : Matrix ℕ ℕ R}
    (hU : U.IsUpperUnitriangular) (n : ℕ) :
    U.semiInfUnitUpperInv.semiInfTrunc n = (U.semiInfTrunc n)⁻¹ := by
  rw [semiInfUnitUpperInv_def, semiInfTrunc_transpose,
    hU.transpose.semiInfTrunc_semiInfUnitLowerInv n, semiInfTrunc_transpose,
    transpose_nonsing_inv, transpose_transpose]
/-- The semi-infinite inverse `U.semiInfUnitUpperInv` of an upper-unitriangular matrix `U` is
upper unitriangular. -/
theorem IsUpperUnitriangular.semiInfUnitUpperInv {U : Matrix ℕ ℕ R}
    (hU : U.IsUpperUnitriangular) : U.semiInfUnitUpperInv.IsUpperUnitriangular :=
  hU.transpose.semiInfUnitLowerInv.transpose
/-- Right-inverse identity `U.supportMul U.semiInfUnitUpperInv = 1` for upper-unitriangular `U`. -/
theorem IsUpperUnitriangular.supportMul_semiInfUnitUpperInv {U : Matrix ℕ ℕ R}
    (hU : U.IsUpperUnitriangular) : U.supportMul U.semiInfUnitUpperInv = 1 := by
  rw [← transpose_inj, supportMul_transpose, semiInfUnitUpperInv_def, transpose_transpose,
    hU.transpose.semiInfUnitLowerInv_supportMul, transpose_one]
/-- Left-inverse identity `U.semiInfUnitUpperInv.supportMul U = 1` for upper-unitriangular `U`. -/
theorem IsUpperUnitriangular.semiInfUnitUpperInv_supportMul {U : Matrix ℕ ℕ R}
    (hU : U.IsUpperUnitriangular) : U.semiInfUnitUpperInv.supportMul U = 1 := by
  rw [← transpose_inj, supportMul_transpose, semiInfUnitUpperInv_def, transpose_transpose,
    hU.transpose.supportMul_semiInfUnitLowerInv, transpose_one]
/-- Any unrestricted left inverse `X` satisfying `X.supportMul U = 1` for upper-unitriangular `U`
must equal `U.semiInfUnitUpperInv`. -/
theorem IsUpperUnitriangular.eq_semiInfUnitUpperInv_of_eq_one_supportMul {U X : Matrix ℕ ℕ R}
    (hU : U.IsUpperUnitriangular) (hXU : X.supportMul U = 1) : X = U.semiInfUnitUpperInv := by
  rw [← transpose_inj, semiInfUnitUpperInv_def, transpose_transpose]
  refine hU.transpose.eq_semiInfUnitLowerInv_of_supportMul_eq_one ?_
  rw [← supportMul_transpose, hXU, transpose_one]
/-- Any column-finite right inverse `Y` satisfying `U.supportMul Y = 1` for upper-unitriangular `U`
must equal `U.semiInfUnitUpperInv`. -/
theorem IsUpperUnitriangular.eq_semiInfUnitUpperInv_of_supportMul_eq_one {U Y : Matrix ℕ ℕ R}
    (hU : U.IsUpperUnitriangular) (hY : Y.HasFiniteCols) (hUY : U.supportMul Y = 1) :
    Y = U.semiInfUnitUpperInv := by
  rw [← transpose_inj, semiInfUnitUpperInv_def, transpose_transpose]
  refine hU.transpose.eq_semiInfUnitLowerInv_of_eq_one_supportMul hY.transpose ?_
  rw [← supportMul_transpose, hUY, transpose_one]
/-- Semi-infinite upper-unitriangular inversion is an involution. -/
@[simp] theorem IsUpperUnitriangular.semiInfUnitUpperInv_semiInfUnitUpperInv {U : Matrix ℕ ℕ R}
    (hU : U.IsUpperUnitriangular) : U.semiInfUnitUpperInv.semiInfUnitUpperInv = U :=
  (hU.semiInfUnitUpperInv.eq_semiInfUnitUpperInv_of_eq_one_supportMul
    hU.supportMul_semiInfUnitUpperInv).symm

end CommRing

end SemiInfTriangular

/-! ### 3. Semi-infinite Gauss–Borel factorization, coordinate projection, and ABC inverse -/

section SemiInfGaussBorel

/-- A semi-infinite matrix `M : Matrix ℕ ℕ R` admits a *semi-infinite nonsymmetric Gauss–Borel
factorization* `(S, h, Sbar)` if `S` and `Sbar` are unit lower triangular, every pivot `h n` is a
unit in `R`, and
`M = S.semiInfUnitLowerInv.supportMul ((diagonal h).supportMul (Sbar.semiInfUnitLowerInv)ᵀ)`. -/
def IsSemiInfGaussBorel {R : Type*} [CommRing R] (M S : Matrix ℕ ℕ R) (h : ℕ → R)
    (Sbar : Matrix ℕ ℕ R) : Prop :=
  S.IsUnitLowerTriangular ∧ Sbar.IsUnitLowerTriangular ∧ (∀ n, IsUnit (h n)) ∧
    M = S.semiInfUnitLowerInv.supportMul ((diagonal h).supportMul (Sbar.semiInfUnitLowerInv)ᵀ)
/-- Definitional unfolding of `Matrix.IsSemiInfGaussBorel`. -/
theorem isSemiInfGaussBorel_def {R : Type*} [CommRing R] (M S : Matrix ℕ ℕ R) (h : ℕ → R)
    (Sbar : Matrix ℕ ℕ R) :
    M.IsSemiInfGaussBorel S h Sbar =
      (S.IsUnitLowerTriangular ∧ Sbar.IsUnitLowerTriangular ∧ (∀ n, IsUnit (h n)) ∧
        M = S.semiInfUnitLowerInv.supportMul
          ((diagonal h).supportMul (Sbar.semiInfUnitLowerInv)ᵀ)) := by
  rfl
/-- Logical equivalence unfolding `Matrix.IsSemiInfGaussBorel`. -/
@[simp, grind =]
theorem isSemiInfGaussBorel_iff {R : Type*} [CommRing R] (M S : Matrix ℕ ℕ R) (h : ℕ → R)
    (Sbar : Matrix ℕ ℕ R) :
    M.IsSemiInfGaussBorel S h Sbar ↔
      S.IsUnitLowerTriangular ∧ Sbar.IsUnitLowerTriangular ∧ (∀ n, IsUnit (h n)) ∧
        M = S.semiInfUnitLowerInv.supportMul
          ((diagonal h).supportMul (Sbar.semiInfUnitLowerInv)ᵀ) :=
  Iff.rfl

section CommRing

variable {R : Type*} [CommRing R] {M S Sbar : Matrix ℕ ℕ R} {h : ℕ → R}
/-- Left wave factor `S` is unit lower triangular. -/
theorem IsSemiInfGaussBorel.isUnitLowerTriangular_left
    (hGB : M.IsSemiInfGaussBorel S h Sbar) : S.IsUnitLowerTriangular := hGB.1
/-- Right wave factor `Sbar` is unit lower triangular. -/
theorem IsSemiInfGaussBorel.isUnitLowerTriangular_right
    (hGB : M.IsSemiInfGaussBorel S h Sbar) : Sbar.IsUnitLowerTriangular := hGB.2.1
/-- Every pivot `h n` is a unit in `R`. -/
theorem IsSemiInfGaussBorel.isUnit_diag
    (hGB : M.IsSemiInfGaussBorel S h Sbar) (n : ℕ) : IsUnit (h n) := hGB.2.2.1 n
/-- Product decomposition of `M` in `Matrix.IsSemiInfGaussBorel`. -/
theorem IsSemiInfGaussBorel.eq_supportMul (hGB : M.IsSemiInfGaussBorel S h Sbar) :
    M = S.semiInfUnitLowerInv.supportMul ((diagonal h).supportMul (Sbar.semiInfUnitLowerInv)ᵀ) :=
  hGB.2.2.2
/-- Over any nontrivial commutative ring, every pivot `h n` is nonzero. -/
theorem IsSemiInfGaussBorel.diag_ne_zero [Nontrivial R]
    (hGB : M.IsSemiInfGaussBorel S h Sbar) (n : ℕ) : h n ≠ 0 := (hGB.isUnit_diag n).ne_zero
/-- Left identity `S.supportMul M = (diagonal h).supportMul (Sbar.semiInfUnitLowerInv)ᵀ`. -/
theorem IsSemiInfGaussBorel.left_supportMul_eq (hGB : M.IsSemiInfGaussBorel S h Sbar) :
    S.supportMul M = (diagonal h).supportMul (Sbar.semiInfUnitLowerInv)ᵀ := by
  have hS := hGB.isUnitLowerTriangular_left
  rw [hGB.eq_supportMul,
    ← supportMul_assoc_of_hasFiniteRows_left hS.isLowerTriangular.hasFiniteRows_nat
    hS.semiInfUnitLowerInv.isLowerTriangular.hasFiniteRows_nat,
    hS.supportMul_semiInfUnitLowerInv, one_supportMul]
/-- Right identity `M.supportMul Sbarᵀ = S.semiInfUnitLowerInv.supportMul (diagonal h)`. -/
theorem IsSemiInfGaussBorel.supportMul_right_transpose_eq (hGB : M.IsSemiInfGaussBorel S h Sbar) :
    M.supportMul Sbarᵀ = S.semiInfUnitLowerInv.supportMul (diagonal h) := by
  have hS := hGB.isUnitLowerTriangular_left; have hSb := hGB.isUnitLowerTriangular_right
  have hCanc : (Sbar.semiInfUnitLowerInv)ᵀ.supportMul Sbarᵀ = 1 := by
    rw [← supportMul_transpose, hSb.supportMul_semiInfUnitLowerInv, transpose_one]
  rw [hGB.eq_supportMul, supportMul_assoc_of_hasFiniteRows_hasFiniteCols
      hS.semiInfUnitLowerInv.isLowerTriangular.hasFiniteRows_nat
      hSb.transpose.isUpperTriangular.hasFiniteCols_nat,
    supportMul_assoc_of_hasFiniteCols_right
      hSb.semiInfUnitLowerInv.transpose.isUpperTriangular.hasFiniteCols_nat
      hSb.transpose.isUpperTriangular.hasFiniteCols_nat, hCanc, supportMul_one]
/-- Left-associated biorthogonality identity `(S.supportMul M).supportMul Sbarᵀ = diagonal h`. -/
theorem IsSemiInfGaussBorel.biorthogonal_left_assoc (hGB : M.IsSemiInfGaussBorel S h Sbar) :
    (S.supportMul M).supportMul Sbarᵀ = diagonal h := by
  have hSb := hGB.isUnitLowerTriangular_right
  have hCanc : (Sbar.semiInfUnitLowerInv)ᵀ.supportMul Sbarᵀ = 1 := by
    rw [← supportMul_transpose, hSb.supportMul_semiInfUnitLowerInv, transpose_one]
  rw [hGB.left_supportMul_eq, supportMul_assoc_of_hasFiniteCols_right
    hSb.semiInfUnitLowerInv.transpose.isUpperTriangular.hasFiniteCols_nat
    hSb.transpose.isUpperTriangular.hasFiniteCols_nat, hCanc, supportMul_one]
/-- Right-associated biorthogonality identity `S.supportMul (M.supportMul Sbarᵀ) = diagonal h`. -/
theorem IsSemiInfGaussBorel.biorthogonal_right_assoc (hGB : M.IsSemiInfGaussBorel S h Sbar) :
    S.supportMul (M.supportMul Sbarᵀ) = diagonal h := by
  rw [← supportMul_assoc_of_hasFiniteRows_hasFiniteCols
    hGB.isUnitLowerTriangular_left.isLowerTriangular.hasFiniteRows_nat
    hGB.isUnitLowerTriangular_right.transpose.isUpperTriangular.hasFiniteCols_nat,
    hGB.biorthogonal_left_assoc]
/-- **Biorthogonal characterization**: for unit-lower-triangular `S, Sbar` and unit pivots `h`,
`M.IsSemiInfGaussBorel S h Sbar` holds iff `(S.supportMul M).supportMul Sbarᵀ = diagonal h`. -/
theorem isSemiInfGaussBorel_iff_biorthogonal (M : Matrix ℕ ℕ R)
    (hS : S.IsUnitLowerTriangular) (hSbar : Sbar.IsUnitLowerTriangular) (hh : ∀ n, IsUnit (h n)) :
    M.IsSemiInfGaussBorel S h Sbar ↔ (S.supportMul M).supportMul Sbarᵀ = diagonal h := by
  refine ⟨IsSemiInfGaussBorel.biorthogonal_left_assoc, fun hBio ↦ ⟨hS, hSbar, hh, ?_⟩⟩
  have hCanc : Sbarᵀ.supportMul (Sbar.semiInfUnitLowerInv)ᵀ = 1 := by
    rw [← supportMul_transpose, hSbar.semiInfUnitLowerInv_supportMul, transpose_one]
  have hSM : S.supportMul M = (diagonal h).supportMul (Sbar.semiInfUnitLowerInv)ᵀ := by
    rw [← supportMul_one (S.supportMul M), ← hCanc,
      ← supportMul_assoc_of_hasFiniteCols_right hSbar.transpose.isUpperTriangular.hasFiniteCols_nat
        hSbar.semiInfUnitLowerInv.transpose.isUpperTriangular.hasFiniteCols_nat, hBio]
  rw [← one_supportMul M, ← hS.semiInfUnitLowerInv_supportMul,
    supportMul_assoc_of_hasFiniteRows_left
      hS.semiInfUnitLowerInv.isLowerTriangular.hasFiniteRows_nat
      hS.isLowerTriangular.hasFiniteRows_nat, hSM]
/-- **Truncation inheritance**: if `M.IsSemiInfGaussBorel S h Sbar`, then for every `n : ℕ`,
`M.semiInfTrunc n` has finite Gauss–Borel factorization
`((S.semiInfTrunc n)⁻¹, fun i ↦ h i.1, ((Sbar.semiInfTrunc n)⁻¹)ᵀ)`. -/
theorem IsSemiInfGaussBorel.semiInfTrunc (hGB : M.IsSemiInfGaussBorel S h Sbar) (n : ℕ) :
    (M.semiInfTrunc n).IsGaussBorel (S.semiInfTrunc n)⁻¹ (fun i ↦ h i.1)
      ((Sbar.semiInfTrunc n)⁻¹)ᵀ := by
  have hS := hGB.isUnitLowerTriangular_left; have hSb := hGB.isUnitLowerTriangular_right
  rw [isGaussBorel_iff]
  refine ⟨(hS.semiInfTrunc n).inv, (hSb.semiInfTrunc n).inv.transpose,
    fun i ↦ hGB.isUnit_diag i.1, ?_⟩
  rw [hGB.eq_supportMul,
    semiInfTrunc_supportMul_of_isLowerTriangular hS.semiInfUnitLowerInv.isLowerTriangular,
    hS.semiInfTrunc_semiInfUnitLowerInv,
    semiInfTrunc_supportMul_of_isUpperTriangular
      hSb.semiInfUnitLowerInv.transpose.isUpperTriangular,
    semiInfTrunc_diagonal, semiInfTrunc_transpose, hSb.semiInfTrunc_semiInfUnitLowerInv,
    Matrix.mul_assoc]
/-- Determinant product formula `(M.semiInfTrunc n).det = ∏ k ∈ Finset.range (n + 1), h k`. -/
theorem IsSemiInfGaussBorel.det_semiInfTrunc_eq_prod
    (hGB : M.IsSemiInfGaussBorel S h Sbar) (n : ℕ) :
    (M.semiInfTrunc n).det = ∏ k ∈ Finset.range (n + 1), h k := by
  rw [(hGB.semiInfTrunc n).det_eq_prod, Fin.prod_univ_eq_prod_range]
/-- Every finite truncation `M.semiInfTrunc n` has unit determinant. -/
theorem IsSemiInfGaussBorel.isUnit_det_semiInfTrunc
    (hGB : M.IsSemiInfGaussBorel S h Sbar) (n : ℕ) :
    IsUnit (M.semiInfTrunc n).det := (hGB.semiInfTrunc n).isUnit_det
/-- Initial pivot identity `h 0 = (M.semiInfTrunc 0).det`. -/
theorem IsSemiInfGaussBorel.diag_zero_eq_det (hGB : M.IsSemiInfGaussBorel S h Sbar) :
    h 0 = (M.semiInfTrunc 0).det := by rw [hGB.det_semiInfTrunc_eq_prod 0, Finset.prod_range_one]
/-- Determinant recurrence `(M.semiInfTrunc (n + 1)).det = (M.semiInfTrunc n).det * h (n + 1)`. -/
theorem IsSemiInfGaussBorel.det_semiInfTrunc_succ (hGB : M.IsSemiInfGaussBorel S h Sbar) (n : ℕ) :
    (M.semiInfTrunc (n + 1)).det = (M.semiInfTrunc n).det * h (n + 1) := by
  rw [hGB.det_semiInfTrunc_eq_prod (n + 1), hGB.det_semiInfTrunc_eq_prod n,
    Finset.prod_range_succ]
/-- **Uniqueness of semi-infinite Gauss–Borel factorization** over any commutative ring. -/
theorem IsSemiInfGaussBorel.unique {S₁ S₂ Sbar₁ Sbar₂ : Matrix ℕ ℕ R} {h₁ h₂ : ℕ → R}
    (H₁ : M.IsSemiInfGaussBorel S₁ h₁ Sbar₁) (H₂ : M.IsSemiInfGaussBorel S₂ h₂ Sbar₂) :
    S₁ = S₂ ∧ h₁ = h₂ ∧ Sbar₁ = Sbar₂ := by
  have htrunc (n : ℕ) := (H₁.semiInfTrunc n).unique (H₂.semiInfTrunc n)
  have hinv_eq {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
      (hA : A.IsUnitLowerTriangular) (hB : B.IsUnitLowerTriangular) (h : A⁻¹ = B⁻¹) : A = B := by
    rw [← inv_eq_right_inv hA.inv_mul, h, inv_eq_right_inv hB.inv_mul]
  refine ⟨ext_iff_forall_semiInfTrunc_eq.mpr fun n ↦
      hinv_eq (H₁.isUnitLowerTriangular_left.semiInfTrunc n)
        (H₂.isUnitLowerTriangular_left.semiInfTrunc n) (htrunc n).1,
    funext fun n ↦ congrFun (htrunc n).2.1 ⟨n, by omega⟩,
    ext_iff_forall_semiInfTrunc_eq.mpr fun n ↦
      hinv_eq (H₁.isUnitLowerTriangular_right.semiInfTrunc n)
        (H₂.isUnitLowerTriangular_right.semiInfTrunc n) ?_⟩
  simpa only [transpose_transpose] using congrArg transpose (htrunc n).2.2
/-- Transposing `M.IsSemiInfGaussBorel S h Sbar` swaps `S` and `Sbar`. -/
theorem IsSemiInfGaussBorel.transpose (hGB : M.IsSemiInfGaussBorel S h Sbar) :
    Mᵀ.IsSemiInfGaussBorel Sbar h S := by
  rw [isSemiInfGaussBorel_iff_biorthogonal Mᵀ hGB.isUnitLowerTriangular_right
    hGB.isUnitLowerTriangular_left hGB.isUnit_diag]
  have hT := congrArg Matrix.transpose hGB.biorthogonal_right_assoc
  rw [supportMul_transpose, supportMul_transpose, transpose_transpose, diagonal_transpose] at hT
  exact hT
/-- Symmetric reduction: `M` is symmetric iff `S = Sbar`. -/
theorem IsSemiInfGaussBorel.isSymm_iff_eq (hGB : M.IsSemiInfGaussBorel S h Sbar) :
    M.IsSymm ↔ S = Sbar := by
  refine ⟨fun hSymm ↦ (hGB.unique (hSymm.eq ▸ hGB.transpose)).2.2.symm, fun hEq ↦ ?_⟩
  subst hEq; rw [IsSymm, hGB.transpose.eq_supportMul, ← hGB.eq_supportMul]
/-- **Projective-limit Gauss–Borel existence criterion over a commutative ring**: `M` admits a
semi-infinite Gauss–Borel factorization iff `(M.semiInfTrunc n).det` is a unit for all `n : ℕ`. -/
theorem exists_isSemiInfGaussBorel_iff_forall_isUnit_det_semiInfTrunc (M : Matrix ℕ ℕ R) :
    (∃ S h Sbar, M.IsSemiInfGaussBorel S h Sbar) ↔ ∀ n, IsUnit (M.semiInfTrunc n).det := by
  refine ⟨fun ⟨S, h, Sbar, hGB⟩ n ↦ hGB.isUnit_det_semiInfTrunc n, fun hdet ↦ ?_⟩
  have hex (n : ℕ) : ∃ p : Matrix (Fin (n + 1)) (Fin (n + 1)) R ×
      (Fin (n + 1) → R) × Matrix (Fin (n + 1)) (Fin (n + 1)) R,
      (M.semiInfTrunc n).IsGaussBorel p.1 p.2.1 p.2.2 := by
    obtain ⟨L, d, U, hGB⟩ :=
      (exists_isGaussBorel_iff_forall_fin_isUnit_leadingPrincipalMinor (M.semiInfTrunc n)).mpr
        fun k ↦ by
          have hk : k.1 ≤ n := by omega
          rw [leadingPrincipalMinor_def,
            show Nat.succ_le_of_lt k.isLt = Nat.add_le_add_right hk 1 from rfl,
            leadingPrincipalSubmatrix_semiInfTrunc M hk]
          exact hdet k.1
    exact ⟨⟨L, d, U⟩, hGB⟩
  choose p hp using hex
  have hcoh {m n : ℕ} (hmn : m ≤ n) :
      ((p n).1⁻¹).leadingPrincipalSubmatrix (Nat.add_le_add_right hmn 1) = (p m).1⁻¹ ∧
      (fun i : Fin (m + 1) ↦ (p n).2.1 (Fin.castLE (Nat.add_le_add_right hmn 1) i)) = (p m).2.1 ∧
      (((p n).2.2⁻¹)ᵀ).leadingPrincipalSubmatrix (Nat.add_le_add_right hmn 1) =
        ((p m).2.2⁻¹)ᵀ := by
    have hm := (hp n).leadingPrincipalSubmatrix (Nat.add_le_add_right hmn 1)
    rw [leadingPrincipalSubmatrix_semiInfTrunc M hmn] at hm
    obtain ⟨hL, hd, hU⟩ := hm.unique (hp m)
    exact ⟨by rw [(hp n).isUnitLowerTriangular.leadingPrincipalSubmatrix_inv, hL], hd,
      by rw [leadingPrincipalSubmatrix_transpose,
        (hp n).isUpperUnitriangular.leadingPrincipalSubmatrix_inv, hU]⟩
  let S : Matrix ℕ ℕ R := Matrix.of fun i j ↦ ((p (max i j)).1)⁻¹ ⟨i, by omega⟩ ⟨j, by omega⟩
  let h : ℕ → R := fun n ↦ (p n).2.1 ⟨n, by omega⟩
  let Sbar : Matrix ℕ ℕ R :=
    Matrix.of fun i j ↦ (((p (max i j)).2.2)⁻¹)ᵀ ⟨i, by omega⟩ ⟨j, by omega⟩
  have hStrunc (n : ℕ) : S.semiInfTrunc n = (p n).1⁻¹ :=
    semiInfTrunc_of_coherent_family (fun k ↦ (p k).1⁻¹) (fun hmn ↦ (hcoh hmn).1) n
  have hSbtrunc (n : ℕ) : Sbar.semiInfTrunc n = ((p n).2.2⁻¹)ᵀ :=
    semiInfTrunc_of_coherent_family (fun k ↦ ((p k).2.2⁻¹)ᵀ) (fun hmn ↦ (hcoh hmn).2.2) n
  have hhtrunc (n : ℕ) (i : Fin (n + 1)) : h i.1 = (p n).2.1 i := by
    have hi : i.1 ≤ n := by omega
    have hd := congrFun (hcoh hi).2.1 ⟨i.1, by omega⟩
    have hcast : Fin.castLE (Nat.add_le_add_right hi 1) ⟨i.1, by omega⟩ = i := Fin.ext rfl
    simpa only [h, hcast] using hd.symm
  have hS : S.IsUnitLowerTriangular := isUnitLowerTriangular_of_semiInfTrunc fun n ↦ by
    rw [hStrunc]; exact (hp n).isUnitLowerTriangular.inv
  have hSbar : Sbar.IsUnitLowerTriangular := isUnitLowerTriangular_of_semiInfTrunc fun n ↦ by
    rw [hSbtrunc]; exact (hp n).isUpperUnitriangular.inv.transpose
  refine ⟨S, h, Sbar, hS, hSbar, fun n ↦ (hp n).isUnit_diag ⟨n, by omega⟩, ?_⟩
  rw [ext_iff_forall_semiInfTrunc_eq]; intro n
  have hLinv : ((p n).1⁻¹)⁻¹ = (p n).1 := inv_eq_right_inv (hp n).isUnitLowerTriangular.inv_mul
  have hUinv : ((((p n).2.2⁻¹)ᵀ)⁻¹)ᵀ = (p n).2.2 := by
    rw [← transpose_nonsing_inv, transpose_transpose]
    exact inv_eq_right_inv (hp n).isUpperUnitriangular.inv_mul
  have hdiag : (diagonal fun i : Fin (n + 1) ↦ h i.1) = diagonal (p n).2.1 := by
    ext i j; by_cases hij : i = j <;> simp [hij, hhtrunc n]
  have hSbU := hSbar.semiInfUnitLowerInv.transpose.isUpperTriangular
  rw [semiInfTrunc_supportMul_of_isLowerTriangular hS.semiInfUnitLowerInv.isLowerTriangular,
    hS.semiInfTrunc_semiInfUnitLowerInv, hStrunc, hLinv,
    semiInfTrunc_supportMul_of_isUpperTriangular hSbU, semiInfTrunc_diagonal, hdiag,
    semiInfTrunc_transpose, hSbar.semiInfTrunc_semiInfUnitLowerInv, hSbtrunc, hUinv,
    ← Matrix.mul_assoc, ← (hp n).eq_mul]
/-- **Unique-existence criterion for semi-infinite Gauss–Borel factorization**. -/
theorem existsUnique_isSemiInfGaussBorel_iff_forall_isUnit_det_semiInfTrunc (M : Matrix ℕ ℕ R) :
    (∃! p : Matrix ℕ ℕ R × (ℕ → R) × Matrix ℕ ℕ R,
      M.IsSemiInfGaussBorel p.1 p.2.1 p.2.2) ↔ ∀ n, IsUnit (M.semiInfTrunc n).det := by
  refine ⟨fun ⟨⟨_, _, _⟩, hGB, _⟩ n ↦ hGB.isUnit_det_semiInfTrunc n, fun hdet ↦ ?_⟩
  obtain ⟨S, h, Sbar, hGB⟩ :=
    (exists_isSemiInfGaussBorel_iff_forall_isUnit_det_semiInfTrunc M).mpr hdet
  refine ⟨⟨S, h, Sbar⟩, hGB, ?_⟩
  rintro ⟨S', h', Sbar'⟩ hGB'; obtain ⟨rfl, rfl, rfl⟩ := hGB'.unique hGB; rfl

end CommRing

section Field

variable {K : Type*} [Field K] {M S Sbar : Matrix ℕ ℕ K} {h : ℕ → K}
/-- Over a field, `h (n + 1) = (M.semiInfTrunc (n + 1)).det / (M.semiInfTrunc n).det`. -/
theorem IsSemiInfGaussBorel.diag_succ_eq_div (hGB : M.IsSemiInfGaussBorel S h Sbar) (n : ℕ) :
    h (n + 1) = (M.semiInfTrunc (n + 1)).det / (M.semiInfTrunc n).det := by
  rw [hGB.det_semiInfTrunc_succ n, mul_div_cancel_left₀ _ (hGB.isUnit_det_semiInfTrunc n).ne_zero]
/-- **Projective-limit Gauss–Borel existence criterion over a field**: `M` admits a semi-infinite
Gauss–Borel factorization iff `(M.semiInfTrunc n).det ≠ 0` for all `n : ℕ`. -/
theorem exists_isSemiInfGaussBorel_iff_forall_det_semiInfTrunc_ne_zero (M : Matrix ℕ ℕ K) :
    (∃ S h Sbar, M.IsSemiInfGaussBorel S h Sbar) ↔ ∀ n, (M.semiInfTrunc n).det ≠ 0 := by
  simp only [exists_isSemiInfGaussBorel_iff_forall_isUnit_det_semiInfTrunc, isUnit_iff_ne_zero]
/-- **Unique-existence criterion for semi-infinite Gauss–Borel factorization over a field**. -/
theorem existsUnique_isSemiInfGaussBorel_iff_forall_det_semiInfTrunc_ne_zero (M : Matrix ℕ ℕ K) :
    (∃! p : Matrix ℕ ℕ K × (ℕ → K) × Matrix ℕ ℕ K,
      M.IsSemiInfGaussBorel p.1 p.2.1 p.2.2) ↔ ∀ n, (M.semiInfTrunc n).det ≠ 0 := by
  simp only [existsUnique_isSemiInfGaussBorel_iff_forall_isUnit_det_semiInfTrunc,
    isUnit_iff_ne_zero]

end Field

/-! #### Coordinate projection, zero-padding, rectangular sandwich, and ABC truncated inverse -/

section CoordinateProjectionAndABC

/-- Order-`(n + 1)` coordinate projection `Π_n = diagonal (fun k ↦ if k ≤ n then 1 else 0)`. -/
def semiInfCoordProj (R : Type*) [Zero R] [One R] (n : ℕ) : Matrix ℕ ℕ R :=
  diagonal fun k ↦ if k ≤ n then 1 else 0
/-- Definitional unfolding of `Matrix.semiInfCoordProj`. -/
theorem semiInfCoordProj_def (R : Type*) [Zero R] [One R] (n : ℕ) :
    semiInfCoordProj R n = diagonal fun k ↦ if k ≤ n then 1 else 0 := by rfl
/-- Diagonal entry formula for `Matrix.semiInfCoordProj`. -/
@[simp, grind =] theorem semiInfCoordProj_apply_diag (R : Type*) [Zero R] [One R] (n k : ℕ) :
    semiInfCoordProj R n k k = if k ≤ n then 1 else 0 := by
  rw [semiInfCoordProj_def, diagonal_apply_eq]
/-- Off-diagonal entries of `Matrix.semiInfCoordProj` vanish. -/
theorem semiInfCoordProj_apply_ne (R : Type*) [Zero R] [One R] (n : ℕ) {i j : ℕ} (hij : i ≠ j) :
    semiInfCoordProj R n i j = 0 := by
  rw [semiInfCoordProj_def, diagonal_apply_ne _ hij]
/-- `semiInfCoordProj R n` has finite rows. -/
@[simp] theorem hasFiniteRows_semiInfCoordProj (R : Type*) [Zero R] [One R] (n : ℕ) :
    (semiInfCoordProj R n).HasFiniteRows := by
  rw [semiInfCoordProj_def]; exact hasFiniteRows_diagonal _
/-- `semiInfCoordProj R n` has finite columns. -/
@[simp] theorem hasFiniteCols_semiInfCoordProj (R : Type*) [Zero R] [One R] (n : ℕ) :
    (semiInfCoordProj R n).HasFiniteCols := by
  rw [semiInfCoordProj_def]; exact hasFiniteCols_diagonal _
/-- Coordinate projection is idempotent under `Matrix.supportMul`. -/
@[simp] theorem semiInfCoordProj_supportMul_self (R : Type*) [NonAssocSemiring R] (n : ℕ) :
    (semiInfCoordProj R n).supportMul (semiInfCoordProj R n) = semiInfCoordProj R n := by
  rw [semiInfCoordProj_def, diagonal_supportMul_diagonal]; congr 1; ext k
  by_cases hk : k ≤ n <;> simp [hk]
/-- Zero-padded semi-infinite extension `ι_n(B) : Matrix ℕ ℕ R` of `B`. -/
def semiInfZeroPad {R : Type*} [Zero R] {n : ℕ}
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Matrix ℕ ℕ R :=
  Matrix.of fun i j ↦
    if hi : i < n + 1 then if hj : j < n + 1 then B ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0
/-- Definitional unfolding of `Matrix.semiInfZeroPad`. -/
theorem semiInfZeroPad_def {R : Type*} [Zero R] {n : ℕ}
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    semiInfZeroPad B = Matrix.of fun i j ↦
      if hi : i < n + 1 then if hj : j < n + 1 then B ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0 := by rfl
/-- Entrywise formula for `Matrix.semiInfZeroPad`. -/
@[simp, grind =] theorem semiInfZeroPad_apply {R : Type*} [Zero R] {n : ℕ}
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i j : ℕ) :
    semiInfZeroPad B i j =
      if hi : i < n + 1 then if hj : j < n + 1 then B ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0 := by rfl
/-- Restricting `semiInfZeroPad B` to its order-`(n + 1)` truncation recovers `B`. -/
@[simp] theorem semiInfTrunc_semiInfZeroPad {R : Type*} [Zero R] {n : ℕ}
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : (semiInfZeroPad B).semiInfTrunc n = B := by
  ext i j; simp [semiInfZeroPad_apply, i.isLt, j.isLt]
/-- `semiInfZeroPad B` has finite rows. -/
@[simp] theorem hasFiniteRows_semiInfZeroPad {R : Type*} [Zero R] {n : ℕ}
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : (semiInfZeroPad B).HasFiniteRows := fun _ ↦
  (Finset.range (n + 1)).finite_toSet.subset fun _ hj ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra hge; exact hj (by simp [hge])
/-- `semiInfZeroPad B` has finite columns. -/
@[simp] theorem hasFiniteCols_semiInfZeroPad {R : Type*} [Zero R] {n : ℕ}
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : (semiInfZeroPad B).HasFiniteCols := fun _ ↦
  (Finset.range (n + 1)).finite_toSet.subset fun _ hi ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra hge; exact hi (by simp [hge])
/-- Zero-padding the `(n + 1) × (n + 1)` identity matrix yields `semiInfCoordProj R n`. -/
@[simp] theorem semiInfZeroPad_one_eq_semiInfCoordProj (R : Type*) [Zero R] [One R] (n : ℕ) :
    semiInfZeroPad (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) = semiInfCoordProj R n := by
  ext i j; by_cases hij : i = j
  · subst hij; by_cases hi : i ≤ n <;> simp [hi]
  · simp [semiInfCoordProj_def, hij]
private lemma supportMul_semiInfZeroPad_apply {α R : Type*} [NonUnitalNonAssocSemiring R] {n : ℕ}
    (X : Matrix α ℕ R) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i : α) (q : ℕ) :
    (X.supportMul (semiInfZeroPad B)) i q =
      if hq : q < n + 1 then ∑ p : Fin (n + 1), X i p.1 * B p ⟨q, hq⟩ else 0 := by
  have hsub : {p : ℕ | semiInfZeroPad B p q ≠ 0} ⊆ (Finset.range (n + 1) : Set ℕ) := fun _ hp ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra hge; exact hp (by simp [hge])
  rw [supportMul_apply_eq_sum_of_colSupport_subset hsub]
  split_ifs with hq
  · rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [p.isLt, hq]
  · exact Finset.sum_eq_zero fun _ _ ↦ by simp [hq]
private lemma semiInfZeroPad_supportMul_apply {γ R : Type*} [NonUnitalNonAssocSemiring R] {n : ℕ}
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Y : Matrix ℕ γ R) (p : ℕ) (l : γ) :
    ((semiInfZeroPad B).supportMul Y) p l =
      if hp : p < n + 1 then ∑ q : Fin (n + 1), B ⟨p, hp⟩ q * Y q.1 l else 0 := by
  have hsub : {q : ℕ | semiInfZeroPad B p q ≠ 0} ⊆ (Finset.range (n + 1) : Set ℕ) := fun _ hq ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra hge; exact hq (by simp [hge])
  rw [supportMul_apply_eq_sum_of_rowSupport_subset hsub]
  split_ifs with hp
  · rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun q _ ↦ by simp [hp, q.isLt]
  · exact Finset.sum_eq_zero fun _ _ ↦ by simp [hp]
/-- Zero-padding is multiplicative under `Matrix.supportMul`. -/
@[simp] theorem semiInfZeroPad_supportMul_semiInfZeroPad {R : Type*} [NonUnitalNonAssocSemiring R]
    {n : ℕ} (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    (semiInfZeroPad X).supportMul (semiInfZeroPad Y) = semiInfZeroPad (X * Y) := by
  ext i j; rw [supportMul_semiInfZeroPad_apply, semiInfZeroPad_apply]
  split_ifs with hj hi hi
  · rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun p _ ↦ by simp [hi, p.isLt]
  · exact Finset.sum_eq_zero fun _ _ ↦ by simp [hi]
  all_goals rfl
/-- First `n + 1` columns of a rectangular matrix `X : Matrix α ℕ R`. -/
@[expose] def semiInfColTrunc {α R : Type*} (X : Matrix α ℕ R) (n : ℕ) :
    Matrix α (Fin (n + 1)) R :=
  Matrix.of fun i j ↦ X i j.1
/-- Definitional unfolding of `Matrix.semiInfColTrunc`. -/
theorem semiInfColTrunc_def {α R : Type*} (X : Matrix α ℕ R) (n : ℕ) :
    X.semiInfColTrunc n = Matrix.of fun i j ↦ X i j.1 := by rfl
/-- Entrywise formula for `Matrix.semiInfColTrunc`. -/
@[simp, grind =] theorem semiInfColTrunc_apply {α R : Type*} (X : Matrix α ℕ R) (n : ℕ) (i : α)
    (j : Fin (n + 1)) : X.semiInfColTrunc n i j = X i j.1 := by rfl
/-- First `n + 1` rows of a rectangular matrix `Y : Matrix ℕ γ R`. -/
@[expose] def semiInfRowTrunc {γ R : Type*} (Y : Matrix ℕ γ R) (n : ℕ) :
    Matrix (Fin (n + 1)) γ R :=
  Matrix.of fun i j ↦ Y i.1 j
/-- Definitional unfolding of `Matrix.semiInfRowTrunc`. -/
theorem semiInfRowTrunc_def {γ R : Type*} (Y : Matrix ℕ γ R) (n : ℕ) :
    Y.semiInfRowTrunc n = Matrix.of fun i j ↦ Y i.1 j := by rfl
/-- Entrywise formula for `Matrix.semiInfRowTrunc`. -/
@[simp, grind =] theorem semiInfRowTrunc_apply {γ R : Type*} (Y : Matrix ℕ γ R) (n : ℕ)
    (i : Fin (n + 1)) (j : γ) : Y.semiInfRowTrunc n i j = Y i.1 j := by rfl
/-- **Rectangular zero-padded sandwich identity (left association)**:
`(X.supportMul (semiInfZeroPad B)).supportMul Y = X.semiInfColTrunc n * B * Y.semiInfRowTrunc n`. -/
theorem supportMul_semiInfZeroPad_supportMul {α γ R : Type*} [NonUnitalSemiring R] {n : ℕ}
    (X : Matrix α ℕ R) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Y : Matrix ℕ γ R) :
    (X.supportMul (semiInfZeroPad B)).supportMul Y =
      X.semiInfColTrunc n * B * Y.semiInfRowTrunc n := by
  ext i l
  have hsubQ : {q : ℕ | (X.supportMul (semiInfZeroPad B)) i q ≠ 0} ⊆
      (Finset.range (n + 1) : Set ℕ) := fun _ hq ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra hge
    exact hq (by rw [supportMul_semiInfZeroPad_apply, dite_eq_right hge])
  rw [supportMul_apply_eq_sum_of_rowSupport_subset hsubQ, ← Fin.sum_univ_eq_sum_range,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [supportMul_semiInfZeroPad_apply, dite_eq_left q.isLt]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_assoc]
/-- **Rectangular zero-padded sandwich identity (right association)**:
`X.supportMul ((semiInfZeroPad B).supportMul Y) = X.semiInfColTrunc n * B * Y.semiInfRowTrunc n`. -/
theorem supportMul_semiInfZeroPad_supportMul_right {α γ R : Type*} [NonUnitalSemiring R] {n : ℕ}
    (X : Matrix α ℕ R) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Y : Matrix ℕ γ R) :
    X.supportMul ((semiInfZeroPad B).supportMul Y) =
      X.semiInfColTrunc n * B * Y.semiInfRowTrunc n := by
  ext i l
  have hsubP : {p : ℕ | ((semiInfZeroPad B).supportMul Y) p l ≠ 0} ⊆
      (Finset.range (n + 1) : Set ℕ) := fun _ hp ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra hge
    exact hp (by rw [semiInfZeroPad_supportMul_apply, dite_eq_right hge])
  rw [supportMul_apply_eq_sum_of_colSupport_subset hsubP, ← Fin.sum_univ_eq_sum_range,
    Matrix.mul_apply]
  simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [semiInfZeroPad_supportMul_apply, dite_eq_left p.isLt, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_assoc]
/-- **Coordinate projection sandwich identity**:
`(X.supportMul (semiInfCoordProj R n)).supportMul Y = X.semiInfColTrunc n * Y.semiInfRowTrunc n`. -/
theorem supportMul_semiInfCoordProj_supportMul {α γ R : Type*} [Semiring R] (n : ℕ)
    (X : Matrix α ℕ R) (Y : Matrix ℕ γ R) :
    (X.supportMul (semiInfCoordProj R n)).supportMul Y =
      X.semiInfColTrunc n * Y.semiInfRowTrunc n := by
  rw [← semiInfZeroPad_one_eq_semiInfCoordProj R n, supportMul_semiInfZeroPad_supportMul,
    Matrix.mul_one]

section CommRing

variable {R : Type*} [CommRing R] {M S Sbar : Matrix ℕ ℕ R} {h : ℕ → R}
/-- Right-projecting `Sbarᵀ` onto the first `n + 1` coordinates gives
`semiInfZeroPad ((Sbar.semiInfTrunc n)ᵀ)`. -/
theorem IsSemiInfGaussBorel.transpose_supportMul_semiInfCoordProj
    (hGB : M.IsSemiInfGaussBorel S h Sbar) (n : ℕ) :
    Sbarᵀ.supportMul (semiInfCoordProj R n) = semiInfZeroPad (Sbar.semiInfTrunc n)ᵀ := by
  ext i j
  rw [semiInfCoordProj_def, supportMul_diagonal_apply, transpose_apply, semiInfZeroPad_apply]
  split_ifs with hj hi hj' <;> try omega
  · simp
  · rw [mul_one, hGB.isUnitLowerTriangular_right.apply_of_lt (by omega : j < i)]
  all_goals rw [mul_zero]
/-- Left-projecting `(diagonal (Ring.inverse ∘ h)).supportMul S` onto the first `n + 1` coordinates
gives `semiInfZeroPad (diagonal (fun i ↦ Ring.inverse (h i.1)) * S.semiInfTrunc n)`. -/
theorem IsSemiInfGaussBorel.semiInfCoordProj_supportMul_diag_inv_supportMul
    (hGB : M.IsSemiInfGaussBorel S h Sbar) (n : ℕ) :
    (semiInfCoordProj R n).supportMul ((diagonal fun k ↦ Ring.inverse (h k)).supportMul S) =
      semiInfZeroPad
        (diagonal (fun i : Fin (n + 1) ↦ Ring.inverse (h i.1)) * S.semiInfTrunc n) := by
  ext i j
  rw [semiInfCoordProj_def, diagonal_supportMul_apply, diagonal_supportMul_apply,
    semiInfZeroPad_apply]
  split_ifs with hi hi' hj <;> try omega
  · rw [one_mul, Matrix.diagonal_mul]; rfl
  · rw [one_mul, hGB.isUnitLowerTriangular_left.apply_of_lt (by omega : i < j), mul_zero]
  · rw [zero_mul]
/-- **Aitken–Berg–Collar truncated inverse identity over a commutative ring**:
`(Sbarᵀ.supportMul (semiInfCoordProj R n)).supportMul`
`((diagonal (fun k ↦ Ring.inverse (h k))).supportMul S) = semiInfZeroPad (M.semiInfTrunc n)⁻¹`. -/
theorem IsSemiInfGaussBorel.abc_truncated_inv (hGB : M.IsSemiInfGaussBorel S h Sbar) (n : ℕ) :
    (Sbarᵀ.supportMul (semiInfCoordProj R n)).supportMul
      ((diagonal fun k ↦ Ring.inverse (h k)).supportMul S) =
      semiInfZeroPad (M.semiInfTrunc n)⁻¹ := by
  have hproj :
      (semiInfZeroPad (Sbar.semiInfTrunc n)ᵀ).supportMul
        ((semiInfCoordProj R n).supportMul ((diagonal fun k ↦ Ring.inverse (h k)).supportMul S)) =
        (semiInfZeroPad (Sbar.semiInfTrunc n)ᵀ).supportMul
          ((diagonal fun k ↦ Ring.inverse (h k)).supportMul S) := by
    ext i l; rw [semiInfZeroPad_supportMul_apply, semiInfZeroPad_supportMul_apply]
    split_ifs with hi
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hq : q.1 ≤ n := Nat.lt_succ_iff.mp q.isLt
      rw [semiInfCoordProj_def, diagonal_supportMul_apply,
        ite_eq_left_iff.mpr fun h' ↦ False.elim (h' hq), one_mul]
    · rfl
  rw [hGB.transpose_supportMul_semiInfCoordProj n, ← hproj,
    hGB.semiInfCoordProj_supportMul_diag_inv_supportMul n, semiInfZeroPad_supportMul_semiInfZeroPad,
    (hGB.semiInfTrunc n).inv_eq, transpose_nonsing_inv,
    inv_eq_right_inv ((hGB.isUnitLowerTriangular_right.semiInfTrunc n).transpose.inv_mul),
    inv_eq_right_inv ((hGB.isUnitLowerTriangular_left.semiInfTrunc n).inv_mul), Matrix.mul_assoc]

end CommRing

section Field

variable {K : Type*} [Field K] {M S Sbar : Matrix ℕ ℕ K} {h : ℕ → K}
/-- **Aitken–Berg–Collar truncated inverse identity over a field**:
`(Sbarᵀ.supportMul (semiInfCoordProj K n)).supportMul ((diagonal (fun k ↦ (h k)⁻¹)).supportMul S) =`
`semiInfZeroPad (M.semiInfTrunc n)⁻¹`. -/
theorem IsSemiInfGaussBorel.abc_truncated_inv_field
    (hGB : M.IsSemiInfGaussBorel S h Sbar) (n : ℕ) :
    (Sbarᵀ.supportMul (semiInfCoordProj K n)).supportMul
      ((diagonal fun k ↦ (h k)⁻¹).supportMul S) =
      semiInfZeroPad (M.semiInfTrunc n)⁻¹ := by
  have hinv : (fun k ↦ (h k)⁻¹) = fun k ↦ Ring.inverse (h k) := by
    ext k; rw [Ring.inverse_eq_inv']
  rw [hinv]; exact hGB.abc_truncated_inv n

end Field

end CoordinateProjectionAndABC

end SemiInfGaussBorel

/-! ### 4. Concrete benchmark witnesses over `ℚ` -/

section Witnesses

private def ratGeomLower (c : ℚ) : Matrix ℕ ℕ ℚ :=
  Matrix.of fun i j ↦ if j ≤ i then (-c) ^ (i - j) else 0

private def ratBidiagLower (c : ℚ) : Matrix ℕ ℕ ℚ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = j + 1 then c else 0

private lemma isUnitLowerTriangular_ratGeomLower (c : ℚ) :
    (ratGeomLower c).IsUnitLowerTriangular :=
  (isUnitLowerTriangular_def _).mpr ⟨fun i j hij ↦ by
    have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
    simp [ratGeomLower, show ¬ j ≤ i by omega], fun _ ↦ by simp [ratGeomLower]⟩

private lemma ratGeomLower_supportMul_ratBidiagLower (c : ℚ) :
    (ratGeomLower c).supportMul (ratBidiagLower c) = 1 := by
  ext i j
  have hsub : {k : ℕ | ratBidiagLower c k j ≠ 0} ⊆ ({j, j + 1} : Finset ℕ) := fun k hk ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    by_cases hk1 : k = j
    · exact Or.inl hk1
    · by_cases hk2 : k = j + 1
      · exact Or.inr hk2
      · exfalso; apply hk; simp [ratBidiagLower, hk1, hk2]
  rw [supportMul_apply_eq_sum_of_colSupport_subset hsub, Finset.sum_pair (by omega : j ≠ j + 1)]
  simp only [ratGeomLower, ratBidiagLower, of_apply, Matrix.one_apply, ite_true, mul_one,
    show j + 1 ≠ j by omega, ite_false]
  split_ifs with h1 h2 h3 <;> try omega
  · have hpow : (-c) ^ (i - j) = (-c) ^ (i - (j + 1)) * (-c) := by
      rw [← pow_succ]; congr 1; omega
    rw [hpow]; ring
  · simp_all
  · simp

/-- **Explicit nonsymmetric tridiagonal semi-infinite Gauss–Borel benchmark over `ℚ`**:
for `M_{i, i} = 7 i + 1`, `M_{i, i+1} = 3(i + 1)`, `M_{j+1, j} = 2(j + 1)` (zero elsewhere),
`S_{i, j} = (-2)^{i - j}`, `Sbar_{i, j} = (-3)^{i - j}` (`j ≤ i`), and `h k = k + 1`, we have
`M ≠ Mᵀ`, `S ≠ Sbar`, and `M.IsSemiInfGaussBorel S h Sbar`. -/
theorem exists_nonsymm_tridiagonal_isSemiInfGaussBorel_rat :
    ∃ M S Sbar : Matrix ℕ ℕ ℚ, ∃ h : ℕ → ℚ,
      M ≠ Mᵀ ∧ S ≠ Sbar ∧ M.IsSemiInfGaussBorel S h Sbar := by
  let M : Matrix ℕ ℕ ℚ := Matrix.of fun i j ↦
    if i = j then (7 : ℚ) * (i : ℚ) + 1
    else if j = i + 1 then 3 * ((i : ℚ) + 1)
    else if i = j + 1 then 2 * ((j : ℚ) + 1)
    else 0
  let S : Matrix ℕ ℕ ℚ := ratGeomLower 2
  let Sbar : Matrix ℕ ℕ ℚ := ratGeomLower 3
  let h : ℕ → ℚ := fun k ↦ (k : ℚ) + 1
  have hS : S.IsUnitLowerTriangular := isUnitLowerTriangular_ratGeomLower 2
  have hSbar : Sbar.IsUnitLowerTriangular := isUnitLowerTriangular_ratGeomLower 3
  have hSinv : S.semiInfUnitLowerInv = ratBidiagLower 2 :=
    (hS.eq_semiInfUnitLowerInv_of_supportMul_eq_one (ratGeomLower_supportMul_ratBidiagLower 2)).symm
  have hSbarinv : Sbar.semiInfUnitLowerInv = ratBidiagLower 3 :=
    (hSbar.eq_semiInfUnitLowerInv_of_supportMul_eq_one
      (ratGeomLower_supportMul_ratBidiagLower 3)).symm
  have hM : M =
      S.semiInfUnitLowerInv.supportMul ((diagonal h).supportMul (Sbar.semiInfUnitLowerInv)ᵀ) := by
    rw [hSinv, hSbarinv]; ext i j
    have hsub : {k : ℕ | ratBidiagLower 2 i k ≠ 0} ⊆ ({i - 1, i} : Finset ℕ) := fun k hk ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      by_cases hk2 : k = i
      · exact Or.inr hk2
      · by_cases hk1 : k = i - 1
        · exact Or.inl hk1
        · exfalso; apply hk; have hi : i ≠ k + 1 := by omega
          simp [ratBidiagLower, Ne.symm hk2, hi]
    rw [supportMul_apply_eq_sum_of_rowSupport_subset hsub]
    rcases i with _ | m
    · simp only [Nat.zero_sub, Finset.insert_eq_of_mem (Finset.mem_singleton.mpr rfl),
        Finset.sum_singleton, diagonal_supportMul_apply, transpose_apply]
      rcases j with _ | _ | j' <;> simp [M, h, ratBidiagLower]
    · rw [Finset.sum_pair (by omega : m + 1 - 1 ≠ m + 1)]
      simp only [Nat.add_sub_cancel, diagonal_supportMul_apply, transpose_apply, M, h,
        ratBidiagLower,
        of_apply]
      split_ifs <;> try omega
      all_goals subst_vars; push_cast; ring
  refine ⟨M, S, Sbar, h, fun hEq ↦ ?_, fun hEq ↦ ?_, hS, hSbar,
    fun _ ↦ Ne.isUnit (by positivity), hM⟩
  · have h01 := congrFun (congrFun hEq 0) 1; norm_num [M, transpose_apply] at h01
  · have h10 := congrFun (congrFun hEq 1) 0; norm_num [S, Sbar, ratGeomLower] at h10

/-- **Semi-infinite permutation failure witness over `ℚ`**: swapping indices `1` and `2` gives
an involutive permutation matrix `P` (`P.supportMul P = 1`) with `(P.semiInfTrunc 0).det = 1` and
`(P.semiInfTrunc 1).det = 0`, so `P` admits no semi-infinite Gauss–Borel factorization. -/
theorem supportMul_self_and_not_exists_isSemiInfGaussBorel_swap_one_two_rat :
    let P : Matrix ℕ ℕ ℚ := Matrix.of fun i j ↦
      if (if i = 1 then 2 else if i = 2 then 1 else i) = j then 1 else 0
    P.supportMul P = 1 ∧ (P.semiInfTrunc 0).det = 1 ∧ (P.semiInfTrunc 1).det = 0 ∧
      ¬ ∃ S h Sbar, P.IsSemiInfGaussBorel S h Sbar := by
  dsimp only
  let P : Matrix ℕ ℕ ℚ := Matrix.of fun i j ↦
    if (if i = 1 then 2 else if i = 2 then 1 else i) = j then 1 else 0
  have hPP : P.supportMul P = 1 := by
    ext i j
    rw [supportMul_apply,
      finsum_eq_single _ (if i = 1 then 2 else if i = 2 then 1 else i) fun k hk ↦ ?_]
    · simp only [P, of_apply, ite_true, one_mul, Matrix.one_apply]
      by_cases hi1 : i = 1 <;> by_cases hi2 : i = 2 <;>
        by_cases hj1 : j = 1 <;> by_cases hj2 : j = 2 <;> simp [hi1, hi2, hj1, hj2]
    · have hPik : P i k = 0 := by
        simp only [P, of_apply, ite_eq_right_iff]; intro hik; exact False.elim (hk hik.symm)
      rw [hPik, zero_mul]
  have hdet0 : (P.semiInfTrunc 0).det = 1 := by rw [det_fin_one]; simp [P]
  have hdet1 : (P.semiInfTrunc 1).det = 0 := by rw [det_fin_two]; simp [P]
  refine ⟨hPP, hdet0, hdet1, ?_⟩
  rw [exists_isSemiInfGaussBorel_iff_forall_det_semiInfTrunc_ne_zero]; push Not; exact ⟨1, hdet1⟩

end Witnesses

end Matrix
