module

public import PaperLib.Optimization.BigM.IntervalOverlap
public import PaperLib.Optimization.IntegerProgramming.UnitCommitment.MatrixSum

/-!
# Conservative Index-Aggregation Operators and Partition-Overlap Matrices

Reusable optimization infrastructure for positive-support matrix aggregation operators,
conservative (column-stochastic) index-aggregation matrices, and canonical partition-overlap
matrices built over `Mathlib` matrices and `Optimization.exactOverlapFraction`.

## Main declarations

- **Positive-support index sets**: `PaperLib.Optimization.aggRowSupport`,
  `PaperLib.Optimization.aggColSupport`, `PaperLib.Optimization.aggActivePairs`,
  `PaperLib.Optimization.mem_aggRowSupport`, `PaperLib.Optimization.mem_aggColSupport`,
  `PaperLib.Optimization.mem_aggActivePairs`,
  `PaperLib.Optimization.mem_aggRowSupport_iff_mem_aggColSupport`,
  `PaperLib.Optimization.aggRowSupport_transpose`,
  `PaperLib.Optimization.aggColSupport_transpose`.
- **Filtered aggregation operators**: `PaperLib.Optimization.aggRow`,
  `PaperLib.Optimization.aggCol`, algebraic linearity (`PaperLib.Optimization.aggRow_zero`,
  `PaperLib.Optimization.aggCol_zero`, `PaperLib.Optimization.aggRow_add`,
  `PaperLib.Optimization.aggCol_add`, `PaperLib.Optimization.aggRow_sub`,
  `PaperLib.Optimization.aggCol_sub`, `PaperLib.Optimization.aggRow_neg`,
  `PaperLib.Optimization.aggCol_neg`, `PaperLib.Optimization.aggRow_smul`,
  `PaperLib.Optimization.aggCol_smul`), order preservation (`PaperLib.Optimization.aggRow_nonneg`,
  `PaperLib.Optimization.aggCol_nonneg`, `PaperLib.Optimization.aggRow_mono`,
  `PaperLib.Optimization.aggCol_mono`), bridges to `Matrix.mulVec` and `Matrix.vecMul`
  (`PaperLib.Optimization.aggRow_eq_mulVec`, `PaperLib.Optimization.aggCol_eq_vecMul`), superset
  filter invariance (`PaperLib.Optimization.sum_filter_pos_eq_aggRow`), and the adjoint pairing
  identity (`PaperLib.Optimization.sum_mul_aggRow_eq_sum_aggCol_mul`).
- **Conservative index-aggregation matrices**: `PaperLib.Optimization.IsConservativeAgg`,
  `PaperLib.Optimization.IsConservativeAgg.nonneg`,
  `PaperLib.Optimization.IsConservativeAgg.colSum_eq_one`,
  `PaperLib.Optimization.IsConservativeAgg.le_one`,
  `PaperLib.Optimization.sum_aggRow_eq_sum_of_isConservativeAgg`,
  `PaperLib.Optimization.sum_rowSum_eq_card_of_isConservativeAgg`,
  `PaperLib.Optimization.aggCol_one_of_isConservativeAgg`,
  `PaperLib.Optimization.convex_isConservativeAgg`, `PaperLib.Optimization.IsConservativeAgg.mul`,
  `PaperLib.Optimization.isConservativeAgg_one`.
- **Canonical partition-overlap matrices and uniform grids**:
  `PaperLib.Optimization.partitionOverlapMatrix`,
  `PaperLib.Optimization.partitionOverlapMatrix_nonneg`,
  `PaperLib.Optimization.partitionOverlapMatrix_le_one`,
  `PaperLib.Optimization.isConservativeAgg_partitionOverlapMatrix`,
  `PaperLib.Optimization.sum_aggRow_partitionOverlapMatrix`,
  `PaperLib.Optimization.uniformPartition`, `PaperLib.Optimization.uniformPartition_strictMono`,
  `PaperLib.Optimization.uniformPartition_mono`, `PaperLib.Optimization.uniformPartition_zero`,
  `PaperLib.Optimization.uniformPartition_last`,
  `PaperLib.Optimization.isConservativeAgg_partitionOverlapMatrix_uniform`.
- **Non-vacuity and sharpness witnesses**: private exact `3 × 4` inhomogeneous uniform
  partition-overlap matrix witness, non-unit column sum failure
  (`PaperLib.Optimization.not_isConservativeAgg_const_one`), negative-entry column-sum-one failure
  (`PaperLib.Optimization.not_isConservativeAgg_neg_entry`), and horizon-coverage sharpness
  (`PaperLib.Optimization.sharpness_partitionOverlap_uncovered`).
-/

public section

open scoped Matrix

namespace PaperLib.Optimization

/-! ### Positive-support sets -/

section Supports

variable {P T R : Type*}

/-- Finite set of column indices `τ : T` where row `p` of `M` is strictly positive (`0 < M p τ`).
-/
@[expose]
noncomputable def aggRowSupport [Fintype T] [Zero R] [LT R] (M : Matrix P T R) (p : P) :
    Finset T :=
  @Finset.filter T (fun τ ↦ 0 < M p τ) (Classical.decPred _) Finset.univ

/-- Finite set of row indices `p : P` where column `τ` of `M` is strictly positive (`0 < M p τ`).
-/
@[expose]
noncomputable def aggColSupport [Fintype P] [Zero R] [LT R] (M : Matrix P T R) (τ : T) :
    Finset P :=
  @Finset.filter P (fun p ↦ 0 < M p τ) (Classical.decPred _) Finset.univ

/-- Finite set of index pairs `(p, τ) : P × T` where `0 < M p τ`. -/
@[expose]
noncomputable def aggActivePairs [Fintype P] [Fintype T] [Zero R] [LT R] (M : Matrix P T R) :
    Finset (P × T) :=
  @Finset.filter (P × T) (fun x ↦ 0 < M x.1 x.2) (Classical.decPred _) Finset.univ

lemma aggRowSupport_def [Fintype T] [Zero R] [LT R] (M : Matrix P T R) (p : P) :
    aggRowSupport M p = @Finset.filter T (fun τ ↦ 0 < M p τ) (Classical.decPred _) Finset.univ :=
  rfl

lemma aggColSupport_def [Fintype P] [Zero R] [LT R] (M : Matrix P T R) (τ : T) :
    aggColSupport M τ = @Finset.filter P (fun p ↦ 0 < M p τ) (Classical.decPred _) Finset.univ :=
  rfl

lemma aggActivePairs_def [Fintype P] [Fintype T] [Zero R] [LT R] (M : Matrix P T R) :
    aggActivePairs M =
      @Finset.filter (P × T) (fun x ↦ 0 < M x.1 x.2) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
lemma mem_aggRowSupport [Fintype T] [Zero R] [LT R] (M : Matrix P T R) (p : P) (τ : T) :
    τ ∈ aggRowSupport M p ↔ 0 < M p τ := by
  classical
  rw [aggRowSupport_def, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ τ)

@[simp, grind =]
lemma mem_aggColSupport [Fintype P] [Zero R] [LT R] (M : Matrix P T R) (p : P) (τ : T) :
    p ∈ aggColSupport M τ ↔ 0 < M p τ := by
  classical
  rw [aggColSupport_def, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ p)

@[simp, grind =]
lemma mem_aggActivePairs [Fintype P] [Fintype T] [Zero R] [LT R]
    (M : Matrix P T R) (x : P × T) :
    x ∈ aggActivePairs M ↔ 0 < M x.1 x.2 := by
  classical
  rw [aggActivePairs_def, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ x)

/-- Row positive support at `p` and column positive support at `τ` detect the same entries. -/
theorem mem_aggRowSupport_iff_mem_aggColSupport [Fintype P] [Fintype T] [Zero R] [LT R]
    (M : Matrix P T R) (p : P) (τ : T) :
    τ ∈ aggRowSupport M p ↔ p ∈ aggColSupport M τ := by
  simp only [mem_aggRowSupport, mem_aggColSupport]

@[simp, grind =]
lemma aggRowSupport_transpose [Fintype P] [Zero R] [LT R] (M : Matrix P T R) (τ : T) :
    aggRowSupport Mᵀ τ = aggColSupport M τ := by
  ext p
  simp [Matrix.transpose_apply]

@[simp, grind =]
lemma aggColSupport_transpose [Fintype T] [Zero R] [LT R] (M : Matrix P T R) (p : P) :
    aggColSupport Mᵀ p = aggRowSupport M p := by
  ext τ
  simp [Matrix.transpose_apply]

end Supports

/-! ### Filtered aggregation operators -/

section AggOperators

variable {P T R : Type*}

/-- Filtered row-aggregation operator summing `M p τ * x τ` over `τ ∈ aggRowSupport M p`. -/
@[expose]
noncomputable def aggRow [Fintype T] [Mul R] [AddCommMonoid R] [LT R]
    (M : Matrix P T R) (x : T → R) (p : P) : R :=
  ∑ τ ∈ aggRowSupport M p, M p τ * x τ

/-- Filtered column-aggregation operator summing `M p τ * y p` over `p ∈ aggColSupport M τ`. -/
@[expose]
noncomputable def aggCol [Fintype P] [Mul R] [AddCommMonoid R] [LT R]
    (M : Matrix P T R) (y : P → R) (τ : T) : R :=
  ∑ p ∈ aggColSupport M τ, M p τ * y p

lemma aggRow_def [Fintype T] [Mul R] [AddCommMonoid R] [LT R]
    (M : Matrix P T R) (x : T → R) (p : P) :
    aggRow M x p = ∑ τ ∈ aggRowSupport M p, M p τ * x τ := rfl

lemma aggCol_def [Fintype P] [Mul R] [AddCommMonoid R] [LT R]
    (M : Matrix P T R) (y : P → R) (τ : T) :
    aggCol M y τ = ∑ p ∈ aggColSupport M τ, M p τ * y p := rfl

@[simp, grind =]
lemma aggRow_transpose [Fintype P] [Mul R] [AddCommMonoid R] [LT R]
    (M : Matrix P T R) (y : P → R) (τ : T) :
    aggRow Mᵀ y τ = aggCol M y τ := by
  simp [aggRow_def, aggCol_def]

@[simp, grind =]
lemma aggCol_transpose [Fintype T] [Mul R] [AddCommMonoid R] [LT R]
    (M : Matrix P T R) (x : T → R) (p : P) :
    aggCol Mᵀ x p = aggRow M x p := by
  simp [aggRow_def, aggCol_def]

@[simp, grind =]
lemma aggRow_zero [Fintype T] [NonUnitalNonAssocSemiring R] [LT R]
    (M : Matrix P T R) (p : P) :
    aggRow M 0 p = 0 := by
  simp [aggRow_def]

@[simp, grind =]
lemma aggCol_zero [Fintype P] [NonUnitalNonAssocSemiring R] [LT R]
    (M : Matrix P T R) (τ : T) :
    aggCol M 0 τ = 0 := by
  simp [aggCol_def]

@[simp, grind =]
lemma aggRow_add [Fintype T] [NonUnitalNonAssocSemiring R] [LT R]
    (M : Matrix P T R) (x₁ x₂ : T → R) (p : P) :
    aggRow M (x₁ + x₂) p = aggRow M x₁ p + aggRow M x₂ p := by
  simp [aggRow_def, mul_add, Finset.sum_add_distrib]

@[simp, grind =]
lemma aggCol_add [Fintype P] [NonUnitalNonAssocSemiring R] [LT R]
    (M : Matrix P T R) (y₁ y₂ : P → R) (τ : T) :
    aggCol M (y₁ + y₂) τ = aggCol M y₁ τ + aggCol M y₂ τ := by
  simp [aggCol_def, mul_add, Finset.sum_add_distrib]

@[simp, grind =]
lemma aggRow_neg [Fintype T] [Ring R] [LT R]
    (M : Matrix P T R) (x : T → R) (p : P) :
    aggRow M (-x) p = -aggRow M x p := by
  simp [aggRow_def, Finset.sum_neg_distrib]

@[simp, grind =]
lemma aggCol_neg [Fintype P] [Ring R] [LT R]
    (M : Matrix P T R) (y : P → R) (τ : T) :
    aggCol M (-y) τ = -aggCol M y τ := by
  simp [aggCol_def, Finset.sum_neg_distrib]

@[simp, grind =]
lemma aggRow_sub [Fintype T] [Ring R] [LT R]
    (M : Matrix P T R) (x₁ x₂ : T → R) (p : P) :
    aggRow M (x₁ - x₂) p = aggRow M x₁ p - aggRow M x₂ p := by
  simp [aggRow_def, mul_sub, Finset.sum_sub_distrib]

@[simp, grind =]
lemma aggCol_sub [Fintype P] [Ring R] [LT R]
    (M : Matrix P T R) (y₁ y₂ : P → R) (τ : T) :
    aggCol M (y₁ - y₂) τ = aggCol M y₁ τ - aggCol M y₂ τ := by
  simp [aggCol_def, mul_sub, Finset.sum_sub_distrib]

@[simp, grind =]
lemma aggRow_smul {S : Type*} [Fintype T] [NonUnitalNonAssocSemiring R] [LT R]
    [DistribSMul S R] [SMulCommClass S R R]
    (M : Matrix P T R) (c : S) (x : T → R) (p : P) :
    aggRow M (c • x) p = c • aggRow M x p := by
  simp [aggRow_def, Finset.smul_sum, mul_smul_comm]

@[simp, grind =]
lemma aggCol_smul {S : Type*} [Fintype P] [NonUnitalNonAssocSemiring R] [LT R]
    [DistribSMul S R] [SMulCommClass S R R]
    (M : Matrix P T R) (c : S) (y : P → R) (τ : T) :
    aggCol M (c • y) τ = c • aggCol M y τ := by
  simp [aggCol_def, Finset.smul_sum, mul_smul_comm]

/-- Filtered row aggregation preserves entrywise nonnegativity, unconditionally in `M` because
every active index satisfies `0 < M p τ`. -/
theorem aggRow_nonneg [Fintype T] [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {M : Matrix P T R} {x : T → R} (hx : ∀ τ, 0 ≤ x τ) (p : P) :
    0 ≤ aggRow M x p :=
  Finset.sum_nonneg fun τ hτ ↦
    mul_nonneg ((mem_aggRowSupport M p τ).mp hτ).le (hx τ)

/-- Filtered column aggregation preserves entrywise nonnegativity, unconditionally in `M`. -/
theorem aggCol_nonneg [Fintype P] [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {M : Matrix P T R} {y : P → R} (hy : ∀ p, 0 ≤ y p) (τ : T) :
    0 ≤ aggCol M y τ :=
  Finset.sum_nonneg fun p hp ↦
    mul_nonneg ((mem_aggColSupport M p τ).mp hp).le (hy p)

/-- Filtered row aggregation is monotone in `x`, unconditionally in `M`. -/
theorem aggRow_mono [Fintype T] [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {M : Matrix P T R} {x₁ x₂ : T → R} (hx : ∀ τ, x₁ τ ≤ x₂ τ) (p : P) :
    aggRow M x₁ p ≤ aggRow M x₂ p :=
  Finset.sum_le_sum fun τ hτ ↦
    mul_le_mul_of_nonneg_left (hx τ) ((mem_aggRowSupport M p τ).mp hτ).le

/-- Filtered column aggregation is monotone in `y`, unconditionally in `M`. -/
theorem aggCol_mono [Fintype P] [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {M : Matrix P T R} {y₁ y₂ : P → R} (hy : ∀ p, y₁ p ≤ y₂ p) (τ : T) :
    aggCol M y₁ τ ≤ aggCol M y₂ τ :=
  Finset.sum_le_sum fun p hp ↦
    mul_le_mul_of_nonneg_left (hy p) ((mem_aggColSupport M p τ).mp hp).le

/-- When `M` is entrywise nonnegative, filtered row aggregation coincides with `Matrix.mulVec`. -/
theorem aggRow_eq_mulVec [Fintype T] [Semiring R] [PartialOrder R]
    {M : Matrix P T R} (hM : ∀ p τ, 0 ≤ M p τ) (x : T → R) :
    aggRow M x = M.mulVec x := by
  classical
  ext p
  rw [aggRow_def, aggRowSupport_def, Matrix.mulVec, dotProduct, Finset.sum_filter]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  split_ifs with hpos
  · rfl
  · have h0 : M p τ = 0 := by
      by_contra hne
      exact hpos (lt_of_le_of_ne (hM p τ) (Ne.symm hne))
    simp [h0]

/-- When `M` is entrywise nonnegative over a commutative semiring, filtered column aggregation
coincides with `Matrix.vecMul`. -/
theorem aggCol_eq_vecMul [Fintype P] [CommSemiring R] [PartialOrder R]
    {M : Matrix P T R} (hM : ∀ p τ, 0 ≤ M p τ) (y : P → R) :
    aggCol M y = Matrix.vecMul y M := by
  classical
  ext τ
  rw [aggCol_def, aggColSupport_def, Matrix.vecMul, dotProduct, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs with hpos
  · exact mul_comm (M p τ) (y p)
  · have h0 : M p τ = 0 := by
      by_contra hne
      exact hpos (lt_of_le_of_ne (hM p τ) (Ne.symm hne))
    simp [h0]

/-- Filtering any superset `S ⊇ aggRowSupport M p` by `0 < M p τ` reproduces `aggRow M x p`. -/
theorem sum_filter_pos_eq_aggRow [Fintype T] [Mul R] [AddCommMonoid R] [LT R]
    {M : Matrix P T R} {x : T → R} {p : P} {S : Finset T}
    [DecidablePred (fun τ ↦ 0 < M p τ)]
    (hsub : aggRowSupport M p ⊆ S) :
    ∑ τ ∈ S.filter (fun τ ↦ 0 < M p τ), M p τ * x τ = aggRow M x p := by
  rw [aggRow_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext τ
  rw [Finset.mem_filter, mem_aggRowSupport]
  exact ⟨fun ⟨_, hpos⟩ ↦ hpos, fun hpos ↦ ⟨hsub ((mem_aggRowSupport M p τ).mpr hpos), hpos⟩⟩

/-- Adjoint identity pairing `y` against `aggRow M x` with `aggCol M y` against `x`. -/
theorem sum_mul_aggRow_eq_sum_aggCol_mul [Fintype P] [Fintype T] [CommSemiring R] [LT R]
    (M : Matrix P T R) (x : T → R) (y : P → R) :
    ∑ p, y p * aggRow M x p = ∑ τ, aggCol M y τ * x τ := by
  classical
  simp only [aggRow_def, aggRowSupport_def, aggCol_def, aggColSupport_def,
    Finset.mul_sum, Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hpos : 0 < M p τ <;> simp [hpos, mul_left_comm, mul_assoc]

/-- The adjoint pairing equals the sum of `y p * M p τ * x τ` over `aggActivePairs M`. -/
theorem sum_mul_aggRow_eq_sum_activePairs [Fintype P] [Fintype T] [CommSemiring R] [LT R]
    (M : Matrix P T R) (x : T → R) (y : P → R) :
    ∑ p, y p * aggRow M x p = ∑ z ∈ aggActivePairs M, y z.1 * (M z.1 z.2 * x z.2) := by
  classical
  simp only [aggRow_def, aggRowSupport_def, aggActivePairs_def, Finset.mul_sum, Finset.sum_filter]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hpos : 0 < M z.1 z.2 <;> simp [hpos]

end AggOperators

/-! ### Conservative index-aggregation matrices -/

section ConservativeAgg

variable {P Q T R : Type*}

/-- A matrix `M : Matrix P T R` is a *conservative index-aggregation matrix* if every entry is
nonnegative and every column sums to `1`. -/
@[expose]
def IsConservativeAgg [Fintype P] [AddCommMonoid R] [One R] [LE R]
    (M : Matrix P T R) : Prop :=
  (∀ p τ, 0 ≤ M p τ) ∧ (∀ τ, PaperLib.UnitCommitment.colSum M τ = 1)

lemma isConservativeAgg_def [Fintype P] [AddCommMonoid R] [One R] [LE R]
    (M : Matrix P T R) :
    IsConservativeAgg M =
      ((∀ p τ, 0 ≤ M p τ) ∧ (∀ τ, PaperLib.UnitCommitment.colSum M τ = 1)) := rfl

@[grind =]
lemma isConservativeAgg_iff [Fintype P] [AddCommMonoid R] [One R] [LE R]
    (M : Matrix P T R) :
    IsConservativeAgg M ↔
      (∀ p τ, 0 ≤ M p τ) ∧ (∀ τ, PaperLib.UnitCommitment.colSum M τ = 1) := Iff.rfl

/-- Every entry of a conservative aggregation matrix is nonnegative. -/
theorem IsConservativeAgg.nonneg [Fintype P] [AddCommMonoid R] [One R] [LE R]
    {M : Matrix P T R} (h : IsConservativeAgg M) (p : P) (τ : T) :
    0 ≤ M p τ :=
  h.1 p τ

/-- Every column of a conservative aggregation matrix sums to `1`. -/
theorem IsConservativeAgg.colSum_eq_one [Fintype P] [AddCommMonoid R] [One R] [LE R]
    {M : Matrix P T R} (h : IsConservativeAgg M) (τ : T) :
    PaperLib.UnitCommitment.colSum M τ = 1 :=
  h.2 τ

/-- Every entry of a conservative aggregation matrix is bounded above by `1`. -/
theorem IsConservativeAgg.le_one [Fintype P] [AddCommMonoid R] [One R] [PartialOrder R]
    [AddLeftMono R] {M : Matrix P T R} (h : IsConservativeAgg M) (p : P) (τ : T) :
    M p τ ≤ 1 := by
  calc
    M p τ ≤ ∑ p' : P, M p' τ :=
      Finset.single_le_sum (fun p' _ ↦ h.nonneg p' τ) (Finset.mem_univ p)
    _ = PaperLib.UnitCommitment.colSum M τ := rfl
    _ = 1 := h.colSum_eq_one τ

/-- Mass conservation: aggregating any fine-grid vector `x : T → R` across a conservative matrix
`M` preserves the total sum `∑ p, aggRow M x p = ∑ τ, x τ`. -/
theorem sum_aggRow_eq_sum_of_isConservativeAgg [Fintype P] [Fintype T]
    [Semiring R] [PartialOrder R] {M : Matrix P T R} (h : IsConservativeAgg M) (x : T → R) :
    ∑ p, aggRow M x p = ∑ τ, x τ := by
  rw [aggRow_eq_mulVec h.nonneg]
  simp_rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [← Finset.sum_mul, ← PaperLib.UnitCommitment.colSum_apply M τ, h.colSum_eq_one τ, one_mul]

/-- The sum of all row sums of a conservative `P × T` matrix equals `|T|` cast into `R`. -/
theorem sum_rowSum_eq_card_of_isConservativeAgg [Fintype P] [Fintype T]
    [NonAssocSemiring R] [LE R] {M : Matrix P T R} (h : IsConservativeAgg M) :
    ∑ p, PaperLib.UnitCommitment.rowSum M p = (Fintype.card T : R) := by
  rw [← PaperLib.UnitCommitment.grandSum_eq_sum_rowSum,
    PaperLib.UnitCommitment.grandSum_eq_sum_colSum]
  simp_rw [h.colSum_eq_one]
  simp

/-- Column aggregation of the all-ones vector by a conservative matrix equals `1` everywhere. -/
theorem aggCol_one_of_isConservativeAgg [Fintype P] [Semiring R] [PartialOrder R]
    {M : Matrix P T R} (h : IsConservativeAgg M) (τ : T) :
    aggCol M 1 τ = 1 := by
  classical
  rw [aggCol_def, aggColSupport_def, Finset.sum_filter]
  have hsum : ∑ p : P, (if 0 < M p τ then M p τ * (1 : P → R) p else 0) =
      ∑ p : P, M p τ := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Pi.one_apply]
    split_ifs with hpos
    · exact mul_one _
    · by_contra hne
      have h0 : M p τ = 0 := by
        by_contra hM0
        exact hpos (lt_of_le_of_ne (h.nonneg p τ) (Ne.symm hM0))
      exact hne h0.symm
  rw [hsum, ← PaperLib.UnitCommitment.colSum_apply M τ, h.colSum_eq_one τ]

/-- The set of conservative aggregation matrices is convex over any ordered semiring `R`. -/
theorem convex_isConservativeAgg [Fintype P] [Semiring R] [PartialOrder R] [IsOrderedRing R] :
    Convex R {M : Matrix P T R | IsConservativeAgg M} := by
  intro M₁ h₁ M₂ h₂ a b ha hb hab
  refine ⟨fun p τ ↦ ?_, fun τ ↦ ?_⟩
  · exact add_nonneg (mul_nonneg ha (h₁.nonneg p τ)) (mul_nonneg hb (h₂.nonneg p τ))
  · simp only [PaperLib.UnitCommitment.colSum_add, PaperLib.UnitCommitment.colSum_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, h₁.colSum_eq_one τ, h₂.colSum_eq_one τ,
      mul_one, hab]

/-- Conservative aggregation matrices are closed under matrix multiplication `M₂ * M₁`. -/
theorem IsConservativeAgg.mul [Fintype Q] [Fintype P]
    [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {M₂ : Matrix Q P R} {M₁ : Matrix P T R}
    (h₂ : IsConservativeAgg M₂) (h₁ : IsConservativeAgg M₁) :
    IsConservativeAgg (M₂ * M₁) := by
  refine ⟨fun q τ ↦ ?_, fun τ ↦ ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (h₂.nonneg q p) (h₁.nonneg p τ)
  · simp only [PaperLib.UnitCommitment.colSum_apply, Matrix.mul_apply]
    rw [Finset.sum_comm]
    have hstep : ∀ p : P, ∑ q : Q, M₂ q p * M₁ p τ = M₁ p τ := fun p ↦ by
      rw [← Finset.sum_mul, ← PaperLib.UnitCommitment.colSum_apply M₂ p,
        h₂.colSum_eq_one p, one_mul]
    simp_rw [hstep]
    exact h₁.colSum_eq_one τ

/-- The identity matrix `1 : Matrix P P R` is conservative whenever `0 ≤ (1 : R)`. -/
theorem isConservativeAgg_one [DecidableEq P] [Fintype P]
    [Semiring R] [PartialOrder R] [ZeroLEOneClass R] :
    IsConservativeAgg (1 : Matrix P P R) := by
  refine ⟨fun p τ ↦ ?_, fun τ ↦ ?_⟩
  · by_cases h : p = τ <;> simp [Matrix.one_apply, h, zero_le_one]
  · simp [PaperLib.UnitCommitment.colSum_apply, Matrix.one_apply]

end ConservativeAgg

/-! ### Canonical partition-overlap matrices and uniform grids -/

section PartitionOverlap

/-- Canonical `P × T` partition-overlap matrix assigning to `(p, τ)` the exact overlap fraction of
the fine cell `[BT τ.castSucc, BT τ.succ]` inside the coarse cell `[BP p.castSucc, BP p.succ]`. -/
@[expose]
noncomputable def partitionOverlapMatrix {P T : ℕ}
    (BP : Fin (P + 1) → ℝ) (BT : Fin (T + 1) → ℝ) : Matrix (Fin P) (Fin T) ℝ :=
  Matrix.of fun p τ ↦
    _root_.Optimization.exactOverlapFraction (BT τ.castSucc) (BT τ.succ) (BP p.castSucc) (BP p.succ)

lemma partitionOverlapMatrix_def {P T : ℕ}
    (BP : Fin (P + 1) → ℝ) (BT : Fin (T + 1) → ℝ) :
    partitionOverlapMatrix BP BT =
      Matrix.of fun p τ ↦
        _root_.Optimization.exactOverlapFraction
          (BT τ.castSucc) (BT τ.succ) (BP p.castSucc) (BP p.succ) := rfl

@[simp, grind =]
lemma partitionOverlapMatrix_apply {P T : ℕ}
    (BP : Fin (P + 1) → ℝ) (BT : Fin (T + 1) → ℝ) (p : Fin P) (τ : Fin T) :
    partitionOverlapMatrix BP BT p τ =
      _root_.Optimization.exactOverlapFraction
        (BT τ.castSucc) (BT τ.succ) (BP p.castSucc) (BP p.succ) := rfl

/-- Every entry of `partitionOverlapMatrix BP BT` is nonnegative whenever the fine grid cells are
nondegenerate (`BT τ.castSucc < BT τ.succ`). -/
theorem partitionOverlapMatrix_nonneg {P T : ℕ} {BP : Fin (P + 1) → ℝ} {BT : Fin (T + 1) → ℝ}
    (hBT : ∀ τ : Fin T, BT τ.castSucc < BT τ.succ) (p : Fin P) (τ : Fin T) :
    0 ≤ partitionOverlapMatrix BP BT p τ :=
  _root_.Optimization.exactOverlapFraction_nonneg (hBT τ) _ _

/-- Every entry of `partitionOverlapMatrix BP BT` is at most `1` whenever the fine grid cells are
nondegenerate (`BT τ.castSucc < BT τ.succ`). -/
theorem partitionOverlapMatrix_le_one {P T : ℕ} {BP : Fin (P + 1) → ℝ} {BT : Fin (T + 1) → ℝ}
    (hBT : ∀ τ : Fin T, BT τ.castSucc < BT τ.succ) (p : Fin P) (τ : Fin T) :
    partitionOverlapMatrix BP BT p τ ≤ 1 :=
  _root_.Optimization.exactOverlapFraction_le_one (hBT τ) _ _

/-- If `BP` is monotone, `BT` has strictly increasing adjacent breakpoints, and `[BT 0, BT T]` is
covered by `[BP 0, BP P]`, then `partitionOverlapMatrix BP BT` is conservative. -/
theorem isConservativeAgg_partitionOverlapMatrix {P T : ℕ}
    {BP : Fin (P + 1) → ℝ} {BT : Fin (T + 1) → ℝ}
    (hBP : Monotone BP) (hBT : ∀ τ : Fin T, BT τ.castSucc < BT τ.succ)
    (hlo : BP 0 ≤ BT 0) (hhi : BT (Fin.last T) ≤ BP (Fin.last P)) :
    IsConservativeAgg (partitionOverlapMatrix BP BT) := by
  have hBT_mono : Monotone BT := (Fin.strictMono_iff_lt_succ.mpr hBT).monotone
  refine ⟨partitionOverlapMatrix_nonneg hBT, fun τ ↦ ?_⟩
  simp only [PaperLib.UnitCommitment.colSum_apply, partitionOverlapMatrix_apply]
  exact _root_.Optimization.sum_exactOverlapFraction_partition hBP
    (hlo.trans (hBT_mono (Fin.zero_le τ.castSucc))) (hBT τ)
    ((hBT_mono (Fin.le_last τ.succ)).trans hhi)

/-- Aggregating any fine-grid vector `x : Fin T → ℝ` by a covering partition-overlap matrix
conserves the total sum `∑ p, aggRow (partitionOverlapMatrix BP BT) x p = ∑ τ, x τ`. -/
theorem sum_aggRow_partitionOverlapMatrix {P T : ℕ}
    {BP : Fin (P + 1) → ℝ} {BT : Fin (T + 1) → ℝ}
    (hBP : Monotone BP) (hBT : ∀ τ : Fin T, BT τ.castSucc < BT τ.succ)
    (hlo : BP 0 ≤ BT 0) (hhi : BT (Fin.last T) ≤ BP (Fin.last P)) (x : Fin T → ℝ) :
    ∑ p, aggRow (partitionOverlapMatrix BP BT) x p = ∑ τ, x τ :=
  sum_aggRow_eq_sum_of_isConservativeAgg
    (isConservativeAgg_partitionOverlapMatrix hBP hBT hlo hhi) x

/-- Uniform breakpoint sequence with `n` cells of step size `step`, mapping `i ↦ (i : ℝ) * step`.
-/
@[expose]
noncomputable def uniformPartition (step : ℝ) (n : ℕ) : Fin (n + 1) → ℝ :=
  fun i ↦ (i : ℝ) * step

lemma uniformPartition_def (step : ℝ) (n : ℕ) :
    uniformPartition step n = fun i : Fin (n + 1) ↦ (i : ℝ) * step := rfl

@[simp, grind =]
lemma uniformPartition_apply (step : ℝ) (n : ℕ) (i : Fin (n + 1)) :
    uniformPartition step n i = (i : ℝ) * step := rfl

/-- A uniform partition with strictly positive step size is strictly monotone. -/
theorem uniformPartition_strictMono {step : ℝ} (hstep : 0 < step) (n : ℕ) :
    StrictMono (uniformPartition step n) := by
  intro i j hij
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hstep

/-- A uniform partition with nonnegative step size is monotone. -/
theorem uniformPartition_mono {step : ℝ} (hstep : 0 ≤ step) (n : ℕ) :
    Monotone (uniformPartition step n) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hstep

/-- A uniform partition starts at `0`. -/
theorem uniformPartition_zero (step : ℝ) (n : ℕ) :
    uniformPartition step n 0 = 0 := by
  simp [uniformPartition_apply]

/-- The final breakpoint of a uniform partition of `n` cells with step `step` is `(n : ℝ) * step`.
-/
theorem uniformPartition_last (step : ℝ) (n : ℕ) :
    uniformPartition step n (Fin.last n) = (n : ℝ) * step := by
  simp [uniformPartition_apply]

/-- A uniform coarse partition with step `stepP ≥ 0` covering a uniform fine partition with step
`stepT > 0` (i.e. `(T : ℝ) * stepT ≤ (P : ℝ) * stepP`) yields a conservative overlap matrix. -/
theorem isConservativeAgg_partitionOverlapMatrix_uniform {P T : ℕ} {stepP stepT : ℝ}
    (hstepP : 0 ≤ stepP) (hstepT : 0 < stepT)
    (hcov : (T : ℝ) * stepT ≤ (P : ℝ) * stepP) :
    IsConservativeAgg
      (partitionOverlapMatrix (uniformPartition stepP P) (uniformPartition stepT T)) := by
  refine isConservativeAgg_partitionOverlapMatrix (uniformPartition_mono hstepP P)
    (fun τ ↦ uniformPartition_strictMono hstepT T (Fin.castSucc_lt_succ (i := τ))) ?_ ?_
  · simp
  · simpa using hcov

end PartitionOverlap

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness on an inhomogeneous `3 × 4` uniform grid (`P = 3, stepP = 4` vs
`T = 4, stepT = 3`): `partitionOverlapMatrix (uniformPartition 4 3) (uniformPartition 3 4)` equals
the exact matrix with rows `[1, 1 / 3, 0, 0]`, `[0, 2 / 3, 2 / 3, 0]`, `[0, 0, 1 / 3, 1]` and
satisfies `IsConservativeAgg`. -/
private theorem partitionOverlapMatrix_uniform_3_4_witness :
    partitionOverlapMatrix (uniformPartition 4 3) (uniformPartition 3 4) =
      Matrix.of (fun (p : Fin 3) (τ : Fin 4) ↦
        match p with
        | 0 => (![1, 1 / 3, 0, 0] : Fin 4 → ℝ) τ
        | 1 => (![0, 2 / 3, 2 / 3, 0] : Fin 4 → ℝ) τ
        | 2 => (![0, 0, 1 / 3, 1] : Fin 4 → ℝ) τ) ∧
      IsConservativeAgg (partitionOverlapMatrix (uniformPartition 4 3) (uniformPartition 3 4)) := by
  refine ⟨?_, isConservativeAgg_partitionOverlapMatrix_uniform (by norm_num) (by norm_num)
    (by norm_num)⟩
  ext p τ
  fin_cases p <;> fin_cases τ <;>
    simp only [partitionOverlapMatrix_apply, uniformPartition_apply,
      _root_.Optimization.exactOverlapFraction_def, _root_.Optimization.exactOverlapLen_def,
      Matrix.of_apply] <;>
    norm_num

/-- Negative witness: the `2 × 2` all-ones matrix is nonnegative everywhere but fails
`IsConservativeAgg` because every column sum equals `2 ≠ 1`. -/
theorem not_isConservativeAgg_const_one :
    ¬ IsConservativeAgg (Matrix.of fun (_ : Fin 2) (_ : Fin 2) ↦ (1 : ℝ)) := by
  intro h
  have hcol := h.colSum_eq_one 0
  rw [PaperLib.UnitCommitment.colSum_apply, Fin.sum_univ_two] at hcol
  norm_num at hcol

/-- Negative witness: a `2 × 2` matrix with entries `2` and `-1` in each column has unit column
sums `2 + (-1) = 1` yet fails `IsConservativeAgg` due to its negative entry `-1`. -/
theorem not_isConservativeAgg_neg_entry :
    ¬ IsConservativeAgg
      (Matrix.of fun (p : Fin 2) (_ : Fin 2) ↦ if p = 0 then (2 : ℝ) else -1) := by
  intro h
  have hneg := h.nonneg 1 0
  norm_num at hneg

/-- Sharpness of entrywise nonnegativity in `IsConservativeAgg`: the matrix with column entries `2`
and `-1` satisfies `PaperLib.UnitCommitment.colSum M τ = 1` for every `τ`, yet fails
`IsConservativeAgg`. -/
theorem sharpness_isConservativeAgg_colSum_without_nonneg :
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun p _ ↦ if p = 0 then 2 else -1
    (∀ τ, PaperLib.UnitCommitment.colSum M τ = 1) ∧ ¬ IsConservativeAgg M := by
  refine ⟨fun τ ↦ ?_, not_isConservativeAgg_neg_entry⟩
  rw [PaperLib.UnitCommitment.colSum_apply, Fin.sum_univ_two]
  norm_num

/-- Sharpness of horizon coverage `BT (Fin.last T) ≤ BP (Fin.last P)`: with `BP = ![0, 2]` and
`BT = ![0, 3]` on `P = T = 1`, the column sum of `partitionOverlapMatrix BP BT` is `2 / 3 ≠ 1`, so
conservativity fails. -/
theorem sharpness_partitionOverlap_uncovered :
    ¬ IsConservativeAgg (partitionOverlapMatrix (![0, 2] : Fin 2 → ℝ) (![0, 3] : Fin 2 → ℝ)) := by
  intro h
  have hcol := h.colSum_eq_one 0
  simp only [PaperLib.UnitCommitment.colSum_apply, Fin.sum_univ_one, partitionOverlapMatrix_apply,
    _root_.Optimization.exactOverlapFraction_def, _root_.Optimization.exactOverlapLen_def] at hcol
  norm_num at hcol

end Witnesses

end PaperLib.Optimization
