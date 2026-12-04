module

public import PaperLib.NumericalAnalysis.LinearAlgebra.BidiagonalFactorization
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Tail Null Sequences, Bounded Banded Matrices, and `ℓ²` Operator Realizations

Reusable Banach sequence-space infrastructure for closed tail null-sequence subspaces
`SequenceSpace.c0Tail` of `ℓ^∞`, bounded `(p, q)`-banded and strictly lower `m`-banded
semi-infinite matrices over scalar rings and fields, their coefficient and operator norms,
their bounded linear realizations on the Hilbert space `ℓ²(ℕ, 𝕜)`, Banach completeness,
and non-vacuity witnesses.

## Main declarations

* **Tail null-sequence subspace**: `SequenceSpace.c0Tail`, `SequenceSpace.c0Tail_def`,
  `SequenceSpace.mem_c0Tail`, `SequenceSpace.c0Tail_isClosed`.
* **Bounded banded and strictly lower banded matrices**:
  `SequenceSpace.BoundedBandMatrix`, `SequenceSpace.BoundedBandMatrix.mul`,
  `SequenceSpace.StrictLowerBandMatrix`, `SequenceSpace.coefNorm`,
  `SequenceSpace.coefNorm_nonneg`, `SequenceSpace.norm_entry_le_coefNorm`.
* **Hilbert-space `ℓ²` realizations and Banach completeness**:
  `SequenceSpace.bandApply`, `SequenceSpace.bandToLM`, `SequenceSpace.bandToCLM`,
  `SequenceSpace.bandToCLM_apply_eq_tsum`, `SequenceSpace.bandToCLM_single_inner`,
  `SequenceSpace.norm_entry_le_norm_bandToCLM`, `SequenceSpace.coefNorm_le_norm_bandToCLM`,
  `SequenceSpace.norm_bandToCLM_le`, `SequenceSpace.bandToCLM_injective`,
  `SequenceSpace.bandToCLM_mul`, `SequenceSpace.instNormedAddCommGroupBoundedBandMatrix`,
  `SequenceSpace.instNormedSpaceBoundedBandMatrix`,
  `SequenceSpace.instCompleteSpaceBoundedBandMatrix`, `SequenceSpace.BoundedBandMatrix.norm_def`,
  `SequenceSpace.BoundedBandMatrix.coefNorm_le_norm`,
  `SequenceSpace.BoundedBandMatrix.norm_le_coefNorm`,
  `SequenceSpace.StrictLowerBandMatrix.toBoundedBandMatrix`,
  `SequenceSpace.StrictLowerBandMatrix.toLp`,
  `SequenceSpace.StrictLowerBandMatrix.toLp_injective`,
  `SequenceSpace.instNormedAddCommGroupStrictLowerBandMatrix`,
  `SequenceSpace.instNormedSpaceStrictLowerBandMatrix`,
  `SequenceSpace.instCompleteSpaceStrictLowerBandMatrix`,
  `SequenceSpace.StrictLowerBandMatrix.norm_def`,
  `SequenceSpace.StrictLowerBandMatrix.norm_toBoundedBandMatrix_le`.
* **Non-vacuity witnesses**: `SequenceSpace.exists_boundedBandMatrix_nonzero`,
  `SequenceSpace.exists_strictLowerBandMatrix_nonzero`.
-/

public section

namespace SequenceSpace

/-! ### Section 1: Closed tail null-sequence subspace of `ℓ^∞` -/

section TailNullSequence

/-- Closed submodule of `lp (fun _ : { n : ℕ // n₀ ≤ n } ↦ 𝕜) ⊤` consisting of bounded tail
sequences tending to `0` at infinity. -/
def c0Tail (𝕜 : Type*) [NormedField 𝕜] (n₀ : ℕ) :
    Submodule 𝕜 (lp (fun _ : { n : ℕ // n₀ ≤ n } ↦ 𝕜) ⊤) where
  carrier :=
    { v | Filter.Tendsto (fun k : ℕ ↦ v ⟨n₀ + k, Nat.le_add_right n₀ k⟩)
      Filter.atTop (nhds 0) }
  add_mem' ha hb := by simpa using ha.add hb
  zero_mem' := by simp
  smul_mem' c _ hv := by simpa using hv.const_smul c

theorem c0Tail_def (𝕜 : Type*) [NormedField 𝕜] (n₀ : ℕ) :
    (c0Tail 𝕜 n₀ : Set (lp (fun _ : { n : ℕ // n₀ ≤ n } ↦ 𝕜) ⊤)) =
      { v | Filter.Tendsto (fun k : ℕ ↦ v ⟨n₀ + k, Nat.le_add_right n₀ k⟩)
        Filter.atTop (nhds 0) } := by rfl

@[simp]
theorem mem_c0Tail {𝕜 : Type*} [NormedField 𝕜] {n₀ : ℕ}
    {v : lp (fun _ : { n : ℕ // n₀ ≤ n } ↦ 𝕜) ⊤} :
    v ∈ c0Tail 𝕜 n₀ ↔
      Filter.Tendsto (fun k : ℕ ↦ v ⟨n₀ + k, Nat.le_add_right n₀ k⟩)
        Filter.atTop (nhds 0) := by rfl

/-- The tail null-sequence subspace `c0Tail 𝕜 n₀` is closed in
`lp (fun _ : { n : ℕ // n₀ ≤ n } ↦ 𝕜) ⊤`. -/
theorem c0Tail_isClosed (𝕜 : Type*) [NormedField 𝕜] (n₀ : ℕ) :
    IsClosed (c0Tail 𝕜 n₀ : Set (lp (fun _ : { n : ℕ // n₀ ≤ n } ↦ 𝕜) ⊤)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u l hu hul
  rw [SetLike.mem_coe, mem_c0Tail, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hul (ε / 2) (half_pos hε)
  have huN : Filter.Tendsto (fun k : ℕ ↦ (u N) ⟨n₀ + k, Nat.le_add_right n₀ k⟩)
      Filter.atTop (nhds 0) := mem_c0Tail.mp (hu N)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp huN (ε / 2) (half_pos hε)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hdiff : dist (l ⟨n₀ + k, Nat.le_add_right n₀ k⟩)
      ((u N) ⟨n₀ + k, Nat.le_add_right n₀ k⟩) < ε / 2 := by
    calc dist (l ⟨n₀ + k, Nat.le_add_right n₀ k⟩) ((u N) ⟨n₀ + k, Nat.le_add_right n₀ k⟩)
        = ‖(u N - l) ⟨n₀ + k, Nat.le_add_right n₀ k⟩‖ := by
          rw [dist_comm, dist_eq_norm, lp.coeFn_sub, Pi.sub_apply]
      _ ≤ ‖u N - l‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero _ _
      _ < ε / 2 := by simpa [dist_eq_norm] using hN N le_rfl
  calc dist (l ⟨n₀ + k, Nat.le_add_right n₀ k⟩) 0
      ≤ dist (l ⟨n₀ + k, Nat.le_add_right n₀ k⟩) ((u N) ⟨n₀ + k, Nat.le_add_right n₀ k⟩) +
          dist ((u N) ⟨n₀ + k, Nat.le_add_right n₀ k⟩) 0 := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdiff (hK k hk)
    _ = ε := add_halves ε

end TailNullSequence

/-! ### Section 2: Bounded banded matrices, strictly lower banded matrices, and `coefNorm` -/

/-- Uniformly bounded `(p, q)`-banded semi-infinite matrix over `𝕜`. -/
@[ext]
structure BoundedBandMatrix (𝕜 : Type*) [Zero 𝕜] [Norm 𝕜] (p q : ℕ) where
  /-- Underlying semi-infinite matrix entry function `ℕ → ℕ → 𝕜`. -/
  entry : ℕ → ℕ → 𝕜
  /-- Vanishing of entries outside the `(p, q)`-band. -/
  banded : Matrix.IsInfBanded p q entry
  /-- Uniform bound on all entry norms. -/
  bdd : BddAbove (Set.range fun x : ℕ × ℕ ↦ ‖entry x.1 x.2‖)

section BoundedBandAlg

variable {𝕜 : Type*} {p q : ℕ}

/-- Zero `(p, q)`-banded bounded matrix. -/
instance instZeroBoundedBandMatrix [Zero 𝕜] [Norm 𝕜] : Zero (BoundedBandMatrix 𝕜 p q) where
  zero := ⟨0, fun _ _ _ ↦ rfl, ⟨‖(0 : 𝕜)‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩

@[simp]
theorem BoundedBandMatrix.zero_entry [Zero 𝕜] [Norm 𝕜] (i j : ℕ) :
    (0 : BoundedBandMatrix 𝕜 p q).entry i j = 0 := rfl

/-- Entrywise addition of `(p, q)`-banded bounded matrices. -/
instance instAddBoundedBandMatrix [SeminormedAddCommGroup 𝕜] :
    Add (BoundedBandMatrix 𝕜 p q) where
  add A B :=
    { entry := fun i j ↦ A.entry i j + B.entry i j
      banded := fun i j hij ↦ by simp [A.banded i j hij, B.banded i j hij]
      bdd := by
        obtain ⟨M₁, hM₁⟩ := A.bdd
        obtain ⟨M₂, hM₂⟩ := B.bdd
        refine ⟨M₁ + M₂, ?_⟩
        rintro _ ⟨⟨i, j⟩, rfl⟩
        exact le_trans (norm_add_le _ _)
          (add_le_add (hM₁ ⟨(i, j), rfl⟩) (hM₂ ⟨(i, j), rfl⟩)) }

@[simp]
theorem BoundedBandMatrix.add_entry [SeminormedAddCommGroup 𝕜] (A B : BoundedBandMatrix 𝕜 p q)
    (i j : ℕ) :
    (A + B).entry i j = A.entry i j + B.entry i j := rfl

/-- Entrywise negation of `(p, q)`-banded bounded matrices. -/
instance instNegBoundedBandMatrix [SeminormedAddCommGroup 𝕜] :
    Neg (BoundedBandMatrix 𝕜 p q) where
  neg A :=
    { entry := fun i j ↦ -A.entry i j
      banded := fun i j hij ↦ by simp [A.banded i j hij]
      bdd := by
        obtain ⟨M, hM⟩ := A.bdd
        exact ⟨M, by rintro _ ⟨⟨i, j⟩, rfl⟩; simpa using hM ⟨(i, j), rfl⟩⟩ }

@[simp]
theorem BoundedBandMatrix.neg_entry [SeminormedAddCommGroup 𝕜] (A : BoundedBandMatrix 𝕜 p q)
    (i j : ℕ) :
    (-A).entry i j = -A.entry i j := rfl

/-- Entrywise subtraction of `(p, q)`-banded bounded matrices. -/
instance instSubBoundedBandMatrix [SeminormedAddCommGroup 𝕜] :
    Sub (BoundedBandMatrix 𝕜 p q) where
  sub A B := A + -B

@[simp]
theorem BoundedBandMatrix.sub_entry [SeminormedAddCommGroup 𝕜] (A B : BoundedBandMatrix 𝕜 p q)
    (i j : ℕ) :
    (A - B).entry i j = A.entry i j - B.entry i j :=
  (sub_eq_add_neg (A.entry i j) (B.entry i j)).symm

/-- Entrywise scalar multiplication on `(p, q)`-banded bounded matrices. -/
instance instSMulBoundedBandMatrix [NormedRing 𝕜] :
    SMul 𝕜 (BoundedBandMatrix 𝕜 p q) where
  smul c A :=
    { entry := fun i j ↦ c * A.entry i j
      banded := fun i j hij ↦ by simp [A.banded i j hij]
      bdd := by
        obtain ⟨M, hM⟩ := A.bdd
        refine ⟨‖c‖ * M, ?_⟩
        rintro _ ⟨⟨i, j⟩, rfl⟩
        exact (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (hM ⟨(i, j), rfl⟩) (norm_nonneg c)) }

@[simp]
theorem BoundedBandMatrix.smul_entry [NormedRing 𝕜] (c : 𝕜) (A : BoundedBandMatrix 𝕜 p q)
    (i j : ℕ) :
    (c • A).entry i j = c * A.entry i j := rfl

/-- Additive commutative group structure on `BoundedBandMatrix 𝕜 p q`. -/
instance instAddCommGroupBoundedBandMatrix [SeminormedAddCommGroup 𝕜] :
    AddCommGroup (BoundedBandMatrix 𝕜 p q) where
  add_assoc A B C := by ext i j; simp [add_assoc]
  zero_add A := by ext i j; simp
  add_zero A := by ext i j; simp
  nsmul n A :=
    { entry := fun i j ↦ n • A.entry i j
      banded := fun i j hij ↦ by simp [A.banded i j hij]
      bdd := by
        obtain ⟨M, hM⟩ := A.bdd
        refine ⟨(n : ℝ) * M, ?_⟩
        rintro _ ⟨⟨i, j⟩, rfl⟩
        exact norm_nsmul_le.trans
          (mul_le_mul_of_nonneg_left (hM ⟨(i, j), rfl⟩) (Nat.cast_nonneg n)) }
  zsmul n A :=
    { entry := fun i j ↦ n • A.entry i j
      banded := fun i j hij ↦ by simp [A.banded i j hij]
      bdd := by
        obtain ⟨M, hM⟩ := A.bdd
        refine ⟨‖n‖ * M, ?_⟩
        rintro _ ⟨⟨i, j⟩, rfl⟩
        exact (norm_zsmul_le n _).trans
          (mul_le_mul_of_nonneg_left (hM ⟨(i, j), rfl⟩) (norm_nonneg n)) }
  nsmul_zero A := by ext i j; exact zero_nsmul _
  nsmul_succ n A := by ext i j; exact succ_nsmul _ n
  zsmul_zero' A := by ext i j; exact zero_zsmul _
  zsmul_succ' n A := by
    ext i j
    change (((n + 1 : ℕ) : ℤ) • A.entry i j) = (n : ℤ) • A.entry i j + A.entry i j
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
  zsmul_neg' n A := by
    ext i j
    change (Int.negSucc n • A.entry i j) = -((n.succ : ℤ) • A.entry i j)
    rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel A := by ext i j; simp
  add_comm A B := by ext i j; simp [add_comm]
  sub_eq_add_neg _ _ := rfl

/-- Left `𝕜`-module structure on `BoundedBandMatrix 𝕜 p q`. -/
instance instModuleBoundedBandMatrix [NormedRing 𝕜] :
    Module 𝕜 (BoundedBandMatrix 𝕜 p q) where
  one_smul A := by ext i j; simp
  mul_smul c d A := by ext i j; simp [mul_assoc]
  smul_zero c := by ext i j; simp
  smul_add c A B := by ext i j; simp [mul_add]
  add_smul c d A := by ext i j; simp [add_mul]
  zero_smul A := by ext i j; simp

end BoundedBandAlg

/-- Coefficient supremum norm `sup_{i, j} ‖A i j‖` of a semi-infinite matrix `A`. -/
noncomputable def coefNorm {𝕜 : Type*} [Norm 𝕜] (A : ℕ → ℕ → 𝕜) : ℝ :=
  sSup (Set.range fun x : ℕ × ℕ ↦ ‖A x.1 x.2‖)

theorem coefNorm_def {𝕜 : Type*} [Norm 𝕜] (A : ℕ → ℕ → 𝕜) :
    coefNorm A = sSup (Set.range fun x : ℕ × ℕ ↦ ‖A x.1 x.2‖) := by rfl

/-- The coefficient norm `coefNorm A` is always nonnegative. -/
theorem coefNorm_nonneg {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] (A : ℕ → ℕ → 𝕜) :
    0 ≤ coefNorm A := by
  rw [coefNorm_def]
  exact Real.sSup_nonneg (Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _)

/-- Every entry norm of a bounded banded matrix is bounded above by its coefficient norm. -/
theorem norm_entry_le_coefNorm {𝕜 : Type*} [Zero 𝕜] [Norm 𝕜] {p q : ℕ}
    (A : BoundedBandMatrix 𝕜 p q) (i j : ℕ) :
    ‖A.entry i j‖ ≤ coefNorm A.entry := by
  rw [coefNorm_def]
  exact le_csSup A.bdd ⟨(i, j), rfl⟩

/-- Banded matrix product `A * B : BoundedBandMatrix 𝕜 (p₁ + p₂) (q₁ + q₂)` over a normed ring. -/
noncomputable def BoundedBandMatrix.mul {𝕜 : Type*} [NormedRing 𝕜] {p₁ q₁ p₂ q₂ : ℕ}
    (A : BoundedBandMatrix 𝕜 p₁ q₁) (B : BoundedBandMatrix 𝕜 p₂ q₂) :
    BoundedBandMatrix 𝕜 (p₁ + p₂) (q₁ + q₂) where
  entry := Matrix.infMul A.entry B.entry
  banded := Matrix.isInfBanded_infMul A.banded B.banded
  bdd := by
    refine ⟨((p₁ + q₁ + 1 : ℕ) : ℝ) * (coefNorm A.entry * coefNorm B.entry), ?_⟩
    rintro _ ⟨⟨i, j⟩, rfl⟩
    dsimp only
    rw [Matrix.infMul_eq_sum_range_of_row_bound (M := i + q₁ + 1)
      (fun k hk ↦ A.banded i k (Or.inr (by omega)))]
    have hsplit : Finset.range (i + q₁ + 1) =
        Finset.range (i - p₁) ∪ Finset.Icc (i - p₁) (i + q₁) := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hzero : ∑ k ∈ Finset.range (i - p₁), A.entry i k * B.entry k j = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [A.banded i k (Or.inl (by omega)), zero_mul]
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Icc] at hk1 hk2; omega), hzero, zero_add]
    calc ‖∑ k ∈ Finset.Icc (i - p₁) (i + q₁), A.entry i k * B.entry k j‖
        ≤ ∑ k ∈ Finset.Icc (i - p₁) (i + q₁), ‖A.entry i k * B.entry k j‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Icc (i - p₁) (i + q₁), coefNorm A.entry * coefNorm B.entry := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact (norm_mul_le _ _).trans (mul_le_mul (norm_entry_le_coefNorm A i k)
            (norm_entry_le_coefNorm B k j) (norm_nonneg _) (coefNorm_nonneg A.entry))
      _ = ((Finset.Icc (i - p₁) (i + q₁)).card : ℝ) *
            (coefNorm A.entry * coefNorm B.entry) := by simp
      _ ≤ ((p₁ + q₁ + 1 : ℕ) : ℝ) * (coefNorm A.entry * coefNorm B.entry) := by
          refine mul_le_mul_of_nonneg_right ?_
            (mul_nonneg (coefNorm_nonneg _) (coefNorm_nonneg _))
          norm_cast
          rw [Nat.card_Icc]
          omega

theorem BoundedBandMatrix.mul_def {𝕜 : Type*} [NormedRing 𝕜] {p₁ q₁ p₂ q₂ : ℕ}
    (A : BoundedBandMatrix 𝕜 p₁ q₁) (B : BoundedBandMatrix 𝕜 p₂ q₂) :
    (A.mul B).entry = Matrix.infMul A.entry B.entry := by rfl

@[simp]
theorem BoundedBandMatrix.mul_entry {𝕜 : Type*} [NormedRing 𝕜] {p₁ q₁ p₂ q₂ : ℕ}
    (A : BoundedBandMatrix 𝕜 p₁ q₁) (B : BoundedBandMatrix 𝕜 p₂ q₂) (i j : ℕ) :
    (A.mul B).entry i j = Matrix.infMul A.entry B.entry i j := by rfl

/-- Uniformly bounded strictly lower semi-infinite matrix of bandwidth at most `m` over `𝕜`. -/
@[ext]
structure StrictLowerBandMatrix (𝕜 : Type*) [Zero 𝕜] [Norm 𝕜] (m : ℕ) where
  /-- Underlying semi-infinite strictly lower matrix entry function `ℕ → ℕ → 𝕜`. -/
  entry : ℕ → ℕ → 𝕜
  /-- Vanishing on and above the main diagonal. -/
  strict_lower : ∀ i j : ℕ, i ≤ j → entry i j = 0
  /-- Vanishing strictly below subdiagonal `m`. -/
  bandwidth_le : ∀ i j : ℕ, j + m < i → entry i j = 0
  /-- Uniform bound on all entry norms. -/
  bdd : BddAbove (Set.range fun x : ℕ × ℕ ↦ ‖entry x.1 x.2‖)

section StrictLowerBandAlg

variable {𝕜 : Type*} {m : ℕ}

/-- Zero strictly lower `m`-banded bounded matrix. -/
instance instZeroStrictLowerBandMatrix [Zero 𝕜] [Norm 𝕜] :
    Zero (StrictLowerBandMatrix 𝕜 m) where
  zero := ⟨0, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, ⟨‖(0 : 𝕜)‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩

@[simp]
theorem StrictLowerBandMatrix.zero_entry [Zero 𝕜] [Norm 𝕜] (i j : ℕ) :
    (0 : StrictLowerBandMatrix 𝕜 m).entry i j = 0 := rfl

/-- Entrywise addition of strictly lower `m`-banded bounded matrices. -/
instance instAddStrictLowerBandMatrix [SeminormedAddCommGroup 𝕜] :
    Add (StrictLowerBandMatrix 𝕜 m) where
  add A B :=
    { entry := fun i j ↦ A.entry i j + B.entry i j
      strict_lower := fun i j hij ↦ by simp [A.strict_lower i j hij, B.strict_lower i j hij]
      bandwidth_le := fun i j hij ↦ by simp [A.bandwidth_le i j hij, B.bandwidth_le i j hij]
      bdd := by
        obtain ⟨M₁, hM₁⟩ := A.bdd
        obtain ⟨M₂, hM₂⟩ := B.bdd
        refine ⟨M₁ + M₂, ?_⟩
        rintro _ ⟨⟨i, j⟩, rfl⟩
        exact le_trans (norm_add_le _ _)
          (add_le_add (hM₁ ⟨(i, j), rfl⟩) (hM₂ ⟨(i, j), rfl⟩)) }

@[simp]
theorem StrictLowerBandMatrix.add_entry [SeminormedAddCommGroup 𝕜]
    (A B : StrictLowerBandMatrix 𝕜 m) (i j : ℕ) :
    (A + B).entry i j = A.entry i j + B.entry i j := rfl

/-- Entrywise negation of strictly lower `m`-banded bounded matrices. -/
instance instNegStrictLowerBandMatrix [SeminormedAddCommGroup 𝕜] :
    Neg (StrictLowerBandMatrix 𝕜 m) where
  neg A :=
    { entry := fun i j ↦ -A.entry i j
      strict_lower := fun i j hij ↦ by simp [A.strict_lower i j hij]
      bandwidth_le := fun i j hij ↦ by simp [A.bandwidth_le i j hij]
      bdd := by
        obtain ⟨M, hM⟩ := A.bdd
        exact ⟨M, by rintro _ ⟨⟨i, j⟩, rfl⟩; simpa using hM ⟨(i, j), rfl⟩⟩ }

@[simp]
theorem StrictLowerBandMatrix.neg_entry [SeminormedAddCommGroup 𝕜]
    (A : StrictLowerBandMatrix 𝕜 m) (i j : ℕ) :
    (-A).entry i j = -A.entry i j := rfl

/-- Entrywise subtraction of strictly lower `m`-banded bounded matrices. -/
instance instSubStrictLowerBandMatrix [SeminormedAddCommGroup 𝕜] :
    Sub (StrictLowerBandMatrix 𝕜 m) where
  sub A B := A + -B

@[simp]
theorem StrictLowerBandMatrix.sub_entry [SeminormedAddCommGroup 𝕜]
    (A B : StrictLowerBandMatrix 𝕜 m) (i j : ℕ) :
    (A - B).entry i j = A.entry i j - B.entry i j :=
  (sub_eq_add_neg (A.entry i j) (B.entry i j)).symm

/-- Entrywise scalar multiplication on strictly lower `m`-banded bounded matrices. -/
instance instSMulStrictLowerBandMatrix [NormedRing 𝕜] :
    SMul 𝕜 (StrictLowerBandMatrix 𝕜 m) where
  smul c A :=
    { entry := fun i j ↦ c * A.entry i j
      strict_lower := fun i j hij ↦ by simp [A.strict_lower i j hij]
      bandwidth_le := fun i j hij ↦ by simp [A.bandwidth_le i j hij]
      bdd := by
        obtain ⟨M, hM⟩ := A.bdd
        refine ⟨‖c‖ * M, ?_⟩
        rintro _ ⟨⟨i, j⟩, rfl⟩
        exact (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (hM ⟨(i, j), rfl⟩) (norm_nonneg c)) }

@[simp]
theorem StrictLowerBandMatrix.smul_entry [NormedRing 𝕜] (c : 𝕜) (A : StrictLowerBandMatrix 𝕜 m)
    (i j : ℕ) :
    (c • A).entry i j = c * A.entry i j := rfl

/-- Additive commutative group structure on `StrictLowerBandMatrix 𝕜 m`. -/
instance instAddCommGroupStrictLowerBandMatrix [SeminormedAddCommGroup 𝕜] :
    AddCommGroup (StrictLowerBandMatrix 𝕜 m) where
  add_assoc A B C := by ext i j; simp [add_assoc]
  zero_add A := by ext i j; simp
  add_zero A := by ext i j; simp
  nsmul n A :=
    { entry := fun i j ↦ n • A.entry i j
      strict_lower := fun i j hij ↦ by simp [A.strict_lower i j hij]
      bandwidth_le := fun i j hij ↦ by simp [A.bandwidth_le i j hij]
      bdd := by
        obtain ⟨M, hM⟩ := A.bdd
        refine ⟨(n : ℝ) * M, ?_⟩
        rintro _ ⟨⟨i, j⟩, rfl⟩
        exact norm_nsmul_le.trans
          (mul_le_mul_of_nonneg_left (hM ⟨(i, j), rfl⟩) (Nat.cast_nonneg n)) }
  zsmul n A :=
    { entry := fun i j ↦ n • A.entry i j
      strict_lower := fun i j hij ↦ by simp [A.strict_lower i j hij]
      bandwidth_le := fun i j hij ↦ by simp [A.bandwidth_le i j hij]
      bdd := by
        obtain ⟨M, hM⟩ := A.bdd
        refine ⟨‖n‖ * M, ?_⟩
        rintro _ ⟨⟨i, j⟩, rfl⟩
        exact (norm_zsmul_le n _).trans
          (mul_le_mul_of_nonneg_left (hM ⟨(i, j), rfl⟩) (norm_nonneg n)) }
  nsmul_zero A := by ext i j; exact zero_nsmul _
  nsmul_succ n A := by ext i j; exact succ_nsmul _ n
  zsmul_zero' A := by ext i j; exact zero_zsmul _
  zsmul_succ' n A := by
    ext i j
    change (((n + 1 : ℕ) : ℤ) • A.entry i j) = (n : ℤ) • A.entry i j + A.entry i j
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
  zsmul_neg' n A := by
    ext i j
    change (Int.negSucc n • A.entry i j) = -((n.succ : ℤ) • A.entry i j)
    rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel A := by ext i j; simp
  add_comm A B := by ext i j; simp [add_comm]
  sub_eq_add_neg _ _ := rfl

/-- Left `𝕜`-module structure on `StrictLowerBandMatrix 𝕜 m`. -/
instance instModuleStrictLowerBandMatrix [NormedRing 𝕜] :
    Module 𝕜 (StrictLowerBandMatrix 𝕜 m) where
  one_smul A := by ext i j; simp
  mul_smul c d A := by ext i j; simp [mul_assoc]
  smul_zero c := by ext i j; simp
  smul_add c A B := by ext i j; simp [mul_add]
  add_smul c d A := by ext i j; simp [add_mul]
  zero_smul A := by ext i j; simp

end StrictLowerBandAlg

/-! ### Section 3: Hilbert-space `ℓ²` operator realizations and Banach completeness -/

section HilbertSpaceOperators

/-- Entrywise application of a `(p, q)`-banded bounded matrix to `x : lp (fun _ : ℕ ↦ 𝕜) 2`. -/
def bandApply {𝕜 : Type*} [NormedRing 𝕜] {p q : ℕ}
    (A : BoundedBandMatrix 𝕜 p q) (x : lp (fun _ : ℕ ↦ 𝕜) 2) (i : ℕ) : 𝕜 :=
  ∑ j ∈ Finset.Icc (i - p) (i + q), A.entry i j * x j

theorem bandApply_def {𝕜 : Type*} [NormedRing 𝕜] {p q : ℕ}
    (A : BoundedBandMatrix 𝕜 p q) (x : lp (fun _ : ℕ ↦ 𝕜) 2) (i : ℕ) :
    bandApply A x i = ∑ j ∈ Finset.Icc (i - p) (i + q), A.entry i j * x j := by rfl

@[simp]
theorem bandApply_zero {𝕜 : Type*} [NormedRing 𝕜] {p q : ℕ}
    (x : lp (fun _ : ℕ ↦ 𝕜) 2) (i : ℕ) :
    bandApply (0 : BoundedBandMatrix 𝕜 p q) x i = 0 := by
  simp [bandApply]

@[simp]
theorem bandApply_add {𝕜 : Type*} [NormedRing 𝕜] {p q : ℕ}
    (A B : BoundedBandMatrix 𝕜 p q) (x : lp (fun _ : ℕ ↦ 𝕜) 2) (i : ℕ) :
    bandApply (A + B) x i = bandApply A x i + bandApply B x i := by
  simp [bandApply, add_mul, Finset.sum_add_distrib]

@[simp]
theorem bandApply_smul {𝕜 : Type*} [NormedRing 𝕜] {p q : ℕ} (c : 𝕜)
    (A : BoundedBandMatrix 𝕜 p q) (x : lp (fun _ : ℕ ↦ 𝕜) 2) (i : ℕ) :
    bandApply (c • A) x i = c * bandApply A x i := by
  simp [bandApply, mul_assoc, Finset.mul_sum]

/-- Additivity of `bandApply` in the input sequence `x : lp (fun _ : ℕ ↦ 𝕜) 2`. -/
theorem bandApply_vec_add {𝕜 : Type*} [NormedRing 𝕜] {p q : ℕ}
    (A : BoundedBandMatrix 𝕜 p q) (x y : lp (fun _ : ℕ ↦ 𝕜) 2) (i : ℕ) :
    bandApply A (x + y) i = bandApply A x i + bandApply A y i := by
  simp [bandApply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `bandApply` in the input sequence `x : lp (fun _ : ℕ ↦ 𝕜) 2`. -/
theorem bandApply_vec_smul {𝕜 : Type*} [NormedField 𝕜] {p q : ℕ}
    (A : BoundedBandMatrix 𝕜 p q) (c : 𝕜) (x : lp (fun _ : ℕ ↦ 𝕜) 2) (i : ℕ) :
    bandApply A (c • x) i = c * bandApply A x i := by
  simp only [bandApply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

private def diagShiftApply {𝕜 : Type*} [NormedRing 𝕜] {p q : ℕ}
    (A : BoundedBandMatrix 𝕜 p q) (d : ℤ) (x : lp (fun _ : ℕ ↦ 𝕜) 2) (i : ℕ) : 𝕜 :=
  if 0 ≤ (i : ℤ) - d then A.entry i ((i : ℤ) - d).toNat * x ((i : ℤ) - d).toNat else 0

private lemma diagShiftApply_sum_range_le {𝕜 : Type*} [NormedRing 𝕜] {p q : ℕ}
    (A : BoundedBandMatrix 𝕜 p q) (d : ℤ) (x : lp (fun _ : ℕ ↦ 𝕜) 2) (N : ℕ) :
    ∑ i ∈ Finset.range N, ‖diagShiftApply A d x i‖ ^ 2 ≤ (coefNorm A.entry * ‖x‖) ^ 2 := by
  let S : Finset ℕ := (Finset.range N).filter fun i : ℕ ↦ 0 ≤ (i : ℤ) - d
  have h1 : ∑ i ∈ Finset.range N, ‖diagShiftApply A d x i‖ ^ 2 =
      ∑ i ∈ S, ‖A.entry i ((i : ℤ) - d).toNat * x ((i : ℤ) - d).toNat‖ ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun i : ℕ ↦ 0 ≤ (i : ℤ) - d)]
    have hzero : ∑ i ∈ (Finset.range N).filter (fun i : ℕ ↦ ¬ 0 ≤ (i : ℤ) - d),
        ‖diagShiftApply A d x i‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hnot : ¬ 0 ≤ (i : ℤ) - d := (Finset.mem_filter.mp hi).2
      rw [diagShiftApply, ite_eq_right hnot, norm_zero, zero_pow (by norm_num)]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hpos : 0 ≤ (i : ℤ) - d := (Finset.mem_filter.mp hi).2
    rw [diagShiftApply, ite_eq_left hpos]
  have h2 : ∑ i ∈ S, ‖A.entry i ((i : ℤ) - d).toNat * x ((i : ℤ) - d).toNat‖ ^ 2 ≤
      (coefNorm A.entry) ^ 2 * ∑ i ∈ S, ‖x ((i : ℤ) - d).toNat‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hmul : ‖A.entry i ((i : ℤ) - d).toNat * x ((i : ℤ) - d).toNat‖ ^ 2 ≤
        ‖A.entry i ((i : ℤ) - d).toNat‖ ^ 2 * ‖x ((i : ℤ) - d).toNat‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le _ _) 2
    have hsq : ‖A.entry i ((i : ℤ) - d).toNat‖ ^ 2 ≤ (coefNorm A.entry) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_entry_le_coefNorm A _ _) 2
    exact hmul.trans (mul_le_mul_of_nonneg_right hsq (sq_nonneg _))
  let φ : ℕ → ℕ := fun i ↦ ((i : ℤ) - d).toNat
  have hinj : Set.InjOn φ (S : Set ℕ) := by
    intro a ha b hb hab
    have ha0 : 0 ≤ (a : ℤ) - d := (Finset.mem_filter.mp ha).2
    have hb0 : 0 ≤ (b : ℤ) - d := (Finset.mem_filter.mp hb).2
    dsimp only [φ] at hab
    omega
  have h3 : ∑ i ∈ S, ‖x (φ i)‖ ^ 2 = ∑ j ∈ S.image φ, ‖x j‖ ^ 2 :=
    (Finset.sum_image (f := fun j : ℕ ↦ ‖x j‖ ^ 2)
      (fun a ha b hb hab ↦ hinj ha hb hab)).symm
  have hxs : Summable fun j : ℕ ↦ ‖x j‖ ^ 2 := by
    simpa [ENNReal.toReal_ofNat] using (lp.memℓp x).summable (by norm_num)
  have h4 : ∑ j ∈ S.image φ, ‖x j‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hnorm := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) x
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm
    rw [hnorm]
    exact hxs.sum_le_tsum (S.image φ) fun j _ ↦ sq_nonneg _
  calc ∑ i ∈ Finset.range N, ‖diagShiftApply A d x i‖ ^ 2
      = ∑ i ∈ S, ‖A.entry i (φ i) * x (φ i)‖ ^ 2 := h1
    _ ≤ (coefNorm A.entry) ^ 2 * ∑ i ∈ S, ‖x (φ i)‖ ^ 2 := h2
    _ = (coefNorm A.entry) ^ 2 * ∑ j ∈ S.image φ, ‖x j‖ ^ 2 := by rw [h3]
    _ ≤ (coefNorm A.entry) ^ 2 * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
    _ = (coefNorm A.entry * ‖x‖) ^ 2 := by ring

private noncomputable def diagShiftLP {𝕜 : Type*} [NormedRing 𝕜] {p q : ℕ}
    (A : BoundedBandMatrix 𝕜 p q) (d : ℤ) (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    lp (fun _ : ℕ ↦ 𝕜) 2 :=
  ⟨diagShiftApply A d x, memℓp_gen (p := 2) (by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (diagShiftApply_sum_range_le A d x))⟩

private lemma norm_diagShiftLP_le {𝕜 : Type*} [NormedRing 𝕜] {p q : ℕ}
    (A : BoundedBandMatrix 𝕜 p q) (d : ℤ) (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    ‖diagShiftLP A d x‖ ≤ coefNorm A.entry * ‖x‖ := by
  have hnorm := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal)
    (diagShiftLP A d x)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm
  have htsum : ∑' i : ℕ, ‖diagShiftApply A d x i‖ ^ 2 ≤ (coefNorm A.entry * ‖x‖) ^ 2 :=
    Real.tsum_le_of_sum_range_le (fun _ ↦ sq_nonneg _) (diagShiftApply_sum_range_le A d x)
  have hsq : ‖diagShiftLP A d x‖ ^ 2 ≤ (coefNorm A.entry * ‖x‖) ^ 2 := by
    rw [hnorm]; exact htsum
  nlinarith [norm_nonneg (diagShiftLP A d x),
    mul_nonneg (coefNorm_nonneg A.entry) (norm_nonneg x)]

private lemma bandApply_eq_sum_diagShift {𝕜 : Type*} [NormedRing 𝕜] {p q : ℕ}
    (A : BoundedBandMatrix 𝕜 p q) (x : lp (fun _ : ℕ ↦ 𝕜) 2) (i : ℕ) :
    bandApply A x i = ∑ d ∈ Finset.Icc (-(q : ℤ)) p, diagShiftApply A d x i := by
  classical
  have hfilter : ∑ d ∈ Finset.Icc (-(q : ℤ)) p, diagShiftApply A d x i =
      ∑ d ∈ (Finset.Icc (-(q : ℤ)) p).filter (fun d : ℤ ↦ 0 ≤ (i : ℤ) - d),
        A.entry i ((i : ℤ) - d).toNat * x ((i : ℤ) - d).toNat := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (-(q : ℤ)) p)
      (fun d : ℤ ↦ 0 ≤ (i : ℤ) - d)]
    have hz : ∑ d ∈ (Finset.Icc (-(q : ℤ)) p).filter (fun d : ℤ ↦ ¬ 0 ≤ (i : ℤ) - d),
        diagShiftApply A d x i = 0 := by
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      have hnot : ¬ 0 ≤ (i : ℤ) - d := (Finset.mem_filter.mp hd).2
      rw [diagShiftApply, ite_eq_right hnot]
    rw [hz, add_zero]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hpos : 0 ≤ (i : ℤ) - d := (Finset.mem_filter.mp hd).2
    rw [diagShiftApply, ite_eq_left hpos]
  rw [hfilter, bandApply]
  refine Finset.sum_bij (fun j _ ↦ (i : ℤ) - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc] at hj
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  · intro j₁ _ j₂ _ h; omega
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    refine ⟨((i : ℤ) - d).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j _
    simp

private lemma lp_sum_apply {𝕜 α : Type*} [NormedAddCommGroup 𝕜] (s : Finset α)
    (f : α → lp (fun _ : ℕ ↦ 𝕜) 2) (i : ℕ) :
    (∑ d ∈ s, f d) i = ∑ d ∈ s, f d i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih, Finset.sum_insert ha]

private lemma bandApply_memℓp {𝕜 : Type*} [NormedRing 𝕜] {p q : ℕ}
    (A : BoundedBandMatrix 𝕜 p q) (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    Memℓp (bandApply A x) 2 := by
  let v : lp (fun _ : ℕ ↦ 𝕜) 2 := ∑ d ∈ Finset.Icc (-(q : ℤ)) p, diagShiftLP A d x
  have hv : bandApply A x = ⇑v := by
    ext i
    rw [bandApply_eq_sum_diagShift, lp_sum_apply]
    rfl
  rw [hv]
  exact lp.memℓp v

/-- Apply a `(p, q)`-banded bounded matrix to `x : lp (fun _ : ℕ ↦ 𝕜) 2` as an `ℓ²` linear map. -/
def bandToLM {𝕜 : Type*} [NormedField 𝕜] {p q : ℕ} (A : BoundedBandMatrix 𝕜 p q) :
    lp (fun _ : ℕ ↦ 𝕜) 2 →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 where
  toFun x := ⟨bandApply A x, bandApply_memℓp A x⟩
  map_add' x y := lp.ext (funext fun i ↦ bandApply_vec_add A x y i)
  map_smul' c x := lp.ext (funext fun i ↦ bandApply_vec_smul A c x i)

theorem bandToLM_def {𝕜 : Type*} [NormedField 𝕜] {p q : ℕ} (A : BoundedBandMatrix 𝕜 p q)
    (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    ⇑(bandToLM A x) = bandApply A x := by rfl

@[simp]
theorem bandToLM_apply {𝕜 : Type*} [NormedField 𝕜] {p q : ℕ} (A : BoundedBandMatrix 𝕜 p q)
    (x : lp (fun _ : ℕ ↦ 𝕜) 2) (i : ℕ) :
    bandToLM A x i = bandApply A x i := by rfl

private lemma norm_bandToLM_le_aux {𝕜 : Type*} [NormedField 𝕜] {p q : ℕ}
    (A : BoundedBandMatrix 𝕜 p q) (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    ‖bandToLM A x‖ ≤ ((p + q + 1 : ℕ) : ℝ) * coefNorm A.entry * ‖x‖ := by
  let v : lp (fun _ : ℕ ↦ 𝕜) 2 := ∑ d ∈ Finset.Icc (-(q : ℤ)) p, diagShiftLP A d x
  have hv : bandToLM A x = v := by
    apply lp.ext
    ext i
    rw [bandToLM_apply, bandApply_eq_sum_diagShift, lp_sum_apply]
    rfl
  rw [hv]
  calc ‖∑ d ∈ Finset.Icc (-(q : ℤ)) p, diagShiftLP A d x‖
      ≤ ∑ d ∈ Finset.Icc (-(q : ℤ)) p, ‖diagShiftLP A d x‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ Finset.Icc (-(q : ℤ)) p, coefNorm A.entry * ‖x‖ :=
        Finset.sum_le_sum fun d _ ↦ norm_diagShiftLP_le A d x
    _ = ((Finset.Icc (-(q : ℤ)) p).card : ℝ) * (coefNorm A.entry * ‖x‖) := by simp
    _ = ((p + q + 1 : ℕ) : ℝ) * coefNorm A.entry * ‖x‖ := by
        have hcard : (Finset.Icc (-(q : ℤ)) p).card = p + q + 1 := by
          rw [Int.card_Icc]; omega
        rw [hcard, mul_assoc]

/-- Realization of a `(p, q)`-banded bounded matrix as a continuous linear operator on `ℓ²`. -/
noncomputable def bandToCLM {𝕜 : Type*} [NormedField 𝕜] {p q : ℕ} :
    BoundedBandMatrix 𝕜 p q →ₗ[𝕜]
      (lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2) where
  toFun A := (bandToLM A).mkContinuous (((p + q + 1 : ℕ) : ℝ) * coefNorm A.entry)
    (norm_bandToLM_le_aux A)
  map_add' A B := by
    ext x i
    change bandApply (A + B) x i = bandApply A x i + bandApply B x i
    exact bandApply_add A B x i
  map_smul' c A := by
    ext x i
    change bandApply (c • A) x i = c * bandApply A x i
    exact bandApply_smul c A x i

theorem bandToCLM_def {𝕜 : Type*} [NormedField 𝕜] {p q : ℕ} (A : BoundedBandMatrix 𝕜 p q) :
    (bandToCLM A : lp (fun _ : ℕ ↦ 𝕜) 2 →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2) = bandToLM A := by rfl

@[simp]
theorem bandToCLM_apply {𝕜 : Type*} [NormedField 𝕜] {p q : ℕ} (A : BoundedBandMatrix 𝕜 p q)
    (x : lp (fun _ : ℕ ↦ 𝕜) 2) (i : ℕ) :
    bandToCLM A x i = bandApply A x i := by rfl

/-- Infinite-series coordinate formula for `bandToCLM A x i`. -/
theorem bandToCLM_apply_eq_tsum {𝕜 : Type*} [NormedField 𝕜] {p q : ℕ}
    (A : BoundedBandMatrix 𝕜 p q) (x : lp (fun _ : ℕ ↦ 𝕜) 2) (i : ℕ) :
    bandToCLM A x i = ∑' j : ℕ, A.entry i j * x j := by
  rw [bandToCLM_apply, bandApply, tsum_eq_sum]
  intro j hj
  rw [Finset.mem_Icc, not_and_or] at hj
  have hband : A.entry i j = 0 := A.banded i j (by omega)
  simp [hband]

/-- Matrix-element inner-product identity `⟪eᵢ, (bandToCLM A) eⱼ⟫ = A_{i, j}` on `ℓ²(ℕ, 𝕜)`. -/
theorem bandToCLM_single_inner {𝕜 : Type*} [RCLike 𝕜] {p q : ℕ} (A : BoundedBandMatrix 𝕜 p q)
    (i j : ℕ) :
    inner 𝕜 (lp.single 2 i (1 : 𝕜)) (bandToCLM A (lp.single 2 j (1 : 𝕜))) = A.entry i j := by
  rw [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one, bandToCLM_apply, bandApply]
  by_cases hj : j ∈ Finset.Icc (i - p) (i + q)
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hnot; exact absurd hj hnot
  · rw [Finset.sum_eq_zero]
    · rw [Finset.mem_Icc, not_and_or] at hj
      exact (A.banded i j (by omega)).symm
    · intro k hk
      have hkj : k ≠ j := fun h ↦ hj (h ▸ hk)
      simp [hkj]

/-- Every entry norm of a bounded banded matrix is at most the `ℓ²` operator norm of
`bandToCLM A`. -/
theorem norm_entry_le_norm_bandToCLM {𝕜 : Type*} [RCLike 𝕜] {p q : ℕ}
    (A : BoundedBandMatrix 𝕜 p q) (i j : ℕ) :
    ‖A.entry i j‖ ≤ ‖bandToCLM A‖ := by
  have hi : ‖lp.single (E := fun _ : ℕ ↦ 𝕜) 2 i (1 : 𝕜)‖ = 1 := by
    rw [lp.norm_single (by norm_num), norm_one]
  have hj : ‖lp.single (E := fun _ : ℕ ↦ 𝕜) 2 j (1 : 𝕜)‖ = 1 := by
    rw [lp.norm_single (by norm_num), norm_one]
  rw [← bandToCLM_single_inner A i j]
  calc ‖inner 𝕜 (lp.single 2 i (1 : 𝕜)) (bandToCLM A (lp.single 2 j (1 : 𝕜)))‖
      ≤ ‖lp.single (E := fun _ : ℕ ↦ 𝕜) 2 i (1 : 𝕜)‖ *
          ‖bandToCLM A (lp.single 2 j (1 : 𝕜))‖ := norm_inner_le_norm _ _
    _ = ‖bandToCLM A (lp.single 2 j (1 : 𝕜))‖ := by rw [hi, one_mul]
    _ ≤ ‖bandToCLM A‖ * ‖lp.single (E := fun _ : ℕ ↦ 𝕜) 2 j (1 : 𝕜)‖ :=
        (bandToCLM A).le_opNorm _
    _ = ‖bandToCLM A‖ := by rw [hj, mul_one]

/-- The coefficient norm of a bounded banded matrix is at most `‖bandToCLM A‖`. -/
theorem coefNorm_le_norm_bandToCLM {𝕜 : Type*} [RCLike 𝕜] {p q : ℕ}
    (A : BoundedBandMatrix 𝕜 p q) :
    coefNorm A.entry ≤ ‖bandToCLM A‖ := by
  rw [coefNorm_def]
  refine csSup_le ⟨‖A.entry 0 0‖, ⟨(0, 0), rfl⟩⟩ ?_
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact norm_entry_le_norm_bandToCLM A i j

/-- Operator-norm upper bound `‖bandToCLM A‖ ≤ (p + q + 1) * coefNorm A.entry`. -/
theorem norm_bandToCLM_le {𝕜 : Type*} [RCLike 𝕜] {p q : ℕ} (A : BoundedBandMatrix 𝕜 p q) :
    ‖bandToCLM A‖ ≤ ((p + q + 1 : ℕ) : ℝ) * coefNorm A.entry :=
  LinearMap.mkContinuous_norm_le _
    (mul_nonneg (Nat.cast_nonneg _) (coefNorm_nonneg A.entry)) (norm_bandToLM_le_aux A)

/-- Injectivity of the bounded banded operator realization `bandToCLM`. -/
theorem bandToCLM_injective {𝕜 : Type*} [NormedField 𝕜] {p q : ℕ} :
    Function.Injective (bandToCLM (𝕜 := 𝕜) (p := p) (q := q)) := by
  intro A B h
  ext i j
  have h1 := congrArg (fun T : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 ↦
    T (lp.single 2 j (1 : 𝕜)) i) h
  have eval_single (M : BoundedBandMatrix 𝕜 p q) :
      bandToCLM M (lp.single 2 j (1 : 𝕜)) i = M.entry i j := by
    rw [bandToCLM_apply, bandApply]
    by_cases hj : j ∈ Finset.Icc (i - p) (i + q)
    · rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro hnot; exact absurd hj hnot
    · rw [Finset.sum_eq_zero]
      · rw [Finset.mem_Icc, not_and_or] at hj
        exact (M.banded i j (by omega)).symm
      · intro k hk
        have hkj : k ≠ j := fun h ↦ hj (h ▸ hk)
        simp [hkj]
  simpa [eval_single] using h1

/-- Compatibility of `bandToCLM` with banded matrix multiplication. -/
theorem bandToCLM_mul {𝕜 : Type*} [NormedField 𝕜] {p₁ q₁ p₂ q₂ : ℕ}
    (A : BoundedBandMatrix 𝕜 p₁ q₁) (B : BoundedBandMatrix 𝕜 p₂ q₂) :
    bandToCLM (A.mul B) = (bandToCLM A).comp (bandToCLM B) := by
  ext x i
  simp only [ContinuousLinearMap.comp_apply, bandToCLM_apply, bandApply,
    BoundedBandMatrix.mul_entry]
  have hrow : ∀ j, (∑ k ∈ Finset.Icc (i - p₁) (i + q₁), A.entry i k * B.entry k j) * x j =
      ∑ k ∈ Finset.Icc (i - p₁) (i + q₁), A.entry i k * (B.entry k j * x j) := by
    intro j
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  have hinf : ∀ j, Matrix.infMul A.entry B.entry i j =
      ∑ k ∈ Finset.Icc (i - p₁) (i + q₁), A.entry i k * B.entry k j := by
    intro j
    rw [Matrix.infMul_eq_sum_range_of_row_bound (M := i + q₁ + 1)
      (fun k hk ↦ A.banded i k (Or.inr (by omega)))]
    have hsplit : Finset.range (i + q₁ + 1) =
        Finset.range (i - p₁) ∪ Finset.Icc (i - p₁) (i + q₁) := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hz : ∑ k ∈ Finset.range (i - p₁), A.entry i k * B.entry k j = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk; rw [A.banded i k (Or.inl (by omega)), zero_mul]
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Icc] at hk1 hk2; omega), hz, zero_add]
  simp_rw [hinf, hrow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [← Finset.mul_sum]
  congr 1
  refine (Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun j hj hnot ↦ ?_).symm
  rw [Finset.mem_Icc] at hj hnot
  have hB : B.entry k j = 0 := B.banded k j (by omega)
  simp [hB]

/-- Operator-norm `NormedAddCommGroup` on `BoundedBandMatrix 𝕜 p q` induced from `bandToCLM`. -/
noncomputable scoped instance instNormedAddCommGroupBoundedBandMatrix {𝕜 : Type*} [RCLike 𝕜]
    (p q : ℕ) : NormedAddCommGroup (BoundedBandMatrix 𝕜 p q) :=
  NormedAddCommGroup.induced (BoundedBandMatrix 𝕜 p q)
    (lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2)
    bandToCLM bandToCLM_injective

/-- Operator-norm `NormedSpace 𝕜` on `BoundedBandMatrix 𝕜 p q` induced from `bandToCLM`. -/
noncomputable scoped instance instNormedSpaceBoundedBandMatrix {𝕜 : Type*} [RCLike 𝕜]
    (p q : ℕ) : NormedSpace 𝕜 (BoundedBandMatrix 𝕜 p q) :=
  NormedSpace.induced 𝕜 (BoundedBandMatrix 𝕜 p q)
    (lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2) bandToCLM

theorem BoundedBandMatrix.norm_def {𝕜 : Type*} [RCLike 𝕜] {p q : ℕ}
    (A : BoundedBandMatrix 𝕜 p q) :
    ‖A‖ = ‖bandToCLM A‖ := by rfl

/-- Coefficient norm is bounded above by the operator norm on `BoundedBandMatrix 𝕜 p q`. -/
theorem BoundedBandMatrix.coefNorm_le_norm {𝕜 : Type*} [RCLike 𝕜] {p q : ℕ}
    (A : BoundedBandMatrix 𝕜 p q) :
    coefNorm A.entry ≤ ‖A‖ :=
  coefNorm_le_norm_bandToCLM A

/-- Operator norm is bounded above by `(p + q + 1) * coefNorm A.entry` on
`BoundedBandMatrix 𝕜 p q`. -/
theorem BoundedBandMatrix.norm_le_coefNorm {𝕜 : Type*} [RCLike 𝕜] {p q : ℕ}
    (A : BoundedBandMatrix 𝕜 p q) :
    ‖A‖ ≤ ((p + q + 1 : ℕ) : ℝ) * coefNorm A.entry :=
  norm_bandToCLM_le A

/-- Completeness of `BoundedBandMatrix 𝕜 p q` in operator norm. -/
scoped instance instCompleteSpaceBoundedBandMatrix {𝕜 : Type*} [RCLike 𝕜] (p q : ℕ) :
    CompleteSpace (BoundedBandMatrix 𝕜 p q) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcauchy_op : CauchySeq (fun n ↦ bandToCLM (u n)) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn ↦ hN m hm n hn⟩
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete hcauchy_op
  let limEntry : ℕ → ℕ → 𝕜 := fun i j ↦
    inner 𝕜 (lp.single 2 i (1 : 𝕜)) (T (lp.single 2 j (1 : 𝕜)))
  have hpoint : ∀ i j : ℕ,
      Filter.Tendsto (fun n ↦ (u n).entry i j) Filter.atTop (nhds (limEntry i j)) := by
    intro i j
    have hcont : Continuous fun S : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 ↦
        inner 𝕜 (lp.single 2 i (1 : 𝕜)) (S (lp.single 2 j (1 : 𝕜))) := by fun_prop
    simpa only [Function.comp_def, bandToCLM_single_inner] using (hcont.tendsto T).comp hT
  have hband : Matrix.IsInfBanded p q limEntry := by
    intro i j hij
    have hz : ∀ n : ℕ, (u n).entry i j = 0 := fun n ↦ (u n).banded i j hij
    exact tendsto_nhds_unique (hpoint i j) (by simp [hz])
  have hbdd : BddAbove (Set.range fun x : ℕ × ℕ ↦ ‖limEntry x.1 x.2‖) := by
    refine ⟨‖T‖, ?_⟩
    rintro _ ⟨⟨i, j⟩, rfl⟩
    have hi : ‖lp.single (E := fun _ : ℕ ↦ 𝕜) 2 i (1 : 𝕜)‖ = 1 := by
      rw [lp.norm_single (by norm_num), norm_one]
    have hj : ‖lp.single (E := fun _ : ℕ ↦ 𝕜) 2 j (1 : 𝕜)‖ = 1 := by
      rw [lp.norm_single (by norm_num), norm_one]
    dsimp only
    calc ‖inner 𝕜 (lp.single 2 i (1 : 𝕜)) (T (lp.single 2 j (1 : 𝕜)))‖
        ≤ ‖lp.single (E := fun _ : ℕ ↦ 𝕜) 2 i (1 : 𝕜)‖ *
            ‖T (lp.single 2 j (1 : 𝕜))‖ := norm_inner_le_norm _ _
      _ = ‖T (lp.single 2 j (1 : 𝕜))‖ := by rw [hi, one_mul]
      _ ≤ ‖T‖ * ‖lp.single (E := fun _ : ℕ ↦ 𝕜) 2 j (1 : 𝕜)‖ := T.le_opNorm _
      _ = ‖T‖ := by rw [hj, mul_one]
  let A_lim : BoundedBandMatrix 𝕜 p q := ⟨limEntry, hband, hbdd⟩
  refine ⟨A_lim, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpos : 0 < ε / (((p + q + 1 : ℕ) : ℝ) + 1) := by positivity
  rw [Metric.cauchySeq_iff] at hu
  obtain ⟨N, hN⟩ := hu (ε / (((p + q + 1 : ℕ) : ℝ) + 1)) hpos
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hcoef : coefNorm (u n - A_lim).entry ≤ ε / (((p + q + 1 : ℕ) : ℝ) + 1) := by
    rw [coefNorm_def]
    refine csSup_le ⟨‖(u n - A_lim).entry 0 0‖, ⟨(0, 0), rfl⟩⟩ ?_
    rintro _ ⟨⟨i, j⟩, rfl⟩
    dsimp only
    have hlim_ij : Filter.Tendsto (fun m ↦ ‖(u n).entry i j - (u m).entry i j‖) Filter.atTop
        (nhds ‖(u n).entry i j - limEntry i j‖) :=
      (tendsto_const_nhds.sub (hpoint i j)).norm
    have hle_ev : ∀ᶠ m in Filter.atTop,
        ‖(u n).entry i j - (u m).entry i j‖ ≤ ε / (((p + q + 1 : ℕ) : ℝ) + 1) := by
      rw [Filter.eventually_atTop]
      refine ⟨N, fun m hm ↦ ?_⟩
      rw [← BoundedBandMatrix.sub_entry]
      calc ‖(u n - u m).entry i j‖
          ≤ coefNorm (u n - u m).entry := norm_entry_le_coefNorm (u n - u m) i j
        _ ≤ ‖u n - u m‖ := (u n - u m).coefNorm_le_norm
        _ ≤ ε / (((p + q + 1 : ℕ) : ℝ) + 1) :=
            le_of_lt (by simpa [dist_eq_norm] using hN n hn m hm)
    rw [BoundedBandMatrix.sub_entry]
    exact le_of_tendsto hlim_ij hle_ev
  calc ‖u n - A_lim‖
      ≤ ((p + q + 1 : ℕ) : ℝ) * coefNorm (u n - A_lim).entry := (u n - A_lim).norm_le_coefNorm
    _ ≤ ((p + q + 1 : ℕ) : ℝ) * (ε / (((p + q + 1 : ℕ) : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hcoef (Nat.cast_nonneg _)
    _ < ε := by
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith [hε]

/-- Linear embedding of `StrictLowerBandMatrix 𝕜 m` into `BoundedBandMatrix 𝕜 m 0`. -/
def StrictLowerBandMatrix.toBoundedBandMatrix {𝕜 : Type*} [NormedRing 𝕜] {m : ℕ} :
    StrictLowerBandMatrix 𝕜 m →ₗ[𝕜] BoundedBandMatrix 𝕜 m 0 where
  toFun E :=
    { entry := E.entry
      banded := fun i j hij ↦ by
        rcases hij with hp | hq
        · exact E.bandwidth_le i j hp
        · exact E.strict_lower i j (by omega)
      bdd := E.bdd }
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

theorem StrictLowerBandMatrix.toBoundedBandMatrix_def {𝕜 : Type*} [NormedRing 𝕜] {m : ℕ}
    (E : StrictLowerBandMatrix 𝕜 m) :
    E.toBoundedBandMatrix.entry = E.entry := by rfl

@[simp]
theorem StrictLowerBandMatrix.toBoundedBandMatrix_entry {𝕜 : Type*} [NormedRing 𝕜] {m : ℕ}
    (E : StrictLowerBandMatrix 𝕜 m) (i j : ℕ) :
    E.toBoundedBandMatrix.entry i j = E.entry i j := by rfl

/-- Linear isometric embedding of `StrictLowerBandMatrix 𝕜 m` into
`lp (fun _ : ℕ × ℕ ↦ 𝕜) ⊤`. -/
noncomputable def StrictLowerBandMatrix.toLp {𝕜 : Type*} [NormedRing 𝕜] {m : ℕ} :
    StrictLowerBandMatrix 𝕜 m →ₗ[𝕜] lp (fun _ : ℕ × ℕ ↦ 𝕜) ⊤ where
  toFun E := ⟨fun x ↦ E.entry x.1 x.2, memℓp_infty E.bdd⟩
  map_add' _ _ := lp.ext rfl
  map_smul' _ _ := lp.ext rfl

theorem StrictLowerBandMatrix.toLp_def {𝕜 : Type*} [NormedRing 𝕜] {m : ℕ}
    (E : StrictLowerBandMatrix 𝕜 m) :
    (E.toLp : ℕ × ℕ → 𝕜) = fun x ↦ E.entry x.1 x.2 := by rfl

@[simp]
theorem StrictLowerBandMatrix.toLp_apply {𝕜 : Type*} [NormedRing 𝕜] {m : ℕ}
    (E : StrictLowerBandMatrix 𝕜 m) (x : ℕ × ℕ) :
    E.toLp x = E.entry x.1 x.2 := by rfl

/-- Injectivity of `StrictLowerBandMatrix.toLp`. -/
theorem StrictLowerBandMatrix.toLp_injective {𝕜 : Type*} [NormedRing 𝕜] {m : ℕ} :
    Function.Injective (StrictLowerBandMatrix.toLp (𝕜 := 𝕜) (m := m)) := by
  intro A B h
  ext i j
  have h1 := congrArg (fun v : lp (fun _ : ℕ × ℕ ↦ 𝕜) ⊤ ↦ v (i, j)) h
  simpa using h1

/-- Coefficient-norm `NormedAddCommGroup` on `StrictLowerBandMatrix 𝕜 m`. -/
noncomputable scoped instance instNormedAddCommGroupStrictLowerBandMatrix {𝕜 : Type*}
    [NormedRing 𝕜] (m : ℕ) : NormedAddCommGroup (StrictLowerBandMatrix 𝕜 m) :=
  NormedAddCommGroup.induced (StrictLowerBandMatrix 𝕜 m) (lp (fun _ : ℕ × ℕ ↦ 𝕜) ⊤)
    StrictLowerBandMatrix.toLp StrictLowerBandMatrix.toLp_injective

/-- Coefficient-norm `NormedSpace 𝕜` on `StrictLowerBandMatrix 𝕜 m`. -/
noncomputable scoped instance instNormedSpaceStrictLowerBandMatrix {𝕜 : Type*} [NormedField 𝕜]
    (m : ℕ) : NormedSpace 𝕜 (StrictLowerBandMatrix 𝕜 m) :=
  NormedSpace.induced 𝕜 (StrictLowerBandMatrix 𝕜 m) (lp (fun _ : ℕ × ℕ ↦ 𝕜) ⊤)
    StrictLowerBandMatrix.toLp

theorem StrictLowerBandMatrix.norm_def {𝕜 : Type*} [NormedRing 𝕜] {m : ℕ}
    (E : StrictLowerBandMatrix 𝕜 m) :
    ‖E‖ = coefNorm E.entry := by
  have hnorm : ‖E‖ = ‖E.toLp‖ := rfl
  rw [hnorm, lp.norm_eq_ciSup, coefNorm_def]
  simp only [StrictLowerBandMatrix.toLp_apply]
  rfl

/-- Operator norm of `E.toBoundedBandMatrix` is bounded by `(m + 1) * ‖E‖`. -/
theorem StrictLowerBandMatrix.norm_toBoundedBandMatrix_le {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (E : StrictLowerBandMatrix 𝕜 m) :
    ‖E.toBoundedBandMatrix‖ ≤ ((m + 1 : ℕ) : ℝ) * ‖E‖ := by
  have h := E.toBoundedBandMatrix.norm_le_coefNorm
  simpa [StrictLowerBandMatrix.norm_def, show E.toBoundedBandMatrix.entry = E.entry from
    funext₂ E.toBoundedBandMatrix_entry] using h

/-- Completeness of `StrictLowerBandMatrix 𝕜 m` in coefficient norm. -/
scoped instance instCompleteSpaceStrictLowerBandMatrix {𝕜 : Type*} [NormedRing 𝕜]
    [CompleteSpace 𝕜] (m : ℕ) :
    CompleteSpace (StrictLowerBandMatrix 𝕜 m) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcauchy : CauchySeq (fun n ↦ (u n).toLp) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun a ha b hb ↦ hN a ha b hb⟩
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hpoint : ∀ i j : ℕ,
      Filter.Tendsto (fun n ↦ (u n).entry i j) Filter.atTop (nhds (v (i, j))) := by
    intro i j
    rw [Metric.tendsto_atTop] at hv ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hv ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    calc dist ((u n).entry i j) (v (i, j))
        = ‖((u n).toLp - v) (i, j)‖ := by
          rw [dist_eq_norm, lp.coeFn_sub, Pi.sub_apply, StrictLowerBandMatrix.toLp_apply]
      _ ≤ ‖(u n).toLp - v‖ :=
          lp.norm_apply_le_norm ENNReal.top_ne_zero _ (i, j)
      _ < ε := by simpa [dist_eq_norm] using hN n hn
  let E_lim : StrictLowerBandMatrix 𝕜 m :=
    { entry := fun i j ↦ v (i, j)
      strict_lower := fun i j hij ↦ by
        have hz : ∀ n, (u n).entry i j = 0 := fun n ↦ (u n).strict_lower i j hij
        exact tendsto_nhds_unique (hpoint i j) (by simp [hz])
      bandwidth_le := fun i j hij ↦ by
        have hz : ∀ n, (u n).entry i j = 0 := fun n ↦ (u n).bandwidth_le i j hij
        exact tendsto_nhds_unique (hpoint i j) (by simp [hz])
      bdd := by
        refine ⟨‖v‖, ?_⟩
        rintro _ ⟨⟨i, j⟩, rfl⟩
        exact lp.norm_apply_le_norm ENNReal.top_ne_zero v (i, j) }
  refine ⟨E_lim, ?_⟩
  rw [Metric.tendsto_atTop] at hv ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hv ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlim_lp : E_lim.toLp = v := by
    apply lp.ext
    ext ⟨i, j⟩
    simp [E_lim]
  have hdist : dist (u n) E_lim = dist (u n).toLp v := by
    rw [← hlim_lp]
    rfl
  rw [hdist]
  exact hN n hn

end HilbertSpaceOperators

/-! ### Section 4: Non-vacuity witnesses -/

section NonVacuity

/-- Nonzero `(1, 1)`-banded bounded matrix witness with `1 ≤ ‖bandToCLM A‖` and `0 < ‖A‖`. -/
theorem exists_boundedBandMatrix_nonzero (𝕜 : Type*) [RCLike 𝕜] :
    ∃ A : BoundedBandMatrix 𝕜 1 1, A ≠ 0 ∧ 1 ≤ ‖bandToCLM A‖ ∧ 0 < ‖A‖ := by
  let A : BoundedBandMatrix 𝕜 1 1 :=
    { entry := Matrix.infOne
      banded := Matrix.isInfBanded_mono Matrix.isInfBanded_infOne (by norm_num) (by norm_num)
      bdd := ⟨1, by
        rintro _ ⟨⟨i, j⟩, rfl⟩
        by_cases h : i = j
        · subst h; simp
        · simp [h]⟩ }
  have hclm : (1 : ℝ) ≤ ‖bandToCLM A‖ := by
    calc (1 : ℝ) = ‖A.entry 0 0‖ := by simp [A]
      _ ≤ coefNorm A.entry := norm_entry_le_coefNorm A 0 0
      _ ≤ ‖bandToCLM A‖ := coefNorm_le_norm_bandToCLM A
  have hnorm : (1 : ℝ) ≤ ‖A‖ := by
    rw [BoundedBandMatrix.norm_def]
    exact hclm
  refine ⟨A, fun h ↦ ?_, hclm, by linarith⟩
  have h00 : A.entry 0 0 = (0 : BoundedBandMatrix 𝕜 1 1).entry 0 0 :=
    congrArg (fun M ↦ M.entry 0 0) h
  simp [A] at h00

/-- Nonzero strictly lower `1`-banded bounded matrix witness with positive norm. -/
theorem exists_strictLowerBandMatrix_nonzero (𝕜 : Type*) [RCLike 𝕜] :
    ∃ E : StrictLowerBandMatrix 𝕜 1, E ≠ 0 ∧ 0 < ‖E‖ := by
  let E : StrictLowerBandMatrix 𝕜 1 :=
    { entry := fun i j ↦ if i = 1 ∧ j = 0 then (1 : 𝕜) else 0
      strict_lower := fun i j hij ↦ ite_eq_right_iff.mpr (by omega)
      bandwidth_le := fun i j hij ↦ ite_eq_right_iff.mpr (by omega)
      bdd := ⟨1, by
        rintro _ ⟨⟨i, j⟩, rfl⟩
        dsimp only
        split_ifs <;> simp⟩ }
  have h1 : (1 : ℝ) ≤ ‖E‖ := by
    rw [StrictLowerBandMatrix.norm_def, coefNorm_def]
    calc (1 : ℝ) = ‖E.entry 1 0‖ := by simp [E]
      _ ≤ sSup (Set.range fun x : ℕ × ℕ ↦ ‖E.entry x.1 x.2‖) :=
          le_csSup E.bdd ⟨(1, 0), rfl⟩
  refine ⟨E, fun h ↦ ?_, by linarith⟩
  have h10 : E.entry 1 0 = (0 : StrictLowerBandMatrix 𝕜 1).entry 1 0 :=
    congrArg (fun M ↦ M.entry 1 0) h
  simp [E] at h10

end NonVacuity

end SequenceSpace
