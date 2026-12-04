module

public import PaperLib.Analysis.Matrix.SparsityNorm
public import PaperLib.Statistics.HighDimensional.RestrictedIsometry
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Successive Projection Algorithm (SPA): Definitions, Projector Algebra, and Noiseless Recovery

Deterministic Successive Projection Algorithm (SPA) for separable nonnegative matrix
factorization and simplex mixed-membership recovery (`U = Θ * W + N`), with smallest-index
tie-breaking matching standard implementations:

1. **Convex simplex geometry**: variance-type norm identity for affine/convex combinations
   (`Matrix.simplex_convex_comb_norm_sq_eq`) and the convex-hull Euclidean envelope bound
   (`Matrix.simplex_convex_comb_norm_le_max`).
2. **SPA primitives and orthogonal-projection structure**: smallest maximizing row selection
   (`Matrix.spaArgmaxRow`), rank-one orthogonal projection step (`Matrix.spaProjectStep`),
   iterated residual matrices (`Matrix.spaResidual`), orthogonal complement projectors
   (`Matrix.spaProjMatrix`), selected indices (`Matrix.spaIndex`), extracted vertex submatrix
   (`Matrix.spaVertices`), and membership matrix estimator (`Matrix.spaMembershipEstimate`).
3. **Noiseless exact recovery**: when `Θ` has simplex rows with at least one pure node per
   community and `W` is invertible, SPA recovers a pure node for every community up to permutation
   and recovers `Θ` up to the inverse column permutation (`Matrix.spa_noiseless_exact_recovery`),
   illustrated on a `Fin 3 × Fin 2` non-vacuity witness (`Matrix.spa_noiseless_witness_fin3`).

## Main declarations

- `Matrix.simplex_convex_comb_norm_sq_eq`, `Matrix.simplex_convex_comb_vecL2NormSq_eq`,
  `Matrix.simplex_convex_comb_norm_le_max`, `Matrix.simplex_convex_comb_vecL2Norm_le_max`.
- `Matrix.spaArgmaxRow`, `Matrix.spaProjectStep`, `Matrix.spaResidual`, `Matrix.spaProjMatrix`,
  `Matrix.spaIndex`, `Matrix.spaVertices`, `Matrix.spaMembershipEstimate`.
- `Matrix.spa_noiseless_exact_recovery`, `Matrix.spa_noiseless_witness_fin3`.
-/

public section

open scoped RealInnerProductSpace

namespace Matrix

open PaperLib.Matrix

/-! ### 1. Convex Simplex Geometry -/

section SimplexGeometry

/-- **Affine/convex combination squared-norm identity** in a real inner product space:
whenever `∑ l, π l = 1`, `‖∑ l, π l • w l‖ ^ 2` equals
`∑ l, π l * ‖w l‖ ^ 2 - (1 / 2) * ∑ l, ∑ l', π l * π l' * ‖w l - w l'‖ ^ 2`. -/
theorem simplex_convex_comb_norm_sq_eq {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (π : ι → ℝ) (hsum : ∑ l : ι, π l = 1) (w : ι → E) :
    ‖∑ l : ι, π l • w l‖ ^ 2 =
      ∑ l : ι, π l * ‖w l‖ ^ 2 -
        (1 / 2 : ℝ) * ∑ l : ι, ∑ l' : ι, π l * π l' * ‖w l - w l'‖ ^ 2 := by
  have hexp (l l' : ι) : ‖w l - w l'‖ ^ 2 = ‖w l‖ ^ 2 - 2 * ⟪w l, w l'⟫ + ‖w l'‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, real_inner_sub_sub_self]
  have hA : (∑ l : ι, ∑ l' : ι, π l * π l' * ‖w l‖ ^ 2) = ∑ l : ι, π l * ‖w l‖ ^ 2 :=
    Finset.sum_congr rfl fun l _ ↦ by
      rw [show (∑ l' : ι, π l * π l' * ‖w l‖ ^ 2) = (π l * ‖w l‖ ^ 2) * ∑ l' : ι, π l' by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hsum, mul_one]
  have hC : (∑ l : ι, ∑ l' : ι, π l * π l' * ‖w l'‖ ^ 2) = ∑ l' : ι, π l' * ‖w l'‖ ^ 2 := by
    rw [show (∑ l : ι, ∑ l' : ι, π l * π l' * ‖w l'‖ ^ 2) =
        (∑ l : ι, π l) * ∑ l' : ι, π l' * ‖w l'‖ ^ 2 by
      rw [Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring, hsum, one_mul]
  have hB : (∑ l : ι, ∑ l' : ι, π l * π l' * (2 * ⟪w l, w l'⟫)) =
      2 * ‖∑ l : ι, π l • w l‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [inner_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l' _ ↦ by rw [real_inner_smul_left, real_inner_smul_right]; ring
  have hdouble : ∑ l : ι, ∑ l' : ι, π l * π l' * ‖w l - w l'‖ ^ 2 =
      2 * ∑ l : ι, π l * ‖w l‖ ^ 2 - 2 * ‖∑ l : ι, π l • w l‖ ^ 2 := by
    simp_rw [hexp, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hA, hB, hC]
    ring
  rw [hdouble]; ring

/-- Vector `vecL2NormSq` specialization of `Matrix.simplex_convex_comb_norm_sq_eq`. -/
theorem simplex_convex_comb_vecL2NormSq_eq {ι n : Type*} [Fintype ι] [Fintype n]
    (π : ι → ℝ) (hsum : ∑ l : ι, π l = 1) (w : ι → n → ℝ) :
    vecL2NormSq (fun j : n ↦ ∑ l : ι, π l * w l j) =
      ∑ l : ι, π l * vecL2NormSq (w l) -
        (1 / 2 : ℝ) * ∑ l : ι, ∑ l' : ι, π l * π l' * vecL2NormSq (w l - w l') := by
  let e : ι → EuclideanSpace ℝ n := fun l ↦ WithLp.toLp 2 (w l)
  have hcomb : WithLp.toLp 2 (fun j : n ↦ ∑ l : ι, π l * w l j) = ∑ l : ι, π l • e l := by
    ext j; simp [e, Finset.sum_apply]
  have hn (v : n → ℝ) : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖ ^ 2 = vecL2NormSq v := by
    rw [← vecL2Norm_eq_norm_toLp, sq_vecL2Norm]
  have h := simplex_convex_comb_norm_sq_eq π hsum e
  rw [← hcomb, hn] at h
  simpa only [e, ← WithLp.toLp_sub, hn] using h

/-- **Convex-hull Euclidean norm envelope**: for nonnegative weights summing to `1`,
`‖∑ l, π l • w l‖ ≤ Finset.univ.sup' Finset.univ_nonempty (fun l ↦ ‖w l‖)`. -/
theorem simplex_convex_comb_norm_le_max {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {π : ι → ℝ} (hnn : ∀ l : ι, 0 ≤ π l) (hsum : ∑ l : ι, π l = 1) (w : ι → E) :
    ‖∑ l : ι, π l • w l‖ ≤ Finset.univ.sup' Finset.univ_nonempty (fun l : ι ↦ ‖w l‖) := by
  set M := Finset.univ.sup' Finset.univ_nonempty (fun l : ι ↦ ‖w l‖)
  calc ‖∑ l : ι, π l • w l‖ ≤ ∑ l : ι, ‖π l • w l‖ := norm_sum_le _ _
    _ = ∑ l : ι, π l * ‖w l‖ := Finset.sum_congr rfl fun l _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hnn l)]
    _ ≤ ∑ l : ι, π l * M := Finset.sum_le_sum fun l _ ↦
          mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k : ι ↦ ‖w k‖) (Finset.mem_univ l))
            (hnn l)
    _ = M := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Vector `vecL2Norm` specialization of `Matrix.simplex_convex_comb_norm_le_max`. -/
theorem simplex_convex_comb_vecL2Norm_le_max {ι n : Type*} [Fintype ι] [Nonempty ι] [Fintype n]
    {π : ι → ℝ} (hnn : ∀ l : ι, 0 ≤ π l) (hsum : ∑ l : ι, π l = 1) (w : ι → n → ℝ) :
    vecL2Norm (fun j : n ↦ ∑ l : ι, π l * w l j) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun l : ι ↦ vecL2Norm (w l)) := by
  let e : ι → EuclideanSpace ℝ n := fun l ↦ WithLp.toLp 2 (w l)
  have hcomb : WithLp.toLp 2 (fun j : n ↦ ∑ l : ι, π l * w l j) = ∑ l : ι, π l • e l := by
    ext j; simp [e, Finset.sum_apply]
  have hn (v : n → ℝ) : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖ = vecL2Norm v :=
    (vecL2Norm_eq_norm_toLp v).symm
  rw [vecL2Norm_eq_norm_toLp, hcomb]
  simpa only [e, hn] using simplex_convex_comb_norm_le_max hnn hsum e

end SimplexGeometry

/-! ### 2. SPA Algorithm Definitions and Projector Algebra -/

section SpaDefinitions

/-- Smallest row index `i : m` maximizing the squared Euclidean row norm `∑ j, R i j ^ 2`
(equivalently `R.rowL2Norm i`). -/
noncomputable def spaArgmaxRow {m n : Type*} [Fintype m] [LinearOrder m] [Nonempty m]
    [Fintype n] (R : Matrix m n ℝ) : m :=
  (Finset.univ.filter (p := fun i : m ↦
    ∀ k : m, ∑ j : n, R k j ^ 2 ≤ ∑ j : n, R i j ^ 2)).min'
    (by
      obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_max_image
        (fun i : m ↦ ∑ j : n, R i j ^ 2) Finset.univ_nonempty
      exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k ↦ hi₀ k (Finset.mem_univ _)⟩⟩)

/-- Definitional expansion of `Matrix.spaArgmaxRow`. -/
theorem spaArgmaxRow_def {m n : Type*} [Fintype m] [LinearOrder m] [Nonempty m]
    [Fintype n] (R : Matrix m n ℝ) :
    R.spaArgmaxRow =
      (Finset.univ.filter (p := fun i : m ↦
        ∀ k : m, ∑ j : n, R k j ^ 2 ≤ ∑ j : n, R i j ^ 2)).min'
        (by
          obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_max_image
            (fun i : m ↦ ∑ j : n, R i j ^ 2) Finset.univ_nonempty
          exact ⟨i₀, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, fun k ↦ hi₀ k (Finset.mem_univ _)⟩⟩) := by rfl

/-- One SPA orthogonal projection step: projects every row of `R` onto `vᗮ` (returning `R`
unchanged when `v = 0`). -/
noncomputable def spaProjectStep {m n : Type*} [Fintype n]
    (R : Matrix m n ℝ) (v : n → ℝ) : Matrix m n ℝ :=
  if v ⬝ᵥ v = 0 then R else R - Matrix.of fun i j ↦ ((R i ⬝ᵥ v) / (v ⬝ᵥ v)) * v j

/-- Definitional expansion of `Matrix.spaProjectStep`. -/
theorem spaProjectStep_def {m n : Type*} [Fintype n] (R : Matrix m n ℝ) (v : n → ℝ) :
    R.spaProjectStep v =
      if v ⬝ᵥ v = 0 then R else R - Matrix.of fun i j ↦ ((R i ⬝ᵥ v) / (v ⬝ᵥ v)) * v j := by rfl

/-- Residual matrix of SPA at step `s : ℕ`, obtained by `s` iterated projection steps. -/
noncomputable def spaResidual {m n : Type*} [Fintype m] [LinearOrder m] [Nonempty m]
    [Fintype n] (U : Matrix m n ℝ) : ℕ → Matrix m n ℝ
  | 0 => U
  | s + 1 => let R := spaResidual U s; R.spaProjectStep (R R.spaArgmaxRow)

/-- Definitional expansion of `Matrix.spaResidual`. -/
theorem spaResidual_def {m n : Type*} [Fintype m] [LinearOrder m] [Nonempty m]
    [Fintype n] (U : Matrix m n ℝ) :
    U.spaResidual = fun s ↦ match s with
      | 0 => U
      | s + 1 => let R := U.spaResidual s; R.spaProjectStep (R R.spaArgmaxRow) := by
  ext s i j; cases s <;> rfl

/-- Selected row index at step `s : ℕ` of SPA applied to `U`. -/
noncomputable def spaIndex {m n : Type*} [Fintype m] [LinearOrder m] [Nonempty m]
    [Fintype n] (U : Matrix m n ℝ) (s : ℕ) : m := (U.spaResidual s).spaArgmaxRow

/-- Definitional expansion of `Matrix.spaIndex`. -/
theorem spaIndex_def {m n : Type*} [Fintype m] [LinearOrder m] [Nonempty m]
    [Fintype n] (U : Matrix m n ℝ) (s : ℕ) :
    U.spaIndex s = (U.spaResidual s).spaArgmaxRow := by rfl

/-- `r × r` matrix of rows of `U` selected by the first `r` steps of SPA. -/
noncomputable def spaVertices {m : Type*} [Fintype m] [LinearOrder m] [Nonempty m]
    {r : ℕ} (U : Matrix m (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  U.submatrix (fun s : Fin r ↦ U.spaIndex s.1) id

/-- Definitional expansion of `Matrix.spaVertices`. -/
theorem spaVertices_def {m : Type*} [Fintype m] [LinearOrder m] [Nonempty m]
    {r : ℕ} (U : Matrix m (Fin r) ℝ) :
    U.spaVertices = U.submatrix (fun s : Fin r ↦ U.spaIndex s.1) id := by rfl

/-- SPA membership-matrix estimate `U * (U.spaVertices)⁻¹`. -/
noncomputable def spaMembershipEstimate {m : Type*} [Fintype m] [LinearOrder m] [Nonempty m]
    {r : ℕ} (U : Matrix m (Fin r) ℝ) : Matrix m (Fin r) ℝ := U * (U.spaVertices)⁻¹

/-- Definitional expansion of `Matrix.spaMembershipEstimate`. -/
theorem spaMembershipEstimate_def {m : Type*} [Fintype m] [LinearOrder m] [Nonempty m]
    {r : ℕ} (U : Matrix m (Fin r) ℝ) :
    U.spaMembershipEstimate = U * (U.spaVertices)⁻¹ := by rfl

/-- Cumulative right orthogonal projector `P_s` generated by the first `s` SPA steps:
`U.spaResidual s = U * U.spaProjMatrix s`. -/
noncomputable def spaProjMatrix {m n : Type*} [Fintype m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] (U : Matrix m n ℝ) : ℕ → Matrix n n ℝ
  | 0 => 1
  | s + 1 =>
      let v := U.spaResidual s (U.spaIndex s)
      spaProjMatrix U s * (1 - (v ⬝ᵥ v)⁻¹ • Matrix.vecMulVec v v)

/-- Definitional expansion of `Matrix.spaProjMatrix`. -/
theorem spaProjMatrix_def {m n : Type*} [Fintype m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] (U : Matrix m n ℝ) :
    U.spaProjMatrix = fun s ↦ match s with
      | 0 => 1
      | s + 1 =>
          let v := U.spaResidual s (U.spaIndex s)
          U.spaProjMatrix s * (1 - (v ⬝ᵥ v)⁻¹ • Matrix.vecMulVec v v) := by
  ext s i j; cases s <;> rfl

end SpaDefinitions

section SpaBasicAPI

@[simp]
theorem spaResidual_zero {m n : Type*} [Fintype m] [LinearOrder m] [Nonempty m]
    [Fintype n] (U : Matrix m n ℝ) : U.spaResidual 0 = U := by rfl

@[simp]
theorem spaResidual_succ {m n : Type*} [Fintype m] [LinearOrder m] [Nonempty m]
    [Fintype n] (U : Matrix m n ℝ) (s : ℕ) :
    U.spaResidual (s + 1) =
      (U.spaResidual s).spaProjectStep ((U.spaResidual s) (U.spaIndex s)) := by rfl

@[simp]
theorem spaVertices_apply {m : Type*} [Fintype m] [LinearOrder m] [Nonempty m]
    {r : ℕ} (U : Matrix m (Fin r) ℝ) (s j : Fin r) :
    U.spaVertices s j = U (U.spaIndex s.1) j := by rfl

@[simp]
theorem spaVertices_row {m : Type*} [Fintype m] [LinearOrder m] [Nonempty m]
    {r : ℕ} (U : Matrix m (Fin r) ℝ) (s : Fin r) :
    U.spaVertices s = U (U.spaIndex s.1) := by rfl

@[simp]
theorem spaProjMatrix_zero {m n : Type*} [Fintype m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] (U : Matrix m n ℝ) : U.spaProjMatrix 0 = 1 := by rfl

@[simp]
theorem spaProjMatrix_succ {m n : Type*} [Fintype m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] (U : Matrix m n ℝ) (s : ℕ) :
    U.spaProjMatrix (s + 1) =
      let v := U.spaResidual s (U.spaIndex s)
      U.spaProjMatrix s * (1 - (v ⬝ᵥ v)⁻¹ • Matrix.vecMulVec v v) := by rfl

section ArgmaxRowAPI

variable {m n : Type*} [Fintype m] [LinearOrder m] [Nonempty m] [Fintype n]

private lemma spaArgmaxRow_mem_filter (R : Matrix m n ℝ) :
    R.spaArgmaxRow ∈ Finset.univ.filter (p := fun i : m ↦
      ∀ k : m, ∑ j : n, R k j ^ 2 ≤ ∑ j : n, R i j ^ 2) := by
  rw [spaArgmaxRow_def]; exact Finset.min'_mem _ _

/-- Every row of `R` has squared Euclidean norm at most that of `R.spaArgmaxRow`. -/
theorem sum_sq_le_spaArgmaxRow (R : Matrix m n ℝ) (k : m) :
    ∑ j : n, R k j ^ 2 ≤ ∑ j : n, R R.spaArgmaxRow j ^ 2 :=
  (Finset.mem_filter.mp (spaArgmaxRow_mem_filter R)).2 k

/-- Every row of `R` has Euclidean norm at most `R.rowL2Norm R.spaArgmaxRow`. -/
theorem rowL2Norm_le_spaArgmaxRow (R : Matrix m n ℝ) (k : m) :
    R.rowL2Norm k ≤ R.rowL2Norm R.spaArgmaxRow := by
  rw [rowL2Norm_def, rowL2Norm_def]; exact Real.sqrt_le_sqrt (sum_sq_le_spaArgmaxRow R k)

/-- `R.spaArgmaxRow` is at most any row index maximizing squared Euclidean row norm. -/
theorem spaArgmaxRow_le_of_forall_le (R : Matrix m n ℝ) {i : m}
    (hi : ∀ k : m, ∑ j : n, R k j ^ 2 ≤ ∑ j : n, R i j ^ 2) :
    R.spaArgmaxRow ≤ i := by
  rw [spaArgmaxRow_def]
  exact Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)

/-- Tie-breaking minimality: any row `i` achieving the same squared Euclidean norm as
`R.spaArgmaxRow` satisfies `R.spaArgmaxRow ≤ i`. -/
theorem spaArgmaxRow_le_of_sum_sq_eq (R : Matrix m n ℝ) {i : m}
    (hi : ∑ j : n, R i j ^ 2 = ∑ j : n, R R.spaArgmaxRow j ^ 2) :
    R.spaArgmaxRow ≤ i :=
  spaArgmaxRow_le_of_forall_le R fun k ↦ (sum_sq_le_spaArgmaxRow R k).trans_eq hi.symm

/-- `R.rowL2Norm R.spaArgmaxRow` equals `R.maxRowEuclideanNorm`. -/
theorem rowL2Norm_spaArgmaxRow_eq_maxRowEuclideanNorm (R : Matrix m n ℝ) :
    R.rowL2Norm R.spaArgmaxRow = R.maxRowEuclideanNorm := by
  refine le_antisymm (R.rowL2Norm_le_maxRowEuclideanNorm _) ?_
  rw [maxRowEuclideanNorm_le_iff_rowL2Norm _ (R.rowL2Norm_nonneg _)]
  exact rowL2Norm_le_spaArgmaxRow R

end ArgmaxRowAPI

section ProjectStepAPI

private lemma dotProduct_self_eq_sum_sq {n : Type*} [Fintype n] (v : n → ℝ) :
    v ⬝ᵥ v = ∑ j : n, v j ^ 2 := by
  rw [dotProduct]; exact Finset.sum_congr rfl fun j _ ↦ (sq (v j)).symm

private lemma dotProduct_self_eq_zero_iff {n : Type*} [Fintype n] (v : n → ℝ) :
    v ⬝ᵥ v = 0 ↔ v = 0 := by
  rw [dotProduct_self_eq_sum_sq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [funext_iff]

@[simp]
theorem spaProjectStep_zero_vec {m n : Type*} [Fintype n] (R : Matrix m n ℝ) :
    R.spaProjectStep 0 = R := by rw [spaProjectStep_def]; simp

@[simp]
theorem spaProjectStep_apply {m n : Type*} [Fintype n] (R : Matrix m n ℝ) (v : n → ℝ)
    (i : m) (j : n) :
    R.spaProjectStep v i j = R i j - ((R i ⬝ᵥ v) / (v ⬝ᵥ v)) * v j := by
  rw [spaProjectStep_def]; split_ifs with hv
  · simp [(dotProduct_self_eq_zero_iff v).mp hv]
  · simp

@[simp]
theorem spaProjectStep_row {m n : Type*} [Fintype n] (R : Matrix m n ℝ) (v : n → ℝ) (i : m) :
    (R.spaProjectStep v) i = R i - ((R i ⬝ᵥ v) / (v ⬝ᵥ v)) • v := by ext j; simp

/-- Matrix multiplication form of `Matrix.spaProjectStep`:
`R.spaProjectStep v = R * (1 - (v ⬝ᵥ v)⁻¹ • Matrix.vecMulVec v v)`. -/
theorem spaProjectStep_eq_mul {m n : Type*} [Fintype n] [DecidableEq n]
    (R : Matrix m n ℝ) (v : n → ℝ) :
    R.spaProjectStep v = R * (1 - (v ⬝ᵥ v)⁻¹ • Matrix.vecMulVec v v) := by
  ext i j
  rw [spaProjectStep_apply, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_smul,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  have hdot : (∑ k : n, R i k * (Matrix.vecMulVec v v) k j) = (R i ⬝ᵥ v) * v j := by
    rw [dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [vecMulVec_apply]; ring
  rw [hdot, div_eq_mul_inv]; ring

/-- `Matrix.spaProjectStep` commutes with left matrix multiplication. -/
theorem mul_spaProjectStep {p m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix p m ℝ) (R : Matrix m n ℝ) (v : n → ℝ) :
    (A * R).spaProjectStep v = A * R.spaProjectStep v := by
  ext i j
  rw [spaProjectStep_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [spaProjectStep_apply, mul_sub, Finset.sum_sub_distrib]
  congr 1
  have hdot : (A * R) i ⬝ᵥ v = ∑ l : m, A i l * (R l ⬝ᵥ v) := by
    simp only [dotProduct, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hdot, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [div_eq_mul_inv]; ring

@[simp]
theorem spaProjectStep_add {m n : Type*} [Fintype n] (R₁ R₂ : Matrix m n ℝ) (v : n → ℝ) :
    (R₁ + R₂).spaProjectStep v = R₁.spaProjectStep v + R₂.spaProjectStep v := by
  ext i j
  have hrow : (R₁ + R₂) i = R₁ i + R₂ i := rfl
  simp only [spaProjectStep_apply, Matrix.add_apply, hrow, add_dotProduct]; ring

@[simp]
theorem spaProjectStep_smul {m n : Type*} [Fintype n] (c : ℝ) (R : Matrix m n ℝ) (v : n → ℝ) :
    (c • R).spaProjectStep v = c • R.spaProjectStep v := by
  ext i j
  have hrow : (c • R) i = c • R i := rfl
  simp only [spaProjectStep_apply, Matrix.smul_apply, smul_eq_mul, hrow, smul_dotProduct]; ring

/-- Every row of `R.spaProjectStep v` is orthogonal to `v`. -/
theorem spaProjectStep_row_dot_self_eq_zero {m n : Type*} [Fintype n]
    (R : Matrix m n ℝ) (v : n → ℝ) (i : m) : (R.spaProjectStep v) i ⬝ᵥ v = 0 := by
  by_cases hv : v ⬝ᵥ v = 0
  · simp [(dotProduct_self_eq_zero_iff v).mp hv]
  · rw [spaProjectStep_row, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      div_mul_cancel₀ _ hv, sub_self]

/-- `Matrix.spaProjectStep` preserves orthogonality to vectors orthogonal to `v`. -/
theorem spaProjectStep_row_dot_of_dot_eq_zero {m n : Type*} [Fintype n]
    (R : Matrix m n ℝ) (v u : n → ℝ) (hvu : v ⬝ᵥ u = 0) (i : m) :
    (R.spaProjectStep v) i ⬝ᵥ u = R i ⬝ᵥ u := by
  rw [spaProjectStep_row, sub_dotProduct, smul_dotProduct, smul_eq_mul, hvu, mul_zero, sub_zero]

/-- If row `i` of `R` is zero, row `i` of `R.spaProjectStep v` remains zero. -/
theorem spaProjectStep_row_of_row_eq_zero {m n : Type*} [Fintype n]
    {R : Matrix m n ℝ} {i : m} (hi : R i = 0) (v : n → ℝ) : (R.spaProjectStep v) i = 0 := by
  ext j; simp [hi]

/-- Exact Pythagorean squared-norm drop of `Matrix.spaProjectStep` on row `i`. -/
theorem spaProjectStep_row_norm_sq {m n : Type*} [Fintype n]
    (R : Matrix m n ℝ) (v : n → ℝ) (i : m) :
    ∑ j : n, (R.spaProjectStep v) i j ^ 2 =
      (∑ j : n, R i j ^ 2) - (R i ⬝ᵥ v) ^ 2 / (v ⬝ᵥ v) := by
  rw [← dotProduct_self_eq_sum_sq, ← dotProduct_self_eq_sum_sq]
  by_cases hv : v ⬝ᵥ v = 0
  · simp [(dotProduct_self_eq_zero_iff v).mp hv]
  · rw [spaProjectStep_row, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, smul_dotProduct, dotProduct_comm v (R i)]
    simp only [smul_eq_mul]; field_simp [hv]; ring

/-- Euclidean row norm never increases under `Matrix.spaProjectStep`. -/
theorem spaProjectStep_rowL2Norm_le {m n : Type*} [Fintype n]
    (R : Matrix m n ℝ) (v : n → ℝ) (i : m) :
    (R.spaProjectStep v).rowL2Norm i ≤ R.rowL2Norm i := by
  rw [rowL2Norm_def, rowL2Norm_def]; refine Real.sqrt_le_sqrt ?_; rw [spaProjectStep_row_norm_sq]
  have hnn : 0 ≤ (R i ⬝ᵥ v) ^ 2 / (v ⬝ᵥ v) :=
    div_nonneg (sq_nonneg _) (by rw [dotProduct_self_eq_sum_sq]; positivity)
  linarith

/-- Maximum Euclidean row norm never increases under `Matrix.spaProjectStep`. -/
theorem spaProjectStep_maxRowEuclideanNorm_le {m n : Type*} [Fintype m] [Fintype n]
    (R : Matrix m n ℝ) (v : n → ℝ) :
    (R.spaProjectStep v).maxRowEuclideanNorm ≤ R.maxRowEuclideanNorm := by
  rw [maxRowEuclideanNorm_le_iff_rowL2Norm _ R.maxRowEuclideanNorm_nonneg]
  exact fun i ↦ (spaProjectStep_rowL2Norm_le R v i).trans (R.rowL2Norm_le_maxRowEuclideanNorm i)

end ProjectStepAPI

section ResidualProjectorStructure

/-- Matrix-product factorization of the SPA residual at step `s`:
`U.spaResidual s = U * U.spaProjMatrix s`. -/
theorem spaResidual_eq_mul_spaProjMatrix {m n : Type*} [Fintype m] [LinearOrder m]
    [Nonempty m] [Fintype n] [DecidableEq n] (U : Matrix m n ℝ) (s : ℕ) :
    U.spaResidual s = U * spaProjMatrix U s := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [spaResidual_succ, spaProjectStep_eq_mul]; nth_rw 1 [ih]
      rw [Matrix.mul_assoc, spaProjMatrix_succ]

/-- Previously selected rows vanish in all later SPA residual matrices. -/
theorem spaResidual_row_of_lt {m n : Type*} [Fintype m] [LinearOrder m] [Nonempty m]
    [Fintype n] (U : Matrix m n ℝ) {t s : ℕ} (hts : t < s) :
    U.spaResidual s (U.spaIndex t) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hts
  induction k with
  | zero =>
      ext j; rw [Nat.add_zero, spaResidual_succ, spaProjectStep_apply]
      set v := U.spaResidual t (U.spaIndex t)
      by_cases hv : v ⬝ᵥ v = 0
      · have hv0 := (dotProduct_self_eq_zero_iff v).mp hv; change v j - _ = 0; rw [hv0]; simp
      · change v j - ((v ⬝ᵥ v) / (v ⬝ᵥ v)) * v j = 0; rw [div_self hv, one_mul, sub_self]
  | succ k ih =>
      rw [show t + (k + 1) + 1 = (t + k + 1) + 1 by omega, spaResidual_succ]
      exact spaProjectStep_row_of_row_eq_zero (ih (by omega)) _

/-- Euclidean row norm of `U.spaResidual s` is at most the original row norm of `U`. -/
theorem spaResidual_rowL2Norm_le {m n : Type*} [Fintype m] [LinearOrder m] [Nonempty m]
    [Fintype n] (U : Matrix m n ℝ) (s : ℕ) (i : m) :
    (U.spaResidual s).rowL2Norm i ≤ U.rowL2Norm i := by
  induction s with
  | zero => simp
  | succ s ih => rw [spaResidual_succ]; exact (spaProjectStep_rowL2Norm_le _ _ i).trans ih

/-- Maximum Euclidean row norm of `U.spaResidual s` is at most `U.maxRowEuclideanNorm`. -/
theorem spaResidual_maxRowEuclideanNorm_le {m n : Type*} [Fintype m] [LinearOrder m] [Nonempty m]
    [Fintype n] (U : Matrix m n ℝ) (s : ℕ) :
    (U.spaResidual s).maxRowEuclideanNorm ≤ U.maxRowEuclideanNorm := by
  rw [maxRowEuclideanNorm_le_iff_rowL2Norm _ U.maxRowEuclideanNorm_nonneg]
  exact fun i ↦ (spaResidual_rowL2Norm_le U s i).trans (U.rowL2Norm_le_maxRowEuclideanNorm i)

private lemma spaResidual_row_dot_prev_eq_zero {m n : Type*} [Fintype m] [LinearOrder m]
    [Nonempty m] [Fintype n] (U : Matrix m n ℝ) :
    ∀ s : ℕ, ∀ t < s, ∀ i : m,
      U.spaResidual s i ⬝ᵥ U.spaResidual t (U.spaIndex t) = 0
  | 0, _, ht, _ => absurd ht (Nat.not_lt_zero _)
  | s + 1, t, ht, i => by
      rcases lt_trichotomy t s with hlt | rfl | hgt
      · rw [spaResidual_succ, spaProjectStep_row_dot_of_dot_eq_zero _ _ _
          (spaResidual_row_dot_prev_eq_zero U s t hlt (U.spaIndex s)) i]
        exact spaResidual_row_dot_prev_eq_zero U s t hlt i
      · rw [spaResidual_succ]; exact spaProjectStep_row_dot_self_eq_zero _ _ i
      · omega

private lemma vecMulVec_mul_vecMulVec_eq_zero {n : Type*} [Fintype n]
    {u v : n → ℝ} (huv : u ⬝ᵥ v = 0) :
    Matrix.vecMulVec u u * Matrix.vecMulVec v v = 0 := by
  ext a b; rw [Matrix.mul_apply, Matrix.zero_apply]
  calc ∑ k : n, Matrix.vecMulVec u u a k * Matrix.vecMulVec v v k b
      = (u a * v b) * (u ⬝ᵥ v) := by
          rw [dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by simp only [vecMulVec_apply]; ring
    _ = 0 := by rw [huv, mul_zero]

private lemma spaProjMatrix_step_orth {m n : Type*} [Fintype m] [LinearOrder m] [Nonempty m]
    [Fintype n] (U : Matrix m n ℝ) {t s : ℕ} (hts : t < s) :
    let u := U.spaResidual t (U.spaIndex t)
    let v := U.spaResidual s (U.spaIndex s)
    Matrix.vecMulVec u u * Matrix.vecMulVec v v = 0 ∧
      Matrix.vecMulVec v v * Matrix.vecMulVec u u = 0 := by
  have h1 := spaResidual_row_dot_prev_eq_zero U s t hts (U.spaIndex s)
  have h2 : U.spaResidual t (U.spaIndex t) ⬝ᵥ U.spaResidual s (U.spaIndex s) = 0 := by
    rw [dotProduct_comm]; exact h1
  exact ⟨vecMulVec_mul_vecMulVec_eq_zero h2, vecMulVec_mul_vecMulVec_eq_zero h1⟩

private lemma spaProjMatrix_eq_one_sub_sum {m n : Type*} [Fintype m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] (U : Matrix m n ℝ) (s : ℕ) :
    spaProjMatrix U s =
      1 - ∑ t ∈ Finset.range s,
        ((U.spaResidual t (U.spaIndex t) ⬝ᵥ U.spaResidual t (U.spaIndex t))⁻¹ •
          Matrix.vecMulVec (U.spaResidual t (U.spaIndex t)) (U.spaResidual t (U.spaIndex t))) := by
  induction s with
  | zero => simp
  | succ s ih =>
      set v := U.spaResidual s (U.spaIndex s)
      set c := (v ⬝ᵥ v)⁻¹
      rw [spaProjMatrix_succ, ih, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
        Matrix.sum_mul, Finset.sum_range_succ]
      have hzero : (∑ t ∈ Finset.range s,
          ((U.spaResidual t (U.spaIndex t) ⬝ᵥ U.spaResidual t (U.spaIndex t))⁻¹ •
            Matrix.vecMulVec (U.spaResidual t (U.spaIndex t))
              (U.spaResidual t (U.spaIndex t))) * (c • Matrix.vecMulVec v v)) = 0 :=
        Finset.sum_eq_zero fun t ht ↦ by
          rw [Matrix.smul_mul, Matrix.mul_smul,
            (spaProjMatrix_step_orth U (Finset.mem_range.mp ht)).1, smul_zero, smul_zero]
      rw [hzero, sub_zero]; abel

private lemma spaProjMatrix_transpose {m n : Type*} [Fintype m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] (U : Matrix m n ℝ) (s : ℕ) :
    (spaProjMatrix U s)ᵀ = spaProjMatrix U s := by
  rw [spaProjMatrix_eq_one_sub_sum, transpose_sub, transpose_one, transpose_sum]
  refine congrArg (1 - ·) (Finset.sum_congr rfl fun t _ ↦ ?_)
  rw [transpose_smul]; congr 1; ext a b; simp [vecMulVec_apply, mul_comm]

private lemma spaProjMatrix_mul_self {m n : Type*} [Fintype m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] (U : Matrix m n ℝ) (s : ℕ) :
    spaProjMatrix U s * spaProjMatrix U s = spaProjMatrix U s := by
  induction s with
  | zero => simp
  | succ s ih =>
      set v := U.spaResidual s (U.spaIndex s)
      set c := (v ⬝ᵥ v)⁻¹
      set V := c • Matrix.vecMulVec v v
      set P := (1 : Matrix n n ℝ) - V
      have hPP : P * P = P := by
        by_cases hv : v ⬝ᵥ v = 0
        · simp [P, V, (dotProduct_self_eq_zero_iff v).mp hv]
        · have hvv : Matrix.vecMulVec v v * Matrix.vecMulVec v v =
              (v ⬝ᵥ v) • Matrix.vecMulVec v v := by
            ext a b; rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
              Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ ↦ by simp only [vecMulVec_apply]; ring
          rw [show P = 1 - c • Matrix.vecMulVec v v from rfl, Matrix.sub_mul, Matrix.one_mul,
            Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hvv, smul_smul,
            smul_smul, mul_assoc c c (v ⬝ᵥ v), inv_mul_cancel₀ hv, mul_one, sub_self, sub_zero]
      set S := ∑ t ∈ Finset.range s,
        ((U.spaResidual t (U.spaIndex t) ⬝ᵥ U.spaResidual t (U.spaIndex t))⁻¹ •
          Matrix.vecMulVec (U.spaResidual t (U.spaIndex t)) (U.spaResidual t (U.spaIndex t)))
      have hSV : S * V = 0 := by
        rw [Matrix.sum_mul]; exact Finset.sum_eq_zero fun t ht ↦ by
          rw [Matrix.smul_mul, Matrix.mul_smul,
            (spaProjMatrix_step_orth U (Finset.mem_range.mp ht)).1, smul_zero, smul_zero]
      have hVS : V * S = 0 := by
        rw [Matrix.mul_sum]; exact Finset.sum_eq_zero fun t ht ↦ by
          rw [Matrix.smul_mul, Matrix.mul_smul,
            (spaProjMatrix_step_orth U (Finset.mem_range.mp ht)).2, smul_zero, smul_zero]
      have hQP : spaProjMatrix U s * P = P * spaProjMatrix U s := by
        rw [spaProjMatrix_eq_one_sub_sum]
        calc (1 - S) * (1 - V) = 1 - S - V + S * V := by
              simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
          _ = 1 - V - S + V * S := by rw [hSV, hVS]; abel
          _ = (1 - V) * (1 - S) := by
              simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
      rw [spaProjMatrix_succ]
      calc (spaProjMatrix U s * P) * (spaProjMatrix U s * P)
          = (spaProjMatrix U s * spaProjMatrix U s) * (P * P) := by
              rw [Matrix.mul_assoc (spaProjMatrix U s) P (spaProjMatrix U s * P),
                ← Matrix.mul_assoc P (spaProjMatrix U s) P, ← hQP]; simp only [Matrix.mul_assoc]
        _ = spaProjMatrix U s * P := by rw [ih, hPP]

private lemma spaProjMatrix_pythagorean {m n : Type*} [Fintype m] [LinearOrder m]
    [Nonempty m] [Fintype n] [DecidableEq n] (U : Matrix m n ℝ) (s : ℕ) (w : n → ℝ) :
    w ⬝ᵥ w = (w ᵥ* spaProjMatrix U s) ⬝ᵥ (w ᵥ* spaProjMatrix U s) +
      (w - w ᵥ* spaProjMatrix U s) ⬝ᵥ (w - w ᵥ* spaProjMatrix U s) := by
  set q := w ᵥ* spaProjMatrix U s
  have hqq : q ⬝ᵥ q = q ⬝ᵥ w := calc q ⬝ᵥ q
      = (w ᵥ* spaProjMatrix U s) ⬝ᵥ ((spaProjMatrix U s)ᵀ *ᵥ w) := by rw [mulVec_transpose]
    _ = (w ᵥ* (spaProjMatrix U s * (spaProjMatrix U s)ᵀ)) ⬝ᵥ w := by
          rw [dotProduct_mulVec, vecMul_vecMul]
    _ = q ⬝ᵥ w := by rw [spaProjMatrix_transpose, spaProjMatrix_mul_self]
  have horth : q ⬝ᵥ (w - q) = 0 := by rw [dotProduct_sub, hqq, sub_self]
  calc w ⬝ᵥ w = (q + (w - q)) ⬝ᵥ (q + (w - q)) := by rw [add_sub_cancel]
    _ = q ⬝ᵥ q + 2 * (q ⬝ᵥ (w - q)) + (w - q) ⬝ᵥ (w - q) := by
          rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (w - q) q]; ring
    _ = q ⬝ᵥ q + (w - q) ⬝ᵥ (w - q) := by rw [horth, mul_zero, add_zero]

/-- Orthogonal projection `w ᵥ* U.spaProjMatrix s` does not increase Euclidean vector norm. -/
theorem vecMul_spaProjMatrix_vecL2Norm_le {m n : Type*} [Fintype m] [LinearOrder m]
    [Nonempty m] [Fintype n] [DecidableEq n] (U : Matrix m n ℝ) (s : ℕ) (w : n → ℝ) :
    vecL2Norm (w ᵥ* spaProjMatrix U s) ≤ vecL2Norm w := by
  refine (sq_le_sq₀ (vecL2Norm_nonneg _) (vecL2Norm_nonneg _)).mp ?_
  rw [sq_vecL2Norm, sq_vecL2Norm, vecL2NormSq_eq_dotProduct, vecL2NormSq_eq_dotProduct,
    spaProjMatrix_pythagorean U s w]
  have hnn := vecL2NormSq_nonneg (w - w ᵥ* spaProjMatrix U s)
  rw [vecL2NormSq_eq_dotProduct] at hnn; linarith

/-- Complementary projection `w - w ᵥ* U.spaProjMatrix s` does not increase Euclidean norm. -/
theorem sub_vecMul_spaProjMatrix_vecL2Norm_le {m n : Type*} [Fintype m] [LinearOrder m]
    [Nonempty m] [Fintype n] [DecidableEq n] (U : Matrix m n ℝ) (s : ℕ) (w : n → ℝ) :
    vecL2Norm (w - w ᵥ* spaProjMatrix U s) ≤ vecL2Norm w := by
  refine (sq_le_sq₀ (vecL2Norm_nonneg _) (vecL2Norm_nonneg _)).mp ?_
  rw [sq_vecL2Norm, sq_vecL2Norm, vecL2NormSq_eq_dotProduct, vecL2NormSq_eq_dotProduct,
    spaProjMatrix_pythagorean U s w]
  have hnn := vecL2NormSq_nonneg (w ᵥ* spaProjMatrix U s)
  rw [vecL2NormSq_eq_dotProduct] at hnn; linarith

/-- Expansion of `w - w ᵥ* U.spaProjMatrix s` as a linear combination of selected residual rows. -/
theorem sub_vecMul_spaProjMatrix_eq_sum {m n : Type*} [Fintype m] [LinearOrder m]
    [Nonempty m] [Fintype n] [DecidableEq n] (U : Matrix m n ℝ) (s : ℕ) (w : n → ℝ) :
    w - w ᵥ* spaProjMatrix U s = ∑ t : Fin s,
      ((U.spaResidual t.1 (U.spaIndex t.1) ⬝ᵥ U.spaResidual t.1 (U.spaIndex t.1))⁻¹ *
        (w ⬝ᵥ U.spaResidual t.1 (U.spaIndex t.1))) • U.spaResidual t.1 (U.spaIndex t.1) := by
  rw [spaProjMatrix_eq_one_sub_sum, vecMul_sub, vecMul_one, sub_sub_cancel,
    ← Fin.sum_univ_eq_sum_range, vecMul_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [vecMul_smul, vecMul_vecMulVec, smul_smul]

/-- Span representation of `w ᵥ* U.spaProjMatrix s` in terms of the original selected rows of
`U`. -/
theorem vecMul_spaProjMatrix_eq_sub_sum {m n : Type*} [Fintype m] [LinearOrder m]
    [Nonempty m] [Fintype n] [DecidableEq n] (U : Matrix m n ℝ) (s : ℕ) (w : n → ℝ) :
    ∃ c : Fin s → ℝ, w ᵥ* spaProjMatrix U s = w - ∑ t : Fin s, c t • U (U.spaIndex t.1) := by
  have hspan : ∀ k : ℕ, ∀ v : n → ℝ,
      (∃ a : Fin k → ℝ, v = ∑ t : Fin k, a t • U.spaResidual t.1 (U.spaIndex t.1)) →
      ∃ c : Fin k → ℝ, v = ∑ t : Fin k, c t • U (U.spaIndex t.1) := by
    intro k; induction k with
    | zero => intro v ⟨_, ha⟩; exact ⟨0, by simpa using ha⟩
    | succ k ih =>
        intro v ⟨a, ha⟩
        obtain ⟨c₀, hc₀⟩ := ih _ ⟨fun t ↦ a t.castSucc, rfl⟩
        dsimp only at hc₀
        have hres : U (U.spaIndex k) - U.spaResidual k (U.spaIndex k) =
            U (U.spaIndex k) - U (U.spaIndex k) ᵥ* spaProjMatrix U k := by
          rw [spaResidual_eq_mul_spaProjMatrix]; rfl
        obtain ⟨d, hd⟩ := ih _ ⟨_, hres.trans (sub_vecMul_spaProjMatrix_eq_sum U k _)⟩
        have hlast : U.spaResidual k (U.spaIndex k) =
            U (U.spaIndex k) - ∑ t : Fin k, d t • U (U.spaIndex t.1) := by rw [← hd]; abel
        refine ⟨Fin.snoc (fun t : Fin k ↦ c₀ t - a (Fin.last k) * d t) (a (Fin.last k)), ?_⟩
        rw [ha, Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [hc₀, hlast, Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, Fin.snoc_castSucc, Fin.snoc_last, smul_sub,
          Finset.smul_sum, sub_smul, smul_smul, Finset.sum_sub_distrib]; abel
  obtain ⟨c, hc⟩ := hspan s (w - w ᵥ* spaProjMatrix U s)
    ⟨_, sub_vecMul_spaProjMatrix_eq_sum U s w⟩
  exact ⟨c, by rw [← hc]; abel⟩

/-- Previously selected rows of `U` lie in the kernel of `U.spaProjMatrix s` for `t < s`. -/
theorem spaIndex_vecMul_spaProjMatrix_eq_zero {m n : Type*} [Fintype m] [LinearOrder m]
    [Nonempty m] [Fintype n] [DecidableEq n] (U : Matrix m n ℝ) {t s : ℕ} (hts : t < s) :
    U (U.spaIndex t) ᵥ* spaProjMatrix U s = 0 := by
  have hrow : U (U.spaIndex t) ᵥ* spaProjMatrix U s = U.spaResidual s (U.spaIndex t) := by
    rw [spaResidual_eq_mul_spaProjMatrix]; rfl
  rw [hrow]; exact spaResidual_row_of_lt U hts

end ResidualProjectorStructure

end SpaBasicAPI

/-! ### 3. Noiseless Exact Recovery -/

section NoiselessRecovery

private lemma permMatrix_mul_eq_submatrix {n p R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (σ : Equiv.Perm n) (A : Matrix n p R) :
    Equiv.Perm.permMatrix R σ * A = A.submatrix σ id := by
  ext i j; rw [Matrix.mul_apply, submatrix_apply, id_eq]
  exact congrFun (permMatrix_mulVec (R := R) (σ := σ) (v := fun k ↦ A k j)) i

private lemma mul_permMatrix_symm_eq_submatrix {m n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (A : Matrix m n R) (σ : Equiv.Perm n) :
    A * Equiv.Perm.permMatrix R σ.symm = A.submatrix id σ := by
  ext i j; rw [Matrix.mul_apply, submatrix_apply, id_eq]
  change (A i ᵥ* Equiv.Perm.permMatrix R σ.symm) j = A i (σ j)
  rw [vecMul_permMatrix]; simp

private lemma isUnit_permMatrix {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (σ : Equiv.Perm n) : IsUnit (Equiv.Perm.permMatrix R σ) := by
  refine ⟨⟨Equiv.Perm.permMatrix R σ, Equiv.Perm.permMatrix R σ.symm, ?_, ?_⟩, rfl⟩
  · rw [← permMatrix_mul, ← Equiv.Perm.inv_def, inv_mul_cancel, permMatrix_one]
  · rw [← permMatrix_mul, ← Equiv.Perm.inv_def, mul_inv_cancel, permMatrix_one]

private lemma piSingle_vecMul_matrix {r : ℕ} (l : Fin r) (W : Matrix (Fin r) (Fin r) ℝ) :
    (Pi.single l (1 : ℝ)) ᵥ* W = W l := by ext j; simp [vecMul, dotProduct, Pi.single_apply]

private lemma mul_row_eq_vecMul {m : Type*} {r : ℕ}
    (Θ : Matrix m (Fin r) ℝ) (W : Matrix (Fin r) (Fin r) ℝ) (i : m) :
    (Θ * W) i = Θ i ᵥ* W := rfl

private lemma finset_sum_vecMul {ι n p : Type*} [Fintype n] (s : Finset ι)
    (f : ι → n → ℝ) (A : Matrix n p ℝ) : (∑ k ∈ s, f k) ᵥ* A = ∑ k ∈ s, f k ᵥ* A := by
  ext j; simp only [vecMul, dotProduct, Finset.sum_apply, Finset.sum_mul]; exact Finset.sum_comm

private lemma simplex_balance_eq {ι n : Type*} [Fintype ι] [Fintype n]
    {π : ι → ℝ} (hsum : ∑ l : ι, π l = 1) (w : ι → n → ℝ) (M : ℝ) :
    (∑ l : ι, π l * (M ^ 2 - vecL2NormSq (w l))) +
      (1 / 2 : ℝ) * ∑ l : ι, ∑ l' : ι, π l * π l' * vecL2NormSq (w l - w l') =
      M ^ 2 - vecL2NormSq (fun k : n ↦ ∑ l : ι, π l * w l k) := by
  have hvar := simplex_convex_comb_vecL2NormSq_eq π hsum w
  have hMsq : ∑ l : ι, π l * M ^ 2 = M ^ 2 := by rw [← Finset.sum_mul, hsum, one_mul]
  simp_rw [mul_sub, Finset.sum_sub_distrib, hMsq]; linarith

private lemma simplex_variance_eq_zero_of_ge_max {ι n : Type*} [Fintype ι] [Fintype n]
    {π : ι → ℝ} (hnn : ∀ l : ι, 0 ≤ π l) (hsum : ∑ l : ι, π l = 1) (w : ι → n → ℝ)
    {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ l : ι, vecL2Norm (w l) ≤ M)
    (hge : M ≤ vecL2Norm (fun k : n ↦ ∑ l : ι, π l * w l k)) :
    (∀ l : ι, 0 < π l → vecL2Norm (w l) = M) ∧
      (∀ l l' : ι, 0 < π l → 0 < π l' → w l = w l') := by
  have hsq_ge : M ^ 2 ≤ vecL2NormSq (fun k : n ↦ ∑ l : ι, π l * w l k) := by
    rw [← sq_vecL2Norm]; exact (sq_le_sq₀ hM_nn (vecL2Norm_nonneg _)).mpr hge
  have hbal := simplex_balance_eq hsum w M
  have ht1 (l : ι) : 0 ≤ π l * (M ^ 2 - vecL2NormSq (w l)) := mul_nonneg (hnn l) <| by
    rw [← sq_vecL2Norm]; nlinarith [hM l, vecL2Norm_nonneg (w l)]
  have ht2 (l l' : ι) : 0 ≤ π l * π l' * vecL2NormSq (w l - w l') :=
    mul_nonneg (mul_nonneg (hnn l) (hnn l')) (vecL2NormSq_nonneg _)
  have hs1 : ∑ l : ι, π l * (M ^ 2 - vecL2NormSq (w l)) = 0 := by
    have : 0 ≤ ∑ l : ι, ∑ l' : ι, π l * π l' * vecL2NormSq (w l - w l') :=
      Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun l' _ ↦ ht2 l l'
    have : 0 ≤ ∑ l : ι, π l * (M ^ 2 - vecL2NormSq (w l)) := Finset.sum_nonneg fun l _ ↦ ht1 l
    linarith
  have hs2 : ∑ l : ι, ∑ l' : ι, π l * π l' * vecL2NormSq (w l - w l') = 0 := by
    have : 0 ≤ ∑ l : ι, ∑ l' : ι, π l * π l' * vecL2NormSq (w l - w l') :=
      Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun l' _ ↦ ht2 l l'
    linarith
  refine ⟨fun l hl ↦ ?_, fun l l' hl hl' ↦ ?_⟩
  · have heq := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ ht1 k)).mp hs1 l (Finset.mem_univ l)
    rcases mul_eq_zero.mp heq with h0 | hdiff0
    · linarith
    · rw [← sq_vecL2Norm] at hdiff0; exact (sq_eq_sq₀ (vecL2Norm_nonneg _) hM_nn).mp (by linarith)
  · have heq1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ ht2 a b)).mp hs2 l (Finset.mem_univ l)
    have heq2 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ ht2 l b)).mp
      heq1 l' (Finset.mem_univ l')
    rcases mul_eq_zero.mp heq2 with h0 | hnorm0
    · linarith [mul_pos hl hl']
    · rw [← sq_vecL2Norm] at hnorm0
      exact sub_eq_zero.mp (vecL2Norm_eq_zero_iff.mp (sq_eq_zero_iff.mp hnorm0))

private lemma compl_basis_injective {r s : ℕ} {W Q : Matrix (Fin r) (Fin r) ℝ}
    (hW : IsUnit W) {U_rows : Fin s → Fin r → ℝ} {f : Fin s → Fin r}
    (hU_rows : ∀ t : Fin s, U_rows t = W (f t))
    (hQ_zero : ∀ t : Fin s, U_rows t ᵥ* Q = 0)
    (hQ_sub : ∀ v : Fin r → ℝ, ∃ c : Fin s → ℝ, v ᵥ* Q = v - ∑ t : Fin s, c t • U_rows t) :
    let w : Fin r → Fin r → ℝ := fun l ↦ W l ᵥ* Q
    let S : Finset (Fin r) := Finset.univ.image f
    (∀ t : Fin s, w (f t) = 0) ∧ (∀ l ∉ S, w l ≠ 0) ∧
      (∀ l ∉ S, ∀ l' ∉ S, w l = w l' → l = l') := by
  intro w S
  have hWinj := Matrix.vecMul_injective_of_isUnit hW
  have hcomb (z : Fin r → ℝ) (hz : ∀ t : Fin s, z (f t) = 0) (hzero : (z ᵥ* W) ᵥ* Q = 0) :
      z = 0 := by
    obtain ⟨c, hc⟩ := hQ_sub (z ᵥ* W); rw [hzero] at hc
    have hW_row : z ᵥ* W = (∑ t : Fin s, c t • Pi.single (f t) (1 : ℝ)) ᵥ* W := by
      rw [sub_eq_zero.mp hc.symm, finset_sum_vecMul]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [smul_vecMul, piSingle_vecMul_matrix, hU_rows t]
    ext l; by_cases hlS : ∃ t : Fin s, f t = l
    · obtain ⟨t, rfl⟩ := hlS; exact hz t
    · rw [hWinj hW_row, Finset.sum_apply]
      exact Finset.sum_eq_zero fun t _ ↦ by simp [show f t ≠ l from fun h ↦ hlS ⟨t, h⟩]
  refine ⟨fun t ↦ by change W (f t) ᵥ* Q = 0; rw [← hU_rows t]; exact hQ_zero t,
    fun l hl hzero ↦ ?_, fun l hl l' hl' hweq ↦ by_contra fun hne ↦ ?_⟩
  · have hz0 := hcomb (Pi.single l 1)
      (fun t ↦ by
        simp [show f t ≠ l from fun h ↦ hl (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, h⟩)])
      (by rwa [piSingle_vecMul_matrix])
    have h1 := congrFun hz0 l; simp at h1
  · have hz0 := hcomb (Pi.single l 1 - Pi.single l' 1)
      (fun t ↦ by
        have h1 : f t ≠ l := fun h ↦ hl (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, h⟩)
        have h2 : f t ≠ l' := fun h ↦ hl' (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, h⟩)
        simp [h1, h2])
      (by simp only [sub_vecMul, piSingle_vecMul_matrix]; exact sub_eq_zero.mpr hweq)
    have h1 := congrFun hz0 l; simp [hne] at h1

private lemma simplex_pure_of_ge_max {r : ℕ} (π : Fin r → ℝ)
    (hnn : ∀ l : Fin r, 0 ≤ π l) (hsum : ∑ l : Fin r, π l = 1)
    (S : Finset (Fin r)) (w : Fin r → Fin r → ℝ) (M : ℝ) (hM_pos : 0 < M)
    (hM_le : ∀ l : Fin r, vecL2Norm (w l) ≤ M) (hw_zero : ∀ l ∈ S, w l = 0)
    (hw_inj : ∀ l ∉ S, ∀ l' ∉ S, w l = w l' → l = l')
    (hge : M ≤ vecL2Norm (fun k : Fin r ↦ ∑ l : Fin r, π l * w l k)) :
    ∃ l₀ : Fin r, l₀ ∉ S ∧ π = Pi.single l₀ 1 := by
  obtain ⟨hnorm_eq_M, hvec_eq⟩ := simplex_variance_eq_zero_of_ge_max hnn hsum w hM_pos.le hM_le hge
  have hsupp_compl (l : Fin r) (hlpos : 0 < π l) : l ∉ S := fun hlS ↦ by
    have h0 := hnorm_eq_M l hlpos; rw [hw_zero l hlS, vecL2Norm_zero] at h0; linarith
  obtain ⟨l₀, hl₀⟩ : ∃ l₀ : Fin r, 0 < π l₀ := by
    by_contra hnone; push Not at hnone
    have : ∑ l : Fin r, π l = 0 := Finset.sum_eq_zero fun l _ ↦ le_antisymm (hnone l) (hnn l)
    linarith
  have hother_zero (l : Fin r) (hne : l ≠ l₀) : π l = 0 := by_contra fun hl0 ↦
    hne (hw_inj l (hsupp_compl l (lt_of_le_of_ne (hnn l) (Ne.symm hl0))) l₀
      (hsupp_compl l₀ hl₀) (hvec_eq l l₀ (lt_of_le_of_ne (hnn l) (Ne.symm hl0)) hl₀))
  have hl₀_one : π l₀ = 1 := by
    have hs := hsum; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l₀)] at hs
    have : ∑ l ∈ Finset.univ.erase l₀, π l = 0 :=
      Finset.sum_eq_zero fun l hl ↦ hother_zero l (Finset.ne_of_mem_erase hl)
    linarith
  refine ⟨l₀, hsupp_compl l₀ hl₀, funext fun l ↦ ?_⟩
  by_cases hl : l = l₀ <;> simp [hl, hl₀_one, hother_zero]

private lemma noiseless_step_pure_and_fresh {m : Type*} [Fintype m] [LinearOrder m] [Nonempty m]
    {r : ℕ} {Θ : Matrix m (Fin r) ℝ} (hΘ_nonneg : ∀ i l, 0 ≤ Θ i l)
    (hΘ_sum : ∀ i, ∑ l : Fin r, Θ i l = 1) (hΘ_pure : ∀ l : Fin r, ∃ i : m, Θ i = Pi.single l 1)
    {W : Matrix (Fin r) (Fin r) ℝ} (hW : IsUnit W) (s : ℕ) (hs : s < r)
    (f : Fin s → Fin r) (hf_inj : Function.Injective f)
    (hf_pure : ∀ t : Fin s, Θ ((Θ * W).spaIndex t.1) = Pi.single (f t) 1) :
    ∃ l₀ : Fin r, (∀ t : Fin s, l₀ ≠ f t) ∧ Θ ((Θ * W).spaIndex s) = Pi.single l₀ 1 := by
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  let Q := spaProjMatrix (Θ * W) s
  let w : Fin r → Fin r → ℝ := fun l ↦ W l ᵥ* Q
  let S : Finset (Fin r) := Finset.univ.image f
  obtain ⟨hw_zero_mem, hw_ne_zero, hw_inj⟩ := compl_basis_injective hW
    (U_rows := fun t : Fin s ↦ (Θ * W) ((Θ * W).spaIndex t.1))
    (fun t ↦ by rw [mul_row_eq_vecMul, hf_pure t, piSingle_vecMul_matrix])
    (fun t ↦ spaIndex_vecMul_spaProjMatrix_eq_zero (Θ * W) t.isLt)
    (vecMul_spaProjMatrix_eq_sub_sum (Θ * W) s)
  obtain ⟨l₁, hl₁⟩ : ∃ l₁ : Fin r, l₁ ∉ S := by
    by_contra hall; push Not at hall
    have hcard : S.card = r := by
      rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin] at hcard; omega
  let M := Finset.univ.sup' Finset.univ_nonempty (fun l : Fin r ↦ vecL2Norm (w l))
  have hM_pos : 0 < M := lt_of_lt_of_le (lt_of_le_of_ne (vecL2Norm_nonneg _)
      (Ne.symm (mt vecL2Norm_eq_zero_iff.mp (hw_ne_zero l₁ hl₁))))
    (Finset.le_sup' (fun l : Fin r ↦ vecL2Norm (w l)) (Finset.mem_univ _))
  have hres_row (j : m) : (Θ * W).spaResidual s j = ∑ l : Fin r, Θ j l • w l := by
    rw [spaResidual_eq_mul_spaProjMatrix]
    have hUj : (Θ * W) j = ∑ l : Fin r, Θ j l • W l := by
      ext k; simp [mul_row_eq_vecMul, vecMul, dotProduct, Finset.sum_apply, smul_eq_mul]
    change ((Θ * W) j) ᵥ* Q = _; rw [hUj, finset_sum_vecMul]
    exact Finset.sum_congr rfl fun l _ ↦ smul_vecMul _ _ _
  have hM_le_norm : M ≤ ((Θ * W).spaResidual s).rowL2Norm ((Θ * W).spaIndex s) := by
    obtain ⟨lmax, _, hlmax⟩ := Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty
      (fun l : Fin r ↦ vecL2Norm (w l))
    obtain ⟨jl, hjl⟩ := hΘ_pure lmax
    have hnorm_jl : ((Θ * W).spaResidual s).rowL2Norm jl = vecL2Norm (w lmax) := by
      rw [rowL2Norm_eq_norm_toLp, hres_row jl, hjl]; simp [vecL2Norm_eq_norm_toLp]
    exact hlmax.le.trans ((hnorm_jl.symm).trans_le (rowL2Norm_le_spaArgmaxRow _ jl))
  have hnorm_eq : ((Θ * W).spaResidual s).rowL2Norm ((Θ * W).spaIndex s) =
      vecL2Norm (fun k : Fin r ↦ ∑ l : Fin r, Θ ((Θ * W).spaIndex s) l * w l k) := by
    rw [rowL2Norm_eq_norm_toLp, vecL2Norm_eq_norm_toLp, hres_row]
    congr 1; ext k; simp [Finset.sum_apply, smul_eq_mul]
  obtain ⟨l₀, hl₀_notS, hl₀_eq⟩ := simplex_pure_of_ge_max (Θ ((Θ * W).spaIndex s))
    (hΘ_nonneg _) (hΘ_sum _) S w M hM_pos
    (fun l ↦ Finset.le_sup' (fun k : Fin r ↦ vecL2Norm (w k)) (Finset.mem_univ l))
    (fun l hlS ↦ by obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hlS; exact hw_zero_mem t)
    hw_inj (by rwa [← hnorm_eq])
  exact ⟨l₀, fun t heq ↦ hl₀_notS (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, heq.symm⟩), hl₀_eq⟩

private lemma injective_snoc {s r : ℕ} {f : Fin s → Fin r} (hf : Function.Injective f)
    {l₀ : Fin r} (hl₀ : ∀ t : Fin s, l₀ ≠ f t) : Function.Injective (Fin.snoc f l₀) := by
  intro a b hab
  induction a using Fin.lastCases with
  | last => induction b using Fin.lastCases with
    | last => rfl
    | cast b' => simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab; exact absurd hab (hl₀ b')
  | cast a' => induction b using Fin.lastCases with
    | last => simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab; exact absurd hab.symm (hl₀ a')
    | cast b' => simp only [Fin.snoc_castSucc] at hab; exact congrArg Fin.castSucc (hf hab)

private lemma noiseless_prefix_pure {m : Type*} [Fintype m] [LinearOrder m] [Nonempty m]
    {r : ℕ} {Θ : Matrix m (Fin r) ℝ} (hΘ_nonneg : ∀ i l, 0 ≤ Θ i l)
    (hΘ_sum : ∀ i, ∑ l : Fin r, Θ i l = 1) (hΘ_pure : ∀ l : Fin r, ∃ i : m, Θ i = Pi.single l 1)
    {W : Matrix (Fin r) (Fin r) ℝ} (hW : IsUnit W) :
    ∀ s : ℕ, s ≤ r → ∃ f : Fin s → Fin r, Function.Injective f ∧
      ∀ t : Fin s, Θ ((Θ * W).spaIndex t.1) = Pi.single (f t) 1 := by
  intro s; induction s with
  | zero => intro _; exact ⟨Fin.elim0, fun a _ _ ↦ a.elim0, fun a ↦ a.elim0⟩
  | succ s ih =>
      intro hs; obtain ⟨f, hf_inj, hf_pure⟩ := ih (by omega)
      obtain ⟨l₀, hl₀_fresh, hl₀_pure⟩ :=
        noiseless_step_pure_and_fresh hΘ_nonneg hΘ_sum hΘ_pure hW s hs f hf_inj hf_pure
      refine ⟨Fin.snoc f l₀, injective_snoc hf_inj hl₀_fresh, fun t ↦ ?_⟩
      induction t using Fin.lastCases <;> simp [*]

/-- **Noiseless exact recovery of SPA**: if `Θ` has simplex rows with at least one pure node per
community and `W` is invertible, then SPA selects one pure node per community up to a permutation
`σ : Equiv.Perm (Fin r)`, yields an invertible vertex matrix `(Θ * W).spaVertices`, and recovers
`Θ` up to the inverse column permutation `σ.symm`. -/
theorem spa_noiseless_exact_recovery {m : Type*} [Fintype m] [LinearOrder m] [Nonempty m]
    {r : ℕ} (Θ : Matrix m (Fin r) ℝ) (hΘ_nonneg : ∀ i l, 0 ≤ Θ i l)
    (hΘ_sum : ∀ i, ∑ l : Fin r, Θ i l = 1) (hΘ_pure : ∀ l : Fin r, ∃ i : m, Θ i = Pi.single l 1)
    (W : Matrix (Fin r) (Fin r) ℝ) (hW : IsUnit W) :
    let U := Θ * W
    ∃ σ : Equiv.Perm (Fin r),
      (∀ s : Fin r, Θ (U.spaIndex s.1) = Pi.single (σ s) 1) ∧
      IsUnit U.spaVertices ∧
      U.spaMembershipEstimate = Θ * Equiv.Perm.permMatrix ℝ σ.symm ∧
      ∀ (i : m) (l : Fin r), U.spaMembershipEstimate i (σ.symm l) = Θ i l := by
  intro U
  obtain ⟨f, hf_inj, hf_pure⟩ := noiseless_prefix_pure hΘ_nonneg hΘ_sum hΘ_pure hW r le_rfl
  let σ : Equiv.Perm (Fin r) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp⟩)
  have hσ_pure : ∀ s : Fin r, Θ (U.spaIndex s.1) = Pi.single (σ s) 1 := fun s ↦ hf_pure s
  have hV : U.spaVertices = Equiv.Perm.permMatrix ℝ σ * W := by
    ext s j; rw [spaVertices_apply, permMatrix_mul_eq_submatrix, submatrix_apply, id_eq]
    change ((Θ * W) (U.spaIndex s.1)) j = W (σ s) j
    rw [mul_row_eq_vecMul, hσ_pure s, piSingle_vecMul_matrix]
  have hPinv : (Equiv.Perm.permMatrix ℝ σ)⁻¹ = Equiv.Perm.permMatrix ℝ σ.symm :=
    Matrix.inv_eq_right_inv <| by
      rw [← permMatrix_mul, ← Equiv.Perm.inv_def, inv_mul_cancel, permMatrix_one]
  have hEst : U.spaMembershipEstimate = Θ * Equiv.Perm.permMatrix ℝ σ.symm := by
    rw [spaMembershipEstimate_def, hV, Matrix.mul_inv_rev, hPinv, ← Matrix.mul_assoc]
    calc (Θ * W) * W⁻¹ * Equiv.Perm.permMatrix ℝ σ.symm
        = Θ * (W * W⁻¹) * Equiv.Perm.permMatrix ℝ σ.symm := by simp only [Matrix.mul_assoc]
      _ = Θ * Equiv.Perm.permMatrix ℝ σ.symm := by
          rw [Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hW), Matrix.mul_one]
  refine ⟨σ, hσ_pure, hV ▸ (isUnit_permMatrix σ).mul hW, hEst, fun i l ↦ ?_⟩
  rw [hEst, mul_permMatrix_symm_eq_submatrix, submatrix_apply, id_eq, Equiv.apply_symm_apply]

/-- **Non-vacuity witness (noiseless SPA)**: on the mixed-membership matrix with rows
`(1, 0)`, `(1/2, 1/2)`, `(0, 1)` and diagonal basis `W = diag(2, 1)`, SPA selects indices `0` and
`2`, recovers `spaVertices = W`, and satisfies `spaMembershipEstimate = Θ`. -/
theorem spa_noiseless_witness_fin3 :
    let Θ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else 0)
      else if i = 1 then 1 / 2
      else (if j = 0 then 0 else 1)
    let W : Matrix (Fin 2) (Fin 2) ℝ := diagonal fun i ↦ if i = 0 then (2 : ℝ) else 1
    let U := Θ * W
    (∀ i l, 0 ≤ Θ i l) ∧ (∀ i, ∑ l : Fin 2, Θ i l = 1) ∧
    (∀ l : Fin 2, ∃ i : Fin 3, Θ i = Pi.single l 1) ∧ IsUnit W ∧
    U.spaIndex 0 = 0 ∧ U.spaIndex 1 = 2 ∧
    U.spaVertices = W ∧ U.spaMembershipEstimate = Θ := by
  intro Θ W U
  have hΘ_nn : ∀ i l, 0 ≤ Θ i l := fun i l ↦ by
    fin_cases i <;> fin_cases l <;> simp [Θ]
  have hΘ_sum : ∀ i, ∑ l : Fin 2, Θ i l = 1 := fun i ↦ by
    fin_cases i <;> simp [Θ, Fin.sum_univ_two]
  have hΘ_pure : ∀ l : Fin 2, ∃ i : Fin 3, Θ i = Pi.single l 1 := fun l ↦ by
    fin_cases l
    · exact ⟨0, by ext j; fin_cases j <;> simp [Θ]⟩
    · exact ⟨2, by ext j; fin_cases j <;> simp [Θ]⟩
  have hW : IsUnit W :=
    ⟨⟨W, diagonal fun i ↦ if i = 0 then (1 / 2 : ℝ) else 1,
      by ext i j; fin_cases i <;> fin_cases j <;> simp [W],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [W]⟩, rfl⟩
  let U_exp : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 2 else 0)
    else if i = 1 then (if j = 0 then 1 else 1 / 2)
    else (if j = 0 then 0 else 1)
  have hU : U = U_exp := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, U_exp, Θ, W, Matrix.mul_apply, Matrix.diagonal_apply]
  have hidx0 : U.spaIndex 0 = 0 := by
    refine le_antisymm (spaArgmaxRow_le_of_forall_le U fun k ↦ ?_) (Fin.zero_le _)
    (fin_cases k <;> simp [hU, U_exp]); norm_num
  let R1_exp : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then 0 else if i = 1 then (if j = 0 then 0 else 1 / 2) else (if j = 0 then 0 else 1)
  have hR1 : U.spaResidual 1 = R1_exp := by
    ext i j; rw [spaResidual_succ, spaResidual_zero, hidx0, spaProjectStep_apply]
    fin_cases i <;> fin_cases j <;>
      simp [hU, U_exp, R1_exp, dotProduct]
  have hidx1 : U.spaIndex 1 = 2 := by
    have hmax := sum_sq_le_spaArgmaxRow (U.spaResidual 1) 2
    change ∑ j : Fin 2, (U.spaResidual 1) 2 j ^ 2 ≤
      ∑ j : Fin 2, (U.spaResidual 1) (U.spaIndex 1) j ^ 2 at hmax
    have h0 : U.spaIndex 1 ≠ 0 := fun h ↦ by
      rw [hR1, h] at hmax; simp [R1_exp] at hmax; norm_num at hmax
    have h1 : U.spaIndex 1 ≠ 1 := fun h ↦ by
      rw [hR1, h] at hmax; simp [R1_exp] at hmax; norm_num at hmax
    omega
  have hVert : U.spaVertices = W := by
    ext i j
    rw [spaVertices_apply]
    fin_cases i <;> fin_cases j
    · change U (U.spaIndex 0) 0 = W 0 0; rw [hidx0, hU]; simp [U_exp, W]
    · change U (U.spaIndex 0) 1 = W 0 1; rw [hidx0, hU]; simp [U_exp, W]
    · change U (U.spaIndex 1) 0 = W 1 0; rw [hidx1, hU]; simp [U_exp, W]
    · change U (U.spaIndex 1) 1 = W 1 1; rw [hidx1, hU]; simp [U_exp, W]
  have hEst : U.spaMembershipEstimate = Θ := by
    rw [spaMembershipEstimate_def, hVert, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det W).mp hW), Matrix.mul_one]
  exact ⟨hΘ_nn, hΘ_sum, hΘ_pure, hW, hidx0, hidx1, hVert, hEst⟩

end NoiselessRecovery

end Matrix
