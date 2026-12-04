module

public import PaperLib.LinearAlgebra.Matrix.KhatriRao.Factorization
public import PaperLib.LinearAlgebra.SemiTensorProduct.VectorAction

/-!
# Logical Matrices, Structure Matrices, and Lexicographic Khatri–Rao Extraction

Standard basis vectors `Matrix.stdBasisVec` (`δ_m^i`), index-function logical matrices
`Matrix.logicalMatrixOfFn` (`δ_m[φ]`), algebraic complements for `PaperLib.Matrix.IsLogicalMatrix`
and `PaperLib.Matrix.stpPowerReduced` (from
`PaperLib.LinearAlgebra.Matrix.KhatriRao.Factorization` and
`PaperLib.LinearAlgebra.Matrix.KhatriRao.Basic`), structure matrices `Matrix.fnStructMatrix` of
mixed-radix finite functions, and coordinate-projection Khatri–Rao extraction
`Matrix.coordProjRowMat` for `PaperLib.Matrix.iteratedKhatriRao` inside `namespace Matrix`.

## Main declarations

* `Matrix.stdBasisVec`, `Matrix.stdBasisCol`: `m`-dimensional standard basis vectors `δ_m^i` and
  their single-column matrix embeddings via `Matrix.stpColMat`, together with Kronecker and
  iterated semi-tensor product basis identities (`Matrix.vecKronecker_stdBasisVec`,
  `Matrix.iteratedSemiTensorVec_stdBasisVec`).
* `Matrix.logicalMatrixOfFn`, `Matrix.isLogicalMatrix_iff_col_eq_stdBasisVec`,
  `Matrix.isLogicalMatrix_iff_exists_fn`, `Matrix.existsUnique_fn_of_isLogicalMatrix`,
  `Matrix.IsLogicalMatrix.sum_col`, `Matrix.IsLogicalMatrix.submatrix`,
  `Matrix.isLogicalMatrix_stpSwapMatrix`, `Matrix.isLogicalMatrix_stpSwapMatrixSq`,
  `Matrix.isLogicalMatrix_kroneckerPermMatrix`: canonical index-function logical matrices
  `δ_m[φ]` and logicality bridges complementing
  `PaperLib.LinearAlgebra.Matrix.KhatriRao.Factorization`, plus column and contraction identities
  for `PaperLib.Matrix.stpPowerReduced` (`Matrix.stpPowerReduced_col`,
  `Matrix.mul_stpPowerReduced_col`, `Matrix.kroneckerReindex_mul_stpPowerReduced_col`).
* `Matrix.fnStructMatrix`: structure matrix `M_f` representing a mixed-radix finite function
  `f : ((s : Fin d) → Fin (k s)) → Fin k₀` in row-major order, with action and uniqueness
  (`Matrix.fnStructMatrix_mulVec_iteratedSemiTensorVec`,
  `Matrix.existsUnique_logicalMatrix_mulVec`).
* `Matrix.coordProjRowMat`, `Matrix.iteratedKhatriRao_logicalMatrixOfFn`: mode-`i` extraction
  matrix `coordProjRowMat` (factoring via `Matrix.stpRowMat` and `Matrix.allOnesVec`) and unique
  Khatri–Rao component extraction and recovery (`Matrix.coordProjRowMat_mul_iteratedKhatriRao`,
  `Matrix.iteratedKhatriRao_coordProjRowMat_eq_self`,
  `Matrix.existsUnique_iteratedKhatriRao_of_isLogicalMatrix`,
  `Matrix.existsUnique_iteratedKhatriRao_pow_of_isLogicalMatrix`).
* Sharpness counterexamples: `Matrix.not_existsUnique_fn_of_isLogicalMatrix_punit`,
  `Matrix.coordProjRowMat_mul_iteratedKhatriRao_ne_of_colSum_ne_one`.
-/

public section

namespace Matrix

open PaperLib.Matrix (IsLogicalMatrix isLogicalMatrix_iff iteratedKhatriRao
  iteratedKhatriRao_apply iteratedKhatriRao_apply_lex iteratedKhatriRao_col_eq
  kroneckerReindex kroneckerReindex_apply_finProdFinEquiv stpPowerReduced
  stpPowerReduced_apply)

/-! ### 1. Standard basis vectors and column embeddings -/

section StdBasisVec

/-- The `i`-th standard basis vector `δ_m^i : Fin m → R`, with `1` at coordinate `i` and `0`
elsewhere. -/
@[expose] def stdBasisVec (m : ℕ) (R : Type*) [Zero R] [One R] (i : Fin m) : Fin m → R :=
  Pi.single i 1

/-- Definitional expansion of `Matrix.stdBasisVec`. -/
theorem stdBasisVec_def (m : ℕ) (R : Type*) [Zero R] [One R] (i : Fin m) :
    stdBasisVec m R i = Pi.single i 1 := rfl

@[simp, grind =] theorem stdBasisVec_apply (m : ℕ) (R : Type*) [Zero R] [One R]
    (i j : Fin m) : stdBasisVec m R i j = if j = i then 1 else 0 := by
  simp [stdBasisVec_def, Pi.single_apply]

/-- Evaluating `Matrix.stdBasisVec m R i` at coordinate `i` yields `1`. -/
theorem stdBasisVec_self (m : ℕ) (R : Type*) [Zero R] [One R] (i : Fin m) :
    stdBasisVec m R i i = 1 := by simp

/-- Evaluating `Matrix.stdBasisVec m R i` at any coordinate `j ≠ i` yields `0`. -/
theorem stdBasisVec_ne {m : ℕ} (R : Type*) [Zero R] [One R] {i j : Fin m} (h : j ≠ i) :
    stdBasisVec m R i j = 0 := by simp [h]

/-- Whenever `(1 : R) ≠ 0`, `Matrix.stdBasisVec m R` is injective. In particular, this holds over
every nontrivial monoid with zero or nontrivial semiring (`[MulZeroOneClass R] [Nontrivial R]`). -/
theorem stdBasisVec_injective (m : ℕ) (R : Type*) [Zero R] [One R] [NeZero (1 : R)] :
    Function.Injective (stdBasisVec m R) := fun i j h ↦ by
  by_contra hij
  have hi := congr_fun h i
  simp [hij] at hi

@[simp] theorem stdBasisVec_inj {m : ℕ} {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {i j : Fin m} : stdBasisVec m R i = stdBasisVec m R j ↔ i = j :=
  (stdBasisVec_injective m R).eq_iff

/-- Whenever `(1 : R) ≠ 0`, every standard basis vector `Matrix.stdBasisVec m R i` is nonzero. -/
theorem stdBasisVec_ne_zero {m : ℕ} (R : Type*) [Zero R] [One R] [NeZero (1 : R)]
    (i : Fin m) : stdBasisVec m R i ≠ 0 := fun h ↦ by
  have hi := congr_fun h i
  simp at hi

/-- Column-matrix embedding `m × 1` of the standard basis vector `Matrix.stdBasisVec m R i` via
`Matrix.stpColMat`. -/
@[expose] def stdBasisCol (m : ℕ) (R : Type*) [Zero R] [One R] (i : Fin m) :
    Matrix (Fin m) (Fin 1) R :=
  stpColMat (stdBasisVec m R i)

/-- Definitional expansion of `Matrix.stdBasisCol`. -/
theorem stdBasisCol_def (m : ℕ) (R : Type*) [Zero R] [One R] (i : Fin m) :
    stdBasisCol m R i = stpColMat (stdBasisVec m R i) := rfl

@[simp, grind =] theorem stdBasisCol_apply (m : ℕ) (R : Type*) [Zero R] [One R]
    (i j : Fin m) (c : Fin 1) : stdBasisCol m R i j c = if j = i then 1 else 0 := by
  rw [stdBasisCol_def, stpColMat_apply, stdBasisVec_apply]

/-- Right dot product against `Matrix.stdBasisVec m R i` extracts the `i`-th entry. -/
theorem dotProduct_stdBasisVec {m : ℕ} {R : Type*} [Semiring R] (v : Fin m → R) (i : Fin m) :
    v ⬝ᵥ stdBasisVec m R i = v i := by
  rw [stdBasisVec_def, dotProduct_single_one]

/-- Left dot product against `Matrix.stdBasisVec m R i` extracts the `i`-th entry. -/
theorem stdBasisVec_dotProduct {m : ℕ} {R : Type*} [Semiring R] (i : Fin m) (v : Fin m → R) :
    stdBasisVec m R i ⬝ᵥ v = v i := by
  rw [stdBasisVec_def, single_one_dotProduct]

/-- Left matrix-vector product `M *ᵥ stdBasisVec n R j` extracts the `j`-th column `M.col j`. -/
theorem mulVec_stdBasisVec {m n : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin m) (Fin n) R) (j : Fin n) : M *ᵥ stdBasisVec n R j = M.col j := by
  rw [stdBasisVec_def, mulVec_single_one]

/-- The entries of `Matrix.stdBasisVec m R i` sum to `1`. -/
theorem sum_stdBasisVec {m : ℕ} {R : Type*} [Semiring R] (i : Fin m) :
    (∑ j : Fin m, stdBasisVec m R i j) = 1 := by
  simp

/-- Row-major Kronecker product of two standard basis vectors is the standard basis vector at
`finProdFinEquiv (i, j)`. -/
theorem vecKronecker_stdBasisVec {m n : ℕ} (R : Type*) [MulZeroOneClass R]
    (i : Fin m) (j : Fin n) :
    vecKronecker (stdBasisVec m R i) (stdBasisVec n R j) =
      stdBasisVec (m * n) R (finProdFinEquiv (i, j)) := by
  ext p
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective p
  rw [vecKronecker_finProdFinEquiv, stdBasisVec_apply, stdBasisVec_apply, stdBasisVec_apply]
  by_cases ha : a = i <;> by_cases hb : b = j <;> simp [ha, hb]

/-- Iterated row-major Kronecker product of standard basis vectors is the standard basis vector at
`lexMultiIndexEquiv k x`. -/
theorem iteratedSemiTensorVec_stdBasisVec {d : ℕ} {k : Fin d → ℕ} (R : Type*) [CommSemiring R]
    (x : (s : Fin d) → Fin (k s)) :
    iteratedSemiTensorVec (fun s ↦ stdBasisVec (k s) R (x s)) =
      stdBasisVec (∏ s, k s) R (lexMultiIndexEquiv k x) := by
  ext c
  rw [iteratedSemiTensorVec_apply, stdBasisVec_apply]
  by_cases hc : c = lexMultiIndexEquiv k x
  · subst hc
    simp
  · have hne : (lexMultiIndexEquiv k).symm c ≠ x := fun h ↦
      hc ((Equiv.symm_apply_eq (lexMultiIndexEquiv k)).mp h)
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hne
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs])

end StdBasisVec

/-! ### 2. Index-function logical matrices, closure bridges, and `stpPowerReduced` columns -/

section LogicalMatrix

/-- A matrix `M : Matrix (Fin m) (Fin n) R` is logical (`PaperLib.Matrix.IsLogicalMatrix` from
`PaperLib.LinearAlgebra.Matrix.KhatriRao.Factorization`) if and only if every column `M.col j`
equals a standard basis vector `Matrix.stdBasisVec m R i`. -/
theorem isLogicalMatrix_iff_col_eq_stdBasisVec {m n : ℕ} {R : Type*} [Zero R] [One R]
    {M : Matrix (Fin m) (Fin n) R} :
    IsLogicalMatrix M ↔ ∀ j : Fin n, ∃ i : Fin m, M.col j = stdBasisVec m R i := by
  rw [isLogicalMatrix_iff]
  refine forall_congr' fun j ↦ exists_congr fun i ↦ ⟨fun h ↦ ?_, fun h r ↦ ?_⟩
  · ext r
    simpa [col_apply, stdBasisVec_apply] using h r
  · simpa [col_apply, stdBasisVec_apply] using congr_fun h r

/-- Logical matrix `δ_m[φ(0), …, φ(n-1)]` induced by an index map `φ : Fin n → Fin m`. -/
@[expose] def logicalMatrixOfFn {m n : ℕ} (R : Type*) [Zero R] [One R] (φ : Fin n → Fin m) :
    Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j ↦ if i = φ j then 1 else 0

/-- Definitional expansion of `Matrix.logicalMatrixOfFn`. -/
theorem logicalMatrixOfFn_def {m n : ℕ} (R : Type*) [Zero R] [One R] (φ : Fin n → Fin m) :
    logicalMatrixOfFn R φ = Matrix.of fun i j ↦ if i = φ j then 1 else 0 := rfl

@[simp, grind =] theorem logicalMatrixOfFn_apply {m n : ℕ} (R : Type*) [Zero R] [One R]
    (φ : Fin n → Fin m) (i : Fin m) (j : Fin n) :
    logicalMatrixOfFn R φ i j = if i = φ j then 1 else 0 := rfl

@[simp] theorem logicalMatrixOfFn_col {m n : ℕ} (R : Type*) [Zero R] [One R]
    (φ : Fin n → Fin m) (j : Fin n) :
    (logicalMatrixOfFn R φ).col j = stdBasisVec m R (φ j) := by
  ext i
  simp [col_apply]

theorem isLogicalMatrix_logicalMatrixOfFn {m n : ℕ} (R : Type*) [Zero R] [One R]
    (φ : Fin n → Fin m) : IsLogicalMatrix (logicalMatrixOfFn R φ) :=
  isLogicalMatrix_iff_col_eq_stdBasisVec.mpr fun j ↦ ⟨φ j, logicalMatrixOfFn_col R φ j⟩

/-- Whenever `(1 : R) ≠ 0`, `Matrix.logicalMatrixOfFn R` is injective on index functions
`Fin n → Fin m`. -/
theorem logicalMatrixOfFn_injective {m n : ℕ} (R : Type*) [Zero R] [One R] [NeZero (1 : R)] :
    Function.Injective (logicalMatrixOfFn (m := m) (n := n) R) := fun φ ψ h ↦ by
  funext j
  apply stdBasisVec_injective m R
  rw [← logicalMatrixOfFn_col R φ j, ← logicalMatrixOfFn_col R ψ j, h]

@[simp] theorem logicalMatrixOfFn_inj {m n : ℕ} {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {φ ψ : Fin n → Fin m} : logicalMatrixOfFn R φ = logicalMatrixOfFn R ψ ↔ φ = ψ :=
  (logicalMatrixOfFn_injective R).eq_iff

/-- A matrix is logical if and only if it equals `Matrix.logicalMatrixOfFn R φ` for some index
function `φ : Fin n → Fin m`. -/
theorem isLogicalMatrix_iff_exists_fn {m n : ℕ} {R : Type*} [Zero R] [One R]
    {M : Matrix (Fin m) (Fin n) R} :
    IsLogicalMatrix M ↔ ∃ φ : Fin n → Fin m, M = logicalMatrixOfFn R φ := by
  constructor
  · intro hM
    rw [isLogicalMatrix_iff_col_eq_stdBasisVec] at hM
    choose φ hφ using hM
    refine ⟨φ, ?_⟩
    ext i j
    have h := congr_fun (hφ j) i
    simpa [col_apply] using h
  · rintro ⟨φ, rfl⟩
    exact isLogicalMatrix_logicalMatrixOfFn R φ

/-- Whenever `(1 : R) ≠ 0` (for example, over any nontrivial semiring), every logical matrix
`M : Matrix (Fin m) (Fin n) R` arises from a unique index function `φ : Fin n → Fin m`. -/
theorem existsUnique_fn_of_isLogicalMatrix {m n : ℕ} {R : Type*} [Zero R] [One R]
    [NeZero (1 : R)] {M : Matrix (Fin m) (Fin n) R} (hM : IsLogicalMatrix M) :
    ∃! φ : Fin n → Fin m, M = logicalMatrixOfFn R φ := by
  obtain ⟨φ, rfl⟩ := isLogicalMatrix_iff_exists_fn.mp hM
  exact ⟨φ, rfl, fun ψ h ↦ (logicalMatrixOfFn_injective R h).symm⟩

/-- Every column of a logical matrix over a semiring sums to `1`. -/
theorem IsLogicalMatrix.sum_col {m n R : Type*} [Fintype m] [Semiring R]
    {M : Matrix m n R} (hM : IsLogicalMatrix M) (j : n) :
    (∑ i : m, M i j) = 1 := by
  classical
  rw [isLogicalMatrix_iff] at hM
  obtain ⟨i₀, hi₀⟩ := hM j
  simp [hi₀]

/-- `Matrix.logicalMatrixOfFn R id` is the identity matrix. -/
theorem logicalMatrixOfFn_id (m : ℕ) (R : Type*) [Zero R] [One R] :
    logicalMatrixOfFn R (id : Fin m → Fin m) = 1 := by
  ext i j
  simp [Matrix.one_apply]

/-- Product of two logical matrices corresponds to composition of their column index functions. -/
theorem logicalMatrixOfFn_mul {m n p : ℕ} (R : Type*) [Semiring R]
    (φ : Fin n → Fin m) (ψ : Fin p → Fin n) :
    logicalMatrixOfFn R φ * logicalMatrixOfFn R ψ = logicalMatrixOfFn R (φ ∘ ψ) := by
  ext i j
  simp [Matrix.mul_apply, mul_ite, mul_one, mul_zero]

@[simp] theorem logicalMatrixOfFn_mulVec_stdBasisVec {m n : ℕ} (R : Type*) [Semiring R]
    (φ : Fin n → Fin m) (j : Fin n) :
    logicalMatrixOfFn R φ *ᵥ stdBasisVec n R j = stdBasisVec m R (φ j) := by
  rw [mulVec_stdBasisVec, logicalMatrixOfFn_col]

/-- Reindexing rows by an equivalence and columns by an arbitrary map preserves
`PaperLib.Matrix.IsLogicalMatrix`. -/
theorem IsLogicalMatrix.submatrix {m m' n n' R : Type*} [Zero R] [One R]
    {M : Matrix m n R} (hM : IsLogicalMatrix M) (e : m' ≃ m) (g : n' → n) :
    IsLogicalMatrix (M.submatrix e g) := by
  classical
  rw [isLogicalMatrix_iff] at hM ⊢
  intro j
  obtain ⟨i, hi⟩ := hM (g j)
  refine ⟨e.symm i, fun r ↦ ?_⟩
  rw [submatrix_apply, hi (e r)]
  exact if_congr (Equiv.eq_symm_apply e).symm rfl rfl

/-- The rectangular Cheng swap matrix `Matrix.stpSwapMatrix m n R` is a logical matrix. -/
theorem isLogicalMatrix_stpSwapMatrix (m n : ℕ) (R : Type*) [Semiring R] :
    IsLogicalMatrix (stpSwapMatrix m n R) := by
  refine isLogicalMatrix_iff_exists_fn.mpr
    ⟨fun c ↦ finProdFinEquiv (finProdFinEquiv.symm c).swap, ?_⟩
  ext r c
  rw [stpSwapMatrix_apply, logicalMatrixOfFn_apply]
  refine if_congr ?_ rfl rfl
  constructor
  · intro h
    exact (Equiv.symm_apply_eq finProdFinEquiv).mp (by rw [← h, Prod.swap_swap])
  · intro h
    rw [h, Equiv.symm_apply_apply, Prod.swap_swap]

/-- The square Cheng swap matrix `Matrix.stpSwapMatrixSq m n R` is a logical matrix. -/
theorem isLogicalMatrix_stpSwapMatrixSq (m n : ℕ) (R : Type*) [Semiring R] :
    IsLogicalMatrix (stpSwapMatrixSq m n R) := by
  rw [stpSwapMatrixSq_def, reindex_apply]
  exact Matrix.IsLogicalMatrix.submatrix (isLogicalMatrix_stpSwapMatrix m n R)
    (finCongr (Nat.mul_comm n m)).symm id

/-- Every covariant Kronecker mode-permutation matrix `Matrix.kroneckerPermMatrix` is logical. -/
theorem isLogicalMatrix_kroneckerPermMatrix {d : ℕ} (n : Fin d → ℕ)
    (σ : Equiv.Perm (Fin d)) (R : Type*) [Semiring R] :
    IsLogicalMatrix (kroneckerPermMatrix n σ R) := by
  refine isLogicalMatrix_iff_exists_fn.mpr ⟨fun c ↦ (lexPermEquiv n σ).symm c, ?_⟩
  ext r c
  rw [kroneckerPermMatrix_apply, logicalMatrixOfFn_apply]
  exact if_congr (Equiv.eq_symm_apply _).symm rfl rfl

/-- Row-major Kronecker product of two `Matrix.logicalMatrixOfFn` matrices. -/
theorem logicalMatrixOfFn_kroneckerReindex {m₁ n₁ m₂ n₂ : ℕ} (R : Type*) [MulZeroOneClass R]
    (φ : Fin n₁ → Fin m₁) (ψ : Fin n₂ → Fin m₂) :
    kroneckerReindex (logicalMatrixOfFn R φ) (logicalMatrixOfFn R ψ) =
      logicalMatrixOfFn R fun c ↦
        finProdFinEquiv (φ (finProdFinEquiv.symm c).1, ψ (finProdFinEquiv.symm c).2) := by
  ext r c
  obtain ⟨⟨r₁, r₂⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨c₁, c₂⟩, rfl⟩ := finProdFinEquiv.surjective c
  rw [kroneckerReindex_apply_finProdFinEquiv, logicalMatrixOfFn_apply, logicalMatrixOfFn_apply,
    logicalMatrixOfFn_apply, Equiv.symm_apply_apply]
  by_cases h1 : r₁ = φ c₁ <;> by_cases h2 : r₂ = ψ c₂ <;>
    simp [h1, h2, Prod.ext_iff]

/-- The `j`-th column of `PaperLib.Matrix.stpPowerReduced k R` is
`Matrix.stdBasisVec (k * k) R (finProdFinEquiv (j, j))`. -/
theorem stpPowerReduced_col_eq_stdBasisVec (k : ℕ) (R : Type*) [Zero R] [One R] (j : Fin k) :
    (stpPowerReduced k R).col j = stdBasisVec (k * k) R (finProdFinEquiv (j, j)) := by
  ext r
  rw [col_apply, stpPowerReduced_apply, stdBasisVec_apply]

/-- The `j`-th column of `PaperLib.Matrix.stpPowerReduced k R` is the Kronecker product of
`Matrix.stdBasisVec k R j` with itself. -/
@[simp] theorem stpPowerReduced_col (k : ℕ) (R : Type*) [MulZeroOneClass R] (j : Fin k) :
    (stpPowerReduced k R).col j = vecKronecker (stdBasisVec k R j) (stdBasisVec k R j) := by
  rw [stpPowerReduced_col_eq_stdBasisVec, vecKronecker_stdBasisVec]

/-- Left multiplication of `PaperLib.Matrix.stpPowerReduced k R` on `Matrix.stdBasisVec k R j`
gives `vecKronecker (stdBasisVec k R j) (stdBasisVec k R j)`. -/
theorem stpPowerReduced_mulVec_stdBasisVec (k : ℕ) (R : Type*) [Semiring R] (j : Fin k) :
    stpPowerReduced k R *ᵥ stdBasisVec k R j =
      vecKronecker (stdBasisVec k R j) (stdBasisVec k R j) := by
  rw [mulVec_stdBasisVec, stpPowerReduced_col]

/-- Columnwise action of right-multiplying `M` by `PaperLib.Matrix.stpPowerReduced k R`. -/
@[simp] theorem mul_stpPowerReduced_col {m k : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin m) (Fin (k * k)) R) (j : Fin k) :
    (M * stpPowerReduced k R).col j =
      M *ᵥ vecKronecker (stdBasisVec k R j) (stdBasisVec k R j) := by
  rw [col_mul_eq_mulVec_col, stpPowerReduced_col]

/-- Contracting `kroneckerReindex A B` with `PaperLib.Matrix.stpPowerReduced k R` extracts the
columnwise Kronecker product `vecKronecker (A.col j) (B.col j)`. -/
theorem kroneckerReindex_mul_stpPowerReduced_col {m p k : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin m) (Fin k) R) (B : Matrix (Fin p) (Fin k) R) (j : Fin k) :
    (kroneckerReindex A B * stpPowerReduced k R).col j = vecKronecker (A.col j) (B.col j) := by
  rw [mul_stpPowerReduced_col, kroneckerReindex_mulVec_vecKronecker, mulVec_stdBasisVec,
    mulVec_stdBasisVec]

end LogicalMatrix

/-! ### 3. Structure matrices of mixed-radix finite functions -/

section FnStructMatrix

/-- Structure matrix `M_f` of size `k₀ × ∏ s, k s` representing a mixed-radix finite function
`f : ((s : Fin d) → Fin (k s)) → Fin k₀` in row-major (`Matrix.lexMultiIndexEquiv`) order. -/
@[expose] def fnStructMatrix {d : ℕ} (k : Fin d → ℕ) {k₀ : ℕ}
    (f : ((s : Fin d) → Fin (k s)) → Fin k₀) (R : Type*) [Zero R] [One R] :
    Matrix (Fin k₀) (Fin (∏ s, k s)) R :=
  logicalMatrixOfFn R fun c ↦ f ((lexMultiIndexEquiv k).symm c)

/-- Definitional expansion of `Matrix.fnStructMatrix`. -/
theorem fnStructMatrix_def {d : ℕ} (k : Fin d → ℕ) {k₀ : ℕ}
    (f : ((s : Fin d) → Fin (k s)) → Fin k₀) (R : Type*) [Zero R] [One R] :
    fnStructMatrix k f R = logicalMatrixOfFn R fun c ↦ f ((lexMultiIndexEquiv k).symm c) := rfl

@[simp, grind =] theorem fnStructMatrix_apply {d : ℕ} (k : Fin d → ℕ) {k₀ : ℕ}
    (f : ((s : Fin d) → Fin (k s)) → Fin k₀) (R : Type*) [Zero R] [One R]
    (r : Fin k₀) (c : Fin (∏ s, k s)) :
    fnStructMatrix k f R r c = if r = f ((lexMultiIndexEquiv k).symm c) then 1 else 0 := rfl

@[grind =] theorem fnStructMatrix_apply_lex {d : ℕ} (k : Fin d → ℕ) {k₀ : ℕ}
    (f : ((s : Fin d) → Fin (k s)) → Fin k₀) (R : Type*) [Zero R] [One R]
    (r : Fin k₀) (x : (s : Fin d) → Fin (k s)) :
    fnStructMatrix k f R r (lexMultiIndexEquiv k x) = if r = f x then 1 else 0 := by
  simp

@[simp] theorem fnStructMatrix_col {d : ℕ} (k : Fin d → ℕ) {k₀ : ℕ}
    (f : ((s : Fin d) → Fin (k s)) → Fin k₀) (R : Type*) [Zero R] [One R]
    (c : Fin (∏ s, k s)) :
    (fnStructMatrix k f R).col c = stdBasisVec k₀ R (f ((lexMultiIndexEquiv k).symm c)) :=
  logicalMatrixOfFn_col R _ c

/-- Column of `Matrix.fnStructMatrix` indexed by a decoded multi-index `x`. -/
theorem fnStructMatrix_col_lex {d : ℕ} (k : Fin d → ℕ) {k₀ : ℕ}
    (f : ((s : Fin d) → Fin (k s)) → Fin k₀) (R : Type*) [Zero R] [One R]
    (x : (s : Fin d) → Fin (k s)) :
    (fnStructMatrix k f R).col (lexMultiIndexEquiv k x) = stdBasisVec k₀ R (f x) := by
  simp

theorem isLogicalMatrix_fnStructMatrix {d : ℕ} (k : Fin d → ℕ) {k₀ : ℕ}
    (f : ((s : Fin d) → Fin (k s)) → Fin k₀) (R : Type*) [Zero R] [One R] :
    IsLogicalMatrix (fnStructMatrix k f R) :=
  isLogicalMatrix_logicalMatrixOfFn R _

/-- Whenever `(1 : R) ≠ 0`, `Matrix.fnStructMatrix` is injective on mixed-radix finite functions. -/
theorem fnStructMatrix_injective {d : ℕ} (k : Fin d → ℕ) {k₀ : ℕ} (R : Type*)
    [Zero R] [One R] [NeZero (1 : R)] :
    Function.Injective (fnStructMatrix k (k₀ := k₀) · R) := fun f g h ↦ by
  funext x
  have hinj := logicalMatrixOfFn_injective R h
  simpa using congr_fun hinj (lexMultiIndexEquiv k x)

/-- Structure matrix evaluation on iterated Kronecker standard basis vectors:
`fnStructMatrix k f R *ᵥ ⨂_s δ_{k_s}^{x_s} = δ_{k₀}^{f x}`. -/
theorem fnStructMatrix_mulVec_iteratedSemiTensorVec {d : ℕ} (k : Fin d → ℕ) {k₀ : ℕ}
    (f : ((s : Fin d) → Fin (k s)) → Fin k₀) (R : Type*) [CommSemiring R]
    (x : (s : Fin d) → Fin (k s)) :
    fnStructMatrix k f R *ᵥ iteratedSemiTensorVec (fun s ↦ stdBasisVec (k s) R (x s)) =
      stdBasisVec k₀ R (f x) := by
  rw [iteratedSemiTensorVec_stdBasisVec, fnStructMatrix_def,
    logicalMatrixOfFn_mulVec_stdBasisVec, Equiv.symm_apply_apply]

/-- Existence and uniqueness of the logical structure matrix representing a mixed-radix finite
function `f` on iterated Kronecker products of standard basis vectors over any commutative
semiring `R`. -/
theorem existsUnique_logicalMatrix_mulVec {d : ℕ} (k : Fin d → ℕ) {k₀ : ℕ}
    (f : ((s : Fin d) → Fin (k s)) → Fin k₀) (R : Type*) [CommSemiring R] :
    ∃! M : Matrix (Fin k₀) (Fin (∏ s, k s)) R, IsLogicalMatrix M ∧
      ∀ x : (s : Fin d) → Fin (k s),
        M *ᵥ iteratedSemiTensorVec (fun s ↦ stdBasisVec (k s) R (x s)) =
          stdBasisVec k₀ R (f x) := by
  refine ⟨fnStructMatrix k f R,
    ⟨isLogicalMatrix_fnStructMatrix k f R, fnStructMatrix_mulVec_iteratedSemiTensorVec k f R⟩,
    fun M ⟨_, hM⟩ ↦ ?_⟩
  ext r c
  have hx := congr_fun (hM ((lexMultiIndexEquiv k).symm c)) r
  rw [iteratedSemiTensorVec_stdBasisVec, Equiv.apply_symm_apply, mulVec_stdBasisVec,
    col_apply] at hx
  rw [hx, stdBasisVec_apply, fnStructMatrix_apply]

end FnStructMatrix

/-! ### 4. Coordinate projection and unique Khatri–Rao component extraction -/

section KhatriRaoExtract

/-- Each column `j` of `PaperLib.Matrix.iteratedKhatriRao F` is the iterated row-major Kronecker
product of the `j`-th columns of the factors `F s`. -/
theorem iteratedKhatriRao_col {d : ℕ} {k : Fin d → ℕ} {c : ℕ} {R : Type*} [CommSemiring R]
    (F : (s : Fin d) → Matrix (Fin (k s)) (Fin c) R) (j : Fin c) :
    (iteratedKhatriRao F).col j = iteratedSemiTensorVec (fun s ↦ (F s).col j) := by
  ext r
  exact congrFun (iteratedKhatriRao_col_eq F j) r

/-- The iterated Khatri–Rao product of logical matrices induced by `φ s : Fin c → Fin (k s)`
is the logical matrix induced by `fun j ↦ lexMultiIndexEquiv k (fun s ↦ φ s j)`. -/
theorem iteratedKhatriRao_logicalMatrixOfFn {d : ℕ} {k : Fin d → ℕ} {c : ℕ} (R : Type*)
    [CommSemiring R] (φ : (s : Fin d) → Fin c → Fin (k s)) :
    iteratedKhatriRao (fun s ↦ logicalMatrixOfFn R (φ s)) =
      logicalMatrixOfFn R fun j ↦ lexMultiIndexEquiv k fun s ↦ φ s j := by
  ext r j
  rw [iteratedKhatriRao_apply, logicalMatrixOfFn_apply]
  by_cases hr : r = lexMultiIndexEquiv k fun s ↦ φ s j
  · subst hr
    simp
  · have hne : (lexMultiIndexEquiv k).symm r ≠ fun s ↦ φ s j := fun h ↦
      hr ((Equiv.symm_apply_eq (lexMultiIndexEquiv k)).mp h)
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hne
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr]
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs])

/-- Mode-`i` coordinate projection row matrix `W_i` of size `(k i) × (∏ s, k s)` extracting the
`i`-th logical factor from an iterated Khatri–Rao product. -/
@[expose] def coordProjRowMat {d : ℕ} (k : Fin d → ℕ) (i : Fin d) (R : Type*) [Zero R] [One R] :
    Matrix (Fin (k i)) (Fin (∏ s, k s)) R :=
  Matrix.of fun r c ↦ if (lexMultiIndexEquiv k).symm c i = r then 1 else 0

/-- Definitional expansion of `Matrix.coordProjRowMat`. -/
theorem coordProjRowMat_def {d : ℕ} (k : Fin d → ℕ) (i : Fin d) (R : Type*) [Zero R] [One R] :
    coordProjRowMat k i R =
      Matrix.of fun r c ↦ if (lexMultiIndexEquiv k).symm c i = r then 1 else 0 := rfl

@[simp, grind =] theorem coordProjRowMat_apply {d : ℕ} (k : Fin d → ℕ) (i : Fin d)
    (R : Type*) [Zero R] [One R] (r : Fin (k i)) (c : Fin (∏ s, k s)) :
    coordProjRowMat k i R r c = if (lexMultiIndexEquiv k).symm c i = r then 1 else 0 := rfl

/-- Evaluating `Matrix.coordProjRowMat k i R` at an encoded multi-index `x`. -/
theorem coordProjRowMat_apply_lex {d : ℕ} (k : Fin d → ℕ) (i : Fin d)
    (R : Type*) [Zero R] [One R] (r : Fin (k i)) (x : (s : Fin d) → Fin (k s)) :
    coordProjRowMat k i R r (lexMultiIndexEquiv k x) = if x i = r then 1 else 0 := by
  simp

/-- Kronecker-product factorization of `Matrix.coordProjRowMat`:
`coordProjRowMat k i R` equals the row-major iterated Kronecker product with `I_{k_i}` in mode `i`
and `stpRowMat (allOnesVec (k t) R)` in every mode `t ≠ i`. -/
theorem coordProjRowMat_eq_kronecker {d : ℕ} (k : Fin d → ℕ) (i : Fin d)
    (R : Type*) [CommSemiring R] :
    coordProjRowMat k i R =
      (iteratedLexKronecker (m := fun t ↦ if t = i then k t else 1) (n := k)
        (fun t ↦ if ht : t = i then
          (1 : Matrix (Fin (k i)) (Fin (k i)) R).submatrix
            (finCongr (by simp [ht])) (finCongr (congrArg k ht))
        else
          (stpRowMat (allOnesVec (k t) R)).submatrix (finCongr (by simp [ht])) id)).submatrix
        (finCongr (by rw [Finset.prod_ite_eq' Finset.univ i k]; simp :
          (∏ t : Fin d, if t = i then k t else 1) = k i).symm) id := by
  ext r c
  let r₀ : (t : Fin d) → Fin (if t = i then k t else 1) := fun t ↦
    if ht : t = i then (finCongr (by simp [ht])).symm r else ⟨0, by simp [ht]⟩
  have hrow : finCongr (by rw [Finset.prod_ite_eq' Finset.univ i k]; simp :
      (∏ t : Fin d, if t = i then k t else 1) = k i).symm r =
      lexMultiIndexEquiv (fun t ↦ if t = i then k t else 1) r₀ := Fin.ext <| by
    simp only [finCongr_apply, Fin.val_cast, lexMultiIndexEquiv_val]
    rw [Finset.sum_eq_single i (fun t _ h ↦ by simp [r₀, h]) (fun h ↦ absurd (Finset.mem_univ i) h)]
    have hst : lexStride (fun t ↦ if t = i then k t else 1) i = 1 :=
      lexStride_def _ i ▸ Finset.prod_eq_one fun t ht ↦ by
        simp [ne_of_gt (Finset.mem_filter.mp ht).2]
    simp [r₀, hst]
  rw [coordProjRowMat_apply, submatrix_apply, id_eq, hrow, iteratedLexKronecker_apply,
    Equiv.symm_apply_apply]
  have hprod : (∏ t : Fin d, (if ht : t = i then
        (1 : Matrix (Fin (k i)) (Fin (k i)) R).submatrix
          (finCongr (by simp [ht])) (finCongr (congrArg k ht))
      else
        (stpRowMat (allOnesVec (k t) R)).submatrix (finCongr (by simp [ht])) id)
      (r₀ t) ((lexMultiIndexEquiv k).symm c t)) =
      if r = (lexMultiIndexEquiv k).symm c i then 1 else 0 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hother : (∏ t ∈ Finset.univ.erase i, (if ht : t = i then
        (1 : Matrix (Fin (k i)) (Fin (k i)) R).submatrix
          (finCongr (by simp [ht])) (finCongr (congrArg k ht))
      else
        (stpRowMat (allOnesVec (k t) R)).submatrix (finCongr (by simp [ht])) id)
      (r₀ t) ((lexMultiIndexEquiv k).symm c t)) = 1 := Finset.prod_eq_one fun t ht ↦ by
      have hti : t ≠ i := Finset.ne_of_mem_erase ht
      simp [hti]
    rw [hother, mul_one]
    simp [r₀, Matrix.one_apply]
  rw [hprod]
  exact if_congr eq_comm rfl rfl

/-- Left multiplication of `Matrix.coordProjRowMat k i R` onto a `Matrix.logicalMatrixOfFn`
extracts its `i`-th decoded mode coordinate map. -/
theorem coordProjRowMat_mul_logicalMatrixOfFn {d : ℕ} (k : Fin d → ℕ) (i : Fin d) {c : ℕ}
    (R : Type*) [Semiring R] (φ : Fin c → Fin (∏ s, k s)) :
    coordProjRowMat k i R * logicalMatrixOfFn R φ =
      logicalMatrixOfFn R fun j ↦ (lexMultiIndexEquiv k).symm (φ j) i := by
  ext r j
  simp only [Matrix.mul_apply, coordProjRowMat_apply, logicalMatrixOfFn_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact if_congr eq_comm rfl rfl

/-- Multiplying any logical matrix `M` on the left by `Matrix.coordProjRowMat k i R` produces a
logical matrix. -/
theorem isLogicalMatrix_coordProjRowMat_mul {d : ℕ} (k : Fin d → ℕ) (i : Fin d) {c : ℕ}
    {R : Type*} [Semiring R] {M : Matrix (Fin (∏ s, k s)) (Fin c) R} (hM : IsLogicalMatrix M) :
    IsLogicalMatrix (coordProjRowMat k i R * M) := by
  obtain ⟨φ, rfl⟩ := isLogicalMatrix_iff_exists_fn.mp hM
  rw [coordProjRowMat_mul_logicalMatrixOfFn]
  exact isLogicalMatrix_logicalMatrixOfFn R _

/-- **Khatri–Rao component extraction**: if every column of `F s` (for `s ≠ i`) sums to `1`, then
`coordProjRowMat k i R * iteratedKhatriRao F = F i`. -/
theorem coordProjRowMat_mul_iteratedKhatriRao {d : ℕ} {k : Fin d → ℕ} {c : ℕ} {R : Type*}
    [CommSemiring R] (F : (s : Fin d) → Matrix (Fin (k s)) (Fin c) R) (i : Fin d)
    (hsum : ∀ s ≠ i, ∀ j : Fin c, (∑ a : Fin (k s), F s a j) = 1) :
    coordProjRowMat k i R * iteratedKhatriRao F = F i := by
  classical
  ext r j
  rw [Matrix.mul_apply, ← (lexMultiIndexEquiv k).sum_comp]
  simp only [coordProjRowMat_apply, Equiv.symm_apply_apply, iteratedKhatriRao_apply_lex, ite_mul,
    one_mul, zero_mul]
  rw [← (Equiv.piSplitAt i fun s ↦ Fin (k s)).symm.sum_comp, Fintype.sum_prod_type]
  have hself : ∀ (r' : Fin (k i)) (x' : (s : {s : Fin d // s ≠ i}) → Fin (k s.1)),
      (Equiv.piSplitAt i fun s ↦ Fin (k s)).symm (r', x') i = r' := fun r' x' ↦ by simp
  rw [Finset.sum_eq_single r]
  · have hprod : ∀ x' : (s : {s : Fin d // s ≠ i}) → Fin (k s.1),
        (∏ s : Fin d, F s ((Equiv.piSplitAt i fun s ↦ Fin (k s)).symm (r, x') s) j) =
          F i r j * ∏ s : {s : Fin d // s ≠ i}, F s.1 (x' s) j := fun x' ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      · rw [hself]
      · rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
        refine Fintype.prod_equiv
          (Equiv.subtypeEquivRight fun s ↦ by simp [Finset.mem_erase]) _ _ fun ⟨s, hs⟩ ↦ ?_
        have hs' : s ≠ i := (Finset.mem_erase.mp hs).1
        have hne : (Equiv.piSplitAt i fun t ↦ Fin (k t)).symm (r, x') s = x' ⟨s, hs'⟩ := by
          simp [Equiv.piSplitAt_symm_apply, hs']
        rw [hne]
        rfl
    simp only [hself, ↓reduceIte]
    simp_rw [hprod, ← Finset.mul_sum]
    have hps : (∑ x' : (s : {s : Fin d // s ≠ i}) → Fin (k s.1),
        ∏ s : {s : Fin d // s ≠ i}, F s.1 (x' s) j) = 1 := by
      rw [← Fintype.prod_sum (fun s : {s : Fin d // s ≠ i} ↦ fun a : Fin (k s.1) ↦ F s.1 a j)]
      exact Finset.prod_eq_one fun s _ ↦ hsum s.1 s.2 j
    rw [hps, mul_one]
  · intro r' _ hr'
    refine Finset.sum_eq_zero fun x' _ ↦ ?_
    simp [hself, hr']
  · exact fun hr ↦ False.elim (hr (Finset.mem_univ r))

/-- Specializing `Matrix.coordProjRowMat_mul_iteratedKhatriRao` to families of logical matrices. -/
theorem coordProjRowMat_mul_iteratedKhatriRao_of_isLogicalMatrix {d : ℕ} {k : Fin d → ℕ} {c : ℕ}
    {R : Type*} [CommSemiring R] {F : (s : Fin d) → Matrix (Fin (k s)) (Fin c) R}
    (hF : ∀ s, IsLogicalMatrix (F s)) (i : Fin d) :
    coordProjRowMat k i R * iteratedKhatriRao F = F i :=
  coordProjRowMat_mul_iteratedKhatriRao F i fun s _ j ↦ Matrix.IsLogicalMatrix.sum_col (hF s) j

/-- Every logical matrix `M` of row dimension `∏ s, k s` reconstructs identically as the
iterated Khatri–Rao product of its `Matrix.coordProjRowMat` projections. -/
theorem iteratedKhatriRao_coordProjRowMat_eq_self {d : ℕ} {k : Fin d → ℕ} {c : ℕ} {R : Type*}
    [CommSemiring R] {M : Matrix (Fin (∏ s, k s)) (Fin c) R} (hM : IsLogicalMatrix M) :
    iteratedKhatriRao (fun i ↦ coordProjRowMat k i R * M) = M := by
  obtain ⟨φ, rfl⟩ := isLogicalMatrix_iff_exists_fn.mp hM
  simp_rw [coordProjRowMat_mul_logicalMatrixOfFn]
  rw [iteratedKhatriRao_logicalMatrixOfFn]
  congr 1
  funext j
  exact (lexMultiIndexEquiv k).apply_symm_apply (φ j)

/-- **Existence and uniqueness of lexicographic Khatri–Rao factorization**: over any commutative
semiring `R`, every logical matrix `M` of row dimension `∏ s, k s` factors uniquely as
`PaperLib.Matrix.iteratedKhatriRao F` with all factors `F i` logical. -/
theorem existsUnique_iteratedKhatriRao_of_isLogicalMatrix {d : ℕ} {k : Fin d → ℕ} {c : ℕ}
    {R : Type*} [CommSemiring R] {M : Matrix (Fin (∏ s, k s)) (Fin c) R}
    (hM : IsLogicalMatrix M) :
    ∃! F : (i : Fin d) → Matrix (Fin (k i)) (Fin c) R,
      (∀ i, IsLogicalMatrix (F i)) ∧ M = iteratedKhatriRao F := by
  refine ⟨fun i ↦ coordProjRowMat k i R * M,
    ⟨fun i ↦ isLogicalMatrix_coordProjRowMat_mul k i hM,
      (iteratedKhatriRao_coordProjRowMat_eq_self hM).symm⟩,
    fun G ⟨hG, hGM⟩ ↦ funext fun i ↦ ?_⟩
  rw [hGM, coordProjRowMat_mul_iteratedKhatriRao_of_isLogicalMatrix hG i]

/-- Explicit factor-recovery formula for the unique logical Khatri–Rao factorization: whenever
`M = iteratedKhatriRao F` with each `F s` logical, `F i = coordProjRowMat k i R * M`. -/
theorem iteratedKhatriRao_factor_eq_coordProjRowMat_mul {d : ℕ} {k : Fin d → ℕ} {c : ℕ}
    {R : Type*} [CommSemiring R] {M : Matrix (Fin (∏ s, k s)) (Fin c) R}
    {F : (i : Fin d) → Matrix (Fin (k i)) (Fin c) R} (hF : ∀ i, IsLogicalMatrix (F i))
    (hM : M = iteratedKhatriRao F) (i : Fin d) :
    F i = coordProjRowMat k i R * M := by
  rw [hM, coordProjRowMat_mul_iteratedKhatriRao_of_isLogicalMatrix hF i]

/-- Uniform-dimension (`k _ = m`, `∏ _ : Fin d, m = m ^ d`) specialization of unique lexicographic
Khatri–Rao factorization for logical matrices `M : Matrix (Fin (m ^ d)) (Fin c) R`. -/
theorem existsUnique_iteratedKhatriRao_pow_of_isLogicalMatrix {d m c : ℕ} {R : Type*}
    [CommSemiring R] {M : Matrix (Fin (m ^ d)) (Fin c) R} (hM : IsLogicalMatrix M) :
    ∃! F : Fin d → Matrix (Fin m) (Fin c) R,
      (∀ i, IsLogicalMatrix (F i)) ∧
        M = (iteratedKhatriRao (p := fun _ ↦ m) F).submatrix
          (finCongr (by simp : m ^ d = ∏ _ : Fin d, m)) id := by
  let e : Fin (∏ _ : Fin d, m) ≃ Fin (m ^ d) := finCongr (by simp)
  have hMe : IsLogicalMatrix (M.submatrix e id) := Matrix.IsLogicalMatrix.submatrix hM e id
  obtain ⟨F, ⟨hF, hMF⟩, huniq⟩ := existsUnique_iteratedKhatriRao_of_isLogicalMatrix hMe
  refine ⟨F, ⟨hF, ?_⟩, fun G ⟨hG, hMG⟩ ↦ huniq G ⟨hG, ?_⟩⟩
  · ext r j
    have h := congr_fun (congr_fun hMF (e.symm r)) j
    simpa [e] using h
  · ext r j
    have h := congr_fun (congr_fun hMG (e r)) j
    simpa [e] using h

/-- Explicit factor-recovery formula for the uniform-dimension (`m ^ d`) lexicographic Khatri–Rao
factorization. -/
theorem iteratedKhatriRao_pow_factor_eq_coordProjRowMat_mul {d m c : ℕ} {R : Type*}
    [CommSemiring R] {M : Matrix (Fin (m ^ d)) (Fin c) R}
    {F : Fin d → Matrix (Fin m) (Fin c) R} (hF : ∀ i, IsLogicalMatrix (F i))
    (hM : M = (iteratedKhatriRao (p := fun _ ↦ m) F).submatrix
      (finCongr (by simp : m ^ d = ∏ _ : Fin d, m)) id) (i : Fin d) :
    F i = coordProjRowMat (fun _ ↦ m) i R *
      M.submatrix (finCongr (by simp : (∏ _ : Fin d, m) = m ^ d)) id := by
  refine iteratedKhatriRao_factor_eq_coordProjRowMat_mul hF ?_ i
  ext r j
  simp [hM]

end KhatriRaoExtract

/-! ### 5. Sharpness counterexamples -/

section Counterexamples

private lemma lexMultiIndexEquiv_fin_two_symm_pair (k : Fin 2 → ℕ) (c : Fin (∏ s, k s)) :
    ((lexMultiIndexEquiv k).symm c 0, (lexMultiIndexEquiv k).symm c 1) =
      finProdFinEquiv.symm (finCongr (Fin.prod_univ_two k) c) := by
  have h := lexMultiIndexEquiv_fin_two k ((lexMultiIndexEquiv k).symm c)
  rw [Equiv.apply_symm_apply] at h
  have h' := congrArg (finCongr (Fin.prod_univ_two k)) h.symm
  simp only [finCongr_apply, Fin.cast_cast, Fin.cast_eq_self] at h'
  exact (Equiv.eq_symm_apply finProdFinEquiv).mpr h'

private lemma lexMultiIndexEquiv_fin_two_symm_zero (k : Fin 2 → ℕ) (c : Fin (∏ s, k s)) :
    (lexMultiIndexEquiv k).symm c 0 =
      (finProdFinEquiv.symm (finCongr (Fin.prod_univ_two k) c)).1 :=
  congrArg Prod.fst (lexMultiIndexEquiv_fin_two_symm_pair k c)

private lemma lexMultiIndexEquiv_fin_two_symm_one (k : Fin 2 → ℕ) (c : Fin (∏ s, k s)) :
    (lexMultiIndexEquiv k).symm c 1 =
      (finProdFinEquiv.symm (finCongr (Fin.prod_univ_two k) c)).2 :=
  congrArg Prod.snd (lexMultiIndexEquiv_fin_two_symm_pair k c)

/-- Sharpness counterexample at `Subsingleton` (`PUnit`): uniqueness in
`Matrix.existsUnique_fn_of_isLogicalMatrix` and injectivity of `Matrix.logicalMatrixOfFn` both
fail when `(1 : R) = 0`. -/
theorem not_existsUnique_fn_of_isLogicalMatrix_punit :
    let M : Matrix (Fin 2) (Fin 1) PUnit.{1} := logicalMatrixOfFn PUnit.{1} fun _ ↦ 0
    IsLogicalMatrix M ∧
      ¬ (∃! φ : Fin 1 → Fin 2, M = logicalMatrixOfFn PUnit.{1} φ) ∧
      ¬ Function.Injective (logicalMatrixOfFn (m := 2) (n := 1) PUnit.{1}) := by
  intro M
  have hM : IsLogicalMatrix M := isLogicalMatrix_logicalMatrixOfFn PUnit.{1} _
  let φ₀ : Fin 1 → Fin 2 := fun _ ↦ 0
  let φ₁ : Fin 1 → Fin 2 := fun _ ↦ 1
  have hne : φ₀ ≠ φ₁ := fun h ↦ by
    have h0 := congr_fun h 0
    simp [φ₀, φ₁] at h0
  have heq : M = logicalMatrixOfFn PUnit.{1} φ₁ := Subsingleton.elim _ _
  refine ⟨hM, ?_, fun hinj ↦ hne (hinj (Subsingleton.elim _ _))⟩
  rintro ⟨ψ, _, huniq⟩
  exact hne ((huniq φ₀ rfl).trans (huniq φ₁ heq).symm)

/-- Sharpness counterexample for `Matrix.coordProjRowMat_mul_iteratedKhatriRao`: when the inactive
factor `F 1` has column sum `2 ≠ 1`, `coordProjRowMat k 0 ℤ * iteratedKhatriRao F ≠ F 0`. -/
theorem coordProjRowMat_mul_iteratedKhatriRao_ne_of_colSum_ne_one :
    let F : (s : Fin 2) → Matrix (Fin 2) (Fin 2) ℤ :=
      ![1, Matrix.of fun _ _ ↦ 1]
    coordProjRowMat (fun _ : Fin 2 ↦ 2) 0 ℤ * iteratedKhatriRao F ≠ F 0 := by
  intro F h
  have h00 := congr_fun (congr_fun h 0) 0
  rw [Matrix.mul_apply] at h00
  simp only [coordProjRowMat_apply, iteratedKhatriRao_apply, Fin.prod_univ_two,
    lexMultiIndexEquiv_fin_two_symm_zero, lexMultiIndexEquiv_fin_two_symm_one,
    finProdFinEquiv_symm_apply, finCongr_apply, Fin.val_cast, Fin.divNat, F,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, Matrix.one_apply,
    mul_one, Fin.ext_iff, Fin.val_zero] at h00
  let e : Fin (∏ _ : Fin 2, 2) ≃ Fin 4 := finCongr (by decide)
  rw [← e.symm.sum_comp] at h00
  dsimp only [e] at h00
  revert h00
  decide

end Counterexamples

end Matrix
