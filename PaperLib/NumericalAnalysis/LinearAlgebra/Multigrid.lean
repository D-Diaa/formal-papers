module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning

/-!
# Smoothed Two-Grid Multigrid Contraction, V-Cycle Work Complexity, and Prolongation Operators

Algebraic and energy-norm foundations for smoothed two-grid multigrid cycles, geometric coarsening
work bounds, and finite-element intergrid prolongation operators built directly on
`Matrix.amgCoarseMatrix`, `Matrix.amgCoarseCorrection`, and `Matrix.amgErrorPropagation`:

1. **Symmetrized `ν`-step smoothed two-grid error propagator (`Matrix.twoGridErrorMatrix`) and
   `A`-energy quadratic form (`Matrix.energyQuad`)**:
   - Definition `twoGridErrorMatrix A P S_pre S_post ν`
     `= S_post ^ ν * amgErrorPropagation Pᵀ A P * S_pre ^ ν` with base-step API (`ν = 0`, `ν = 1`,
     `ν + 1`, zero matrix/prolongation, identity smoothers).
   - `A`-energy quadratic form `energyQuad A e = e ⬝ᵥ (A *ᵥ e)` with positivity, homogeneity, and
     direct bridge `PosDef.energyQuad_amgErrorPropagation_le` to
     `Matrix.amgErrorPropagation_energy_le`.
   - `A`-self-adjointness: splitting smoothers `1 - M⁻¹ * A` and `1 - (Mᵀ)⁻¹ * A` form an
     `A`-adjoint pair (`Matrix.mul_one_sub_inv_transpose_mul`), and whenever `A.IsSymm` and
     `A * S_post = S_preᵀ * A`, the symmetrized `ν`-step two-grid error propagator is
     `A`-self-adjoint (`Matrix.mul_twoGridErrorMatrix_eq_transpose_mul`,
     `Matrix.isSymm_mul_twoGridErrorMatrix`).
   - `A`-energy contraction for `ν`-step smoothed two-grid
     (`Matrix.energyQuad_twoGridErrorMatrix_le`) and logarithmic mesh-independent cycle counts
     (`Matrix.pow_le_of_log_div_log_le`, `Matrix.energyQuad_pow_le_tol`,
     `Matrix.energyQuad_pow_le_tol_inv`, `Matrix.energyQuad_twoGridErrorMatrix_pow_le_tol`).
2. **Geometric coarsening sequences (`Matrix.IsGeometricCoarsening`) and `O(n₀)` V-cycle work
   complexity (`Matrix.vCycleWork`)**:
   - Exponential level decay `(n k : ℝ) ≤ (n 0 : ℝ) / C_m ^ k`, geometric series total-DOF bound
     `∑ k < L + 1, n k ≤ (C_m / (C_m - 1)) * n 0` (strict when `0 < n 0`), factor-of-`2` bound for
     `2 ≤ C_m`, linear `O(n₀)` V-cycle arithmetic work bounds
     (`IsGeometricCoarsening.vCycleWork_le`), and invariance under positive DOF-per-node scaling
     (`IsGeometricCoarsening.mul_const`).
3. **Nodal, surface-projected, and quadrature prolongation matrices**:
   - `Matrix.nodalProjectionCoeff`, `Matrix.nodalProlongationMatrix`,
     `Matrix.projectedProlongationMatrix`, and `Matrix.quadratureProlongationMatrix` with
     action formulas (`*_mulVec`), identity specialization under Kronecker-delta bases, coincidence
     of projected and nodal prolongation on fixed nodes, and one-point quadrature specialization.
4. **Nontrivial witnesses**:
   - Concrete `Fin 2` → `Fin 1` smoothed two-grid witness with `ν = 3`, `A = 1`, `P = (1, 1)ᵀ`,
     and `S = (1 / 2) • 1` proving `A`-self-adjointness and strict energy contraction with factor
     `(1 / 4) ^ 3 = 1 / 64`.
   - Positive and negative witnesses for `Matrix.IsGeometricCoarsening`.

## Main declarations

- `Matrix.twoGridErrorMatrix`, `Matrix.twoGridErrorMatrix_def`, `Matrix.twoGridErrorMatrix_zero`,
  `Matrix.twoGridErrorMatrix_one`, `Matrix.twoGridErrorMatrix_succ`.
- `Matrix.energyQuad`, `Matrix.energyQuad_def`, `Matrix.energyQuad_apply`, `Matrix.energyQuad_zero`,
  `Matrix.energyQuad_smul`, `Matrix.PosDef.energyQuad_nonneg`, `Matrix.PosDef.energyQuad_pos`,
  `Matrix.PosDef.energyQuad_amgErrorPropagation_le`.
- `Matrix.mul_one_sub_inv_transpose_mul`, `Matrix.mul_amgErrorPropagation_eq_transpose_mul`,
  `Matrix.mul_twoGridErrorMatrix_eq_transpose_mul`, `Matrix.isSymm_mul_twoGridErrorMatrix`.
- `Matrix.energyQuad_pow_mulVec_le`, `Matrix.energyQuad_twoGridErrorMatrix_le`,
  `Matrix.pow_le_of_log_div_log_le`, `Matrix.pow_le_of_ceil_log_le`,
  `Matrix.energyQuad_pow_le_tol`, `Matrix.energyQuad_pow_le_tol_inv`,
  `Matrix.energyQuad_twoGridErrorMatrix_pow_le_tol`.
- `Matrix.IsGeometricCoarsening`, `Matrix.isGeometricCoarsening_def`,
  `Matrix.isGeometricCoarsening_iff`, `Matrix.vCycleWork`, `Matrix.vCycleWork_def`,
  `Matrix.IsGeometricCoarsening.level_le`, `Matrix.IsGeometricCoarsening.sum_le_geom`,
  `Matrix.IsGeometricCoarsening.sum_lt_geom`, `Matrix.IsGeometricCoarsening.sum_le_two_mul`,
  `Matrix.IsGeometricCoarsening.vCycleWork_le`,
  `Matrix.IsGeometricCoarsening.vCycleWork_le_two_mul`,
  `Matrix.IsGeometricCoarsening.mul_const`.
- `Matrix.nodalProjectionCoeff`, `Matrix.nodalProlongationMatrix`,
  `Matrix.projectedProlongationMatrix`, `Matrix.quadratureProlongationMatrix`,
  `Matrix.nodalProlongationMatrix_mulVec`, `Matrix.projectedProlongationMatrix_eq_nodal`,
  `Matrix.nodalProlongationMatrix_eq_one`, `Matrix.quadratureProlongationMatrix_mulVec`.
- `Matrix.exists_twoGridErrorMatrix_contraction_fin_two`,
  `Matrix.exists_isGeometricCoarsening_and_not`.
-/

@[expose] public section

namespace Matrix

/-! ### 1. Symmetrized `ν`-step smoothed two-grid error propagator and `A`-energy quadratic form -/

section TwoGridErrorMatrix

variable {I J R : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [CommRing R]

/-- The `ν`-step smoothed two-grid multigrid error propagation matrix
`E_TG(ν) = S_post ^ ν * amgErrorPropagation Pᵀ A P * S_pre ^ ν`, built directly on top of
`Matrix.amgErrorPropagation` with Galerkin restriction `Pᵀ`. -/
noncomputable def twoGridErrorMatrix (A : Matrix I I R) (P : Matrix I J R)
    (S_pre S_post : Matrix I I R) (ν : ℕ) : Matrix I I R :=
  S_post ^ ν * amgErrorPropagation Pᵀ A P * S_pre ^ ν

/-- Definitional expansion of `Matrix.twoGridErrorMatrix`. -/
theorem twoGridErrorMatrix_def (A : Matrix I I R) (P : Matrix I J R)
    (S_pre S_post : Matrix I I R) (ν : ℕ) :
    twoGridErrorMatrix A P S_pre S_post ν =
      S_post ^ ν * amgErrorPropagation Pᵀ A P * S_pre ^ ν := rfl

@[simp, grind =]
theorem twoGridErrorMatrix_zero (A : Matrix I I R) (P : Matrix I J R)
    (S_pre S_post : Matrix I I R) :
    twoGridErrorMatrix A P S_pre S_post 0 = amgErrorPropagation Pᵀ A P := by
  simp [twoGridErrorMatrix_def]

@[simp, grind =]
theorem twoGridErrorMatrix_one (A : Matrix I I R) (P : Matrix I J R)
    (S_pre S_post : Matrix I I R) :
    twoGridErrorMatrix A P S_pre S_post 1 = S_post * amgErrorPropagation Pᵀ A P * S_pre := by
  simp [twoGridErrorMatrix_def]

@[simp, grind =]
theorem twoGridErrorMatrix_zero_matrix (P : Matrix I J R) (S_pre S_post : Matrix I I R) (ν : ℕ) :
    twoGridErrorMatrix (0 : Matrix I I R) P S_pre S_post ν = S_post ^ ν * S_pre ^ ν := by
  simp [twoGridErrorMatrix_def]

@[simp, grind =]
theorem twoGridErrorMatrix_zero_prolongation (A : Matrix I I R) (S_pre S_post : Matrix I I R)
    (ν : ℕ) :
    twoGridErrorMatrix A (0 : Matrix I J R) S_pre S_post ν = S_post ^ ν * S_pre ^ ν := by
  simp [twoGridErrorMatrix_def]

@[simp, grind =]
theorem twoGridErrorMatrix_one_smoothers (A : Matrix I I R) (P : Matrix I J R) (ν : ℕ) :
    twoGridErrorMatrix A P 1 1 ν = amgErrorPropagation Pᵀ A P := by
  simp [twoGridErrorMatrix_def]

/-- Inductive recurrence for increasing the number of pre- and post-smoothing steps by one:
`twoGridErrorMatrix A P S_pre S_post (ν + 1)`
`= S_post * twoGridErrorMatrix A P S_pre S_post ν * S_pre`. -/
theorem twoGridErrorMatrix_succ (A : Matrix I I R) (P : Matrix I J R)
    (S_pre S_post : Matrix I I R) (ν : ℕ) :
    twoGridErrorMatrix A P S_pre S_post (ν + 1) =
      S_post * twoGridErrorMatrix A P S_pre S_post ν * S_pre := by
  rw [twoGridErrorMatrix_def, twoGridErrorMatrix_def, pow_succ', pow_succ]
  simp only [Matrix.mul_assoc]

end TwoGridErrorMatrix

section EnergyQuad

section Semiring

variable {I R : Type*} [Fintype I] [Semiring R]

/-- The `A`-energy quadratic form `e ↦ e ⬝ᵥ (A *ᵥ e)`. -/
def energyQuad (A : Matrix I I R) (e : I → R) : R :=
  dotProduct e (A *ᵥ e)

/-- Definitional expansion of `Matrix.energyQuad`. -/
theorem energyQuad_def (A : Matrix I I R) :
    energyQuad A = fun e ↦ dotProduct e (A *ᵥ e) := rfl

@[simp, grind =]
theorem energyQuad_apply (A : Matrix I I R) (e : I → R) :
    energyQuad A e = dotProduct e (A *ᵥ e) := rfl

/-- The `A`-energy quadratic form vanishes at the zero vector. -/
theorem energyQuad_zero (A : Matrix I I R) : energyQuad A 0 = 0 := by
  simp

/-- The `0`-matrix energy quadratic form vanishes identically. -/
theorem energyQuad_zero_left (e : I → R) : energyQuad (0 : Matrix I I R) e = 0 := by
  simp

/-- For the identity matrix, `energyQuad 1 e` equals the Euclidean dot product `e ⬝ᵥ e`. -/
theorem energyQuad_one [DecidableEq I] (e : I → R) :
    energyQuad (1 : Matrix I I R) e = dotProduct e e := by
  simp

end Semiring

section CommSemiring

variable {I R : Type*} [Fintype I] [CommSemiring R]

/-- Quadratic homogeneity of `Matrix.energyQuad`:
`energyQuad A (c • e) = c ^ 2 * energyQuad A e`. -/
theorem energyQuad_smul (A : Matrix I I R) (c : R) (e : I → R) :
    energyQuad A (c • e) = c ^ 2 * energyQuad A e := by
  simp only [energyQuad_apply, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, sq,
    mul_assoc]

end CommSemiring

section Ring

variable {I R : Type*} [Fintype I] [Ring R]

/-- Sign invariance of `Matrix.energyQuad`: `energyQuad A (-e) = energyQuad A e`. -/
theorem energyQuad_neg (A : Matrix I I R) (e : I → R) :
    energyQuad A (-e) = energyQuad A e := by
  simp [mulVec_neg]

end Ring

section PosDefBridge

variable {I : Type*} [Fintype I]

/-- For a positive-definite matrix `A` over an ordered ring with trivial star (in particular `ℝ`),
the `A`-energy quadratic form `energyQuad A e` is nonnegative for every vector `e`. -/
theorem PosDef.energyQuad_nonneg {R : Type*} [CommRing R] [PartialOrder R] [StarRing R]
    [TrivialStar R] {A : Matrix I I R} (hA : A.PosDef) (e : I → R) :
    0 ≤ energyQuad A e := by
  simpa only [energyQuad_apply, star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg e

/-- For a positive-definite matrix `A` over an ordered ring with trivial star (in particular `ℝ`),
the `A`-energy quadratic form `energyQuad A e` is strictly positive for every nonzero vector `e`. -/
theorem PosDef.energyQuad_pos {R : Type*} [CommRing R] [PartialOrder R] [StarRing R]
    [TrivialStar R] {A : Matrix I I R} (hA : A.PosDef) {e : I → R} (he : e ≠ 0) :
    0 < energyQuad A e := by
  simpa only [energyQuad_apply, star_trivial] using hA.dotProduct_mulVec_pos he

/-- For a positive-definite matrix `A` over an ordered ring with trivial star (in particular `ℝ`),
`energyQuad A e = 0` if and only if `e = 0`. -/
theorem PosDef.energyQuad_eq_zero_iff {R : Type*} [CommRing R] [PartialOrder R] [StarRing R]
    [TrivialStar R] {A : Matrix I I R} (hA : A.PosDef) (e : I → R) :
    energyQuad A e = 0 ↔ e = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, energyQuad_zero]⟩
  by_contra hne
  exact (ne_of_gt (hA.energyQuad_pos hne)) h0

/-- **Galerkin coarse-grid `A`-energy contraction in `energyQuad` form**: for a positive-definite
matrix `A` and injective prolongation `P` over an ordered field with trivial star (in particular
`ℝ`), the Galerkin coarse-grid error propagator `amgErrorPropagation Pᵀ A P` does not increase
`energyQuad A`, bridging directly to `Matrix.amgErrorPropagation_energy_le`. -/
theorem PosDef.energyQuad_amgErrorPropagation_le {J K : Type*} [DecidableEq I] [Fintype J]
    [DecidableEq J] [Field K] [PartialOrder K] [StarRing K] [TrivialStar K]
    [IsOrderedAddMonoid K] {A : Matrix I I K} (hA : A.PosDef) {P : Matrix I J K}
    (hP : Function.Injective P.mulVec) (e : I → K) :
    energyQuad A (amgErrorPropagation Pᵀ A P *ᵥ e) ≤ energyQuad A e := by
  have hle := amgErrorPropagation_energy_le hA hP e
  rwa [conjTranspose_eq_transpose_of_trivial, star_trivial, star_trivial] at hle

end PosDefBridge

end EnergyQuad

section SelfAdjointness

variable {I J R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

/-- **`A`-adjointness of forward and backward splitting smoothers**: for any symmetric matrix `A`
and any preconditioner/splitting matrix `M` (in particular any nonsingular `M` such as an ILU or
Gauss–Seidel triangular factor), the forward and backward error smoothers `1 - M⁻¹ * A` and
`1 - (Mᵀ)⁻¹ * A` form an `A`-adjoint pair: `A * (1 - (Mᵀ)⁻¹ * A) = (1 - M⁻¹ * A)ᵀ * A`. -/
theorem mul_one_sub_inv_transpose_mul {A : Matrix I I R} (hA : A.IsSymm) (M : Matrix I I R) :
    A * (1 - (Mᵀ)⁻¹ * A) = (1 - M⁻¹ * A)ᵀ * A := by
  rw [Matrix.mul_sub, Matrix.mul_one, transpose_sub, transpose_one, transpose_mul,
    transpose_nonsing_inv, hA.eq, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]

/-- **`A`-self-adjointness of the Galerkin coarse-grid error propagator**: for any symmetric matrix
`A` and prolongation matrix `P`,
`A * amgErrorPropagation Pᵀ A P = (amgErrorPropagation Pᵀ A P)ᵀ * A`. -/
theorem mul_amgErrorPropagation_eq_transpose_mul [Fintype J] [DecidableEq J] {A : Matrix I I R}
    (hA : A.IsSymm) (P : Matrix I J R) :
    A * amgErrorPropagation Pᵀ A P = (amgErrorPropagation Pᵀ A P)ᵀ * A := by
  have hAc_symm : (amgCoarseMatrix Pᵀ A P)ᵀ = amgCoarseMatrix Pᵀ A P := by
    rw [amgCoarseMatrix_def, transpose_mul, transpose_mul, transpose_transpose, hA.eq,
      Matrix.mul_assoc]
  rw [amgErrorPropagation_def, amgCoarseCorrection_def, Matrix.mul_sub, Matrix.mul_one,
    transpose_sub, transpose_one, transpose_mul, transpose_mul, transpose_mul,
    transpose_transpose, transpose_nonsing_inv, hAc_symm, hA.eq, Matrix.sub_mul, Matrix.one_mul]
  simp only [Matrix.mul_assoc]

private theorem mul_pow_eq_transpose_pow_mul {A S_pre S_post : Matrix I I R}
    (hS : A * S_post = S_preᵀ * A) (ν : ℕ) :
    A * S_post ^ ν = (S_pre ^ ν)ᵀ * A := by
  induction ν with
  | zero => simp
  | succ k ih =>
    calc A * S_post ^ (k + 1)
      _ = A * (S_post * S_post ^ k) := by rw [pow_succ']
      _ = (A * S_post) * S_post ^ k := by rw [Matrix.mul_assoc]
      _ = S_preᵀ * (A * S_post ^ k) := by rw [hS, Matrix.mul_assoc]
      _ = S_preᵀ * ((S_pre ^ k)ᵀ * A) := by rw [ih]
      _ = (S_pre ^ k * S_pre)ᵀ * A := by rw [transpose_mul, Matrix.mul_assoc]
      _ = (S_pre ^ (k + 1))ᵀ * A := by rw [pow_succ]

/-- **`A`-self-adjointness of the symmetrized `ν`-step smoothed two-grid error propagator**: if `A`
is symmetric and the pre- and post-smoothers satisfy the `A`-adjoint relation
`A * S_post = S_preᵀ * A`, then
`A * twoGridErrorMatrix A P S_pre S_post ν = (twoGridErrorMatrix A P S_pre S_post ν)ᵀ * A`. -/
theorem mul_twoGridErrorMatrix_eq_transpose_mul [Fintype J] [DecidableEq J] {A : Matrix I I R}
    (hA : A.IsSymm) (P : Matrix I J R) {S_pre S_post : Matrix I I R}
    (hS : A * S_post = S_preᵀ * A) (ν : ℕ) :
    A * twoGridErrorMatrix A P S_pre S_post ν =
      (twoGridErrorMatrix A P S_pre S_post ν)ᵀ * A := by
  have hS_rev : A * S_pre = S_postᵀ * A := by
    have h := congrArg transpose hS
    rw [transpose_mul, transpose_mul, transpose_transpose, hA.eq] at h
    exact h.symm
  have hpost : A * S_post ^ ν = (S_pre ^ ν)ᵀ * A := mul_pow_eq_transpose_pow_mul hS ν
  have hpre : A * S_pre ^ ν = (S_post ^ ν)ᵀ * A := mul_pow_eq_transpose_pow_mul hS_rev ν
  have hE : A * amgErrorPropagation Pᵀ A P = (amgErrorPropagation Pᵀ A P)ᵀ * A :=
    mul_amgErrorPropagation_eq_transpose_mul hA P
  rw [twoGridErrorMatrix_def, transpose_mul, transpose_mul]
  calc A * (S_post ^ ν * amgErrorPropagation Pᵀ A P * S_pre ^ ν)
    _ = (A * S_post ^ ν) * amgErrorPropagation Pᵀ A P * S_pre ^ ν := by simp only [Matrix.mul_assoc]
    _ = (S_pre ^ ν)ᵀ * (A * amgErrorPropagation Pᵀ A P) * S_pre ^ ν := by
          rw [hpost]; simp only [Matrix.mul_assoc]
    _ = (S_pre ^ ν)ᵀ * (amgErrorPropagation Pᵀ A P)ᵀ * (A * S_pre ^ ν) := by
          rw [hE]; simp only [Matrix.mul_assoc]
    _ = (S_pre ^ ν)ᵀ * ((amgErrorPropagation Pᵀ A P)ᵀ * (S_post ^ ν)ᵀ) * A := by
          rw [hpre]; simp only [Matrix.mul_assoc]

/-- Symmetry of the `A`-weighted two-grid error operator `A * twoGridErrorMatrix A P S_pre S_post ν`
when `A` is symmetric and `A * S_post = S_preᵀ * A`. -/
theorem isSymm_mul_twoGridErrorMatrix [Fintype J] [DecidableEq J] {A : Matrix I I R}
    (hA : A.IsSymm) (P : Matrix I J R) {S_pre S_post : Matrix I I R}
    (hS : A * S_post = S_preᵀ * A) (ν : ℕ) :
    (A * twoGridErrorMatrix A P S_pre S_post ν).IsSymm := by
  rw [IsSymm, transpose_mul, hA.eq]
  exact (mul_twoGridErrorMatrix_eq_transpose_mul hA P hS ν).symm

/-- Bilinear `A`-inner-product self-adjointness of `twoGridErrorMatrix A P S_pre S_post ν`:
`x ⬝ᵥ (A *ᵥ (E_TG y)) = (E_TG x) ⬝ᵥ (A *ᵥ y)` when `A` is symmetric and
`A * S_post = S_preᵀ * A`. -/
theorem dotProduct_mulVec_twoGridErrorMatrix_comm [Fintype J] [DecidableEq J] {A : Matrix I I R}
    (hA : A.IsSymm) (P : Matrix I J R) {S_pre S_post : Matrix I I R}
    (hS : A * S_post = S_preᵀ * A) (ν : ℕ) (x y : I → R) :
    dotProduct x (A *ᵥ (twoGridErrorMatrix A P S_pre S_post ν *ᵥ y)) =
      dotProduct (twoGridErrorMatrix A P S_pre S_post ν *ᵥ x) (A *ᵥ y) := by
  rw [mulVec_mulVec, mul_twoGridErrorMatrix_eq_transpose_mul hA P hS ν, ← mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose]

end SelfAdjointness

section EnergyContraction

variable {I J : Type*} [Fintype I] [DecidableEq I]

/-- **Iterated `A`-energy contraction**: if `S` contracts the `A`-energy quadratic form by a
nonnegative factor `ρ` (`energyQuad A (S *ᵥ x) ≤ ρ * energyQuad A x` for all `x`), then `S ^ k`
contracts `energyQuad A` by `ρ ^ k`. -/
theorem energyQuad_pow_mulVec_le {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {A S : Matrix I I R} {ρ : R} (hρ : 0 ≤ ρ)
    (hS : ∀ x : I → R, energyQuad A (S *ᵥ x) ≤ ρ * energyQuad A x) (k : ℕ) (e : I → R) :
    energyQuad A ((S ^ k) *ᵥ e) ≤ ρ ^ k * energyQuad A e := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← mulVec_mulVec]
    calc energyQuad A (S *ᵥ ((S ^ m) *ᵥ e))
      _ ≤ ρ * energyQuad A ((S ^ m) *ᵥ e) := hS _
      _ ≤ ρ * (ρ ^ m * energyQuad A e) := mul_le_mul_of_nonneg_left ih hρ
      _ = ρ ^ (m + 1) * energyQuad A e := by rw [← mul_assoc, ← pow_succ']

/-- **`A`-energy contraction of the `ν`-step smoothed two-grid error propagator**: if `A` is
positive definite, `P.mulVec` is injective, and the pre- and post-smoothers contract `energyQuad A`
by nonnegative factors `ρ_pre` and `ρ_post`, then
`energyQuad A (twoGridErrorMatrix A P S_pre S_post ν *ᵥ e) ≤ (ρ_post * ρ_pre) ^ ν * energyQuad A e`.
-/
theorem energyQuad_twoGridErrorMatrix_le [Fintype J] [DecidableEq J] {K : Type*} [Field K]
    [PartialOrder K] [IsOrderedRing K] [StarRing K] [TrivialStar K]
    {A : Matrix I I K} (hA : A.PosDef) {P : Matrix I J K} (hP : Function.Injective P.mulVec)
    {S_pre S_post : Matrix I I K} {ρ_pre ρ_post : K} (hρ_pre : 0 ≤ ρ_pre) (hρ_post : 0 ≤ ρ_post)
    (hPre : ∀ x : I → K, energyQuad A (S_pre *ᵥ x) ≤ ρ_pre * energyQuad A x)
    (hPost : ∀ x : I → K, energyQuad A (S_post *ᵥ x) ≤ ρ_post * energyQuad A x)
    (ν : ℕ) (e : I → K) :
    energyQuad A (twoGridErrorMatrix A P S_pre S_post ν *ᵥ e) ≤
      (ρ_post * ρ_pre) ^ ν * energyQuad A e := by
  rw [twoGridErrorMatrix_def, ← mulVec_mulVec, ← mulVec_mulVec]
  calc energyQuad A (S_post ^ ν *ᵥ (amgErrorPropagation Pᵀ A P *ᵥ (S_pre ^ ν *ᵥ e)))
    _ ≤ ρ_post ^ ν * energyQuad A (amgErrorPropagation Pᵀ A P *ᵥ (S_pre ^ ν *ᵥ e)) :=
          energyQuad_pow_mulVec_le hρ_post hPost ν _
    _ ≤ ρ_post ^ ν * energyQuad A (S_pre ^ ν *ᵥ e) :=
          mul_le_mul_of_nonneg_left (hA.energyQuad_amgErrorPropagation_le hP _)
            (pow_nonneg hρ_post ν)
    _ ≤ ρ_post ^ ν * (ρ_pre ^ ν * energyQuad A e) :=
          mul_le_mul_of_nonneg_left (energyQuad_pow_mulVec_le hρ_pre hPre ν e)
            (pow_nonneg hρ_post ν)
    _ = (ρ_post * ρ_pre) ^ ν * energyQuad A e := by rw [← mul_assoc, ← mul_pow]

/-- **Logarithmic iteration bound for geometric decay**: for any contraction factor `r ∈ (0, 1)`
and target tolerance `tol > 0`, every natural number `m ≥ Real.log tol / Real.log r` satisfies
`r ^ m ≤ tol`. -/
theorem pow_le_of_log_div_log_le {r tol : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (htol : 0 < tol)
    {m : ℕ} (hm : Real.log tol / Real.log r ≤ (m : ℝ)) :
    r ^ m ≤ tol := by
  have hlogr : Real.log r < 0 := Real.log_neg hr0 hr1
  have hmul : (m : ℝ) * Real.log r ≤ Real.log tol := by
    have := (div_le_iff_of_neg hlogr).mp hm
    linarith
  have hlog_pow : Real.log (r ^ m) ≤ Real.log tol := by
    rw [Real.log_pow]
    exact hmul
  have hexp := Real.exp_le_exp.mpr hlog_pow
  rwa [Real.exp_log (pow_pos hr0 m), Real.exp_log htol] at hexp

/-- **Ceiling-logarithm iteration bound**: for `r ∈ (0, 1)` and `tol > 0`, every
`m ≥ ⌈Real.log tol / Real.log r⌉₊` satisfies `r ^ m ≤ tol`. -/
theorem pow_le_of_ceil_log_le {r tol : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (htol : 0 < tol)
    {m : ℕ} (hm : Nat.ceil (Real.log tol / Real.log r) ≤ m) :
    r ^ m ≤ tol :=
  pow_le_of_log_div_log_le hr0 hr1 htol ((Nat.le_ceil _).trans (Nat.cast_le.mpr hm))

/-- **Mesh-independent logarithmic cycle count for `A`-energy reduction**: if `A` is positive
definite and an error propagator `T` contracts `energyQuad A` by `r ∈ (0, 1)`, then for any
`tol > 0`, `m ≥ ⌈Real.log tol / Real.log r⌉₊` cycles reduce `energyQuad A` by at least `tol`,
uniformly in the initial error `e` and independent of the problem dimension `|I|`. -/
theorem energyQuad_pow_le_tol {A T : Matrix I I ℝ} (hA : A.PosDef) {r tol : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (htol : 0 < tol)
    (hT : ∀ x : I → ℝ, energyQuad A (T *ᵥ x) ≤ r * energyQuad A x)
    {m : ℕ} (hm : Nat.ceil (Real.log tol / Real.log r) ≤ m) (e : I → ℝ) :
    energyQuad A ((T ^ m) *ᵥ e) ≤ tol * energyQuad A e := by
  calc energyQuad A ((T ^ m) *ᵥ e)
    _ ≤ r ^ m * energyQuad A e := energyQuad_pow_mulVec_le (le_of_lt hr0) hT m e
    _ ≤ tol * energyQuad A e :=
          mul_le_mul_of_nonneg_right (pow_le_of_ceil_log_le hr0 hr1 htol hm)
            (hA.energyQuad_nonneg e)

/-- Reciprocal-logarithm form of `Matrix.energyQuad_pow_le_tol` using
`⌈Real.log (1 / tol) / Real.log (1 / r)⌉₊`. -/
theorem energyQuad_pow_le_tol_inv {A T : Matrix I I ℝ} (hA : A.PosDef) {r tol : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (htol : 0 < tol)
    (hT : ∀ x : I → ℝ, energyQuad A (T *ᵥ x) ≤ r * energyQuad A x)
    {m : ℕ} (hm : Nat.ceil (Real.log (1 / tol) / Real.log (1 / r)) ≤ m) (e : I → ℝ) :
    energyQuad A ((T ^ m) *ᵥ e) ≤ tol * energyQuad A e := by
  have heq : Real.log (1 / tol) / Real.log (1 / r) = Real.log tol / Real.log r := by
    rw [one_div, one_div, Real.log_inv, Real.log_inv, neg_div_neg_eq]
  rw [heq] at hm
  exact energyQuad_pow_le_tol hA hr0 hr1 htol hT hm e

/-- **Logarithmic cycle count for iterated `ν`-step smoothed two-grid cycles**: under
positive-definite `A`, injective `P`, and smoother contraction factors `ρ_pre, ρ_post > 0` with
`ρ_post * ρ_pre < 1` and `ν ≥ 1`, `m ≥ ⌈Real.log tol / Real.log ((ρ_post * ρ_pre) ^ ν)⌉₊` two-grid
cycles guarantee
`energyQuad A ((twoGridErrorMatrix A P S_pre S_post ν ^ m) *ᵥ e) ≤ tol * energyQuad A e`. -/
theorem energyQuad_twoGridErrorMatrix_pow_le_tol [Fintype J] [DecidableEq J]
    {A : Matrix I I ℝ} (hA : A.PosDef) {P : Matrix I J ℝ} (hP : Function.Injective P.mulVec)
    {S_pre S_post : Matrix I I ℝ} {ρ_pre ρ_post tol : ℝ}
    (hρ_pre : 0 < ρ_pre) (hρ_post : 0 < ρ_post) (hprod : ρ_post * ρ_pre < 1) (htol : 0 < tol)
    (hPre : ∀ x : I → ℝ, energyQuad A (S_pre *ᵥ x) ≤ ρ_pre * energyQuad A x)
    (hPost : ∀ x : I → ℝ, energyQuad A (S_post *ᵥ x) ≤ ρ_post * energyQuad A x)
    {ν m : ℕ} (hν : 0 < ν)
    (hm : Nat.ceil (Real.log tol / Real.log ((ρ_post * ρ_pre) ^ ν)) ≤ m) (e : I → ℝ) :
    energyQuad A ((twoGridErrorMatrix A P S_pre S_post ν ^ m) *ᵥ e) ≤ tol * energyQuad A e := by
  have hr0 : 0 < (ρ_post * ρ_pre) ^ ν := pow_pos (mul_pos hρ_post hρ_pre) ν
  have hr1 : (ρ_post * ρ_pre) ^ ν < 1 :=
    pow_lt_one₀ (le_of_lt (mul_pos hρ_post hρ_pre)) hprod (Nat.ne_of_gt hν)
  exact energyQuad_pow_le_tol hA hr0 hr1 htol
    (energyQuad_twoGridErrorMatrix_le hA hP (le_of_lt hρ_pre) (le_of_lt hρ_post) hPre hPost ν)
    hm e

end EnergyContraction

/-! ### 2. Geometric coarsening sequences and linear `O(n₀)` V-cycle work complexity -/

section GeometricCoarsening

/-- A multilevel degree-of-freedom sequence `n : ℕ → ℕ` of depth `L` satisfies **geometric
coarsening** with coarsening factor `C_m > 1` if `C_m * n (k + 1) < n k` at every level `k < L`. -/
def IsGeometricCoarsening (C_m : ℝ) (L : ℕ) (n : ℕ → ℕ) : Prop :=
  1 < C_m ∧ ∀ k < L, C_m * (n (k + 1) : ℝ) < (n k : ℝ)

/-- Definitional expansion of `Matrix.IsGeometricCoarsening`. -/
theorem isGeometricCoarsening_def (C_m : ℝ) (L : ℕ) (n : ℕ → ℕ) :
    IsGeometricCoarsening C_m L n = (1 < C_m ∧ ∀ k < L, C_m * (n (k + 1) : ℝ) < (n k : ℝ)) := rfl

@[simp, grind =]
theorem isGeometricCoarsening_iff (C_m : ℝ) (L : ℕ) (n : ℕ → ℕ) :
    IsGeometricCoarsening C_m L n ↔ 1 < C_m ∧ ∀ k < L, C_m * (n (k + 1) : ℝ) < (n k : ℝ) :=
  Iff.rfl

/-- Total arithmetic work of one V-cycle across `L` fine/intermediate smoothing levels (cost
`w_smooth` per degree of freedom) plus one coarsest-grid solve at level `L` (cost `w_coarse` per
degree of freedom). -/
def vCycleWork (L : ℕ) (n : ℕ → ℕ) (w_smooth w_coarse : ℝ) : ℝ :=
  (∑ k ∈ Finset.range L, w_smooth * (n k : ℝ)) + w_coarse * (n L : ℝ)

/-- Definitional expansion of `Matrix.vCycleWork`. -/
theorem vCycleWork_def (L : ℕ) (n : ℕ → ℕ) (w_smooth w_coarse : ℝ) :
    vCycleWork L n w_smooth w_coarse =
      (∑ k ∈ Finset.range L, w_smooth * (n k : ℝ)) + w_coarse * (n L : ℝ) := rfl

@[simp, grind =]
theorem vCycleWork_zero (n : ℕ → ℕ) (w_smooth w_coarse : ℝ) :
    vCycleWork 0 n w_smooth w_coarse = w_coarse * (n 0 : ℝ) := by
  simp [vCycleWork_def]

@[simp, grind =]
theorem vCycleWork_zero_weights (L : ℕ) (n : ℕ → ℕ) :
    vCycleWork L n 0 0 = 0 := by
  simp [vCycleWork_def]

/-- When smoothing and coarsest-solve per-DOF costs coincide, `vCycleWork` factors as `w` times the
total number of degrees of freedom across all `L + 1` levels. -/
theorem vCycleWork_eq_mul_sum (L : ℕ) (n : ℕ → ℕ) (w : ℝ) :
    vCycleWork L n w w = w * ∑ k ∈ Finset.range (L + 1), (n k : ℝ) := by
  rw [vCycleWork_def, Finset.sum_range_succ, mul_add, Finset.mul_sum]

/-- Nonnegativity of `vCycleWork` under nonnegative per-DOF costs `w_smooth` and `w_coarse`. -/
theorem vCycleWork_nonneg (L : ℕ) (n : ℕ → ℕ) {w_smooth w_coarse : ℝ}
    (hw_s : 0 ≤ w_smooth) (hw_c : 0 ≤ w_coarse) :
    0 ≤ vCycleWork L n w_smooth w_coarse := by
  rw [vCycleWork_def]
  exact add_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg hw_s (Nat.cast_nonneg _))
    (mul_nonneg hw_c (Nat.cast_nonneg _))

/-- Bounding `vCycleWork` by the larger per-DOF cost times the total DOF sum across levels
`0..L`. -/
theorem vCycleWork_le_max_mul_sum (L : ℕ) (n : ℕ → ℕ) (w_smooth w_coarse : ℝ) :
    vCycleWork L n w_smooth w_coarse ≤
      max w_smooth w_coarse * ∑ k ∈ Finset.range (L + 1), (n k : ℝ) := by
  rw [vCycleWork_def, Finset.sum_range_succ, mul_add, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) ?_
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)

namespace IsGeometricCoarsening

variable {C_m : ℝ} {L : ℕ} {n : ℕ → ℕ}

/-- The coarsening factor satisfies `1 < C_m`. -/
theorem one_lt (h : IsGeometricCoarsening C_m L n) : 1 < C_m := h.1

/-- The coarsening factor is strictly positive. -/
theorem pos (h : IsGeometricCoarsening C_m L n) : 0 < C_m := lt_trans zero_lt_one h.1

/-- Truncating a geometric coarsening hierarchy to any smaller depth `L' ≤ L` preserves geometric
coarsening. -/
theorem mono {L' : ℕ} (h : IsGeometricCoarsening C_m L n) (hL' : L' ≤ L) :
    IsGeometricCoarsening C_m L' n :=
  ⟨h.1, fun k hk ↦ h.2 k (lt_of_lt_of_le hk hL')⟩

/-- Every fine/intermediate level `k < L` has strictly positive degree-of-freedom count. -/
theorem pos_of_lt (h : IsGeometricCoarsening C_m L n) {k : ℕ} (hk : k < L) : 0 < n k := by
  have hlt : (0 : ℝ) < (n k : ℝ) :=
    lt_of_le_of_lt (mul_nonneg (le_of_lt h.pos) (Nat.cast_nonneg _)) (h.2 k hk)
  exact Nat.cast_pos.mp hlt

/-- **Exponential level decay**: under geometric coarsening with factor `C_m > 1`, every level
`k ≤ L` satisfies `(n k : ℝ) ≤ (n 0 : ℝ) / C_m ^ k`. -/
theorem level_le (h : IsGeometricCoarsening C_m L n) {k : ℕ} (hk : k ≤ L) :
    (n k : ℝ) ≤ (n 0 : ℝ) / C_m ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hmL : m < L := Nat.lt_of_succ_le hk
    have hstep : C_m * (n (m + 1) : ℝ) < (n m : ℝ) := h.2 m hmL
    have ihm : (n m : ℝ) ≤ (n 0 : ℝ) / C_m ^ m := ih (le_of_lt hmL)
    have hlt : C_m * (n (m + 1) : ℝ) < (n 0 : ℝ) / C_m ^ m := lt_of_lt_of_le hstep ihm
    have hdiv : (n (m + 1) : ℝ) < ((n 0 : ℝ) / C_m ^ m) / C_m :=
      (lt_div_iff₀' h.pos).mpr hlt
    rw [div_div, ← pow_succ] at hdiv
    exact le_of_lt hdiv

/-- Strict exponential level decay for all coarse levels `0 < k ≤ L`. -/
theorem level_lt (h : IsGeometricCoarsening C_m L n) {k : ℕ} (hk0 : 0 < k) (hk : k ≤ L) :
    (n k : ℝ) < (n 0 : ℝ) / C_m ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk0)
  have hmL : m < L := Nat.lt_of_succ_le hk
  have hlt : C_m * (n (m + 1) : ℝ) < (n 0 : ℝ) / C_m ^ m :=
    lt_of_lt_of_le (h.2 m hmL) (h.level_le (le_of_lt hmL))
  have hdiv : (n (m + 1) : ℝ) < ((n 0 : ℝ) / C_m ^ m) / C_m :=
    (lt_div_iff₀' h.pos).mpr hlt
  rwa [div_div, ← pow_succ] at hdiv

private theorem geom_sum_inv_lt (hCm : 1 < C_m) (L : ℕ) :
    ∑ k ∈ Finset.range (L + 1), (C_m⁻¹) ^ k < C_m / (C_m - 1) := by
  have hpos : 0 < C_m := lt_trans zero_lt_one hCm
  have hne : C_m⁻¹ ≠ 1 := ne_of_lt (inv_lt_one_of_one_lt₀ hCm)
  have hsub_pos : 0 < 1 - C_m⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hCm)
  have hpow_pos : 0 < (C_m⁻¹) ^ (L + 1) := pow_pos (inv_pos.mpr hpos) (L + 1)
  rw [geom_sum_eq hne]
  have hfrac : ((C_m⁻¹) ^ (L + 1) - 1) / (C_m⁻¹ - 1) = (1 - (C_m⁻¹) ^ (L + 1)) / (1 - C_m⁻¹) := by
    rw [← neg_div_neg_eq]; ring_nf
  rw [hfrac]
  have hlt : (1 - (C_m⁻¹) ^ (L + 1)) / (1 - C_m⁻¹) < 1 / (1 - C_m⁻¹) :=
    div_lt_div_of_pos_right (by linarith) hsub_pos
  have heq : 1 / (1 - C_m⁻¹) = C_m / (C_m - 1) := by
    have hCm0 : C_m ≠ 0 := ne_of_gt hpos
    have hCm1 : C_m - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hCm)
    field_simp [hCm0, hCm1]
  rwa [heq] at hlt

/-- **Strict geometric total-DOF bound**: when `0 < n 0`, the total number of degrees of freedom
across all `L + 1` levels is strictly bounded by `(C_m / (C_m - 1)) * n 0`. -/
theorem sum_lt_geom (h : IsGeometricCoarsening C_m L n) (hn0 : 0 < n 0) :
    ∑ k ∈ Finset.range (L + 1), (n k : ℝ) < (C_m / (C_m - 1)) * (n 0 : ℝ) := by
  have hsum_le : ∑ k ∈ Finset.range (L + 1), (n k : ℝ) ≤
      (n 0 : ℝ) * ∑ k ∈ Finset.range (L + 1), (C_m⁻¹) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkL : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simpa only [div_eq_mul_inv, inv_pow] using h.level_le hkL
  have hlt : (n 0 : ℝ) * ∑ k ∈ Finset.range (L + 1), (C_m⁻¹) ^ k <
      (n 0 : ℝ) * (C_m / (C_m - 1)) :=
    mul_lt_mul_of_pos_left (geom_sum_inv_lt h.1 L) (Nat.cast_pos.mpr hn0)
  linarith

/-- **Geometric total-DOF bound**: the total number of degrees of freedom across all `L + 1` levels
satisfies `∑ k < L + 1, n k ≤ (C_m / (C_m - 1)) * n 0`. -/
theorem sum_le_geom (h : IsGeometricCoarsening C_m L n) :
    ∑ k ∈ Finset.range (L + 1), (n k : ℝ) ≤ (C_m / (C_m - 1)) * (n 0 : ℝ) := by
  rcases Nat.eq_zero_or_pos (n 0) with hn0 | hn0
  · have hzero : ∀ k ≤ L, (n k : ℝ) = 0 := fun k hk ↦ by
      have hle := h.level_le hk
      rw [hn0, Nat.cast_zero, zero_div] at hle
      exact le_antisymm hle (Nat.cast_nonneg _)
    have hsum0 : ∑ k ∈ Finset.range (L + 1), (n k : ℝ) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ hzero k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rw [hsum0, hn0, Nat.cast_zero, mul_zero]
  · exact le_of_lt (h.sum_lt_geom hn0)

/-- **Factor-of-2 total-DOF bound**: whenever the coarsening factor satisfies `2 ≤ C_m`, the total
number of degrees of freedom across all `L + 1` levels is at most `2 * n 0`. -/
theorem sum_le_two_mul (h : IsGeometricCoarsening C_m L n) (hC2 : 2 ≤ C_m) :
    ∑ k ∈ Finset.range (L + 1), (n k : ℝ) ≤ 2 * (n 0 : ℝ) := by
  have hratio : C_m / (C_m - 1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith : 0 < C_m - 1)]
    linarith
  exact (h.sum_le_geom).trans (mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _))

/-- **Linear `O(n₀)` V-cycle work complexity**: under geometric coarsening with factor `C_m > 1`
and nonnegative per-DOF cost bound `0 ≤ max w_smooth w_coarse`, one V-cycle performs at most
`(C_m / (C_m - 1)) * max w_smooth w_coarse * n 0` operations. -/
theorem vCycleWork_le (h : IsGeometricCoarsening C_m L n) {w_smooth w_coarse : ℝ}
    (hw : 0 ≤ max w_smooth w_coarse) :
    vCycleWork L n w_smooth w_coarse ≤
      (C_m / (C_m - 1)) * max w_smooth w_coarse * (n 0 : ℝ) := by
  calc vCycleWork L n w_smooth w_coarse
    _ ≤ max w_smooth w_coarse * ∑ k ∈ Finset.range (L + 1), (n k : ℝ) :=
          vCycleWork_le_max_mul_sum L n w_smooth w_coarse
    _ ≤ max w_smooth w_coarse * ((C_m / (C_m - 1)) * (n 0 : ℝ)) :=
          mul_le_mul_of_nonneg_left h.sum_le_geom hw
    _ = (C_m / (C_m - 1)) * max w_smooth w_coarse * (n 0 : ℝ) := by ring

/-- **Factor-of-2 linear V-cycle work complexity**: when `2 ≤ C_m` and `0 ≤ max w_smooth w_coarse`,
one V-cycle performs at most `2 * max w_smooth w_coarse * n 0` operations. -/
theorem vCycleWork_le_two_mul (h : IsGeometricCoarsening C_m L n) (hC2 : 2 ≤ C_m)
    {w_smooth w_coarse : ℝ} (hw : 0 ≤ max w_smooth w_coarse) :
    vCycleWork L n w_smooth w_coarse ≤ 2 * max w_smooth w_coarse * (n 0 : ℝ) := by
  calc vCycleWork L n w_smooth w_coarse
    _ ≤ max w_smooth w_coarse * ∑ k ∈ Finset.range (L + 1), (n k : ℝ) :=
          vCycleWork_le_max_mul_sum L n w_smooth w_coarse
    _ ≤ max w_smooth w_coarse * (2 * (n 0 : ℝ)) :=
          mul_le_mul_of_nonneg_left (h.sum_le_two_mul hC2) hw
    _ = 2 * max w_smooth w_coarse * (n 0 : ℝ) := by ring

/-- Scaling every level's degree-of-freedom count by a positive integer `c > 0` (e.g., passing from
mesh nodes to vector-valued nodal DOFs) preserves geometric coarsening with the same factor
`C_m`. -/
theorem mul_const (h : IsGeometricCoarsening C_m L n) {c : ℕ} (hc : 0 < c) :
    IsGeometricCoarsening C_m L (fun k ↦ c * n k) := by
  refine ⟨h.1, fun k hk ↦ ?_⟩
  simp only [Nat.cast_mul]
  have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hlt := mul_lt_mul_of_pos_left (h.2 k hk) hcR
  linarith

end IsGeometricCoarsening

end GeometricCoarsening

/-! ### 3. Nodal, surface-projected, and quadrature prolongation matrices -/

section ProlongationOperators

section BasicDefs

variable {I_f I_c X R : Type*} [Semiring R]

/-- The `i`-th nodal projection coefficient `f (node i) * basis_f i (node i)` of a function `f`
against a fine-grid nodal basis `basis_f` evaluated at fine nodes `node`. -/
def nodalProjectionCoeff (node : I_f → X) (basis_f : I_f → X → R) (f : X → R) (i : I_f) : R :=
  f (node i) * basis_f i (node i)

/-- Definitional expansion of `Matrix.nodalProjectionCoeff`. -/
theorem nodalProjectionCoeff_def (node : I_f → X) (basis_f : I_f → X → R) (f : X → R) :
    nodalProjectionCoeff node basis_f f = fun i ↦ f (node i) * basis_f i (node i) := rfl

@[simp, grind =]
theorem nodalProjectionCoeff_apply (node : I_f → X) (basis_f : I_f → X → R) (f : X → R)
    (i : I_f) :
    nodalProjectionCoeff node basis_f f i = f (node i) * basis_f i (node i) := rfl

/-- Linearity of `nodalProjectionCoeff` in zero functions. -/
theorem nodalProjectionCoeff_zero (node : I_f → X) (basis_f : I_f → X → R) (i : I_f) :
    nodalProjectionCoeff node basis_f 0 i = 0 := by
  simp

/-- Additivity of `nodalProjectionCoeff` in the function argument. -/
theorem nodalProjectionCoeff_add (node : I_f → X) (basis_f : I_f → X → R) (f g : X → R)
    (i : I_f) :
    nodalProjectionCoeff node basis_f (f + g) i =
      nodalProjectionCoeff node basis_f f i + nodalProjectionCoeff node basis_f g i := by
  simp [add_mul]

/-- The **nodal prolongation matrix** `P` with entries
`P i j = basis_c j (node i) * basis_f i (node i)` mapping coarse-grid basis coefficients to
fine-grid nodal coefficients. -/
def nodalProlongationMatrix (node : I_f → X) (basis_f : I_f → X → R) (basis_c : I_c → X → R) :
    Matrix I_f I_c R :=
  Matrix.of fun i j ↦ basis_c j (node i) * basis_f i (node i)

/-- Definitional expansion of `Matrix.nodalProlongationMatrix`. -/
theorem nodalProlongationMatrix_def (node : I_f → X) (basis_f : I_f → X → R)
    (basis_c : I_c → X → R) :
    nodalProlongationMatrix node basis_f basis_c =
      Matrix.of fun i j ↦ basis_c j (node i) * basis_f i (node i) := rfl

@[simp, grind =]
theorem nodalProlongationMatrix_apply (node : I_f → X) (basis_f : I_f → X → R)
    (basis_c : I_c → X → R) (i : I_f) (j : I_c) :
    nodalProlongationMatrix node basis_f basis_c i j = basis_c j (node i) * basis_f i (node i) :=
  rfl

/-- The **surface-projected prolongation matrix** `P_proj` with entries
`P_proj i j = basis_c j (proj (node i)) * basis_f i (node i)` evaluating coarse basis functions at
projected fine-grid nodes `proj (node i)` (for non-nested curved/surface meshes). -/
def projectedProlongationMatrix (proj : X → X) (node : I_f → X) (basis_f : I_f → X → R)
    (basis_c : I_c → X → R) : Matrix I_f I_c R :=
  Matrix.of fun i j ↦ basis_c j (proj (node i)) * basis_f i (node i)

/-- Definitional expansion of `Matrix.projectedProlongationMatrix`. -/
theorem projectedProlongationMatrix_def (proj : X → X) (node : I_f → X) (basis_f : I_f → X → R)
    (basis_c : I_c → X → R) :
    projectedProlongationMatrix proj node basis_f basis_c =
      Matrix.of fun i j ↦ basis_c j (proj (node i)) * basis_f i (node i) := rfl

@[simp, grind =]
theorem projectedProlongationMatrix_apply (proj : X → X) (node : I_f → X) (basis_f : I_f → X → R)
    (basis_c : I_c → X → R) (i : I_f) (j : I_c) :
    projectedProlongationMatrix proj node basis_f basis_c i j =
      basis_c j (proj (node i)) * basis_f i (node i) := rfl

/-- The **quadrature prolongation matrix** `P_quad` with entries
`P_quad i j = ∑ q, qWt i q * basis_c j (qPt q)` assembling an `L²`-projection or Petrov–Galerkin
intergrid transfer via quadrature points `qPt` and weights `qWt`. -/
def quadratureProlongationMatrix {Q : Type*} [Fintype Q] (qPt : Q → X) (qWt : I_f → Q → R)
    (basis_c : I_c → X → R) : Matrix I_f I_c R :=
  Matrix.of fun i j ↦ ∑ q : Q, qWt i q * basis_c j (qPt q)

/-- Definitional expansion of `Matrix.quadratureProlongationMatrix`. -/
theorem quadratureProlongationMatrix_def {Q : Type*} [Fintype Q] (qPt : Q → X) (qWt : I_f → Q → R)
    (basis_c : I_c → X → R) :
    quadratureProlongationMatrix qPt qWt basis_c =
      Matrix.of fun i j ↦ ∑ q : Q, qWt i q * basis_c j (qPt q) := rfl

@[simp, grind =]
theorem quadratureProlongationMatrix_apply {Q : Type*} [Fintype Q] (qPt : Q → X)
    (qWt : I_f → Q → R) (basis_c : I_c → X → R) (i : I_f) (j : I_c) :
    quadratureProlongationMatrix qPt qWt basis_c i j =
      ∑ q : Q, qWt i q * basis_c j (qPt q) := rfl

/-- When the projection `proj` fixes every fine-grid node (`proj (node i) = node i`), the
surface-projected prolongation matrix coincides with the nodal prolongation matrix. -/
theorem projectedProlongationMatrix_eq_nodal {proj : X → X} {node : I_f → X}
    (hproj : ∀ i : I_f, proj (node i) = node i) (basis_f : I_f → X → R) (basis_c : I_c → X → R) :
    projectedProlongationMatrix proj node basis_f basis_c =
      nodalProlongationMatrix node basis_f basis_c := by
  ext i j
  simp [hproj i]

/-- With `proj = id`, `projectedProlongationMatrix` equals `nodalProlongationMatrix`. -/
theorem projectedProlongationMatrix_id (node : I_f → X) (basis_f : I_f → X → R)
    (basis_c : I_c → X → R) :
    projectedProlongationMatrix id node basis_f basis_c =
      nodalProlongationMatrix node basis_f basis_c :=
  projectedProlongationMatrix_eq_nodal (proj := id) (node := node) (fun _ ↦ rfl) basis_f basis_c

/-- **Identity prolongation for Kronecker-delta nodal bases**: when the coarse and fine spaces
coincide and `basis_f j (node i) = δ_{i j}`, the nodal prolongation matrix is the identity `1`. -/
theorem nodalProlongationMatrix_eq_one [DecidableEq I_f] {node : I_f → X}
    {basis_f : I_f → X → R} (hdelta : ∀ i j : I_f, basis_f j (node i) = if i = j then 1 else 0) :
    nodalProlongationMatrix node basis_f basis_f = 1 := by
  ext i j
  simp [hdelta, Matrix.one_apply]

/-- When a fine nodal basis is unit-normalized at its own nodes (`basis_f i (node i) = 1`), the
nodal prolongation matrix entries simplify to the coarse basis evaluations `basis_c j (node i)`. -/
theorem nodalProlongationMatrix_apply_of_diag_one {node : I_f → X} {basis_f : I_f → X → R}
    (hdiag : ∀ i : I_f, basis_f i (node i) = 1) (basis_c : I_c → X → R) (i : I_f) (j : I_c) :
    nodalProlongationMatrix node basis_f basis_c i j = basis_c j (node i) := by
  simp [hdiag i]

end BasicDefs

section CommSemiringProps

variable {I_f I_c X R : Type*} [CommSemiring R]

/-- **Action of nodal prolongation on a coarse coefficient vector**: applying
`nodalProlongationMatrix` to `c : I_c → R` yields the nodal projection coefficients of the coarse
linear combination `x ↦ ∑ j, c j * basis_c j x`. -/
theorem nodalProlongationMatrix_mulVec [Fintype I_c] (node : I_f → X) (basis_f : I_f → X → R)
    (basis_c : I_c → X → R) (c : I_c → R) (i : I_f) :
    (nodalProlongationMatrix node basis_f basis_c *ᵥ c) i =
      nodalProjectionCoeff node basis_f (fun x ↦ ∑ j : I_c, c j * basis_c j x) i := by
  simp only [mulVec, dotProduct, nodalProlongationMatrix_apply, nodalProjectionCoeff_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Action of surface-projected prolongation on a coarse coefficient vector**: applying
`projectedProlongationMatrix` to `c` yields the nodal projection coefficients of the pulled-back
coarse function `x ↦ ∑ j, c j * basis_c j (proj x)`. -/
theorem projectedProlongationMatrix_mulVec [Fintype I_c] (proj : X → X) (node : I_f → X)
    (basis_f : I_f → X → R) (basis_c : I_c → X → R) (c : I_c → R) (i : I_f) :
    (projectedProlongationMatrix proj node basis_f basis_c *ᵥ c) i =
      nodalProjectionCoeff node basis_f (fun x ↦ ∑ j : I_c, c j * basis_c j (proj x)) i := by
  simp only [mulVec, dotProduct, projectedProlongationMatrix_apply, nodalProjectionCoeff_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Action of quadrature prolongation on a coarse coefficient vector**: multiplying
`quadratureProlongationMatrix qPt qWt basis_c` by `c` evaluates the weighted quadrature sum of the
coarse function `x ↦ ∑ j, c j * basis_c j x` at the quadrature points `qPt`. -/
theorem quadratureProlongationMatrix_mulVec [Fintype I_c] {Q : Type*} [Fintype Q]
    (qPt : Q → X) (qWt : I_f → Q → R) (basis_c : I_c → X → R) (c : I_c → R) (i : I_f) :
    (quadratureProlongationMatrix qPt qWt basis_c *ᵥ c) i =
      ∑ q : Q, qWt i q * ∑ j : I_c, c j * basis_c j (qPt q) := by
  simp only [mulVec, dotProduct, quadratureProlongationMatrix_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Nodal prolongation as a one-point quadrature specialization**: taking quadrature points
`qPt = node` and Kronecker weights `qWt i q = if q = i then basis_f i (node i) else 0` recovers
`nodalProlongationMatrix node basis_f basis_c`. -/
theorem quadratureProlongationMatrix_eq_nodalProlongationMatrix [Fintype I_f] [DecidableEq I_f]
    (node : I_f → X) (basis_f : I_f → X → R) (basis_c : I_c → X → R) :
    quadratureProlongationMatrix node (fun i q ↦ if q = i then basis_f i (node i) else 0) basis_c =
      nodalProlongationMatrix node basis_f basis_c := by
  ext i j
  simp [mul_comm]

end CommSemiringProps

end ProlongationOperators

/-! ### 4. Nontrivial witnesses -/

section Witnesses

/-- **Nontrivial smoothed two-grid witness on `Fin 2` → `Fin 1`**: with `ν = 3`, `A = 1`, constant
prolongation `P = (1, 1)ᵀ`, and damped smoother `S = (1 / 2) • 1`, the symmetrized two-grid error
propagator `E_TG(3)` is `A`-self-adjoint, contracts `energyQuad A` uniformly by
`((1 / 4) * (1 / 4)) ^ 3 = 1 / 4096 ≤ (1 / 4) ^ 3 = 1 / 64`, and acts strictly as scalar
multiplication by `(1 / 4) ^ 3 = 1 / 64` on the high-frequency mode `e = (1, -1)` (yielding strict
energy contraction `energyQuad A (E_TG(3) e) < (1 / 4) ^ 3 * energyQuad A e < energyQuad A e`). -/
theorem exists_twoGridErrorMatrix_contraction_fin_two :
    ∃ (A S : Matrix (Fin 2) (Fin 2) ℝ) (P : Matrix (Fin 2) (Fin 1) ℝ),
      A.PosDef ∧ Function.Injective P.mulVec ∧
        A * twoGridErrorMatrix A P S S 3 = (twoGridErrorMatrix A P S S 3)ᵀ * A ∧
        (∀ e : Fin 2 → ℝ,
          energyQuad A (twoGridErrorMatrix A P S S 3 *ᵥ e) ≤
            (1 / 4 : ℝ) ^ 3 * energyQuad A e) ∧
        ∃ e : Fin 2 → ℝ,
          0 < energyQuad A e ∧
            twoGridErrorMatrix A P S S 3 *ᵥ e = (1 / 64 : ℝ) • e ∧
            energyQuad A (twoGridErrorMatrix A P S S 3 *ᵥ e) <
              (1 / 4 : ℝ) ^ 3 * energyQuad A e := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let P : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let S : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  have hA : A.PosDef := PosDef.of_dotProduct_mulVec_pos isHermitian_one fun x hx ↦ by
    rw [one_mulVec, dotProduct, Fin.sum_univ_two]; simp only [star_trivial]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    rcases hne with h0 | h1
    · nlinarith [mul_self_pos.mpr h0, mul_self_nonneg (x 1)]
    · nlinarith [mul_self_pos.mpr h1, mul_self_nonneg (x 0)]
  have hP : Function.Injective P.mulVec := fun u v huv ↦ by
    ext j; fin_cases j; simpa [P, mulVec, dotProduct] using congr_fun huv 0
  have hS_adj : A * S = Sᵀ * A := by
    simp [A, S]
  have hS_con : ∀ x : Fin 2 → ℝ, energyQuad A (S *ᵥ x) ≤ (1 / 4 : ℝ) * energyQuad A x := fun x ↦ by
    have hSx : S *ᵥ x = (1 / 2 : ℝ) • x := by simp [S, smul_mulVec]
    rw [hSx, energyQuad_smul]
    norm_num
  have hTG_selfAdj : A * twoGridErrorMatrix A P S S 3 = (twoGridErrorMatrix A P S S 3)ᵀ * A :=
    mul_twoGridErrorMatrix_eq_transpose_mul isSymm_one P hS_adj 3
  have hTG_bound : ∀ e : Fin 2 → ℝ,
      energyQuad A (twoGridErrorMatrix A P S S 3 *ᵥ e) ≤ (1 / 4 : ℝ) ^ 3 * energyQuad A e := by
    intro e
    have hle := energyQuad_twoGridErrorMatrix_le hA hP (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (0 : ℝ) ≤ 1 / 4) hS_con hS_con 3 e
    have hfac : ((1 / 4 : ℝ) * (1 / 4)) ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := by norm_num
    exact hle.trans (mul_le_mul_of_nonneg_right hfac (hA.energyQuad_nonneg e))
  have hPTe : Pᵀ *ᵥ (![1, -1] : Fin 2 → ℝ) = 0 := by
    ext j; fin_cases j; simp [P, mulVec, dotProduct, Fin.sum_univ_two]
  have hEe : amgErrorPropagation Pᵀ A P *ᵥ (![1, -1] : Fin 2 → ℝ) = ![1, -1] := by
    rw [amgErrorPropagation_def, amgCoarseCorrection_def, sub_mulVec, one_mulVec]
    have h0 : (P * (amgCoarseMatrix Pᵀ A P)⁻¹ * Pᵀ * A) *ᵥ (![1, -1] : Fin 2 → ℝ) = 0 := by
      simp only [A, Matrix.mul_one, ← mulVec_mulVec, hPTe, mulVec_zero]
    rw [h0, sub_zero]
  have hS3 : S ^ 3 = (1 / 8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp only [S, smul_pow, one_pow]
    norm_num
  have hTGe : twoGridErrorMatrix A P S S 3 *ᵥ (![1, -1] : Fin 2 → ℝ) = (1 / 64 : ℝ) • ![1, -1] := by
    simp only [twoGridErrorMatrix_def, hS3, ← mulVec_mulVec, smul_mulVec, one_mulVec, mulVec_smul,
      hEe, smul_smul]
    norm_num
  have he_pos : (0 : ℝ) < energyQuad A ![1, -1] := by
    simp [A, energyQuad_apply, dotProduct, Fin.sum_univ_two]
  refine ⟨A, S, P, hA, hP, hTG_selfAdj, hTG_bound, ![1, -1], he_pos, hTGe, ?_⟩
  rw [hTGe, energyQuad_smul]
  nlinarith

/-- **Non-vacuity and sharpness witnesses for `Matrix.IsGeometricCoarsening`**:
1. The 4-level geometric sequence `n k = 4 ^ (3 - k)` (`64, 16, 4, 1`) satisfies
   `IsGeometricCoarsening 2 3 n` with `vCycleWork 3 n 1 1 = 85 ≤ 2 * 64`.
2. The constant positive sequence `k ↦ 4` fails `IsGeometricCoarsening 2 1`.
3. Even the geometric sequence `n k = 4 ^ (3 - k)` fails `IsGeometricCoarsening 1 3` because
   `C_m = 1` violates `1 < C_m`. -/
theorem exists_isGeometricCoarsening_and_not :
    (∃ (C_m : ℝ) (L : ℕ) (n : ℕ → ℕ),
      0 < n 0 ∧ IsGeometricCoarsening C_m L n ∧
        vCycleWork L n 1 1 ≤ 2 * (n 0 : ℝ)) ∧
    (∃ (C_m : ℝ) (L : ℕ) (n : ℕ → ℕ),
      1 < C_m ∧ 0 < L ∧ ¬ IsGeometricCoarsening C_m L n) ∧
    (∃ (C_m : ℝ) (L : ℕ) (n : ℕ → ℕ),
      (∀ k < L, C_m * (n (k + 1) : ℝ) < (n k : ℝ)) ∧ ¬ IsGeometricCoarsening C_m L n) := by
  let n : ℕ → ℕ := fun k ↦ 4 ^ (3 - k)
  have hpos : IsGeometricCoarsening 2 3 n := by
    refine ⟨by norm_num, fun k hk ↦ ?_⟩
    interval_cases k <;> norm_num [n]
  refine ⟨⟨2, 3, n, by norm_num [n], hpos, ?_⟩, ⟨2, 1, fun _ ↦ 4, by norm_num, by omega, ?_⟩,
    ⟨1, 3, n, fun k hk ↦ ?_, ?_⟩⟩
  · simpa only [max_self, mul_one] using
      hpos.vCycleWork_le_two_mul le_rfl (w_smooth := 1) (w_coarse := 1) (by norm_num)
  · intro h
    have h0 := h.2 0 (by omega)
    norm_num at h0
  · interval_cases k <;> norm_num [n]
  · intro h
    linarith [h.1]

end Witnesses

end Matrix
