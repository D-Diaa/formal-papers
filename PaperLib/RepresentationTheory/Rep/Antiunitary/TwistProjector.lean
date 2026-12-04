module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.Matrix.EuclideanLin
public import PaperLib.RepresentationTheory.Rep.Antiunitary.Basic

import PaperLib.LinearAlgebra.Matrix.UnitarySymmetric
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Twist Operators, Group-Averaged Projectors, and Anti-unitary Subspace Basis Tuning

This module develops the Kronecker-product reshaping calculus, unit and generalized twist
operators, group-averaged Reynolds and twisted projectors, trace-to-dimension identities, and
subspace Autonne--Takagi basis tuning underlying Clebsch--Gordan coupling and invariant bilinear /
sesquilinear forms for anti-unitary symmetry groups. All results are proved under standard Lean
axioms.

Given an index type `ι`, row-major reshaping `PaperLib.Antiunitary.reshapeEquiv` identifies
`Matrix ι ι R` with `ι × ι → R` so that `A ⊗ₖ B` acts as `Γ ↦ A * Γ * Bᵀ`, and `M ⊗ₖ M.map star`
acts as adjoint conjugation `Γ ↦ M * Γ * Mᴴ`. The **unit twist matrix**
`PaperLib.Antiunitary.unitTwist` implements matrix transposition `Γ ↦ Γᵀ`, swaps Kronecker
factors under conjugation, and contracts Kronecker traces via
`((X ⊗ₖ Y) * unitTwist ι R).trace = (X * Y).trace`. For a phase `η₀ : ℂ` and matrix
`S : Matrix ι ι ℂ`, the **generalized twist** `PaperLib.Antiunitary.generalizedTwist η₀ S` acts
as `Γ ↦ η₀ • (S * Γ)ᵀ` and squares to `S ⊗ₖ (η₀ ^ 2 • S)`, extending via Kronecker product with
`D_T₀ : Matrix μ μ ℂ` to the coupled 3-tensor twist `PaperLib.Antiunitary.coupledTwist`.

For a finite unitary matrix representation `W : H → Matrix K K ℂ` and twist operator `T`
satisfying `T * T = W σ` (`σ ∈ H`) and commuting with
`PaperLib.Antiunitary.reynoldsProjector W`, the **twisted projector**
`PaperLib.Antiunitary.twistedProjector W T` is a Hermitian idempotent whose range consists of
simultaneous `W`- and `T`-fixed vectors and whose matrix trace equals the complex dimension of
that joint invariant subspace. Restricting an anti-unitary operator
`PaperLib.Antiunitary.antiunitaryOp V` (`V ∈ unitaryGroup K ℂ`) to an invariant complex subspace
`S` on which `V * V.map star` acts as the identity yields an orthonormal `ℂ`-basis of `S` fixed
pointwise by `antiunitaryOp V`, identifying `Module.finrank ℂ S` with the real dimension
`Module.finrank ℝ (PaperLib.Antiunitary.antiunitaryFixedSubspace V S)`.

## Main declarations

* **Reshaping and Kronecker conjugation**:
  `PaperLib.Antiunitary.reshapeEquiv`, `PaperLib.Antiunitary.kronecker_mulVec_reshape`,
  `PaperLib.Antiunitary.kronecker_map_star_mulVec_reshape`,
  `PaperLib.Antiunitary.kronecker_self_map_star_mulVec_reshape`,
  `PaperLib.Antiunitary.trace_kronecker_map_star`,
  `PaperLib.Antiunitary.trace_kronecker_self_map_star`,
  `PaperLib.Antiunitary.coupledReshapeEquiv`,
  `PaperLib.Antiunitary.kronecker_coupled_mulVec_reshape`.
* **Unit, generalized, and coupled twist operators**:
  `PaperLib.Antiunitary.unitTwist`, `PaperLib.Antiunitary.unitTwist_mulVec_reshape`,
  `PaperLib.Antiunitary.unitTwist_mul_self`, `PaperLib.Antiunitary.unitTwist_mem_unitaryGroup`,
  `PaperLib.Antiunitary.unitTwist_mul_kronecker_mul_unitTwist`,
  `PaperLib.Antiunitary.trace_kronecker_mul_unitTwist`, `PaperLib.Antiunitary.generalizedTwist`,
  `PaperLib.Antiunitary.generalizedTwist_mulVec_reshape`,
  `PaperLib.Antiunitary.generalizedTwist_mulVec_reshape_eq_iff`,
  `PaperLib.Antiunitary.generalizedTwist_mul_self`, `PaperLib.Antiunitary.coupledTwist`,
  `PaperLib.Antiunitary.coupledTwist_mulVec_coupledReshape`,
  `PaperLib.Antiunitary.coupledTwist_sq`, `PaperLib.Antiunitary.trace_kronecker_mul_coupledTwist`.
* **Reynolds and twisted projectors**:
  `PaperLib.Antiunitary.reynoldsProjector`,
  `PaperLib.Antiunitary.isIdempotentElem_reynoldsProjector`,
  `PaperLib.Antiunitary.isHermitian_reynoldsProjector`,
  `PaperLib.Antiunitary.reynoldsProjector_mulVec_eq_iff`,
  `PaperLib.Antiunitary.trace_reynoldsProjector`, `PaperLib.Antiunitary.twistedStep`,
  `PaperLib.Antiunitary.twistedProjector`,
  `PaperLib.Antiunitary.commute_reynoldsProjector_of_bijective`,
  `PaperLib.Antiunitary.commute_reynoldsProjector_of_conjElement`,
  `PaperLib.Antiunitary.isIdempotentElem_twistedProjector`,
  `PaperLib.Antiunitary.isHermitian_twistedProjector`,
  `PaperLib.Antiunitary.forall_twistedStep_mulVec_eq_iff`,
  `PaperLib.Antiunitary.twistedProjector_mulVec_eq_iff`,
  `PaperLib.Antiunitary.trace_twistedProjector`.
* **Subspace anti-unitary basis tuning and real fixed subspace**:
  `PaperLib.Antiunitary.antiunitaryOp`, `PaperLib.Antiunitary.antiunitaryFixedSubspace`,
  `PaperLib.Antiunitary.exists_orthonormalBasis_antiunitaryOp_eq_self`,
  `PaperLib.Antiunitary.finrank_real_antiunitaryFixedSubspace_eq`,
  `PaperLib.Antiunitary.antiunitaryFixedDecompEquiv`,
  `PaperLib.Antiunitary.trace_twistedProjector_eq_finrank_real_antiunitaryFixedSubspace`.
-/

public section

open scoped Matrix Kronecker InnerProductSpace

namespace PaperLib.Antiunitary

/-! ### Section 1: Matrix Reshaping and Kronecker Conjugation Calculus -/

section ReshapeAndKronecker

/-- Row-major linear equivalence reshaping a square matrix `Γ : Matrix ι ι R` into a vector on
`ι × ι` via `p ↦ Γ p.1 p.2`. -/
def reshapeEquiv (ι R : Type*) [Semiring R] : Matrix ι ι R ≃ₗ[R] (ι × ι → R) where
  toFun Γ p := Γ p.1 p.2
  invFun v := Matrix.of fun i j ↦ v (i, j)
  left_inv Γ := by ext i j; rfl
  right_inv v := by ext ⟨i, j⟩; rfl
  map_add' _ _ := by ext ⟨i, j⟩; rfl
  map_smul' _ _ := by ext ⟨i, j⟩; rfl

/-- Definitional expansion of `PaperLib.Antiunitary.reshapeEquiv`. -/
theorem reshapeEquiv_def (ι R : Type*) [Semiring R] :
    reshapeEquiv ι R =
      { toFun := fun Γ p ↦ Γ p.1 p.2
        invFun := fun v ↦ Matrix.of fun i j ↦ v (i, j)
        left_inv := fun _ ↦ by ext i j; rfl
        right_inv := fun _ ↦ by ext ⟨i, j⟩; rfl
        map_add' := fun _ _ ↦ by ext ⟨i, j⟩; rfl
        map_smul' := fun _ _ ↦ by ext ⟨i, j⟩; rfl } := (rfl)

/-- Forward evaluation of `PaperLib.Antiunitary.reshapeEquiv` at `p : ι × ι`. -/
@[simp, grind =]
theorem reshapeEquiv_apply {ι R : Type*} [Semiring R] (Γ : Matrix ι ι R) (p : ι × ι) :
    reshapeEquiv ι R Γ p = Γ p.1 p.2 := (rfl)

/-- Inverse evaluation of `PaperLib.Antiunitary.reshapeEquiv` at `(i, j)`. -/
@[simp, grind =]
theorem reshapeEquiv_symm_apply {ι R : Type*} [Semiring R] (v : ι × ι → R) (i j : ι) :
    (reshapeEquiv ι R).symm v i j = v (i, j) := (rfl)

/-- **Kronecker conjugation identity**: under row-major reshaping `reshapeEquiv`, the Kronecker
product `A ⊗ₖ B` acts on `Γ : Matrix ι ι R` as `A * Γ * Bᵀ`. -/
theorem kronecker_mulVec_reshape {ι R : Type*} [Fintype ι] [CommSemiring R]
    (A B Γ : Matrix ι ι R) :
    (A ⊗ₖ B) *ᵥ reshapeEquiv ι R Γ = reshapeEquiv ι R (A * Γ * Bᵀ) := by
  ext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, reshapeEquiv_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ac_rfl

/-- Unreshaping `(A ⊗ₖ B) *ᵥ v` gives `A * (reshapeEquiv ι R).symm v * Bᵀ`. -/
theorem reshapeEquiv_symm_kronecker_mulVec {ι R : Type*} [Fintype ι] [CommSemiring R]
    (A B : Matrix ι ι R) (v : ι × ι → R) :
    (reshapeEquiv ι R).symm ((A ⊗ₖ B) *ᵥ v) = A * (reshapeEquiv ι R).symm v * Bᵀ := by
  apply (reshapeEquiv ι R).injective
  rw [LinearEquiv.apply_symm_apply, ← kronecker_mulVec_reshape, LinearEquiv.apply_symm_apply]

/-- Over a commutative `⋆`-semiring, `M ⊗ₖ N.map star` acts on `reshapeEquiv ι R Γ` as
`M * Γ * Nᴴ`. -/
theorem kronecker_map_star_mulVec_reshape {ι R : Type*} [Fintype ι] [CommSemiring R] [StarRing R]
    (M N Γ : Matrix ι ι R) :
    (M ⊗ₖ N.map star) *ᵥ reshapeEquiv ι R Γ = reshapeEquiv ι R (M * Γ * Nᴴ) :=
  kronecker_mulVec_reshape M (N.map star) Γ

/-- Adjoint conjugation under `reshapeEquiv`: `M ⊗ₖ M.map star` maps `Γ` to `M * Γ * Mᴴ`. -/
theorem kronecker_self_map_star_mulVec_reshape {ι R : Type*} [Fintype ι] [CommSemiring R]
    [StarRing R] (M Γ : Matrix ι ι R) :
    (M ⊗ₖ M.map star) *ᵥ reshapeEquiv ι R Γ = reshapeEquiv ι R (M * Γ * Mᴴ) :=
  kronecker_map_star_mulVec_reshape M M Γ

/-- Entrywise `star` commutes with `Matrix.trace`. -/
theorem trace_map_star {ι R : Type*} [Fintype ι] [AddCommMonoid R] [StarAddMonoid R]
    (M : Matrix ι ι R) : (M.map star).trace = star M.trace := by
  simp [Matrix.trace, Matrix.diag]

/-- Trace of `M ⊗ₖ N.map star` equals `M.trace * star N.trace`. -/
theorem trace_kronecker_map_star {ι κ R : Type*} [Fintype ι] [Fintype κ] [Semiring R]
    [StarRing R] (M : Matrix ι ι R) (N : Matrix κ κ R) :
    (M ⊗ₖ N.map star).trace = M.trace * star N.trace := by
  rw [Matrix.trace_kronecker, trace_map_star]

/-- Trace of `M ⊗ₖ M.map star` equals `M.trace * star M.trace`. -/
theorem trace_kronecker_self_map_star {ι R : Type*} [Fintype ι] [Semiring R] [StarRing R]
    (M : Matrix ι ι R) : (M ⊗ₖ M.map star).trace = M.trace * star M.trace :=
  trace_kronecker_map_star M M

/-- Coupled 3-tensor reshaping equivalence identifying `μ → Matrix ι ι R` with
`μ × (ι × ι) → R` via `(m, (i, j)) ↦ Γ m i j`. -/
def coupledReshapeEquiv (μ ι R : Type*) [Semiring R] :
    (μ → Matrix ι ι R) ≃ₗ[R] (μ × (ι × ι) → R) where
  toFun Γ p := Γ p.1 p.2.1 p.2.2
  invFun v m := Matrix.of fun i j ↦ v (m, (i, j))
  left_inv Γ := by ext m i j; rfl
  right_inv v := by ext ⟨m, ⟨i, j⟩⟩; rfl
  map_add' _ _ := by ext ⟨m, ⟨i, j⟩⟩; rfl
  map_smul' _ _ := by ext ⟨m, ⟨i, j⟩⟩; rfl

/-- Definitional expansion of `PaperLib.Antiunitary.coupledReshapeEquiv`. -/
theorem coupledReshapeEquiv_def (μ ι R : Type*) [Semiring R] :
    coupledReshapeEquiv μ ι R =
      { toFun := fun Γ p ↦ Γ p.1 p.2.1 p.2.2
        invFun := fun v m ↦ Matrix.of fun i j ↦ v (m, (i, j))
        left_inv := fun _ ↦ by ext m i j; rfl
        right_inv := fun _ ↦ by ext ⟨m, ⟨i, j⟩⟩; rfl
        map_add' := fun _ _ ↦ by ext ⟨m, ⟨i, j⟩⟩; rfl
        map_smul' := fun _ _ ↦ by ext ⟨m, ⟨i, j⟩⟩; rfl } := (rfl)

/-- Forward evaluation of `PaperLib.Antiunitary.coupledReshapeEquiv` at `(m, (i, j))`. -/
@[simp, grind =]
theorem coupledReshapeEquiv_apply {μ ι R : Type*} [Semiring R]
    (Γ : μ → Matrix ι ι R) (m : μ) (i j : ι) :
    coupledReshapeEquiv μ ι R Γ (m, (i, j)) = Γ m i j := (rfl)

/-- Inverse evaluation of `PaperLib.Antiunitary.coupledReshapeEquiv` at `m, i, j`. -/
@[simp, grind =]
theorem coupledReshapeEquiv_symm_apply {μ ι R : Type*} [Semiring R]
    (v : μ × (ι × ι) → R) (m : μ) (i j : ι) :
    (coupledReshapeEquiv μ ι R).symm v m i j = v (m, (i, j)) := (rfl)

private lemma kronecker_operator_mulVec_coupledReshape {μ ι R : Type*} [Fintype μ] [Fintype ι]
    [CommSemiring R] (D : Matrix μ μ R) (L : Matrix (ι × ι) (ι × ι) R) (Γ : μ → Matrix ι ι R) :
    (D ⊗ₖ L) *ᵥ coupledReshapeEquiv μ ι R Γ =
      coupledReshapeEquiv μ ι R
        (fun m ↦ ∑ n : μ, D m n • (reshapeEquiv ι R).symm (L *ᵥ reshapeEquiv ι R (Γ n))) := by
  ext ⟨m, ⟨i, j⟩⟩
  simp only [Matrix.mulVec, dotProduct, coupledReshapeEquiv_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.sum_apply, Matrix.smul_apply, reshapeEquiv_symm_apply,
    reshapeEquiv_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun l _ ↦ by ac_rfl

/-- **Coupled 3-tensor Kronecker action**: `D ⊗ₖ (M ⊗ₖ F)` maps `Γ : μ → Matrix ι ι R` under
`coupledReshapeEquiv` to `fun m ↦ ∑ n, D m n • (M * Γ n * Fᵀ)`. -/
theorem kronecker_coupled_mulVec_reshape {μ ι R : Type*} [Fintype μ] [Fintype ι] [CommSemiring R]
    (D : Matrix μ μ R) (M F : Matrix ι ι R) (Γ : μ → Matrix ι ι R) :
    (D ⊗ₖ (M ⊗ₖ F)) *ᵥ coupledReshapeEquiv μ ι R Γ =
      coupledReshapeEquiv μ ι R (fun m ↦ ∑ n : μ, D m n • (M * Γ n * Fᵀ)) := by
  rw [kronecker_operator_mulVec_coupledReshape]
  congr 1; ext m i j
  simp [kronecker_mulVec_reshape]

end ReshapeAndKronecker

/-! ### Section 2: Unit Twist, Generalized Twist, and Coupled Twist Operators -/

section TwistOperators

/-- The **unit twist matrix** $\mathscr{T}$ on `ι × ι`, with entries
`unitTwist ι R (k, l) (i, j) = 1` when `k = j ∧ l = i` and `0` otherwise. -/
def unitTwist (ι R : Type*) [DecidableEq ι] [Zero R] [One R] : Matrix (ι × ι) (ι × ι) R :=
  Matrix.of fun kl ij ↦ if kl.1 = ij.2 ∧ kl.2 = ij.1 then 1 else 0

/-- Definitional expansion of `PaperLib.Antiunitary.unitTwist`. -/
theorem unitTwist_def (ι R : Type*) [DecidableEq ι] [Zero R] [One R] :
    unitTwist ι R = Matrix.of fun kl ij ↦ if kl.1 = ij.2 ∧ kl.2 = ij.1 then 1 else 0 := (rfl)

/-- Entry formula for `PaperLib.Antiunitary.unitTwist`. -/
@[simp, grind =]
theorem unitTwist_apply {ι R : Type*} [DecidableEq ι] [Zero R] [One R] (k l i j : ι) :
    unitTwist ι R (k, l) (i, j) = if k = j ∧ l = i then 1 else 0 := (rfl)

private lemma unitTwist_apply_col {ι R : Type*} [DecidableEq ι] [Zero R] [One R]
    (kl : ι × ι) (i j : ι) :
    unitTwist ι R kl (i, j) = if kl = (j, i) then 1 else 0 := by
  rcases kl with ⟨k, l⟩; simp [Prod.ext_iff]

private lemma unitTwist_apply_row {ι R : Type*} [DecidableEq ι] [Zero R] [One R]
    (k l : ι) (ij : ι × ι) :
    unitTwist ι R (k, l) ij = if ij = (l, k) then 1 else 0 := by
  rcases ij with ⟨i, j⟩
  simp only [unitTwist_apply, Prod.mk.injEq]
  exact if_congr ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩⟩ rfl rfl

/-- Right multiplication by `unitTwist ι R` swaps the column pair `(i, j) ↦ (j, i)`. -/
@[simp]
theorem mul_unitTwist_apply {α ι R : Type*} [Fintype ι] [DecidableEq ι] [NonAssocSemiring R]
    (X : Matrix α (ι × ι) R) (p : α) (i j : ι) :
    (X * unitTwist ι R) p (i, j) = X p (j, i) := by
  simp [Matrix.mul_apply, unitTwist_apply_col]

/-- Left multiplication by `unitTwist ι R` swaps the row pair `(k, l) ↦ (l, k)`. -/
@[simp]
theorem unitTwist_mul_apply {α ι R : Type*} [Fintype ι] [DecidableEq ι] [NonAssocSemiring R]
    (X : Matrix (ι × ι) α R) (k l : ι) (q : α) :
    (unitTwist ι R * X) (k, l) q = X (l, k) q := by
  simp [Matrix.mul_apply, unitTwist_apply_row]

/-- Under `reshapeEquiv`, `unitTwist ι R` acts as matrix transposition `Γ ↦ Γᵀ`. -/
@[simp]
theorem unitTwist_mulVec_reshape {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (Γ : Matrix ι ι R) :
    unitTwist ι R *ᵥ reshapeEquiv ι R Γ = reshapeEquiv ι R Γᵀ := by
  ext ⟨k, l⟩
  simp [Matrix.mulVec, dotProduct, unitTwist_apply_row]

/-- `unitTwist ι R` is an involution: `unitTwist ι R * unitTwist ι R = 1`. -/
@[simp]
theorem unitTwist_mul_self {ι R : Type*} [Fintype ι] [DecidableEq ι] [NonAssocSemiring R] :
    unitTwist ι R * unitTwist ι R = 1 := by
  ext ⟨k, l⟩ ⟨i, j⟩
  simp only [unitTwist_mul_apply, unitTwist_apply, Matrix.one_apply, Prod.mk.injEq]
  exact if_congr and_comm rfl rfl

/-- `unitTwist ι R` is symmetric. -/
@[simp]
theorem transpose_unitTwist {ι R : Type*} [DecidableEq ι] [Zero R] [One R] :
    (unitTwist ι R)ᵀ = unitTwist ι R := by
  ext ⟨k, l⟩ ⟨i, j⟩
  simp only [Matrix.transpose_apply, unitTwist_apply]
  exact if_congr ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩⟩ rfl rfl

/-- Entrywise `star` fixes `unitTwist ι R`. -/
@[simp]
theorem map_star_unitTwist {ι R : Type*} [DecidableEq ι] [NonAssocSemiring R] [StarRing R] :
    (unitTwist ι R).map star = unitTwist ι R := by
  ext ⟨k, l⟩ ⟨i, j⟩
  by_cases h : k = j ∧ l = i <;> simp [h]

/-- `unitTwist ι R` is Hermitian (`(unitTwist ι R)ᴴ = unitTwist ι R`). -/
@[simp]
theorem conjTranspose_unitTwist {ι R : Type*} [DecidableEq ι] [NonAssocSemiring R] [StarRing R] :
    (unitTwist ι R)ᴴ = unitTwist ι R := by
  change ((unitTwist ι R)ᵀ).map star = unitTwist ι R
  rw [transpose_unitTwist, map_star_unitTwist]

/-- `unitTwist ι R` belongs to `Matrix.unitaryGroup (ι × ι) R`. -/
theorem unitTwist_mem_unitaryGroup {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [StarRing R] : unitTwist ι R ∈ Matrix.unitaryGroup (ι × ι) R := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_unitTwist,
    unitTwist_mul_self]

/-- Conjugating `X ⊗ₖ Y` by `unitTwist ι R` swaps the Kronecker factors to `Y ⊗ₖ X`. -/
theorem unitTwist_mul_kronecker_mul_unitTwist {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (X Y : Matrix ι ι R) :
    unitTwist ι R * (X ⊗ₖ Y) * unitTwist ι R = Y ⊗ₖ X := by
  ext ⟨k, l⟩ ⟨i, j⟩
  rw [mul_unitTwist_apply, unitTwist_mul_apply, Matrix.kronecker_apply, Matrix.kronecker_apply,
    mul_comm]

/-- **Kronecker twist trace contraction**: `((X ⊗ₖ Y) * unitTwist ι R).trace = (X * Y).trace`. -/
theorem trace_kronecker_mul_unitTwist {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (X Y : Matrix ι ι R) : ((X ⊗ₖ Y) * unitTwist ι R).trace = (X * Y).trace := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
  simp_rw [mul_unitTwist_apply, Matrix.kronecker_apply, Matrix.mul_apply]

/-- Trace of `unitTwist ι R` equals `(Fintype.card ι : R)`. -/
@[simp]
theorem trace_unitTwist {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R] :
    (unitTwist ι R).trace = (Fintype.card ι : R) := by
  have h := trace_kronecker_mul_unitTwist (1 : Matrix ι ι R) (1 : Matrix ι ι R)
  simpa [Matrix.one_kronecker_one] using h

/-- The **generalized $\eta_0$-twist operator**
`generalizedTwist η₀ S = η₀ • (unitTwist ι ℂ * (S ⊗ₖ 1))` on `(ι × ι)`. -/
def generalizedTwist {ι : Type*} [Fintype ι] [DecidableEq ι] (η₀ : ℂ) (S : Matrix ι ι ℂ) :
    Matrix (ι × ι) (ι × ι) ℂ :=
  η₀ • (unitTwist ι ℂ * (S ⊗ₖ (1 : Matrix ι ι ℂ)))

/-- Definitional expansion of `PaperLib.Antiunitary.generalizedTwist`. -/
theorem generalizedTwist_def {ι : Type*} [Fintype ι] [DecidableEq ι] (η₀ : ℂ)
    (S : Matrix ι ι ℂ) :
    generalizedTwist η₀ S = η₀ • (unitTwist ι ℂ * (S ⊗ₖ (1 : Matrix ι ι ℂ))) := (rfl)

/-- Entry formula for `PaperLib.Antiunitary.generalizedTwist`. -/
@[simp, grind =]
theorem generalizedTwist_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (η₀ : ℂ)
    (S : Matrix ι ι ℂ) (k l i j : ι) :
    generalizedTwist η₀ S (k, l) (i, j) = if k = j then η₀ * S l i else 0 := by
  rw [generalizedTwist_def, Matrix.smul_apply, unitTwist_mul_apply, Matrix.kronecker_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hkj : k = j <;> simp [hkj]

/-- Under `reshapeEquiv`, `generalizedTwist η₀ S` acts as `Γ ↦ η₀ • (S * Γ)ᵀ`. -/
@[simp]
theorem generalizedTwist_mulVec_reshape {ι : Type*} [Fintype ι] [DecidableEq ι] (η₀ : ℂ)
    (S Γ : Matrix ι ι ℂ) :
    generalizedTwist η₀ S *ᵥ reshapeEquiv ι ℂ Γ = reshapeEquiv ι ℂ (η₀ • (S * Γ)ᵀ) := by
  rw [generalizedTwist_def, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, kronecker_mulVec_reshape,
    Matrix.transpose_one, Matrix.mul_one, unitTwist_mulVec_reshape, ← map_smul]

/-- Fixed-point characterization of `generalizedTwist η₀ S` under `reshapeEquiv`:
`generalizedTwist η₀ S *ᵥ reshapeEquiv ι ℂ Γ = reshapeEquiv ι ℂ Γ ↔ Γᵀ = η₀ • (S * Γ)`. -/
theorem generalizedTwist_mulVec_reshape_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (η₀ : ℂ)
    (S Γ : Matrix ι ι ℂ) :
    generalizedTwist η₀ S *ᵥ reshapeEquiv ι ℂ Γ = reshapeEquiv ι ℂ Γ ↔
      Γᵀ = η₀ • (S * Γ) := by
  rw [generalizedTwist_mulVec_reshape, (reshapeEquiv ι ℂ).injective.eq_iff]
  exact ⟨fun h ↦ by simpa using (congrArg Matrix.transpose h).symm,
    fun h ↦ by simpa using (congrArg Matrix.transpose h).symm⟩

/-- At `S = 1`, `generalizedTwist η₀ 1` reduces to `η₀ • unitTwist ι ℂ`. -/
@[simp]
theorem generalizedTwist_one {ι : Type*} [Fintype ι] [DecidableEq ι] (η₀ : ℂ) :
    generalizedTwist η₀ (1 : Matrix ι ι ℂ) = η₀ • unitTwist ι ℂ := by
  rw [generalizedTwist_def, Matrix.one_kronecker_one, Matrix.mul_one]

/-- **Square identity for `generalizedTwist`**:
`generalizedTwist η₀ S * generalizedTwist η₀ S = S ⊗ₖ (η₀ ^ 2 • S)`. -/
theorem generalizedTwist_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (η₀ : ℂ)
    (S : Matrix ι ι ℂ) :
    generalizedTwist η₀ S * generalizedTwist η₀ S = S ⊗ₖ (η₀ ^ 2 • S) := by
  calc generalizedTwist η₀ S * generalizedTwist η₀ S
      = (η₀ * η₀) • ((unitTwist ι ℂ * (S ⊗ₖ (1 : Matrix ι ι ℂ)) * unitTwist ι ℂ) *
          (S ⊗ₖ (1 : Matrix ι ι ℂ))) := by
        simp only [generalizedTwist_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.mul_assoc]
    _ = (η₀ ^ 2) • (((1 : Matrix ι ι ℂ) ⊗ₖ S) * (S ⊗ₖ (1 : Matrix ι ι ℂ))) := by
        rw [← sq, unitTwist_mul_kronecker_mul_unitTwist]
    _ = (η₀ ^ 2) • (S ⊗ₖ S) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    _ = S ⊗ₖ (η₀ ^ 2 • S) := (Matrix.kronecker_smul (η₀ ^ 2) S S).symm

private lemma kronecker_mem_unitaryGroup {μ ν : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] {A : Matrix μ μ ℂ} {B : Matrix ν ν ℂ}
    (hA : A ∈ Matrix.unitaryGroup μ ℂ) (hB : B ∈ Matrix.unitaryGroup ν ℂ) :
    A ⊗ₖ B ∈ Matrix.unitaryGroup (μ × ν) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul]
  have hA1 : A * Aᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hA
  have hB1 : B * Bᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hB
  rw [hA1, hB1, Matrix.one_kronecker_one]

/-- When `η₀ ∈ unitary ℂ` and `S ∈ unitaryGroup ι ℂ`, `generalizedTwist η₀ S` is unitary. -/
theorem generalizedTwist_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] {η₀ : ℂ}
    {S : Matrix ι ι ℂ} (hη : η₀ ∈ unitary ℂ) (hS : S ∈ Matrix.unitaryGroup ι ℂ) :
    generalizedTwist η₀ S ∈ Matrix.unitaryGroup (ι × ι) ℂ := by
  have hU : unitTwist ι ℂ * (S ⊗ₖ (1 : Matrix ι ι ℂ)) ∈ Matrix.unitaryGroup (ι × ι) ℂ :=
    Submonoid.mul_mem _ unitTwist_mem_unitaryGroup
      (kronecker_mem_unitaryGroup hS (OneMemClass.one_mem _))
  rw [generalizedTwist_def, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hη1 : η₀ * star η₀ = 1 := (Unitary.mem_iff.mp hη).2
  have hU1 : (unitTwist ι ℂ * (S ⊗ₖ (1 : Matrix ι ι ℂ))) *
      (unitTwist ι ℂ * (S ⊗ₖ (1 : Matrix ι ι ℂ)))ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  rw [hη1, hU1, one_smul]

/-- Trace contraction for `generalizedTwist`:
`((M ⊗ₖ F) * generalizedTwist η₀ S).trace = η₀ * (M * F * S).trace`. -/
theorem trace_kronecker_mul_generalizedTwist {ι : Type*} [Fintype ι] [DecidableEq ι] (η₀ : ℂ)
    (M F S : Matrix ι ι ℂ) :
    ((M ⊗ₖ F) * generalizedTwist η₀ S).trace = η₀ * (M * F * S).trace := by
  rw [generalizedTwist_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  calc ((M ⊗ₖ F) * (unitTwist ι ℂ * (S ⊗ₖ (1 : Matrix ι ι ℂ)))).trace
      = (((M ⊗ₖ F) * unitTwist ι ℂ) * (S ⊗ₖ (1 : Matrix ι ι ℂ))).trace := by
        rw [← Matrix.mul_assoc]
    _ = (((S ⊗ₖ (1 : Matrix ι ι ℂ)) * (M ⊗ₖ F)) * unitTwist ι ℂ).trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    _ = (((S * M) ⊗ₖ F) * unitTwist ι ℂ).trace := by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    _ = (S * M * F).trace := trace_kronecker_mul_unitTwist (S * M) F
    _ = (M * F * S).trace := by rw [Matrix.mul_assoc S M F, Matrix.trace_mul_comm]

/-- The **coupled generalized twist operator** `D_T₀ ⊗ₖ generalizedTwist η₀ S` on
`μ × (ι × ι)`. -/
def coupledTwist {μ ι : Type*} [Fintype ι] [DecidableEq ι] (D_T₀ : Matrix μ μ ℂ) (η₀ : ℂ)
    (S : Matrix ι ι ℂ) : Matrix (μ × (ι × ι)) (μ × (ι × ι)) ℂ :=
  D_T₀ ⊗ₖ generalizedTwist η₀ S

/-- Definitional expansion of `PaperLib.Antiunitary.coupledTwist`. -/
theorem coupledTwist_def {μ ι : Type*} [Fintype ι] [DecidableEq ι] (D_T₀ : Matrix μ μ ℂ)
    (η₀ : ℂ) (S : Matrix ι ι ℂ) :
    coupledTwist D_T₀ η₀ S = D_T₀ ⊗ₖ generalizedTwist η₀ S := (rfl)

/-- Entry formula for `PaperLib.Antiunitary.coupledTwist`. -/
@[simp, grind =]
theorem coupledTwist_apply {μ ι : Type*} [Fintype ι] [DecidableEq ι] (D_T₀ : Matrix μ μ ℂ)
    (η₀ : ℂ) (S : Matrix ι ι ℂ) (m n : μ) (k l i j : ι) :
    coupledTwist D_T₀ η₀ S (m, (k, l)) (n, (i, j)) =
      D_T₀ m n * generalizedTwist η₀ S (k, l) (i, j) := (rfl)

/-- Action of `coupledTwist` under `coupledReshapeEquiv`:
`coupledTwist D_T₀ η₀ S` sends `Γ` to `fun m ↦ η₀ • (S * ∑ n, D_T₀ m n • Γ n)ᵀ`. -/
@[simp]
theorem coupledTwist_mulVec_coupledReshape {μ ι : Type*} [Fintype μ] [Fintype ι] [DecidableEq ι]
    (D_T₀ : Matrix μ μ ℂ) (η₀ : ℂ) (S : Matrix ι ι ℂ) (Γ : μ → Matrix ι ι ℂ) :
    coupledTwist D_T₀ η₀ S *ᵥ coupledReshapeEquiv μ ι ℂ Γ =
      coupledReshapeEquiv μ ι ℂ (fun m ↦ η₀ • (S * ∑ n : μ, D_T₀ m n • Γ n)ᵀ) := by
  rw [coupledTwist_def, kronecker_operator_mulVec_coupledReshape]
  congr 1; ext m i j
  simp only [generalizedTwist_mulVec_reshape, LinearEquiv.symm_apply_apply,
    Matrix.mul_smul, Matrix.transpose_sum, Matrix.transpose_smul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- Fixed-point characterization of `coupledTwist` under `coupledReshapeEquiv`. -/
theorem coupledTwist_mulVec_coupledReshape_eq_iff {μ ι : Type*} [Fintype μ] [Fintype ι]
    [DecidableEq ι] (D_T₀ : Matrix μ μ ℂ) (η₀ : ℂ) (S : Matrix ι ι ℂ) (Γ : μ → Matrix ι ι ℂ) :
    coupledTwist D_T₀ η₀ S *ᵥ coupledReshapeEquiv μ ι ℂ Γ = coupledReshapeEquiv μ ι ℂ Γ ↔
      ∀ m : μ, (Γ m)ᵀ = η₀ • (S * ∑ n : μ, D_T₀ m n • Γ n) := by
  rw [coupledTwist_mulVec_coupledReshape, (coupledReshapeEquiv μ ι ℂ).injective.eq_iff, funext_iff]
  exact forall_congr' fun m ↦ ⟨fun h ↦ by simpa using (congrArg Matrix.transpose h).symm,
    fun h ↦ by simpa using (congrArg Matrix.transpose h).symm⟩

/-- Product square of `coupledTwist`:
`coupledTwist D_T₀ η₀ S * coupledTwist D_T₀ η₀ S = (D_T₀ * D_T₀) ⊗ₖ (S ⊗ₖ (η₀ ^ 2 • S))`. -/
theorem coupledTwist_mul_self {μ ι : Type*} [Fintype μ] [Fintype ι] [DecidableEq ι]
    (D_T₀ : Matrix μ μ ℂ) (η₀ : ℂ) (S : Matrix ι ι ℂ) :
    coupledTwist D_T₀ η₀ S * coupledTwist D_T₀ η₀ S =
      (D_T₀ * D_T₀) ⊗ₖ (S ⊗ₖ (η₀ ^ 2 • S)) := by
  rw [coupledTwist_def, ← Matrix.mul_kronecker_mul, generalizedTwist_mul_self]

/-- Squared power form `(coupledTwist D_T₀ η₀ S) ^ 2 = (D_T₀ * D_T₀) ⊗ₖ (S ⊗ₖ (η₀ ^ 2 • S))`. -/
theorem coupledTwist_sq {μ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι]
    (D_T₀ : Matrix μ μ ℂ) (η₀ : ℂ) (S : Matrix ι ι ℂ) :
    coupledTwist D_T₀ η₀ S ^ 2 = (D_T₀ * D_T₀) ⊗ₖ (S ⊗ₖ (η₀ ^ 2 • S)) := by
  rw [sq, coupledTwist_mul_self]

/-- Unitarity of `coupledTwist D_T₀ η₀ S` when `D_T₀`, `η₀`, and `S` are unitary. -/
theorem coupledTwist_mem_unitaryGroup {μ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype ι]
    [DecidableEq ι] {D_T₀ : Matrix μ μ ℂ} {η₀ : ℂ} {S : Matrix ι ι ℂ}
    (hD : D_T₀ ∈ Matrix.unitaryGroup μ ℂ) (hη : η₀ ∈ unitary ℂ)
    (hS : S ∈ Matrix.unitaryGroup ι ℂ) :
    coupledTwist D_T₀ η₀ S ∈ Matrix.unitaryGroup (μ × (ι × ι)) ℂ :=
  kronecker_mem_unitaryGroup hD (generalizedTwist_mem_unitaryGroup hη hS)

/-- **Coupled twist trace contraction**:
`((D_h ⊗ₖ (M_h ⊗ₖ F_h)) * coupledTwist D_T₀ η₀ S).trace =
  η₀ * (D_h * D_T₀).trace * (M_h * F_h * S).trace`. -/
theorem trace_kronecker_mul_coupledTwist {μ ι : Type*} [Fintype μ] [Fintype ι] [DecidableEq ι]
    (D_h D_T₀ : Matrix μ μ ℂ) (M_h F_h S : Matrix ι ι ℂ) (η₀ : ℂ) :
    ((D_h ⊗ₖ (M_h ⊗ₖ F_h)) * coupledTwist D_T₀ η₀ S).trace =
      η₀ * (D_h * D_T₀).trace * (M_h * F_h * S).trace := by
  rw [coupledTwist_def, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
    trace_kronecker_mul_generalizedTwist]
  ring

end TwistOperators

/-! ### Section 3: Group-Averaged Projectors, Twisted Projectors, and Subspace Basis Tuning -/

section ProjectorsAndBasisTuning

/-- The group-averaged **Reynolds projector**
`reynoldsProjector W = (|H| : ℂ)⁻¹ • ∑ h : H, W h`. -/
noncomputable def reynoldsProjector {H K : Type*} [Fintype H] (W : H → Matrix K K ℂ) :
    Matrix K K ℂ :=
  (Fintype.card H : ℂ)⁻¹ • ∑ h : H, W h

/-- Definitional expansion of `PaperLib.Antiunitary.reynoldsProjector`. -/
theorem reynoldsProjector_def {H K : Type*} [Fintype H] (W : H → Matrix K K ℂ) :
    reynoldsProjector W = (Fintype.card H : ℂ)⁻¹ • ∑ h : H, W h := (rfl)

/-- Entry formula for `PaperLib.Antiunitary.reynoldsProjector`. -/
@[simp, grind =]
theorem reynoldsProjector_apply {H K : Type*} [Fintype H] (W : H → Matrix K K ℂ) (i j : K) :
    reynoldsProjector W i j = (Fintype.card H : ℂ)⁻¹ * ∑ h : H, W h i j := by
  simp [reynoldsProjector_def, Matrix.sum_apply]

/-- Left invariance `W h * reynoldsProjector W = reynoldsProjector W` for a multiplicative map
`W : H → Matrix K K ℂ`. -/
theorem mul_reynoldsProjector {H K : Type*} [Group H] [Fintype H] [Fintype K]
    {W : H → Matrix K K ℂ} (hW_mul : ∀ h₁ h₂ : H, W (h₁ * h₂) = W h₁ * W h₂) (h : H) :
    W h * reynoldsProjector W = reynoldsProjector W := by
  rw [reynoldsProjector_def, Matrix.mul_smul, Matrix.mul_sum]
  congr 1; simp_rw [← hW_mul]; exact Equiv.sum_comp (Equiv.mulLeft h) W

/-- Right invariance `reynoldsProjector W * W h = reynoldsProjector W` for a multiplicative map
`W : H → Matrix K K ℂ`. -/
theorem reynoldsProjector_mul {H K : Type*} [Group H] [Fintype H] [Fintype K]
    {W : H → Matrix K K ℂ} (hW_mul : ∀ h₁ h₂ : H, W (h₁ * h₂) = W h₁ * W h₂) (h : H) :
    reynoldsProjector W * W h = reynoldsProjector W := by
  rw [reynoldsProjector_def, Matrix.smul_mul, Matrix.sum_mul]
  congr 1; simp_rw [← hW_mul]; exact Equiv.sum_comp (Equiv.mulRight h) W

/-- Idempotence product `reynoldsProjector W * reynoldsProjector W = reynoldsProjector W`. -/
theorem reynoldsProjector_mul_self {H K : Type*} [Group H] [Fintype H] [Fintype K]
    {W : H → Matrix K K ℂ} (hW_mul : ∀ h₁ h₂ : H, W (h₁ * h₂) = W h₁ * W h₂) :
    reynoldsProjector W * reynoldsProjector W = reynoldsProjector W := by
  have hcard : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc reynoldsProjector W * reynoldsProjector W
      = (Fintype.card H : ℂ)⁻¹ • ∑ h : H, W h * reynoldsProjector W := by
        rw [reynoldsProjector_def, Matrix.smul_mul, Matrix.sum_mul]
    _ = (Fintype.card H : ℂ)⁻¹ • ∑ _h : H, reynoldsProjector W := by
        simp_rw [mul_reynoldsProjector hW_mul]
    _ = reynoldsProjector W := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
          inv_mul_cancel₀ hcard, one_smul]

/-- `reynoldsProjector W` is an idempotent matrix element (`IsIdempotentElem`). -/
theorem isIdempotentElem_reynoldsProjector {H K : Type*} [Group H] [Fintype H] [Fintype K]
    {W : H → Matrix K K ℂ} (hW_mul : ∀ h₁ h₂ : H, W (h₁ * h₂) = W h₁ * W h₂) :
    IsIdempotentElem (reynoldsProjector W) :=
  reynoldsProjector_mul_self hW_mul

/-- For a unitary group representation `W`, `reynoldsProjector W` is Hermitian. -/
theorem isHermitian_reynoldsProjector {H K : Type*} [Group H] [Fintype H] [Fintype K]
    [DecidableEq K] {W : H → Matrix K K ℂ} (hW_one : W 1 = 1)
    (hW_mul : ∀ h₁ h₂ : H, W (h₁ * h₂) = W h₁ * W h₂)
    (hW_unit : ∀ h : H, W h ∈ Matrix.unitaryGroup K ℂ) :
    (reynoldsProjector W).IsHermitian := by
  have hadj : ∀ h : H, (W h)ᴴ = W h⁻¹ := fun h ↦ by
    have hL : (W h)ᴴ * W h = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hW_unit h)
    have hR : W h * W h⁻¹ = 1 := by rw [← hW_mul, mul_inv_cancel, hW_one]
    calc (W h)ᴴ = (W h)ᴴ * (W h * W h⁻¹) := by rw [hR, Matrix.mul_one]
      _ = ((W h)ᴴ * W h) * W h⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = W h⁻¹ := by rw [hL, Matrix.one_mul]
  rw [Matrix.IsHermitian, reynoldsProjector_def, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sum]
  have hstar : star ((Fintype.card H : ℂ)⁻¹) = (Fintype.card H : ℂ)⁻¹ := by simp
  rw [hstar]; congr 1; simp_rw [hadj]; exact Equiv.sum_comp (Equiv.inv H) W

/-- **Fixed-point characterization of `reynoldsProjector`**:
`reynoldsProjector W *ᵥ v = v ↔ ∀ h : H, W h *ᵥ v = v`. -/
theorem reynoldsProjector_mulVec_eq_iff {H K : Type*} [Group H] [Fintype H] [Fintype K]
    {W : H → Matrix K K ℂ} (hW_mul : ∀ h₁ h₂ : H, W (h₁ * h₂) = W h₁ * W h₂) (v : K → ℂ) :
    reynoldsProjector W *ᵥ v = v ↔ ∀ h : H, W h *ᵥ v = v := by
  refine ⟨fun hv h ↦ ?_, fun hv ↦ ?_⟩
  · calc W h *ᵥ v = W h *ᵥ (reynoldsProjector W *ᵥ v) := by rw [hv]
      _ = (W h * reynoldsProjector W) *ᵥ v := Matrix.mulVec_mulVec v _ _
      _ = reynoldsProjector W *ᵥ v := by rw [mul_reynoldsProjector hW_mul]
      _ = v := hv
  · have hcard : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [reynoldsProjector_def, Matrix.smul_mulVec, Matrix.sum_mulVec]
    simp_rw [hv]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hcard, one_smul]

/-- For any idempotent complex matrix `P`, membership in `LinearMap.range (toEuclideanLin P)` is
equivalent to being fixed by `P`: `P *ᵥ v.ofLp = v.ofLp`. -/
theorem mem_range_toEuclideanLin_iff_of_isIdempotentElem {K : Type*} [Fintype K] [DecidableEq K]
    {P : Matrix K K ℂ} (hP : IsIdempotentElem P) (v : EuclideanSpace ℂ K) :
    v ∈ LinearMap.range (Matrix.toEuclideanLin P) ↔ P *ᵥ v.ofLp = v.ofLp := by
  refine ⟨?_, fun hv ↦ ⟨v, PiLp.ext fun k ↦ by simpa [Matrix.toLpLin_apply] using congrFun hv k⟩⟩
  rintro ⟨w, rfl⟩
  change P *ᵥ (P *ᵥ w.ofLp) = P *ᵥ w.ofLp
  rw [Matrix.mulVec_mulVec, hP.eq]

/-- **Trace equals range dimension for idempotent matrices**: for any idempotent complex matrix
`P : Matrix K K ℂ`, `P.trace = (Module.finrank ℂ (LinearMap.range (toEuclideanLin P)) : ℂ)`. -/
theorem trace_eq_finrank_range_toEuclideanLin_of_isIdempotentElem {K : Type*} [Fintype K]
    [DecidableEq K] {P : Matrix K K ℂ} (hP : IsIdempotentElem P) :
    P.trace = (Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin P)) : ℂ) := by
  let b := Pi.basisFun ℂ K
  have htr : LinearMap.trace ℂ (K → ℂ) (Matrix.toLin b b P) =
      (Module.finrank ℂ (LinearMap.range (Matrix.toLin b b P)) : ℂ) :=
    LinearMap.trace_eq_finrank_range_of_isIdempotentElem (hP.map (Matrix.toLinAlgEquiv b))
  rw [Matrix.trace_toLin_eq] at htr; rw [htr]; congr 1
  exact (Matrix.rank_eq_finrank_range_toLin P b b).symm.trans
    (Matrix.rank_eq_finrank_range_toEuclideanLin P)

/-- Dimension-trace formula for `reynoldsProjector W`: its trace equals the `ℂ`-dimension of the
`W`-invariant subspace `LinearMap.range (toEuclideanLin (reynoldsProjector W))`. -/
theorem trace_reynoldsProjector {H K : Type*} [Group H] [Fintype H] [Fintype K] [DecidableEq K]
    {W : H → Matrix K K ℂ} (hW_mul : ∀ h₁ h₂ : H, W (h₁ * h₂) = W h₁ * W h₂) :
    (reynoldsProjector W).trace =
      (Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin (reynoldsProjector W))) : ℂ) :=
  trace_eq_finrank_range_toEuclideanLin_of_isIdempotentElem
    (isIdempotentElem_reynoldsProjector hW_mul)

/-- Single-element twisted step operator `(2 : ℂ)⁻¹ • (W h * (1 + T))`. -/
noncomputable def twistedStep {H K : Type*} [Fintype K] [DecidableEq K] (W : H → Matrix K K ℂ)
    (T : Matrix K K ℂ) (h : H) : Matrix K K ℂ :=
  (2 : ℂ)⁻¹ • (W h * (1 + T))

/-- Definitional expansion of `PaperLib.Antiunitary.twistedStep`. -/
theorem twistedStep_def {H K : Type*} [Fintype K] [DecidableEq K] (W : H → Matrix K K ℂ)
    (T : Matrix K K ℂ) (h : H) :
    twistedStep W T h = (2 : ℂ)⁻¹ • (W h * (1 + T)) := (rfl)

/-- The **twisted group-averaged projector**
`twistedProjector W T = (2 : ℂ)⁻¹ • (reynoldsProjector W * (1 + T))`. -/
noncomputable def twistedProjector {H K : Type*} [Fintype H] [Fintype K] [DecidableEq K]
    (W : H → Matrix K K ℂ) (T : Matrix K K ℂ) : Matrix K K ℂ :=
  (2 : ℂ)⁻¹ • (reynoldsProjector W * (1 + T))

/-- Definitional expansion of `PaperLib.Antiunitary.twistedProjector`. -/
theorem twistedProjector_def {H K : Type*} [Fintype H] [Fintype K] [DecidableEq K]
    (W : H → Matrix K K ℂ) (T : Matrix K K ℂ) :
    twistedProjector W T = (2 : ℂ)⁻¹ • (reynoldsProjector W * (1 + T)) := (rfl)

/-- Group-sum decomposition `twistedProjector W T = (|H| : ℂ)⁻¹ • ∑ h : H, twistedStep W T h`. -/
theorem twistedProjector_eq_sum_twistedStep {H K : Type*} [Fintype H] [Fintype K] [DecidableEq K]
    (W : H → Matrix K K ℂ) (T : Matrix K K ℂ) :
    twistedProjector W T = (Fintype.card H : ℂ)⁻¹ • ∑ h : H, twistedStep W T h := by
  simp only [twistedProjector_def, reynoldsProjector_def, twistedStep_def, Matrix.smul_mul,
    Matrix.sum_mul, Finset.smul_sum, smul_smul, mul_comm]

/-- Left invariance `W h * twistedProjector W T = twistedProjector W T`. -/
theorem mul_twistedProjector {H K : Type*} [Group H] [Fintype H] [Fintype K] [DecidableEq K]
    {W : H → Matrix K K ℂ} (hW_mul : ∀ h₁ h₂ : H, W (h₁ * h₂) = W h₁ * W h₂)
    (T : Matrix K K ℂ) (h : H) :
    W h * twistedProjector W T = twistedProjector W T := by
  rw [twistedProjector_def, Matrix.mul_smul, ← Matrix.mul_assoc, mul_reynoldsProjector hW_mul]

/-- Left absorption `reynoldsProjector W * twistedProjector W T = twistedProjector W T`. -/
theorem reynoldsProjector_mul_twistedProjector {H K : Type*} [Group H] [Fintype H] [Fintype K]
    [DecidableEq K] {W : H → Matrix K K ℂ} (hW_mul : ∀ h₁ h₂ : H, W (h₁ * h₂) = W h₁ * W h₂)
    (T : Matrix K K ℂ) :
    reynoldsProjector W * twistedProjector W T = twistedProjector W T := by
  rw [twistedProjector_def, Matrix.mul_smul, ← Matrix.mul_assoc, reynoldsProjector_mul_self hW_mul]

/-- **Bijection criterion for `Commute (reynoldsProjector W) T`**: if `T` intertwines `W` up to a
bijection `φ : H → H` (`∀ h, T * W h = W (φ h) * T`), then `reynoldsProjector W` commutes with
`T`. -/
theorem commute_reynoldsProjector_of_bijective {H K : Type*} [Fintype H] [Fintype K]
    {W : H → Matrix K K ℂ} {T : Matrix K K ℂ} {φ : H → H} (hφ : Function.Bijective φ)
    (hinter : ∀ h : H, T * W h = W (φ h) * T) :
    Commute (reynoldsProjector W) T := by
  rw [commute_iff_eq, reynoldsProjector_def, Matrix.smul_mul, Matrix.mul_smul]
  congr 1; rw [Matrix.sum_mul, Matrix.mul_sum]; simp_rw [hinter]
  exact (Equiv.sum_comp (Equiv.ofBijective φ hφ) fun h ↦ W h * T).symm

/-- **Conjugation criterion for `Commute (reynoldsProjector W) T`** on an index-`2` unitary
subgroup `H ≤ G`: if `T * W h = W (conjElement T₀ h) * T` for all `h : H`, then
`Commute (reynoldsProjector W) T`. -/
theorem commute_reynoldsProjector_of_conjElement {G K : Type*} [Group G] {H : Subgroup G}
    [Fintype H] [Fintype K] (hH : H.index = 2) (T₀ : G) {W : H → Matrix K K ℂ} {T : Matrix K K ℂ}
    (hinter : ∀ h : H,
      T * W h = W ⟨conjElement T₀ h, (conjElement_mem_iff hH T₀ h).mpr h.2⟩ * T) :
    Commute (reynoldsProjector W) T := by
  let φ : H → H := fun h ↦ ⟨conjElement T₀ h, (conjElement_mem_iff hH T₀ h).mpr h.2⟩
  have hφ : Function.Bijective φ :=
    ⟨fun h₁ h₂ heq ↦ Subtype.ext ((conjElement_bijective T₀).1 (congrArg Subtype.val heq)),
      fun h ↦ ⟨⟨conjElement T₀⁻¹ h, (conjElement_mem_iff hH T₀⁻¹ h).mpr h.2⟩,
        Subtype.ext (conjElement_inv_conjElement T₀ h)⟩⟩
  exact commute_reynoldsProjector_of_bijective hφ hinter

/-- **Idempotence of `twistedProjector W T`** when `T * T = W σ` (`σ ∈ H`) and
`Commute (reynoldsProjector W) T`. -/
theorem twistedProjector_mul_self {H K : Type*} [Group H] [Fintype H] [Fintype K] [DecidableEq K]
    {W : H → Matrix K K ℂ} (hW_mul : ∀ h₁ h₂ : H, W (h₁ * h₂) = W h₁ * W h₂)
    {T : Matrix K K ℂ} {σ : H} (hT_sq : T * T = W σ)
    (hcomm : Commute (reynoldsProjector W) T) :
    twistedProjector W T * twistedProjector W T = twistedProjector W T := by
  let P := reynoldsProjector W
  have hPP : P * P = P := reynoldsProjector_mul_self hW_mul
  have hPT2 : P * (T * T) = P := by rw [hT_sq]; exact reynoldsProjector_mul hW_mul σ
  have h1TP : (1 + T) * P = P * (1 + T) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hcomm.eq]
  calc twistedProjector W T * twistedProjector W T
      = ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) • ((P * ((1 + T) * P)) * (1 + T)) := by
        simp only [twistedProjector_def, P, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.mul_assoc]
    _ = ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) • ((P * P) * ((1 + T) * (1 + T))) := by
        rw [h1TP, ← Matrix.mul_assoc P P (1 + T), Matrix.mul_assoc (P * P)]
    _ = ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) • (P * ((1 + T) * (1 + T))) := by rw [hPP]
    _ = ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) • ((2 : ℂ) • (P * (1 + T))) := by
        congr 1
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hPT2, two_smul]
        abel
    _ = twistedProjector W T := by
        rw [smul_smul, mul_assoc, inv_mul_cancel₀ two_ne_zero, mul_one]; rfl

/-- `twistedProjector W T` is idempotent (`IsIdempotentElem`) when `T * T = W σ` and
`Commute (reynoldsProjector W) T`. -/
theorem isIdempotentElem_twistedProjector {H K : Type*} [Group H] [Fintype H] [Fintype K]
    [DecidableEq K] {W : H → Matrix K K ℂ} (hW_mul : ∀ h₁ h₂ : H, W (h₁ * h₂) = W h₁ * W h₂)
    {T : Matrix K K ℂ} {σ : H} (hT_sq : T * T = W σ)
    (hcomm : Commute (reynoldsProjector W) T) :
    IsIdempotentElem (twistedProjector W T) :=
  twistedProjector_mul_self hW_mul hT_sq hcomm

/-- **Hermiticity of `twistedProjector W T`** when `W` and `T` are unitary, `T * T = W σ`, and
`Commute (reynoldsProjector W) T`. -/
theorem isHermitian_twistedProjector {H K : Type*} [Group H] [Fintype H] [Fintype K]
    [DecidableEq K] {W : H → Matrix K K ℂ} (hW_one : W 1 = 1)
    (hW_mul : ∀ h₁ h₂ : H, W (h₁ * h₂) = W h₁ * W h₂)
    (hW_unit : ∀ h : H, W h ∈ Matrix.unitaryGroup K ℂ) {T : Matrix K K ℂ}
    (hT_unit : T ∈ Matrix.unitaryGroup K ℂ) {σ : H} (hT_sq : T * T = W σ)
    (hcomm : Commute (reynoldsProjector W) T) :
    (twistedProjector W T).IsHermitian := by
  let P := reynoldsProjector W
  have hPH : Pᴴ = P := isHermitian_reynoldsProjector hW_one hW_mul hW_unit
  have hTL : Tᴴ * T = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hT_unit
  have hPT2 : P = T * (T * P) := by
    calc P = P * W σ := (reynoldsProjector_mul hW_mul σ).symm
      _ = P * (T * T) := by rw [← hT_sq]
      _ = (P * T) * T := (Matrix.mul_assoc P T T).symm
      _ = (T * P) * T := by rw [hcomm.eq]
      _ = T * (P * T) := Matrix.mul_assoc T P T
      _ = T * (T * P) := by rw [hcomm.eq]
  have hPT_herm : (P * T)ᴴ = P * T := by
    calc (P * T)ᴴ = Tᴴ * Pᴴ := Matrix.conjTranspose_mul P T
      _ = Tᴴ * P := by rw [hPH]
      _ = Tᴴ * (T * (T * P)) := by nth_rw 1 [hPT2]
      _ = (Tᴴ * T) * (T * P) := (Matrix.mul_assoc _ _ _).symm
      _ = T * P := by rw [hTL, Matrix.one_mul]
      _ = P * T := hcomm.symm.eq
  rw [Matrix.IsHermitian, twistedProjector_def, Matrix.conjTranspose_smul, Matrix.mul_add,
    Matrix.mul_one, Matrix.conjTranspose_add, hPH, hPT_herm]
  have hstar : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
  rw [hstar]

/-- **Pointwise twisted-step fixed-point equivalence**: assuming only `W 1 = 1`,
`(∀ h : H, twistedStep W T h *ᵥ v = v) ↔ (∀ h : H, W h *ᵥ v = v) ∧ T *ᵥ v = v`. -/
theorem forall_twistedStep_mulVec_eq_iff {H K : Type*} [One H] [Fintype K] [DecidableEq K]
    {W : H → Matrix K K ℂ} (hW_one : W 1 = 1) (T : Matrix K K ℂ) (v : K → ℂ) :
    (∀ h : H, twistedStep W T h *ᵥ v = v) ↔ (∀ h : H, W h *ᵥ v = v) ∧ T *ᵥ v = v := by
  refine ⟨fun hall ↦ ?_, fun ⟨hW, hT⟩ h ↦ ?_⟩
  · have h1 := hall 1
    rw [twistedStep_def, hW_one, Matrix.one_mul, Matrix.smul_mulVec, Matrix.add_mulVec,
      Matrix.one_mulVec] at h1
    have hsum : v + T *ᵥ v = v + v := by
      have h2 := congrArg ((2 : ℂ) • ·) h1
      rwa [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, two_smul] at h2
    have hTv : T *ᵥ v = v := add_left_cancel hsum
    refine ⟨fun h ↦ ?_, hTv⟩
    have hh := hall h
    rwa [twistedStep_def, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Matrix.add_mulVec,
      Matrix.one_mulVec, hTv, ← two_smul ℂ v, Matrix.mulVec_smul, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul] at hh
  · rw [twistedStep_def, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Matrix.add_mulVec,
      Matrix.one_mulVec, hT, ← two_smul ℂ v, Matrix.mulVec_smul, hW h, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]

/-- **Group-averaged `twistedProjector` fixed-point equivalence**: when
`Commute (reynoldsProjector W) T`, `twistedProjector W T *ᵥ v = v` holds if and only if
`(∀ h : H, W h *ᵥ v = v) ∧ T *ᵥ v = v`. -/
theorem twistedProjector_mulVec_eq_iff {H K : Type*} [Group H] [Fintype H] [Fintype K]
    [DecidableEq K] {W : H → Matrix K K ℂ} (hW_mul : ∀ h₁ h₂ : H, W (h₁ * h₂) = W h₁ * W h₂)
    {T : Matrix K K ℂ} (hcomm : Commute (reynoldsProjector W) T) (v : K → ℂ) :
    twistedProjector W T *ᵥ v = v ↔ (∀ h : H, W h *ᵥ v = v) ∧ T *ᵥ v = v := by
  refine ⟨fun hv ↦ ?_, fun ⟨hW, hT⟩ ↦ ?_⟩
  · have hPv : reynoldsProjector W *ᵥ v = v := by
      calc reynoldsProjector W *ᵥ v
          = reynoldsProjector W *ᵥ (twistedProjector W T *ᵥ v) := by rw [hv]
        _ = (reynoldsProjector W * twistedProjector W T) *ᵥ v := Matrix.mulVec_mulVec v _ _
        _ = twistedProjector W T *ᵥ v := by rw [reynoldsProjector_mul_twistedProjector hW_mul]
        _ = v := hv
    have hWv : ∀ h : H, W h *ᵥ v = v := (reynoldsProjector_mulVec_eq_iff hW_mul v).mp hPv
    have h1TP : reynoldsProjector W * (1 + T) = (1 + T) * reynoldsProjector W := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hcomm.eq]
    have hv' : (2 : ℂ)⁻¹ • (v + T *ᵥ v) = v := by
      calc (2 : ℂ)⁻¹ • (v + T *ᵥ v)
          = (2 : ℂ)⁻¹ • ((1 + T) *ᵥ (reynoldsProjector W *ᵥ v)) := by
            rw [hPv, Matrix.add_mulVec, Matrix.one_mulVec]
        _ = (2 : ℂ)⁻¹ • (((1 + T) * reynoldsProjector W) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = twistedProjector W T *ᵥ v := by
            rw [← h1TP, ← Matrix.smul_mulVec, ← twistedProjector_def]
        _ = v := hv
    have hsum : v + T *ᵥ v = v + v := by
      have h2 := congrArg ((2 : ℂ) • ·) hv'
      rwa [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, two_smul] at h2
    exact ⟨hWv, add_left_cancel hsum⟩
  · have hPv : reynoldsProjector W *ᵥ v = v := (reynoldsProjector_mulVec_eq_iff hW_mul v).mpr hW
    rw [twistedProjector_def, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Matrix.add_mulVec,
      Matrix.one_mulVec, hT, ← two_smul ℂ v, Matrix.mulVec_smul, hPv, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]

/-- Characterization of the Euclidean range of `twistedProjector W T` as the joint `W`- and
`T`-invariant subspace. -/
theorem mem_range_toEuclideanLin_twistedProjector_iff {H K : Type*} [Group H] [Fintype H]
    [Fintype K] [DecidableEq K] {W : H → Matrix K K ℂ}
    (hW_mul : ∀ h₁ h₂ : H, W (h₁ * h₂) = W h₁ * W h₂) {T : Matrix K K ℂ} {σ : H}
    (hT_sq : T * T = W σ) (hcomm : Commute (reynoldsProjector W) T) (v : EuclideanSpace ℂ K) :
    v ∈ LinearMap.range (Matrix.toEuclideanLin (twistedProjector W T)) ↔
      (∀ h : H, W h *ᵥ v.ofLp = v.ofLp) ∧ T *ᵥ v.ofLp = v.ofLp := by
  rw [mem_range_toEuclideanLin_iff_of_isIdempotentElem
    (isIdempotentElem_twistedProjector hW_mul hT_sq hcomm),
    twistedProjector_mulVec_eq_iff hW_mul hcomm]

/-- **Dimension-trace formula for `twistedProjector W T`**: its matrix trace equals the complex
dimension of its joint `W`- and `T`-invariant range. -/
theorem trace_twistedProjector {H K : Type*} [Group H] [Fintype H] [Fintype K] [DecidableEq K]
    {W : H → Matrix K K ℂ} (hW_mul : ∀ h₁ h₂ : H, W (h₁ * h₂) = W h₁ * W h₂)
    {T : Matrix K K ℂ} {σ : H} (hT_sq : T * T = W σ)
    (hcomm : Commute (reynoldsProjector W) T) :
    (twistedProjector W T).trace =
      (Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin (twistedProjector W T))) : ℂ) :=
  trace_eq_finrank_range_toEuclideanLin_of_isIdempotentElem
    (isIdempotentElem_twistedProjector hW_mul hT_sq hcomm)

/-- Explicit character-sum expansion of `(twistedProjector W T).trace`. -/
theorem trace_twistedProjector_eq {H K : Type*} [Fintype H] [Fintype K] [DecidableEq K]
    (W : H → Matrix K K ℂ) (T : Matrix K K ℂ) :
    (twistedProjector W T).trace =
      (2 * Fintype.card H : ℂ)⁻¹ * ∑ h : H, ((W h).trace + (W h * T).trace) := by
  rw [twistedProjector_eq_sum_twistedStep, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  simp only [twistedStep_def, Matrix.mul_add, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_add,
    smul_eq_mul, ← Finset.mul_sum, mul_inv]
  ring

/-- The **anti-unitary operator** `v ↦ WithLp.toLp 2 (V *ᵥ (star ∘ v.ofLp))` on
`EuclideanSpace ℂ K` attached to a matrix `V : Matrix K K ℂ`. -/
def antiunitaryOp {K : Type*} [Fintype K] (V : Matrix K K ℂ) (v : EuclideanSpace ℂ K) :
    EuclideanSpace ℂ K :=
  WithLp.toLp 2 (V *ᵥ (star ∘ v.ofLp))

/-- Definitional expansion of `PaperLib.Antiunitary.antiunitaryOp`. -/
theorem antiunitaryOp_def {K : Type*} [Fintype K] (V : Matrix K K ℂ) (v : EuclideanSpace ℂ K) :
    antiunitaryOp V v = WithLp.toLp 2 (V *ᵥ (star ∘ v.ofLp)) := (rfl)

/-- Underlying coordinate formula `(antiunitaryOp V v).ofLp = V *ᵥ (star ∘ v.ofLp)`. -/
@[simp, grind =]
theorem ofLp_antiunitaryOp {K : Type*} [Fintype K] (V : Matrix K K ℂ) (v : EuclideanSpace ℂ K) :
    (antiunitaryOp V v).ofLp = V *ᵥ (star ∘ v.ofLp) := (rfl)

/-- `antiunitaryOp V` maps `0` to `0`. -/
@[simp]
theorem antiunitaryOp_zero {K : Type*} [Fintype K] (V : Matrix K K ℂ) :
    antiunitaryOp V 0 = 0 := by
  ext k; simp [antiunitaryOp_def]

/-- `antiunitaryOp V` is additive. -/
@[simp]
theorem antiunitaryOp_add {K : Type*} [Fintype K] (V : Matrix K K ℂ)
    (v w : EuclideanSpace ℂ K) :
    antiunitaryOp V (v + w) = antiunitaryOp V v + antiunitaryOp V w := by
  ext k; simp [antiunitaryOp_def, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]

/-- `antiunitaryOp V` is conjugate-linear over `ℂ`. -/
@[simp]
theorem antiunitaryOp_smul {K : Type*} [Fintype K] (V : Matrix K K ℂ) (c : ℂ)
    (v : EuclideanSpace ℂ K) :
    antiunitaryOp V (c • v) = star c • antiunitaryOp V v := by
  ext k; simp [antiunitaryOp_def, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

/-- `antiunitaryOp V` commutes with negation. -/
@[simp]
theorem antiunitaryOp_neg {K : Type*} [Fintype K] (V : Matrix K K ℂ) (v : EuclideanSpace ℂ K) :
    antiunitaryOp V (-v) = -antiunitaryOp V v := by
  rw [← neg_one_smul ℂ v, antiunitaryOp_smul, star_neg, star_one, neg_one_smul]

/-- `antiunitaryOp V` preserves subtraction. -/
@[simp]
theorem antiunitaryOp_sub {K : Type*} [Fintype K] (V : Matrix K K ℂ)
    (v w : EuclideanSpace ℂ K) :
    antiunitaryOp V (v - w) = antiunitaryOp V v - antiunitaryOp V w := by
  rw [sub_eq_add_neg, antiunitaryOp_add, antiunitaryOp_neg, sub_eq_add_neg]

/-- `antiunitaryOp V` is `ℝ`-linear. -/
@[simp]
theorem antiunitaryOp_real_smul {K : Type*} [Fintype K] (V : Matrix K K ℂ) (r : ℝ)
    (v : EuclideanSpace ℂ K) :
    antiunitaryOp V (r • v) = r • antiunitaryOp V v := by
  rw [← Complex.coe_smul, antiunitaryOp_smul, Complex.star_def, Complex.conj_ofReal,
    Complex.coe_smul]

/-- Composing `antiunitaryOp V₁` with `antiunitaryOp V₂` gives linear multiplication by
`V₁ * V₂.map star`. -/
@[simp]
theorem antiunitaryOp_antiunitaryOp {K : Type*} [Fintype K] (V₁ V₂ : Matrix K K ℂ)
    (v : EuclideanSpace ℂ K) :
    antiunitaryOp V₁ (antiunitaryOp V₂ v) =
      WithLp.toLp 2 ((V₁ * V₂.map star) *ᵥ v.ofLp) := by
  apply PiLp.ext; intro k
  have hstar : (star ∘ (antiunitaryOp V₂ v).ofLp) = V₂.map star *ᵥ v.ofLp := by
    ext j; simp [Matrix.mulVec, dotProduct]
  rw [ofLp_antiunitaryOp, hstar, Matrix.mulVec_mulVec]

private lemma antiunitaryOp_sum_smul {K ι : Type*} [Fintype K] (s : Finset ι) (V : Matrix K K ℂ)
    (c : ι → ℂ) (f : ι → EuclideanSpace ℂ K) :
    antiunitaryOp V (∑ i ∈ s, c i • f i) = ∑ i ∈ s, star (c i) • antiunitaryOp V (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- When `V ∈ unitaryGroup K ℂ`, `antiunitaryOp V` conjugates complex inner products:
`⟪antiunitaryOp V v, antiunitaryOp V w⟫_ℂ = star ⟪v, w⟫_ℂ`. -/
theorem inner_antiunitaryOp {K : Type*} [Fintype K] [DecidableEq K] {V : Matrix K K ℂ}
    (hV : V ∈ Matrix.unitaryGroup K ℂ) (v w : EuclideanSpace ℂ K) :
    ⟪antiunitaryOp V v, antiunitaryOp V w⟫_ℂ = star ⟪v, w⟫_ℂ := by
  let u₁ : EuclideanSpace ℂ K := WithLp.toLp 2 (star ∘ v.ofLp)
  let u₂ : EuclideanSpace ℂ K := WithLp.toLp 2 (star ∘ w.ofLp)
  have hVL : Vᴴ * V = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV
  have hiso : ⟪V.toEuclideanLin u₁, V.toEuclideanLin u₂⟫_ℂ = ⟪u₁, u₂⟫_ℂ := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change ⟪u₁, (Matrix.toLpLin 2 2 Vᴴ ∘ₗ Matrix.toLpLin 2 2 V) u₂⟫_ℂ = ⟪u₁, u₂⟫_ℂ
    rw [← Matrix.toLpLin_mul_same, hVL, Matrix.toLpLin_one, LinearMap.id_apply]
  change ⟪V.toEuclideanLin u₁, V.toEuclideanLin u₂⟫_ℂ = star ⟪v, w⟫_ℂ
  rw [hiso]
  simp only [PiLp.inner_apply, RCLike.inner_apply, u₁, u₂, Function.comp_apply, Complex.star_def,
    map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- The **real fixed subspace** `{v ∈ S | antiunitaryOp V v = v}` of `antiunitaryOp V` inside a
complex subspace `S : Submodule ℂ (EuclideanSpace ℂ K)`. -/
def antiunitaryFixedSubspace {K : Type*} [Fintype K] (V : Matrix K K ℂ)
    (S : Submodule ℂ (EuclideanSpace ℂ K)) : Submodule ℝ (EuclideanSpace ℂ K) where
  carrier := {v : EuclideanSpace ℂ K | v ∈ S ∧ antiunitaryOp V v = v}
  zero_mem' := ⟨S.zero_mem, antiunitaryOp_zero V⟩
  add_mem' {v w} hv hw := ⟨S.add_mem hv.1 hw.1, by rw [antiunitaryOp_add, hv.2, hw.2]⟩
  smul_mem' r {v} hv := ⟨by rw [← Complex.coe_smul]; exact S.smul_mem _ hv.1,
    by rw [antiunitaryOp_real_smul, hv.2]⟩

/-- Definitional expansion of `PaperLib.Antiunitary.antiunitaryFixedSubspace`. -/
theorem antiunitaryFixedSubspace_def {K : Type*} [Fintype K] (V : Matrix K K ℂ)
    (S : Submodule ℂ (EuclideanSpace ℂ K)) :
    (antiunitaryFixedSubspace V S : Set (EuclideanSpace ℂ K)) =
      {v : EuclideanSpace ℂ K | v ∈ S ∧ antiunitaryOp V v = v} := (rfl)

/-- Membership characterization for `PaperLib.Antiunitary.antiunitaryFixedSubspace`. -/
@[grind =]
theorem mem_antiunitaryFixedSubspace_iff {K : Type*} [Fintype K] (V : Matrix K K ℂ)
    (S : Submodule ℂ (EuclideanSpace ℂ K)) (v : EuclideanSpace ℂ K) :
    v ∈ antiunitaryFixedSubspace V S ↔ v ∈ S ∧ antiunitaryOp V v = v := Iff.rfl

/-- **Subspace anti-unitary involution normal form (basis tuning)**: if a complex subspace
`S : Submodule ℂ (EuclideanSpace ℂ K)` is invariant under `antiunitaryOp V`
(`V ∈ unitaryGroup K ℂ`) and `V * V.map star` acts as the identity on `S`, then `S` admits an
orthonormal `ℂ`-basis fixed pointwise by `antiunitaryOp V`. -/
theorem exists_orthonormalBasis_antiunitaryOp_eq_self {K : Type*} [Fintype K] [DecidableEq K]
    {V : Matrix K K ℂ} (hV : V ∈ Matrix.unitaryGroup K ℂ)
    (S : Submodule ℂ (EuclideanSpace ℂ K)) (hinv : ∀ v ∈ S, antiunitaryOp V v ∈ S)
    (hsq : ∀ v ∈ S, WithLp.toLp 2 ((V * V.map star) *ᵥ v.ofLp) = v) :
    ∃ Δ : OrthonormalBasis (Fin (Module.finrank ℂ S)) ℂ S,
      ∀ i : Fin (Module.finrank ℂ S),
        antiunitaryOp V (Δ i : EuclideanSpace ℂ K) = (Δ i : EuclideanSpace ℂ K) := by
  let n := Module.finrank ℂ S
  let e : OrthonormalBasis (Fin n) ℂ S := stdOrthonormalBasis ℂ S
  let w : Fin n → S := fun j ↦ ⟨antiunitaryOp V (e j : EuclideanSpace ℂ K), hinv _ (e j).2⟩
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ (e.repr (w j)).ofLp i
  have hrepr_theta : ∀ x : S,
      (e.repr ⟨antiunitaryOp V (x : EuclideanSpace ℂ K), hinv _ x.2⟩).ofLp =
        M *ᵥ (star ∘ (e.repr x).ofLp) := fun x ↦ by
    have hx_coe : (x : EuclideanSpace ℂ K) =
        ∑ j : Fin n, (e.repr x).ofLp j • (e j : EuclideanSpace ℂ K) := by
      simpa using congrArg Subtype.val (e.sum_repr x).symm
    have htheta_coe : (⟨antiunitaryOp V (x : EuclideanSpace ℂ K), hinv _ x.2⟩ : S) =
        ∑ j : Fin n, star ((e.repr x).ofLp j) • w j := by
      apply Subtype.ext
      change antiunitaryOp V (x : EuclideanSpace ℂ K) =
        ((∑ j : Fin n, star ((e.repr x).ofLp j) • w j : S) : EuclideanSpace ℂ K)
      rw [hx_coe, antiunitaryOp_sum_smul, Submodule.coe_sum]; rfl
    ext i
    have hi := congrArg (fun u : EuclideanSpace ℂ (Fin n) ↦ u.ofLp i)
      (congrArg e.repr htheta_coe)
    simp only [map_sum, map_smul] at hi
    rw [hi]; simp [Matrix.mulVec, dotProduct, M, mul_comm]
  have hM_unit : M ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]; ext j k
    have hinner : ⟪e.repr (w j), e.repr (w k)⟫_ℂ = (1 : Matrix (Fin n) (Fin n) ℂ) j k := by
      rw [LinearIsometryEquiv.inner_map_map]
      change ⟪antiunitaryOp V (e j : EuclideanSpace ℂ K),
        antiunitaryOp V (e k : EuclideanSpace ℂ K)⟫_ℂ = _
      rw [inner_antiunitaryOp hV]
      have hejk : ⟪(e j : EuclideanSpace ℂ K), (e k : EuclideanSpace ℂ K)⟫_ℂ =
          if j = k then 1 else 0 := e.inner_eq_ite j k
      rw [hejk, Matrix.one_apply]; by_cases hjk : j = k <;> simp [hjk]
    rw [← hinner]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, PiLp.inner_apply, RCLike.inner_apply,
      M, Matrix.of_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hM_sq : M * M.map star = 1 := by
    ext i k
    have hw_sq : (⟨antiunitaryOp V (w k : EuclideanSpace ℂ K), hinv _ (w k).2⟩ : S) = e k := by
      apply Subtype.ext
      change antiunitaryOp V (antiunitaryOp V (e k : EuclideanSpace ℂ K)) = _
      rw [antiunitaryOp_antiunitaryOp]; exact hsq _ (e k).2
    have h1 := congrFun (hrepr_theta (w k)) i
    rw [hw_sq, OrthonormalBasis.repr_self] at h1
    have h2 : (M *ᵥ (star ∘ (e.repr (w k)).ofLp)) i = (M * M.map star) i k := by
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, M]
    rw [← h2, ← h1, Matrix.one_apply]; simp
  obtain ⟨b₀, hb₀⟩ := Matrix.exists_orthonormalBasis_mulVec_conj_eq_self ⟨M, hM_unit⟩ hM_sq
  let Δ : OrthonormalBasis (Fin n) ℂ S := b₀.map e.repr.symm
  refine ⟨Δ, fun j ↦ ?_⟩
  have hΔ_repr : e.repr (Δ j) = b₀ j := by simp [Δ]
  have hfixed_S : (⟨antiunitaryOp V (Δ j : EuclideanSpace ℂ K), hinv _ (Δ j).2⟩ : S) = Δ j := by
    apply e.repr.injective; apply PiLp.ext; intro i
    have hi := congrFun (hrepr_theta (Δ j)) i
    rw [hΔ_repr] at hi ⊢; exact hi.trans (congrFun (hb₀ j) i)
  exact congrArg Subtype.val hfixed_S

/-- Every `ℂ`-orthonormal basis `Δ` of `S` fixed by `antiunitaryOp V` restricts to an `ℝ`-basis of
`antiunitaryFixedSubspace V S`. -/
noncomputable def realBasisOfFixedOrthonormalBasis {K ι : Type*} [Fintype K] [Fintype ι]
    {V : Matrix K K ℂ} {S : Submodule ℂ (EuclideanSpace ℂ K)} (Δ : OrthonormalBasis ι ℂ S)
    (hΔ : ∀ i : ι, antiunitaryOp V (Δ i : EuclideanSpace ℂ K) = (Δ i : EuclideanSpace ℂ K)) :
    Module.Basis ι ℝ (antiunitaryFixedSubspace V S) :=
  Module.Basis.mk
    (v := fun i ↦ ⟨(Δ i : EuclideanSpace ℂ K), (Δ i).2, hΔ i⟩)
    (by
      rw [Fintype.linearIndependent_iff]; intro r hr
      have hrS : (∑ i : ι, (r i : ℂ) • Δ i) = 0 := by
        apply Subtype.ext
        have hval := congrArg Subtype.val hr
        rw [Submodule.coe_sum] at hval; simpa [Submodule.coe_sum, Complex.coe_smul] using hval
      have hli := Fintype.linearIndependent_iff.mp Δ.toBasis.linearIndependent
      exact fun i ↦ Complex.ofReal_eq_zero.mp (hli (fun j ↦ (r j : ℂ)) hrS i))
    (by
      rintro ⟨v, hvS, hvfix⟩ -
      let c : ι → ℂ := fun i ↦ (Δ.repr ⟨v, hvS⟩).ofLp i
      have hv_coe : v = ∑ i : ι, c i • (Δ i : EuclideanSpace ℂ K) := by
        simpa using congrArg Subtype.val (Δ.sum_repr ⟨v, hvS⟩).symm
      have hc_star : ∀ i : ι, star (c i) = c i := by
        have hfix' : (∑ i : ι, star (c i) • Δ i) = ∑ i : ι, c i • Δ i := by
          apply Subtype.ext; simp only [Submodule.coe_sum, SetLike.val_smul]
          calc ∑ i : ι, star (c i) • (Δ i : EuclideanSpace ℂ K)
              = ∑ i : ι, star (c i) • antiunitaryOp V (Δ i : EuclideanSpace ℂ K) := by simp_rw [hΔ]
            _ = antiunitaryOp V v := by rw [hv_coe, antiunitaryOp_sum_smul]
            _ = ∑ i : ι, c i • (Δ i : EuclideanSpace ℂ K) := hvfix.trans hv_coe
        exact Fintype.linearIndependent_iffₛ.mp Δ.toBasis.linearIndependent _ _ hfix'
      have hc_real : ∀ i : ι, c i = ((c i).re : ℂ) := fun i ↦ by
        have him : (c i).im = 0 := Complex.conj_eq_iff_im.mp (hc_star i)
        apply Complex.ext <;> simp [him]
      have hv_eq : (⟨v, hvS, hvfix⟩ : antiunitaryFixedSubspace V S) =
          ∑ i : ι, (c i).re • ⟨(Δ i : EuclideanSpace ℂ K), (Δ i).2, hΔ i⟩ := by
        apply Subtype.ext
        change v = ((∑ i : ι, (c i).re •
          (⟨(Δ i : EuclideanSpace ℂ K), (Δ i).2, hΔ i⟩ : antiunitaryFixedSubspace V S) :
            antiunitaryFixedSubspace V S) : EuclideanSpace ℂ K)
        rw [Submodule.coe_sum, hv_coe]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change c i • (Δ i : EuclideanSpace ℂ K) = (c i).re • (Δ i : EuclideanSpace ℂ K)
        rw [← Complex.coe_smul, ← hc_real]
      rw [hv_eq]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

/-- Evaluation of `PaperLib.Antiunitary.realBasisOfFixedOrthonormalBasis` on basis index `i`. -/
@[simp, grind =]
theorem coe_realBasisOfFixedOrthonormalBasis_apply {K ι : Type*} [Fintype K] [Fintype ι]
    {V : Matrix K K ℂ} {S : Submodule ℂ (EuclideanSpace ℂ K)} (Δ : OrthonormalBasis ι ℂ S)
    (hΔ : ∀ i : ι, antiunitaryOp V (Δ i : EuclideanSpace ℂ K) = (Δ i : EuclideanSpace ℂ K))
    (i : ι) :
    ((realBasisOfFixedOrthonormalBasis Δ hΔ i : antiunitaryFixedSubspace V S) :
      EuclideanSpace ℂ K) = (Δ i : EuclideanSpace ℂ K) := by
  simp [realBasisOfFixedOrthonormalBasis]

/-- Existence of an `ℝ`-basis of `antiunitaryFixedSubspace V S` indexed by
`Fin (Module.finrank ℂ S)`. -/
theorem exists_realBasis_antiunitaryFixedSubspace {K : Type*} [Fintype K] [DecidableEq K]
    {V : Matrix K K ℂ} (hV : V ∈ Matrix.unitaryGroup K ℂ)
    (S : Submodule ℂ (EuclideanSpace ℂ K)) (hinv : ∀ v ∈ S, antiunitaryOp V v ∈ S)
    (hsq : ∀ v ∈ S, WithLp.toLp 2 ((V * V.map star) *ᵥ v.ofLp) = v) :
    Nonempty (Module.Basis (Fin (Module.finrank ℂ S)) ℝ (antiunitaryFixedSubspace V S)) := by
  obtain ⟨Δ, hΔ⟩ := exists_orthonormalBasis_antiunitaryOp_eq_self hV S hinv hsq
  exact ⟨realBasisOfFixedOrthonormalBasis Δ hΔ⟩

/-- **Real-to-complex dimension identity**: under an anti-unitary involution on `S`,
`Module.finrank ℝ (antiunitaryFixedSubspace V S) = Module.finrank ℂ S`. -/
theorem finrank_real_antiunitaryFixedSubspace_eq {K : Type*} [Fintype K] [DecidableEq K]
    {V : Matrix K K ℂ} (hV : V ∈ Matrix.unitaryGroup K ℂ)
    (S : Submodule ℂ (EuclideanSpace ℂ K)) (hinv : ∀ v ∈ S, antiunitaryOp V v ∈ S)
    (hsq : ∀ v ∈ S, WithLp.toLp 2 ((V * V.map star) *ᵥ v.ofLp) = v) :
    Module.finrank ℝ (antiunitaryFixedSubspace V S) = Module.finrank ℂ S := by
  obtain ⟨b⟩ := exists_realBasis_antiunitaryFixedSubspace hV S hinv hsq
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

/-- Canonical `ℝ`-linear direct-sum decomposition
`(antiunitaryFixedSubspace V S × antiunitaryFixedSubspace V S) ≃ₗ[ℝ] S.restrictScalars ℝ`
sending `(x, y) ↦ x + i • y` (`S = S_real ⊕ i • S_real`). -/
noncomputable def antiunitaryFixedDecompEquiv {K : Type*} [Fintype K] (V : Matrix K K ℂ)
    (S : Submodule ℂ (EuclideanSpace ℂ K)) (hinv : ∀ v ∈ S, antiunitaryOp V v ∈ S)
    (hsq : ∀ v ∈ S, WithLp.toLp 2 ((V * V.map star) *ᵥ v.ofLp) = v) :
    (antiunitaryFixedSubspace V S × antiunitaryFixedSubspace V S) ≃ₗ[ℝ] S.restrictScalars ℝ where
  toFun p := ⟨(p.1 : EuclideanSpace ℂ K) + Complex.I • (p.2 : EuclideanSpace ℂ K),
    S.add_mem p.1.2.1 (S.smul_mem Complex.I p.2.2.1)⟩
  invFun v :=
    (⟨(2 : ℝ)⁻¹ • ((v : EuclideanSpace ℂ K) + antiunitaryOp V v),
        by rw [← Complex.coe_smul]; exact S.smul_mem _ (S.add_mem v.2 (hinv v v.2)),
        by rw [antiunitaryOp_real_smul, antiunitaryOp_add, antiunitaryOp_antiunitaryOp, hsq v v.2,
            add_comm]⟩,
      ⟨(2 : ℝ)⁻¹ • (-(Complex.I • ((v : EuclideanSpace ℂ K) - antiunitaryOp V v))),
        by rw [← Complex.coe_smul]
           exact S.smul_mem _ (S.neg_mem (S.smul_mem Complex.I (S.sub_mem v.2 (hinv v v.2)))),
        by rw [antiunitaryOp_real_smul, antiunitaryOp_neg, antiunitaryOp_smul, antiunitaryOp_sub,
            antiunitaryOp_antiunitaryOp, hsq v v.2, Complex.star_def, Complex.conj_I, neg_smul,
            neg_neg, ← neg_sub (v : EuclideanSpace ℂ K), smul_neg]⟩)
  left_inv := fun ⟨x, y⟩ ↦ by
    have htheta :
        antiunitaryOp V ((x : EuclideanSpace ℂ K) + Complex.I • (y : EuclideanSpace ℂ K)) =
          (x : EuclideanSpace ℂ K) - Complex.I • (y : EuclideanSpace ℂ K) := by
      rw [antiunitaryOp_add, antiunitaryOp_smul, x.2.2, y.2.2, Complex.star_def, Complex.conj_I,
        neg_smul, sub_eq_add_neg]
    apply Prod.ext <;> apply Subtype.ext
    · change (2 : ℝ)⁻¹ • (((x : EuclideanSpace ℂ K) + Complex.I • (y : EuclideanSpace ℂ K)) +
          antiunitaryOp V ((x : EuclideanSpace ℂ K) + Complex.I • (y : EuclideanSpace ℂ K))) =
        (x : EuclideanSpace ℂ K)
      rw [htheta]
      have hadd : (x : EuclideanSpace ℂ K) + Complex.I • (y : EuclideanSpace ℂ K) +
          ((x : EuclideanSpace ℂ K) - Complex.I • (y : EuclideanSpace ℂ K)) =
          (2 : ℝ) • (x : EuclideanSpace ℂ K) := by rw [two_smul]; abel
      rw [hadd, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    · change (2 : ℝ)⁻¹ • (-(Complex.I • (((x : EuclideanSpace ℂ K) +
          Complex.I • (y : EuclideanSpace ℂ K)) -
            antiunitaryOp V ((x : EuclideanSpace ℂ K) + Complex.I • (y : EuclideanSpace ℂ K))))) =
        (y : EuclideanSpace ℂ K)
      rw [htheta]
      have hsub : (x : EuclideanSpace ℂ K) + Complex.I • (y : EuclideanSpace ℂ K) -
          ((x : EuclideanSpace ℂ K) - Complex.I • (y : EuclideanSpace ℂ K)) =
          (2 : ℝ) • (Complex.I • (y : EuclideanSpace ℂ K)) := by rw [two_smul]; abel
      rw [hsub, ← Complex.coe_smul (2 : ℝ), smul_comm Complex.I, Complex.coe_smul, smul_smul,
        Complex.I_mul_I, neg_one_smul, smul_neg (2 : ℝ), neg_neg, smul_smul,
        inv_mul_cancel₀ two_ne_zero, one_smul]
  right_inv v := by
    apply Subtype.ext
    change (2 : ℝ)⁻¹ • ((v : EuclideanSpace ℂ K) + antiunitaryOp V v) +
        Complex.I • ((2 : ℝ)⁻¹ • (-(Complex.I • ((v : EuclideanSpace ℂ K) - antiunitaryOp V v)))) =
      (v : EuclideanSpace ℂ K)
    rw [← Complex.coe_smul (2 : ℝ)⁻¹, ← Complex.coe_smul (2 : ℝ)⁻¹, smul_comm Complex.I,
      smul_neg, smul_smul Complex.I, Complex.I_mul_I, neg_one_smul, neg_neg, ← smul_add]
    have hsum : ((v : EuclideanSpace ℂ K) + antiunitaryOp V v) +
        ((v : EuclideanSpace ℂ K) - antiunitaryOp V v) = (2 : ℂ) • (v : EuclideanSpace ℂ K) := by
      rw [two_smul]; abel
    rw [hsum, smul_smul]; push_cast; rw [inv_mul_cancel₀ two_ne_zero, one_smul]
  map_add' p q := by
    apply Subtype.ext
    change ((p.1 : EuclideanSpace ℂ K) + (q.1 : EuclideanSpace ℂ K)) +
        Complex.I • ((p.2 : EuclideanSpace ℂ K) + (q.2 : EuclideanSpace ℂ K)) =
      ((p.1 : EuclideanSpace ℂ K) + Complex.I • (p.2 : EuclideanSpace ℂ K)) +
        ((q.1 : EuclideanSpace ℂ K) + Complex.I • (q.2 : EuclideanSpace ℂ K))
    rw [smul_add]; abel
  map_smul' r p := by
    apply Subtype.ext
    change r • (p.1 : EuclideanSpace ℂ K) + Complex.I • (r • (p.2 : EuclideanSpace ℂ K)) =
      r • ((p.1 : EuclideanSpace ℂ K) + Complex.I • (p.2 : EuclideanSpace ℂ K))
    rw [smul_add, ← Complex.coe_smul r (p.2 : EuclideanSpace ℂ K), smul_comm Complex.I,
      Complex.coe_smul]

/-- Evaluation of `PaperLib.Antiunitary.antiunitaryFixedDecompEquiv` on `(x, y)`. -/
@[simp, grind =]
theorem coe_antiunitaryFixedDecompEquiv_apply {K : Type*} [Fintype K] (V : Matrix K K ℂ)
    (S : Submodule ℂ (EuclideanSpace ℂ K)) (hinv : ∀ v ∈ S, antiunitaryOp V v ∈ S)
    (hsq : ∀ v ∈ S, WithLp.toLp 2 ((V * V.map star) *ᵥ v.ofLp) = v)
    (p : antiunitaryFixedSubspace V S × antiunitaryFixedSubspace V S) :
    ((antiunitaryFixedDecompEquiv V S hinv hsq p : S.restrictScalars ℝ) : EuclideanSpace ℂ K) =
      (p.1 : EuclideanSpace ℂ K) + Complex.I • (p.2 : EuclideanSpace ℂ K) := (rfl)

/-- **Master trace-to-real-dimension bridge**: when `antiunitaryOp V` preserves the range of
`twistedProjector W T` and squares to the identity there, `(twistedProjector W T).trace` equals
the real dimension `Module.finrank ℝ` of the `antiunitaryOp V`-fixed joint invariant subspace. -/
theorem trace_twistedProjector_eq_finrank_real_antiunitaryFixedSubspace {H K : Type*} [Group H]
    [Fintype H] [Fintype K] [DecidableEq K] {W : H → Matrix K K ℂ}
    (hW_mul : ∀ h₁ h₂ : H, W (h₁ * h₂) = W h₁ * W h₂) {T : Matrix K K ℂ} {σ : H}
    (hT_sq : T * T = W σ) (hcomm : Commute (reynoldsProjector W) T) {V : Matrix K K ℂ}
    (hV : V ∈ Matrix.unitaryGroup K ℂ)
    (hinv : ∀ v ∈ LinearMap.range (Matrix.toEuclideanLin (twistedProjector W T)),
      antiunitaryOp V v ∈ LinearMap.range (Matrix.toEuclideanLin (twistedProjector W T)))
    (hsq : ∀ v ∈ LinearMap.range (Matrix.toEuclideanLin (twistedProjector W T)),
      WithLp.toLp 2 ((V * V.map star) *ᵥ v.ofLp) = v) :
    (twistedProjector W T).trace =
      (Module.finrank ℝ
        (antiunitaryFixedSubspace V
          (LinearMap.range (Matrix.toEuclideanLin (twistedProjector W T)))) : ℂ) := by
  rw [trace_twistedProjector hW_mul hT_sq hcomm,
    finrank_real_antiunitaryFixedSubspace_eq hV _ hinv hsq]

end ProjectorsAndBasisTuning

/-! ### Section 4: Nontrivial Low-Dimensional `Fin 2` Witnesses -/

section Witnesses

/-- Concrete `Fin 2` witness for `unitTwist`: `unitTwist (Fin 2) ℂ` is unitary, non-identity, has
trace `2`, and transposes the off-diagonal matrix unit `single 0 1 1` into `single 1 0 1`. -/
private theorem fin_two_unitTwist_witness :
    unitTwist (Fin 2) ℂ ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ ∧
      unitTwist (Fin 2) ℂ ≠ 1 ∧ (unitTwist (Fin 2) ℂ).trace = 2 ∧
      unitTwist (Fin 2) ℂ *ᵥ reshapeEquiv (Fin 2) ℂ (Matrix.single 0 1 1) =
        reshapeEquiv (Fin 2) ℂ (Matrix.single 1 0 1) := by
  refine ⟨unitTwist_mem_unitaryGroup, fun h1 ↦ ?_, by simp, ?_⟩
  · have h01 := congrFun (congrFun h1 (0, 1)) (0, 1); simp at h01
  · rw [unitTwist_mulVec_reshape]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single]

/-- Concrete `Fin 2` witnesses for `generalizedTwist` at `η₀ = 1` (symmetric fixed points) and
`η₀ = -1` (skew-symmetric fixed points, spanned nontrivially by `single 0 1 1 - single 1 0 1`). -/
private theorem fin_two_generalizedTwist_symm_skew_witness :
    let J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1 - Matrix.single 1 0 1
    J ≠ 0 ∧
      generalizedTwist (-1) (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ reshapeEquiv (Fin 2) ℂ J =
        reshapeEquiv (Fin 2) ℂ J ∧
      generalizedTwist 1 (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ reshapeEquiv (Fin 2) ℂ J ≠
        reshapeEquiv (Fin 2) ℂ J := by
  intro J
  have hJ_ne : J ≠ 0 := fun h0 ↦ by
    have h01 := congrFun (congrFun h0 0) 1; simp [J, Matrix.single] at h01
  have hJT : Jᵀ = -J := by ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.single]
  refine ⟨hJ_ne, ?_, ?_⟩
  · rw [generalizedTwist_mulVec_reshape_eq_iff, Matrix.one_mul, neg_one_smul]; exact hJT
  · rw [ne_eq, generalizedTwist_mulVec_reshape_eq_iff, Matrix.one_mul, one_smul]; intro hsymm
    have h2 : J + J = 0 := by
      calc J + J = Jᵀ + J := by nth_rw 1 [← hsymm]
        _ = -J + J := by rw [hJT]
        _ = 0 := neg_add_cancel J
    have h01 := congrFun (congrFun h2 0) 1; norm_num [J, Matrix.single] at h01

/-- Concrete order-`4` (Type-II-like) `generalizedTwist` witness on `Fin 2`: for the symplectic
matrix `S = single 0 1 1 - single 1 0 1` (`S * S = -1`), `T = generalizedTwist 1 S` is unitary
with `T * T = S ⊗ₖ S ≠ 1` and `(T * T) * (T * T) = 1`. -/
private theorem fin_two_generalizedTwist_order_four_witness :
    let S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1 - Matrix.single 1 0 1
    let T := generalizedTwist 1 S
    T ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ ∧
      T * T = S ⊗ₖ S ∧
      T * T ≠ 1 ∧
      (T * T) * (T * T) = 1 := by
  intro S T
  have hS_sq : S * S = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Matrix.single]
  have hS_conj : Sᴴ = -S := by ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.single]
  have hS_unit : S ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hS_conj, Matrix.mul_neg, hS_sq,
      neg_neg]
  have hT_sq : T * T = S ⊗ₖ S := by simpa [T] using generalizedTwist_mul_self 1 S
  refine ⟨generalizedTwist_mem_unitaryGroup (OneMemClass.one_mem _) hS_unit, hT_sq, ?_, ?_⟩
  · rw [hT_sq]; intro h1
    have h00 := congrFun (congrFun h1 (0, 0)) (0, 0)
    simp [S, Matrix.single] at h00
  · rw [hT_sq, ← Matrix.mul_kronecker_mul, hS_sq,
      ← neg_one_smul ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ), Matrix.smul_kronecker,
      Matrix.kronecker_smul, smul_smul, neg_mul_neg, one_mul, one_smul, Matrix.one_kronecker_one]

/-- Concrete `Fin 2 × Fin 2` witness for `twistedProjector` on `H = Multiplicative (ZMod 2)`:
for `W h = if h = 1 then 1 else -(σ_z ⊗ₖ σ_z)` (`σ_z = diagonal ![1, -1]`),
`reynoldsProjector W` has trace `2`, while both the symmetric twist `unitTwist (Fin 2) ℂ` and the
skew-symmetric twist `generalizedTwist (-1) 1` commute with `reynoldsProjector W` and cut out
`1`-dimensional Hermitian idempotent subspaces of trace `1`. -/
private theorem fin_two_twistedProjector_witness :
    let σ_z : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
    let W : Multiplicative (ZMod 2) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      fun h ↦ if h = 1 then 1 else -(σ_z ⊗ₖ σ_z)
    let T_sym := generalizedTwist 1 (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let T_skew := generalizedTwist (-1) (1 : Matrix (Fin 2) (Fin 2) ℂ)
    (reynoldsProjector W).trace = 2 ∧
      IsIdempotentElem (twistedProjector W T_sym) ∧
      (twistedProjector W T_sym).IsHermitian ∧
      (twistedProjector W T_sym).trace = 1 ∧
      IsIdempotentElem (twistedProjector W T_skew) ∧
      (twistedProjector W T_skew).IsHermitian ∧
      (twistedProjector W T_skew).trace = 1 := by
  intro σ_z W T_sym T_skew
  have hσ_sq : σ_z * σ_z = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [σ_z]
  have hσ_tr : σ_z.trace = 0 := by simp [σ_z, Matrix.trace]
  have hZ2_cases : ∀ h : Multiplicative (ZMod 2), h = 1 ∨ h = Multiplicative.ofAdd 1 := by decide
  have hne1 : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  have h11 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by decide
  have hW_mul : ∀ h₁ h₂ : Multiplicative (ZMod 2), W (h₁ * h₂) = W h₁ * W h₂ := by
    intro h₁ h₂
    rcases hZ2_cases h₁ with rfl | rfl <;> rcases hZ2_cases h₂ with rfl | rfl
    · simp [W]
    · simp [W]
    · simp [W]
    · rw [h11]
      simp only [W, ↓reduceIte, hne1, neg_mul_neg, ← Matrix.mul_kronecker_mul, hσ_sq,
        Matrix.one_kronecker_one]
  have hW_unit : ∀ h : Multiplicative (ZMod 2), W h ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
    intro h; rcases hZ2_cases h with rfl | rfl
    · simp [W, OneMemClass.one_mem]
    · have hσ_u : σ_z ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
        have hH : σ_zᴴ = σ_z := by ext i j; fin_cases i <;> fin_cases j <;> simp [σ_z]
        rw [hH, hσ_sq]
      have hkr := kronecker_mem_unitaryGroup hσ_u hσ_u
      simp only [W, hne1, ↓reduceIte]
      rw [Matrix.mem_unitaryGroup_iff, star_neg, neg_mul_neg]
      exact Matrix.mem_unitaryGroup_iff.mp hkr
  have hcomm_unit : Commute (σ_z ⊗ₖ σ_z) (unitTwist (Fin 2) ℂ) := by
    rw [commute_iff_eq]
    calc (σ_z ⊗ₖ σ_z) * unitTwist (Fin 2) ℂ
        = (unitTwist (Fin 2) ℂ * unitTwist (Fin 2) ℂ) * (σ_z ⊗ₖ σ_z) * unitTwist (Fin 2) ℂ := by
          rw [unitTwist_mul_self, Matrix.one_mul]
      _ = unitTwist (Fin 2) ℂ * (unitTwist (Fin 2) ℂ * (σ_z ⊗ₖ σ_z) * unitTwist (Fin 2) ℂ) := by
          simp only [Matrix.mul_assoc]
      _ = unitTwist (Fin 2) ℂ * (σ_z ⊗ₖ σ_z) := by rw [unitTwist_mul_kronecker_mul_unitTwist]
  have hcomm_W : ∀ η₀ : ℂ, Commute (reynoldsProjector W) (generalizedTwist η₀ 1) := fun η₀ ↦ by
    apply commute_reynoldsProjector_of_bijective (φ := id) Function.bijective_id
    intro h; rcases hZ2_cases h with rfl | rfl
    · simp [W]
    · simp only [W, hne1, ↓reduceIte, id_eq, generalizedTwist_one, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul, hcomm_unit.symm.eq, smul_neg]
  have hTsym_sq : T_sym * T_sym = W 1 := by
    dsimp only [T_sym, W]; rw [generalizedTwist_mul_self]; simp
  have hTskew_sq : T_skew * T_skew = W 1 := by
    dsimp only [T_skew, W]; rw [generalizedTwist_mul_self]; simp
  have hneg_u : (-1 : ℂ) ∈ unitary ℂ := by rw [Unitary.mem_iff]; norm_num
  have hsum_Z2 : ∀ f : Multiplicative (ZMod 2) → ℂ,
      (∑ h : Multiplicative (ZMod 2), f h) = f 1 + f (Multiplicative.ofAdd 1) := fun f ↦ by
    have huniv : (Finset.univ : Finset (Multiplicative (ZMod 2))) =
        {1, Multiplicative.ofAdd 1} := by decide
    rw [huniv, Finset.sum_pair hne1.symm]
  have hcard_Z2 : Fintype.card (Multiplicative (ZMod 2)) = 2 := by decide
  have htr_reyn : (reynoldsProjector W).trace = 2 := by
    rw [reynoldsProjector_def, Matrix.trace_smul, Matrix.trace_sum, hsum_Z2, hcard_Z2]
    simp [W, hne1, Matrix.trace_kronecker, hσ_tr]; norm_num
  have htr_sym : (twistedProjector W T_sym).trace = 1 := by
    rw [trace_twistedProjector_eq, hsum_Z2, hcard_Z2]
    simp only [W, ↓reduceIte, hne1, T_sym, generalizedTwist_one, one_smul, Matrix.one_mul,
      Matrix.neg_mul, Matrix.trace_one, Matrix.trace_neg, Matrix.trace_kronecker, hσ_tr,
      trace_kronecker_mul_unitTwist, hσ_sq, trace_unitTwist, Fintype.card_prod, Fintype.card_fin]
    norm_num
  have htr_skew : (twistedProjector W T_skew).trace = 1 := by
    rw [trace_twistedProjector_eq, hsum_Z2, hcard_Z2]
    simp only [W, ↓reduceIte, hne1, T_skew, generalizedTwist_one, neg_one_smul, Matrix.one_mul,
      Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_one, Matrix.trace_neg,
      Matrix.trace_kronecker, hσ_tr, trace_kronecker_mul_unitTwist, hσ_sq, trace_unitTwist,
      Fintype.card_prod, Fintype.card_fin]
    norm_num
  exact ⟨htr_reyn,
    isIdempotentElem_twistedProjector hW_mul hTsym_sq (hcomm_W 1),
    isHermitian_twistedProjector (by simp [W]) hW_mul hW_unit
      (generalizedTwist_mem_unitaryGroup (OneMemClass.one_mem _) (OneMemClass.one_mem _))
      hTsym_sq (hcomm_W 1),
    htr_sym,
    isIdempotentElem_twistedProjector hW_mul hTskew_sq (hcomm_W (-1)),
    isHermitian_twistedProjector (by simp [W]) hW_mul hW_unit
      (generalizedTwist_mem_unitaryGroup hneg_u (OneMemClass.one_mem _))
      hTskew_sq (hcomm_W (-1)),
    htr_skew⟩

/-- Concrete `Fin 2` subspace basis-tuning witness: the non-diagonal anti-unitary involution
`V = i • σ_x` does not fix `v₀ = !₂[1, 1]` (`antiunitaryOp V v₀ = i • v₀ ≠ v₀`), yet preserves
the `1`-dimensional complex span `S = ℂ ∙ v₀`, yielding an orthonormal `antiunitaryOp V`-fixed
basis of `S` and `Module.finrank ℝ (antiunitaryFixedSubspace V S) = 1`. -/
private theorem fin_two_subspace_basis_tuning_witness :
    let σ_x : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let V : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • σ_x
    let v₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    let S : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := Submodule.span ℂ {v₀}
    antiunitaryOp V v₀ ≠ v₀ ∧
      (∀ v ∈ S, antiunitaryOp V v ∈ S) ∧
      Module.finrank ℂ S = 1 ∧
      Module.finrank ℝ (antiunitaryFixedSubspace V S) = 1 := by
  intro σ_x V v₀ S
  have hσ_sq : σ_x * σ_x = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [σ_x, Matrix.mul_apply]
  have hV_sq : V * V = -1 := by
    rw [show V = Complex.I • σ_x from rfl, Matrix.smul_mul, Matrix.mul_smul, hσ_sq, smul_smul,
      Complex.I_mul_I, neg_one_smul]
  have hV_conj : Vᴴ = -V := by ext i j; fin_cases i <;> fin_cases j <;> simp [V, σ_x]
  have hV_unit : V ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hV_conj, Matrix.mul_neg, hV_sq,
      neg_neg]
  have hV_symm : V.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [V, σ_x]
  have hVVstar : V * V.map star = 1 := Matrix.mul_map_star_eq_one_of_isSymm hV_unit hV_symm
  have hv₀_op : antiunitaryOp V v₀ = Complex.I • v₀ := by
    apply PiLp.ext; intro i
    fin_cases i <;> simp [antiunitaryOp_def, V, σ_x, v₀, Matrix.mulVec, dotProduct]
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u.ofLp 0) h0
    simp [v₀] at h00
  have hv₀_not_fix : antiunitaryOp V v₀ ≠ v₀ := by
    rw [hv₀_op]; intro heq
    have h00 : Complex.I * (1 : ℂ) = 1 :=
      congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u.ofLp 0) heq
    exact absurd (congrArg Complex.im h00) (by norm_num)
  have hinv : ∀ v ∈ S, antiunitaryOp V v ∈ S := by
    intro v hv; rw [Submodule.mem_span_singleton] at hv ⊢
    obtain ⟨c, rfl⟩ := hv
    rw [antiunitaryOp_smul, hv₀_op, smul_smul]
    exact ⟨star c * Complex.I, rfl⟩
  have hsq : ∀ v ∈ S, WithLp.toLp 2 ((V * V.map star) *ᵥ v.ofLp) = v := fun v _ ↦ by
    rw [hVVstar, Matrix.one_mulVec]
  have hfin_C : Module.finrank ℂ S = 1 := finrank_span_singleton hv₀_ne
  refine ⟨hv₀_not_fix, hinv, hfin_C, ?_⟩
  rw [finrank_real_antiunitaryFixedSubspace_eq hV_unit S hinv hsq, hfin_C]

end Witnesses

end PaperLib.Antiunitary
