module

public import PaperLib.LinearAlgebra.QuantumInformation.Lindblad
public import PaperLib.InformationTheory.QuantumChannel.MultipartiteCumulant
public import PaperLib.LinearAlgebra.TraceNorm.PartialTraceInequalities

/-!
# Homodyne Quantum Filtering Operators and Mean-Field Lattice Generators

Finite-dimensional operators and analytic bounds for homodyne quantum trajectories and mean-field
open quantum spin systems on a finite local Hilbert space index `β`:

1. **Single-site Lindblad dissipator**: `QuantumInformation.singleLindbladian` (`_def`, `_apply`)
   specializing `QuantumInformation.lindbladian` to a single jump operator `L`, with trace
   annihilation, involution compatibility, Hermiticity preservation, and the trace-norm bound
   `‖singleLindbladian L ρ‖₁ ≤ 2 ‖L‖² ‖ρ‖₁`.
2. **Nonlinear homodyne innovation operator**: `QuantumInformation.homodyneInnovationOp`
   (`_def`, `_apply`) given by `L * ρ + ρ * Lᴴ - Tr((L + Lᴴ) * ρ) • ρ`, with involution
   compatibility, Hermiticity preservation, trace annihilation on unit-trace states, and the
   quadratic trace-norm bound `‖homodyneInnovationOp L ρ‖₁ ≤ 2 ‖L‖ ‖ρ‖₁ (1 + ‖ρ‖₁)`.
3. **Fréchet derivative, quadratic remainder, Lipschitz bound, and trace adjoint**:
   `QuantumInformation.homodyneInnovationDeriv` and
   `QuantumInformation.homodyneInnovationDerivAdjoint`
   (`_def`, `_apply`) with trace formulas, exact quadratic expansion `homodyneInnovationOp_add`,
   the sharp trace-norm bound `‖homodyneInnovationDeriv L γ ξ‖₁ ≤ 2 ‖L‖ (1 + 2 ‖γ‖₁) ‖ξ‖₁`,
   the local Lipschitz estimate `traceNorm_homodyneInnovationOp_sub_le`, and exact trace duality
   `trace_mul_homodyneInnovationDeriv`.
4. **Bipartite mean-field contraction and exchange-symmetric kernels**:
   `QuantumInformation.bipartiteMeanFieldOp` (`_def`, `_apply`) mapping `ρ` to
   `Tr₂(A * (1 ⊗ₖ ρ))` with operator-norm control `‖bipartiteMeanFieldOp A ρ‖ ≤ ‖A‖ ‖ρ‖₁`,
   Hermiticity preservation, partial-trace commutator factorization, and
   `QuantumInformation.IsExchangeSymmetricKernel`.
5. **Mean-field Hamiltonian and multi-site Lindbladian**:
   `QuantumInformation.meanFieldHamiltonian` and `QuantumInformation.multiSiteLindbladian` on
   `Fin N → β` with Hermiticity preservation, trace annihilation, and concrete `Fin 2` witnesses.

## Main declarations

* `QuantumInformation.singleLindbladian` (`_def`, `_apply`, `trace_singleLindbladian`,
  `singleLindbladian_conjTranspose`, `isHermitian_singleLindbladian`,
  `traceNorm_singleLindbladian_le`).
* `QuantumInformation.homodyneInnovationOp` (`_def`, `_apply`,
  `homodyneInnovationOp_conjTranspose`, `isHermitian_homodyneInnovationOp`,
  `trace_homodyneInnovationOp_of_trace_one`, `traceNorm_homodyneInnovationOp_le`).
* `QuantumInformation.homodyneInnovationDeriv` (`_def`, `_apply`,
  `homodyneInnovationDeriv_conjTranspose`, `trace_homodyneInnovationDeriv`,
  `traceNorm_homodyneInnovationDeriv_le`, `homodyneInnovationOp_add`,
  `traceNorm_homodyneInnovationOp_sub_le`).
* `QuantumInformation.homodyneInnovationDerivAdjoint` (`_def`, `_apply`,
  `trace_mul_homodyneInnovationDeriv`).
* `QuantumInformation.bipartiteMeanFieldOp` (`_def`, `_apply`,
  `l2OpNorm_bipartiteMeanFieldOp_le`, `isHermitian_bipartiteMeanFieldOp`,
  `partialTraceRight_mul_kronecker_eq_mul_bipartiteMeanFieldOp`,
  `partialTraceRight_kronecker_mul_eq_bipartiteMeanFieldOp_mul`,
  `partialTraceRight_commutator_kronecker_eq_commutator_bipartiteMeanFieldOp`).
* `QuantumInformation.IsExchangeSymmetricKernel` (`_def`, `_iff`).
* `QuantumInformation.meanFieldHamiltonian`, `QuantumInformation.multiSiteLindbladian`
  (`_def`, `_apply`, `isHermitian_meanFieldHamiltonian`, `trace_multiSiteLindbladian`,
  `isHermitian_multiSiteLindbladian`).
* `QuantumInformation.exists_homodyneFiltering_witnesses`.
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix Matrix.Norms.L2Operator

namespace QuantumInformation

/-! ### 1. Single-site Lindblad dissipator -/

section SingleLindbladian

variable {β : Type*} [Fintype β]

/-- The single-channel Lindblad dissipator
`L * ρ * Lᴴ - (1 / 2 : ℂ) • (Lᴴ * L * ρ + ρ * Lᴴ * L)` on `Matrix β β ℂ`. -/
@[expose] def singleLindbladian (L : Matrix β β ℂ) : Matrix β β ℂ →ₗ[ℂ] Matrix β β ℂ :=
  lindbladian (fun _ : Unit ↦ L)

/-- Definitional expansion of `QuantumInformation.singleLindbladian`. -/
theorem singleLindbladian_def (L : Matrix β β ℂ) :
    singleLindbladian L = lindbladian (fun _ : Unit ↦ L) := by rfl

/-- Evaluation of `QuantumInformation.singleLindbladian` at `ρ`. -/
@[simp]
theorem singleLindbladian_apply (L ρ : Matrix β β ℂ) :
    singleLindbladian L ρ = L * ρ * Lᴴ - (1 / 2 : ℂ) • (Lᴴ * L * ρ + ρ * Lᴴ * L) := by
  simp [singleLindbladian_def, lindbladian_apply, Matrix.mul_assoc]

/-- Every single-channel Lindblad dissipator is traceless. -/
theorem trace_singleLindbladian (L ρ : Matrix β β ℂ) :
    (singleLindbladian L ρ).trace = 0 :=
  trace_lindbladian_eq_zero (fun _ : Unit ↦ L) ρ

/-- `QuantumInformation.singleLindbladian` commutes with conjugate transposition. -/
theorem singleLindbladian_conjTranspose (L ρ : Matrix β β ℂ) :
    (singleLindbladian L ρ)ᴴ = singleLindbladian L ρᴴ :=
  lindbladian_conjTranspose (fun _ : Unit ↦ L) ρ

/-- `QuantumInformation.singleLindbladian` preserves Hermitian matrices. -/
theorem isHermitian_singleLindbladian (L : Matrix β β ℂ) {ρ : Matrix β β ℂ}
    (hρ : ρ.IsHermitian) : (singleLindbladian L ρ).IsHermitian :=
  isHermitian_lindbladian (fun _ : Unit ↦ L) hρ

/-- Trace-norm bound for `QuantumInformation.singleLindbladian`:
`‖singleLindbladian L ρ‖₁ ≤ 2 * ‖L‖ ^ 2 * ‖ρ‖₁`. -/
theorem traceNorm_singleLindbladian_le [DecidableEq β] (L ρ : Matrix β β ℂ) :
    (singleLindbladian L ρ).traceNorm ≤ 2 * ‖L‖ ^ 2 * ρ.traceNorm := by
  rw [singleLindbladian_apply, sub_eq_add_neg]
  have h1 : (L * ρ * Lᴴ).traceNorm ≤ ‖L‖ ^ 2 * ρ.traceNorm := by
    calc (L * ρ * Lᴴ).traceNorm
        ≤ (L * ρ).traceNorm * ‖Lᴴ‖ := Matrix.traceNorm_mul_le_traceNorm_mul_l2OpNorm (L * ρ) Lᴴ
      _ ≤ (‖L‖ * ρ.traceNorm) * ‖L‖ := by
          rw [Matrix.l2_opNorm_conjTranspose]
          exact mul_le_mul_of_nonneg_right
            (Matrix.traceNorm_mul_le_l2OpNorm_mul_traceNorm L ρ) (norm_nonneg L)
      _ = ‖L‖ ^ 2 * ρ.traceNorm := by ring
  have h2 : (-((1 / 2 : ℂ) • (Lᴴ * L * ρ + ρ * Lᴴ * L))).traceNorm ≤
      ‖L‖ ^ 2 * ρ.traceNorm := by
    rw [Matrix.traceNorm_neg, Matrix.traceNorm_smul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    have hLL : ‖Lᴴ * L‖ = ‖L‖ ^ 2 := by
      rw [Matrix.l2_opNorm_conjTranspose_mul_self, sq]
    have ha : (Lᴴ * L * ρ).traceNorm ≤ ‖L‖ ^ 2 * ρ.traceNorm := by
      calc (Lᴴ * L * ρ).traceNorm
          ≤ ‖Lᴴ * L‖ * ρ.traceNorm :=
            Matrix.traceNorm_mul_le_l2OpNorm_mul_traceNorm (Lᴴ * L) ρ
        _ = ‖L‖ ^ 2 * ρ.traceNorm := by rw [hLL]
    have hb : (ρ * Lᴴ * L).traceNorm ≤ ‖L‖ ^ 2 * ρ.traceNorm := by
      calc (ρ * Lᴴ * L).traceNorm
          = (ρ * (Lᴴ * L)).traceNorm := by rw [Matrix.mul_assoc]
        _ ≤ ρ.traceNorm * ‖Lᴴ * L‖ :=
            Matrix.traceNorm_mul_le_traceNorm_mul_l2OpNorm ρ (Lᴴ * L)
        _ = ‖L‖ ^ 2 * ρ.traceNorm := by rw [hLL, mul_comm]
    calc ‖(1 / 2 : ℂ)‖ * (Lᴴ * L * ρ + ρ * Lᴴ * L).traceNorm
        ≤ (1 / 2 : ℝ) * ((Lᴴ * L * ρ).traceNorm + (ρ * Lᴴ * L).traceNorm) := by
          rw [hhalf]
          exact mul_le_mul_of_nonneg_left (Matrix.traceNorm_add_le _ _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (‖L‖ ^ 2 * ρ.traceNorm + ‖L‖ ^ 2 * ρ.traceNorm) := by
          exact mul_le_mul_of_nonneg_left (add_le_add ha hb) (by norm_num)
      _ = ‖L‖ ^ 2 * ρ.traceNorm := by ring
  calc (L * ρ * Lᴴ + -((1 / 2 : ℂ) • (Lᴴ * L * ρ + ρ * Lᴴ * L))).traceNorm
      ≤ (L * ρ * Lᴴ).traceNorm + (-((1 / 2 : ℂ) • (Lᴴ * L * ρ + ρ * Lᴴ * L))).traceNorm :=
        Matrix.traceNorm_add_le _ _
    _ ≤ ‖L‖ ^ 2 * ρ.traceNorm + ‖L‖ ^ 2 * ρ.traceNorm := add_le_add h1 h2
    _ = 2 * ‖L‖ ^ 2 * ρ.traceNorm := by ring

end SingleLindbladian

/-! ### 2. Homodyne innovation operator -/

section HomodyneInnovation

variable {β : Type*} [Fintype β]

/-- The nonlinear homodyne filtering innovation operator
`L * ρ + ρ * Lᴴ - ((L + Lᴴ) * ρ).trace • ρ`. -/
@[expose] def homodyneInnovationOp (L ρ : Matrix β β ℂ) : Matrix β β ℂ :=
  L * ρ + ρ * Lᴴ - ((L + Lᴴ) * ρ).trace • ρ

/-- Definitional expansion of `QuantumInformation.homodyneInnovationOp`. -/
theorem homodyneInnovationOp_def (L ρ : Matrix β β ℂ) :
    homodyneInnovationOp L ρ = L * ρ + ρ * Lᴴ - ((L + Lᴴ) * ρ).trace • ρ := by rfl

/-- Entrywise evaluation of `QuantumInformation.homodyneInnovationOp`. -/
@[simp]
theorem homodyneInnovationOp_apply (L ρ : Matrix β β ℂ) (i j : β) :
    homodyneInnovationOp L ρ i j =
      (L * ρ) i j + (ρ * Lᴴ) i j - ((L + Lᴴ) * ρ).trace * ρ i j := by rfl

private lemma trace_add_conjTranspose_mul_conjTranspose (L ρ : Matrix β β ℂ) :
    star (((L + Lᴴ) * ρ).trace) = ((L + Lᴴ) * ρᴴ).trace := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, add_comm Lᴴ L, Matrix.trace_mul_comm]

/-- `QuantumInformation.homodyneInnovationOp` commutes with conjugate transposition in `ρ`. -/
theorem homodyneInnovationOp_conjTranspose (L ρ : Matrix β β ℂ) :
    (homodyneInnovationOp L ρ)ᴴ = homodyneInnovationOp L ρᴴ := by
  rw [homodyneInnovationOp_def, homodyneInnovationOp_def, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul,
    trace_add_conjTranspose_mul_conjTranspose, add_comm (ρᴴ * Lᴴ) (L * ρᴴ)]

/-- `QuantumInformation.homodyneInnovationOp` preserves Hermitian matrices. -/
theorem isHermitian_homodyneInnovationOp (L : Matrix β β ℂ) {ρ : Matrix β β ℂ}
    (hρ : ρ.IsHermitian) : (homodyneInnovationOp L ρ).IsHermitian := by
  rw [Matrix.IsHermitian, homodyneInnovationOp_conjTranspose, hρ.eq]

/-- On any matrix `ρ` with `ρ.trace = 1`, `homodyneInnovationOp L ρ` is traceless. -/
theorem trace_homodyneInnovationOp_of_trace_one (L : Matrix β β ℂ) {ρ : Matrix β β ℂ}
    (hρ : ρ.trace = 1) : (homodyneInnovationOp L ρ).trace = 0 := by
  rw [homodyneInnovationOp_def, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, hρ, mul_one, Matrix.add_mul, Matrix.trace_add, Matrix.trace_mul_comm ρ Lᴴ,
    sub_self]

private lemma norm_trace_add_conjTranspose_mul_le [DecidableEq β] (L ρ : Matrix β β ℂ) :
    ‖((L + Lᴴ) * ρ).trace‖ ≤ 2 * ‖L‖ * ρ.traceNorm := by
  have hnorm : ‖L + Lᴴ‖ ≤ 2 * ‖L‖ := by
    calc ‖L + Lᴴ‖ ≤ ‖L‖ + ‖Lᴴ‖ := norm_add_le L Lᴴ
      _ = ‖L‖ + ‖L‖ := by rw [Matrix.l2_opNorm_conjTranspose]
      _ = 2 * ‖L‖ := by ring
  calc ‖((L + Lᴴ) * ρ).trace‖
      ≤ ‖L + Lᴴ‖ * ρ.traceNorm := Matrix.norm_trace_mul_le_l2OpNorm_mul_traceNorm (L + Lᴴ) ρ
    _ ≤ (2 * ‖L‖) * ρ.traceNorm := mul_le_mul_of_nonneg_right hnorm ρ.traceNorm_nonneg
    _ = 2 * ‖L‖ * ρ.traceNorm := by ring

/-- Quadratic trace-norm bound for `QuantumInformation.homodyneInnovationOp`:
`‖homodyneInnovationOp L ρ‖₁ ≤ 2 * ‖L‖ * ‖ρ‖₁ * (1 + ‖ρ‖₁)`. -/
theorem traceNorm_homodyneInnovationOp_le [DecidableEq β] (L ρ : Matrix β β ℂ) :
    (homodyneInnovationOp L ρ).traceNorm ≤ 2 * ‖L‖ * ρ.traceNorm * (1 + ρ.traceNorm) := by
  rw [homodyneInnovationOp_def, sub_eq_add_neg]
  have h1 : (L * ρ).traceNorm ≤ ‖L‖ * ρ.traceNorm :=
    Matrix.traceNorm_mul_le_l2OpNorm_mul_traceNorm L ρ
  have h2 : (ρ * Lᴴ).traceNorm ≤ ‖L‖ * ρ.traceNorm := by
    calc (ρ * Lᴴ).traceNorm
        ≤ ρ.traceNorm * ‖Lᴴ‖ := Matrix.traceNorm_mul_le_traceNorm_mul_l2OpNorm ρ Lᴴ
      _ = ‖L‖ * ρ.traceNorm := by rw [Matrix.l2_opNorm_conjTranspose, mul_comm]
  have h3 : (-(((L + Lᴴ) * ρ).trace • ρ)).traceNorm ≤ 2 * ‖L‖ * ρ.traceNorm * ρ.traceNorm := by
    rw [Matrix.traceNorm_neg, Matrix.traceNorm_smul]
    exact mul_le_mul_of_nonneg_right (norm_trace_add_conjTranspose_mul_le L ρ)
      ρ.traceNorm_nonneg
  calc (L * ρ + ρ * Lᴴ + -(((L + Lᴴ) * ρ).trace • ρ)).traceNorm
      ≤ (L * ρ + ρ * Lᴴ).traceNorm + (-(((L + Lᴴ) * ρ).trace • ρ)).traceNorm :=
        Matrix.traceNorm_add_le _ _
    _ ≤ ((L * ρ).traceNorm + (ρ * Lᴴ).traceNorm) +
          (-(((L + Lᴴ) * ρ).trace • ρ)).traceNorm :=
        add_le_add (Matrix.traceNorm_add_le _ _) le_rfl
    _ ≤ (‖L‖ * ρ.traceNorm + ‖L‖ * ρ.traceNorm) +
          2 * ‖L‖ * ρ.traceNorm * ρ.traceNorm :=
        add_le_add (add_le_add h1 h2) h3
    _ = 2 * ‖L‖ * ρ.traceNorm * (1 + ρ.traceNorm) := by ring

end HomodyneInnovation

/-! ### 3. Fréchet derivative, quadratic remainder, Lipschitz bound, and trace adjoint -/

section HomodyneDeriv

variable {β : Type*} [Fintype β]

/-- Fréchet derivative of `ρ ↦ homodyneInnovationOp L ρ` at basepoint `γ`, acting linearly on `ξ`:
`L * ξ + ξ * Lᴴ - ((L + Lᴴ) * ξ).trace • γ - ((L + Lᴴ) * γ).trace • ξ`. -/
@[expose] def homodyneInnovationDeriv (L γ : Matrix β β ℂ) : Matrix β β ℂ →ₗ[ℂ] Matrix β β ℂ where
  toFun ξ := L * ξ + ξ * Lᴴ - ((L + Lᴴ) * ξ).trace • γ - ((L + Lᴴ) * γ).trace • ξ
  map_add' ξ₁ ξ₂ := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, add_smul, smul_add]
    abel
  map_smul' c ξ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_smul,
      smul_comm c (((L + Lᴴ) * γ).trace) ξ, smul_add, smul_sub, RingHom.id_apply]

/-- Definitional expansion of `QuantumInformation.homodyneInnovationDeriv`. -/
theorem homodyneInnovationDeriv_def (L γ : Matrix β β ℂ) :
    ⇑(homodyneInnovationDeriv L γ) = fun ξ ↦
      L * ξ + ξ * Lᴴ - ((L + Lᴴ) * ξ).trace • γ - ((L + Lᴴ) * γ).trace • ξ := by rfl

/-- Evaluation of `QuantumInformation.homodyneInnovationDeriv` at `ξ`. -/
@[simp]
theorem homodyneInnovationDeriv_apply (L γ ξ : Matrix β β ℂ) :
    homodyneInnovationDeriv L γ ξ =
      L * ξ + ξ * Lᴴ - ((L + Lᴴ) * ξ).trace • γ - ((L + Lᴴ) * γ).trace • ξ := by rfl

/-- Conjugate-transpose equivariance of `QuantumInformation.homodyneInnovationDeriv`. -/
theorem homodyneInnovationDeriv_conjTranspose (L γ ξ : Matrix β β ℂ) :
    (homodyneInnovationDeriv L γ ξ)ᴴ = homodyneInnovationDeriv L γᴴ ξᴴ := by
  rw [homodyneInnovationDeriv_apply, homodyneInnovationDeriv_apply, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, trace_add_conjTranspose_mul_conjTranspose,
    trace_add_conjTranspose_mul_conjTranspose, add_comm (ξᴴ * Lᴴ) (L * ξᴴ)]

/-- `QuantumInformation.homodyneInnovationDeriv L γ` preserves Hermitian matrices whenever `γ` is
Hermitian. -/
theorem isHermitian_homodyneInnovationDeriv (L : Matrix β β ℂ) {γ ξ : Matrix β β ℂ}
    (hγ : γ.IsHermitian) (hξ : ξ.IsHermitian) :
    (homodyneInnovationDeriv L γ ξ).IsHermitian := by
  rw [Matrix.IsHermitian, homodyneInnovationDeriv_conjTranspose, hγ.eq, hξ.eq]

/-- General trace identity for `QuantumInformation.homodyneInnovationDeriv`. -/
theorem trace_homodyneInnovationDeriv (L γ ξ : Matrix β β ℂ) :
    (homodyneInnovationDeriv L γ ξ).trace =
      ((L + Lᴴ) * ξ).trace * (1 - γ.trace) - ((L + Lᴴ) * γ).trace * ξ.trace := by
  rw [homodyneInnovationDeriv_apply, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Matrix.add_mul,
    Matrix.trace_add, Matrix.trace_mul_comm ξ Lᴴ]
  ring

/-- When `γ.trace = 1` and `ξ.trace = 0`, `homodyneInnovationDeriv L γ ξ` is traceless. -/
theorem trace_homodyneInnovationDeriv_eq_zero (L : Matrix β β ℂ) {γ ξ : Matrix β β ℂ}
    (hγ : γ.trace = 1) (hξ : ξ.trace = 0) :
    (homodyneInnovationDeriv L γ ξ).trace = 0 := by
  rw [trace_homodyneInnovationDeriv, hγ, hξ]
  ring

/-- Sharp trace-norm bound for `QuantumInformation.homodyneInnovationDeriv`:
`‖homodyneInnovationDeriv L γ ξ‖₁ ≤ 2 * ‖L‖ * (1 + 2 * ‖γ‖₁) * ‖ξ‖₁`. -/
theorem traceNorm_homodyneInnovationDeriv_le [DecidableEq β] (L γ ξ : Matrix β β ℂ) :
    (homodyneInnovationDeriv L γ ξ).traceNorm ≤
      2 * ‖L‖ * (1 + 2 * γ.traceNorm) * ξ.traceNorm := by
  rw [homodyneInnovationDeriv_apply, sub_eq_add_neg, sub_eq_add_neg]
  have h1 : (L * ξ).traceNorm ≤ ‖L‖ * ξ.traceNorm :=
    Matrix.traceNorm_mul_le_l2OpNorm_mul_traceNorm L ξ
  have h2 : (ξ * Lᴴ).traceNorm ≤ ‖L‖ * ξ.traceNorm := by
    calc (ξ * Lᴴ).traceNorm
        ≤ ξ.traceNorm * ‖Lᴴ‖ := Matrix.traceNorm_mul_le_traceNorm_mul_l2OpNorm ξ Lᴴ
      _ = ‖L‖ * ξ.traceNorm := by rw [Matrix.l2_opNorm_conjTranspose, mul_comm]
  have h3 : (-(((L + Lᴴ) * ξ).trace • γ)).traceNorm ≤
      2 * ‖L‖ * γ.traceNorm * ξ.traceNorm := by
    rw [Matrix.traceNorm_neg, Matrix.traceNorm_smul]
    calc ‖((L + Lᴴ) * ξ).trace‖ * γ.traceNorm
        ≤ (2 * ‖L‖ * ξ.traceNorm) * γ.traceNorm :=
          mul_le_mul_of_nonneg_right (norm_trace_add_conjTranspose_mul_le L ξ)
            γ.traceNorm_nonneg
      _ = 2 * ‖L‖ * γ.traceNorm * ξ.traceNorm := by ring
  have h4 : (-(((L + Lᴴ) * γ).trace • ξ)).traceNorm ≤
      2 * ‖L‖ * γ.traceNorm * ξ.traceNorm := by
    rw [Matrix.traceNorm_neg, Matrix.traceNorm_smul]
    exact mul_le_mul_of_nonneg_right (norm_trace_add_conjTranspose_mul_le L γ)
      ξ.traceNorm_nonneg
  calc (L * ξ + ξ * Lᴴ + -(((L + Lᴴ) * ξ).trace • γ) +
          -(((L + Lᴴ) * γ).trace • ξ)).traceNorm
      ≤ (L * ξ + ξ * Lᴴ + -(((L + Lᴴ) * ξ).trace • γ)).traceNorm +
          (-(((L + Lᴴ) * γ).trace • ξ)).traceNorm := Matrix.traceNorm_add_le _ _
    _ ≤ ((L * ξ + ξ * Lᴴ).traceNorm + (-(((L + Lᴴ) * ξ).trace • γ)).traceNorm) +
          (-(((L + Lᴴ) * γ).trace • ξ)).traceNorm :=
        add_le_add (Matrix.traceNorm_add_le _ _) le_rfl
    _ ≤ (((L * ξ).traceNorm + (ξ * Lᴴ).traceNorm) +
            (-(((L + Lᴴ) * ξ).trace • γ)).traceNorm) +
          (-(((L + Lᴴ) * γ).trace • ξ)).traceNorm :=
        add_le_add (add_le_add (Matrix.traceNorm_add_le _ _) le_rfl) le_rfl
    _ ≤ ((‖L‖ * ξ.traceNorm + ‖L‖ * ξ.traceNorm) + 2 * ‖L‖ * γ.traceNorm * ξ.traceNorm) +
          2 * ‖L‖ * γ.traceNorm * ξ.traceNorm :=
        add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    _ = 2 * ‖L‖ * (1 + 2 * γ.traceNorm) * ξ.traceNorm := by ring

/-- Exact second-order Taylor expansion of `QuantumInformation.homodyneInnovationOp`:
`homodyneInnovationOp L (γ + δ) - homodyneInnovationOp L γ =`
`homodyneInnovationDeriv L γ δ - ((L + Lᴴ) * δ).trace • δ`. -/
theorem homodyneInnovationOp_add (L γ δ : Matrix β β ℂ) :
    homodyneInnovationOp L (γ + δ) - homodyneInnovationOp L γ =
      homodyneInnovationDeriv L γ δ - ((L + Lᴴ) * δ).trace • δ := by
  simp only [homodyneInnovationOp_def, homodyneInnovationDeriv_apply, Matrix.mul_add,
    Matrix.add_mul, Matrix.trace_add, add_smul, smul_add]
  abel

/-- Local Lipschitz bound for `QuantumInformation.homodyneInnovationOp` in trace norm:
`‖homodyneInnovationOp L γ₁ - homodyneInnovationOp L γ₂‖₁ ≤`
`2 * ‖L‖ * (1 + ‖γ₁‖₁ + ‖γ₂‖₁) * ‖γ₁ - γ₂‖₁`. -/
theorem traceNorm_homodyneInnovationOp_sub_le [DecidableEq β] (L γ₁ γ₂ : Matrix β β ℂ) :
    (homodyneInnovationOp L γ₁ - homodyneInnovationOp L γ₂).traceNorm ≤
      2 * ‖L‖ * (1 + γ₁.traceNorm + γ₂.traceNorm) * (γ₁ - γ₂).traceNorm := by
  have hdiff : homodyneInnovationOp L γ₁ - homodyneInnovationOp L γ₂ =
      L * (γ₁ - γ₂) + (γ₁ - γ₂) * Lᴴ - ((L + Lᴴ) * γ₁).trace • (γ₁ - γ₂) -
        ((L + Lᴴ) * (γ₁ - γ₂)).trace • γ₂ := by
    simp only [homodyneInnovationOp_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub,
      smul_sub, sub_smul]
    abel
  rw [hdiff, sub_eq_add_neg, sub_eq_add_neg]
  have h1 : (L * (γ₁ - γ₂)).traceNorm ≤ ‖L‖ * (γ₁ - γ₂).traceNorm :=
    Matrix.traceNorm_mul_le_l2OpNorm_mul_traceNorm L (γ₁ - γ₂)
  have h2 : ((γ₁ - γ₂) * Lᴴ).traceNorm ≤ ‖L‖ * (γ₁ - γ₂).traceNorm := by
    calc ((γ₁ - γ₂) * Lᴴ).traceNorm
        ≤ (γ₁ - γ₂).traceNorm * ‖Lᴴ‖ :=
          Matrix.traceNorm_mul_le_traceNorm_mul_l2OpNorm (γ₁ - γ₂) Lᴴ
      _ = ‖L‖ * (γ₁ - γ₂).traceNorm := by rw [Matrix.l2_opNorm_conjTranspose, mul_comm]
  have h3 : (-(((L + Lᴴ) * γ₁).trace • (γ₁ - γ₂))).traceNorm ≤
      2 * ‖L‖ * γ₁.traceNorm * (γ₁ - γ₂).traceNorm := by
    rw [Matrix.traceNorm_neg, Matrix.traceNorm_smul]
    exact mul_le_mul_of_nonneg_right (norm_trace_add_conjTranspose_mul_le L γ₁)
      (γ₁ - γ₂).traceNorm_nonneg
  have h4 : (-(((L + Lᴴ) * (γ₁ - γ₂)).trace • γ₂)).traceNorm ≤
      2 * ‖L‖ * γ₂.traceNorm * (γ₁ - γ₂).traceNorm := by
    rw [Matrix.traceNorm_neg, Matrix.traceNorm_smul]
    calc ‖((L + Lᴴ) * (γ₁ - γ₂)).trace‖ * γ₂.traceNorm
        ≤ (2 * ‖L‖ * (γ₁ - γ₂).traceNorm) * γ₂.traceNorm :=
          mul_le_mul_of_nonneg_right (norm_trace_add_conjTranspose_mul_le L (γ₁ - γ₂))
            γ₂.traceNorm_nonneg
      _ = 2 * ‖L‖ * γ₂.traceNorm * (γ₁ - γ₂).traceNorm := by ring
  calc (L * (γ₁ - γ₂) + (γ₁ - γ₂) * Lᴴ + -(((L + Lᴴ) * γ₁).trace • (γ₁ - γ₂)) +
          -(((L + Lᴴ) * (γ₁ - γ₂)).trace • γ₂)).traceNorm
      ≤ (L * (γ₁ - γ₂) + (γ₁ - γ₂) * Lᴴ + -(((L + Lᴴ) * γ₁).trace • (γ₁ - γ₂))).traceNorm +
          (-(((L + Lᴴ) * (γ₁ - γ₂)).trace • γ₂)).traceNorm := Matrix.traceNorm_add_le _ _
    _ ≤ ((L * (γ₁ - γ₂) + (γ₁ - γ₂) * Lᴴ).traceNorm +
            (-(((L + Lᴴ) * γ₁).trace • (γ₁ - γ₂))).traceNorm) +
          (-(((L + Lᴴ) * (γ₁ - γ₂)).trace • γ₂)).traceNorm :=
        add_le_add (Matrix.traceNorm_add_le _ _) le_rfl
    _ ≤ (((L * (γ₁ - γ₂)).traceNorm + ((γ₁ - γ₂) * Lᴴ).traceNorm) +
            (-(((L + Lᴴ) * γ₁).trace • (γ₁ - γ₂))).traceNorm) +
          (-(((L + Lᴴ) * (γ₁ - γ₂)).trace • γ₂)).traceNorm :=
        add_le_add (add_le_add (Matrix.traceNorm_add_le _ _) le_rfl) le_rfl
    _ ≤ ((‖L‖ * (γ₁ - γ₂).traceNorm + ‖L‖ * (γ₁ - γ₂).traceNorm) +
            2 * ‖L‖ * γ₁.traceNorm * (γ₁ - γ₂).traceNorm) +
          2 * ‖L‖ * γ₂.traceNorm * (γ₁ - γ₂).traceNorm :=
        add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    _ = 2 * ‖L‖ * (1 + γ₁.traceNorm + γ₂.traceNorm) * (γ₁ - γ₂).traceNorm := by ring

/-- Formal trace-duality adjoint of `homodyneInnovationDeriv L γ`:
`A₀ * L + Lᴴ * A₀ - ((L + Lᴴ) * γ).trace • A₀ - (A₀ * γ).trace • (L + Lᴴ)`. -/
@[expose] def homodyneInnovationDerivAdjoint (L A₀ γ : Matrix β β ℂ) : Matrix β β ℂ :=
  A₀ * L + Lᴴ * A₀ - ((L + Lᴴ) * γ).trace • A₀ - (A₀ * γ).trace • (L + Lᴴ)

/-- Definitional expansion of `QuantumInformation.homodyneInnovationDerivAdjoint`. -/
theorem homodyneInnovationDerivAdjoint_def (L A₀ γ : Matrix β β ℂ) :
    homodyneInnovationDerivAdjoint L A₀ γ =
      A₀ * L + Lᴴ * A₀ - ((L + Lᴴ) * γ).trace • A₀ - (A₀ * γ).trace • (L + Lᴴ) := by rfl

/-- Entrywise evaluation of `QuantumInformation.homodyneInnovationDerivAdjoint`. -/
@[simp]
theorem homodyneInnovationDerivAdjoint_apply (L A₀ γ : Matrix β β ℂ) (i j : β) :
    homodyneInnovationDerivAdjoint L A₀ γ i j =
      (A₀ * L) i j + (Lᴴ * A₀) i j - ((L + Lᴴ) * γ).trace * A₀ i j -
        (A₀ * γ).trace * (L + Lᴴ) i j := by rfl

/-- Exact trace duality between `homodyneInnovationDeriv` and
`homodyneInnovationDerivAdjoint`:
`Tr(A₀ * homodyneInnovationDeriv L γ ξ) = Tr(homodyneInnovationDerivAdjoint L A₀ γ * ξ)`. -/
theorem trace_mul_homodyneInnovationDeriv (L A₀ γ ξ : Matrix β β ℂ) :
    (A₀ * homodyneInnovationDeriv L γ ξ).trace =
      (homodyneInnovationDerivAdjoint L A₀ γ * ξ).trace := by
  simp only [homodyneInnovationDeriv_apply, homodyneInnovationDerivAdjoint_def, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.trace_sub, Matrix.trace_add,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have h1 : (A₀ * (L * ξ)).trace = (A₀ * L * ξ).trace := by rw [Matrix.mul_assoc]
  have h2 : (A₀ * (ξ * Lᴴ)).trace = (Lᴴ * A₀ * ξ).trace := by
    rw [Matrix.trace_mul_comm A₀ (ξ * Lᴴ), Matrix.mul_assoc, Matrix.trace_mul_comm ξ (Lᴴ * A₀)]
  rw [h1, h2]
  ring

end HomodyneDeriv

/-! ### 4. Bipartite mean-field contraction and exchange-symmetric kernels -/

section BipartiteMeanField

variable {β : Type*} [Fintype β]

/-- Effective single-body mean-field operator `ρ ↦ Tr₂(A * (1 ⊗ₖ ρ))` induced by a bipartite
interaction kernel `A : Matrix (β × β) (β × β) ℂ`. -/
@[expose] def bipartiteMeanFieldOp [DecidableEq β] (A : Matrix (β × β) (β × β) ℂ) :
    Matrix β β ℂ →ₗ[ℂ] Matrix β β ℂ where
  toFun ρ := Matrix.partialTraceRight (A * ((1 : Matrix β β ℂ) ⊗ₖ ρ))
  map_add' ρ₁ ρ₂ := by
    rw [Matrix.kronecker_add, Matrix.mul_add, Matrix.partialTraceRight_add]
  map_smul' c ρ := by
    rw [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.partialTraceRight_smul, RingHom.id_apply]

/-- Definitional expansion of `QuantumInformation.bipartiteMeanFieldOp`. -/
theorem bipartiteMeanFieldOp_def [DecidableEq β] (A : Matrix (β × β) (β × β) ℂ) :
    ⇑(bipartiteMeanFieldOp A) =
      fun ρ ↦ Matrix.partialTraceRight (A * ((1 : Matrix β β ℂ) ⊗ₖ ρ)) := by rfl

/-- Evaluation of `QuantumInformation.bipartiteMeanFieldOp` at `ρ`. -/
@[simp]
theorem bipartiteMeanFieldOp_apply [DecidableEq β] (A : Matrix (β × β) (β × β) ℂ)
    (ρ : Matrix β β ℂ) :
    bipartiteMeanFieldOp A ρ =
      Matrix.partialTraceRight (A * ((1 : Matrix β β ℂ) ⊗ₖ ρ)) := by rfl

/-- Operator-norm bound for `QuantumInformation.bipartiteMeanFieldOp`:
`‖bipartiteMeanFieldOp A ρ‖ ≤ ‖A‖ * ‖ρ‖₁`. -/
theorem l2OpNorm_bipartiteMeanFieldOp_le [DecidableEq β] (A : Matrix (β × β) (β × β) ℂ)
    (ρ : Matrix β β ℂ) :
    ‖bipartiteMeanFieldOp A ρ‖ ≤ ‖A‖ * ρ.traceNorm := by
  rw [bipartiteMeanFieldOp_apply]
  exact Matrix.l2OpNorm_partialTraceRight_one_kronecker_mul_le A ρ

private lemma partialTraceRight_one_kronecker_mul_eq_bipartiteMeanFieldOp [DecidableEq β]
    (A : Matrix (β × β) (β × β) ℂ) (ρ : Matrix β β ℂ) :
    Matrix.partialTraceRight (((1 : Matrix β β ℂ) ⊗ₖ ρ) * A) = bipartiteMeanFieldOp A ρ := by
  ext i j
  simp only [Matrix.partialTraceRight_apply, bipartiteMeanFieldOp_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hL (k : β) : (∑ a : β, ∑ b : β,
      ((if i = a then (1 : ℂ) else 0) * ρ k b) * A (a, b) (j, k)) =
      ∑ b : β, ρ k b * A (i, b) (j, k) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro a _ ha; simp [ha.symm]
    · simp
  have hR (k : β) : (∑ a : β, ∑ b : β,
      A (i, k) (a, b) * ((if a = j then (1 : ℂ) else 0) * ρ b k)) =
      ∑ b : β, A (i, k) (j, b) * ρ b k := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro a _ ha; simp [ha]
    · simp
  simp_rw [hL, hR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun b _ ↦ mul_comm _ _

/-- `QuantumInformation.bipartiteMeanFieldOp` preserves Hermiticity when both `A` and `ρ` are
Hermitian. -/
theorem isHermitian_bipartiteMeanFieldOp [DecidableEq β] {A : Matrix (β × β) (β × β) ℂ}
    (hA : A.IsHermitian) {ρ : Matrix β β ℂ} (hρ : ρ.IsHermitian) :
    (bipartiteMeanFieldOp A ρ).IsHermitian := by
  rw [Matrix.IsHermitian]
  conv_lhs =>
    rw [bipartiteMeanFieldOp_apply, ← Matrix.partialTraceRight_conjTranspose,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hA.eq,
      hρ.eq, partialTraceRight_one_kronecker_mul_eq_bipartiteMeanFieldOp]

/-- Right-multiplication factorization across `Tr₂`:
`Tr₂(A * (σ ⊗ₖ ρ)) = bipartiteMeanFieldOp A ρ * σ`. -/
theorem partialTraceRight_mul_kronecker_eq_mul_bipartiteMeanFieldOp [DecidableEq β]
    (A : Matrix (β × β) (β × β) ℂ) (σ ρ : Matrix β β ℂ) :
    Matrix.partialTraceRight (A * (σ ⊗ₖ ρ)) = bipartiteMeanFieldOp A ρ * σ := by
  rw [Matrix.partialTraceRight_mul_kronecker, bipartiteMeanFieldOp_apply]

/-- Left-multiplication factorization across `Tr₂`:
`Tr₂((σ ⊗ₖ ρ) * A) = σ * bipartiteMeanFieldOp A ρ`. -/
theorem partialTraceRight_kronecker_mul_eq_bipartiteMeanFieldOp_mul [DecidableEq β]
    (A : Matrix (β × β) (β × β) ℂ) (σ ρ : Matrix β β ℂ) :
    Matrix.partialTraceRight ((σ ⊗ₖ ρ) * A) = σ * bipartiteMeanFieldOp A ρ := by
  rw [Matrix.partialTraceRight_kronecker_mul_kronecker,
    partialTraceRight_one_kronecker_mul_eq_bipartiteMeanFieldOp]

/-- Commutator factorization across `Tr₂`:
`Tr₂([A, σ ⊗ₖ ρ]) = [bipartiteMeanFieldOp A ρ, σ]`. -/
theorem partialTraceRight_commutator_kronecker_eq_commutator_bipartiteMeanFieldOp [DecidableEq β]
    (A : Matrix (β × β) (β × β) ℂ) (σ ρ : Matrix β β ℂ) :
    Matrix.partialTraceRight (A * (σ ⊗ₖ ρ) - (σ ⊗ₖ ρ) * A) =
      bipartiteMeanFieldOp A ρ * σ - σ * bipartiteMeanFieldOp A ρ := by
  rw [Matrix.partialTraceRight_commutator_kronecker]
  simp only [bipartiteMeanFieldOp_apply,
    partialTraceRight_one_kronecker_mul_eq_bipartiteMeanFieldOp]

omit [Fintype β] in
/-- A bipartite interaction kernel `A : Matrix (β × β) (β × β) ℂ` is exchange-symmetric if it is
invariant under swapping the two tensor slots and symmetric under index transposition. -/
@[expose] def IsExchangeSymmetricKernel (A : Matrix (β × β) (β × β) ℂ) : Prop :=
  (∀ x y x' y', A (x, y) (x', y') = A (y, x) (y', x')) ∧
    (∀ x y x' y', A (x, y) (x', y') = A (x', y') (x, y))

omit [Fintype β] in
/-- Definitional expansion of `QuantumInformation.IsExchangeSymmetricKernel`. -/
theorem isExchangeSymmetricKernel_def (A : Matrix (β × β) (β × β) ℂ) :
    IsExchangeSymmetricKernel A =
      ((∀ x y x' y', A (x, y) (x', y') = A (y, x) (y', x')) ∧
        (∀ x y x' y', A (x, y) (x', y') = A (x', y') (x, y))) := by rfl

omit [Fintype β] in
/-- Characterization of `QuantumInformation.IsExchangeSymmetricKernel`. -/
theorem isExchangeSymmetricKernel_iff (A : Matrix (β × β) (β × β) ℂ) :
    IsExchangeSymmetricKernel A ↔
      (∀ x y x' y', A (x, y) (x', y') = A (y, x) (y', x')) ∧
        (∀ x y x' y', A (x, y) (x', y') = A (x', y') (x, y)) := Iff.rfl

omit [Fintype β] in
/-- Slot-exchange symmetry makes `Matrix.twoSiteLift` invariant under swapping the two sites. -/
theorem twoSiteLift_swap_of_isExchangeSymmetricKernel [DecidableEq β] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j) {A : Matrix (β × β) (β × β) ℂ}
    (hA : IsExchangeSymmetricKernel A) :
    Matrix.twoSiteLift i j hij A = Matrix.twoSiteLift j i hij.symm A := by
  ext σ τ
  simp only [Matrix.twoSiteLift_apply]
  have hiff : (∀ k, k ≠ i → k ≠ j → σ k = τ k) ↔ (∀ k, k ≠ j → k ≠ i → σ k = τ k) :=
    forall_congr' fun _ ↦ forall_comm
  by_cases h : ∀ k, k ≠ i → k ≠ j → σ k = τ k
  · simp only [eq_true h, eq_true (hiff.mp h), ↓reduceIte]
    exact hA.1 (σ i) (σ j) (τ i) (τ j)
  · simp [eq_false h, eq_false (mt hiff.mpr h)]

end BipartiteMeanField

/-! ### 5. Mean-field Hamiltonian and multi-site Lindbladian -/

section MultiSite

variable {β : Type*} [DecidableEq β]

/-- Mean-field `N`-body Hamiltonian on `Fin N → β` with single-site Hamiltonian `H` and
two-body interaction kernel `A`:
`∑ j, subsystemLift j H + (1 / (2 * N)) • ∑ j ≠ k, twoSiteLift j k A`. -/
@[expose] def meanFieldHamiltonian (H : Matrix β β ℂ) (A : Matrix (β × β) (β × β) ℂ)
    (N : ℕ) : Matrix (Fin N → β) (Fin N → β) ℂ :=
  (∑ j : Fin N, Matrix.subsystemLift j H) +
    (1 / (2 * (N : ℂ))) •
      ∑ j : Fin N, ∑ k : Fin N, if h : j ≠ k then Matrix.twoSiteLift j k h A else 0

/-- Definitional expansion of `QuantumInformation.meanFieldHamiltonian`. -/
theorem meanFieldHamiltonian_def (H : Matrix β β ℂ) (A : Matrix (β × β) (β × β) ℂ) (N : ℕ) :
    meanFieldHamiltonian H A N =
      (∑ j : Fin N, Matrix.subsystemLift j H) +
        (1 / (2 * (N : ℂ))) •
          ∑ j : Fin N, ∑ k : Fin N, if h : j ≠ k then Matrix.twoSiteLift j k h A else 0 := by
  rfl

/-- Entrywise evaluation of `QuantumInformation.meanFieldHamiltonian`. -/
@[simp]
theorem meanFieldHamiltonian_apply (H : Matrix β β ℂ) (A : Matrix (β × β) (β × β) ℂ) (N : ℕ)
    (σ τ : Fin N → β) :
    meanFieldHamiltonian H A N σ τ =
      (∑ j : Fin N, Matrix.subsystemLift j H σ τ) +
        (1 / (2 * (N : ℂ))) *
          ∑ j : Fin N, ∑ k : Fin N,
            if h : j ≠ k then Matrix.twoSiteLift j k h A σ τ else 0 := by
  simp only [meanFieldHamiltonian_def, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> rfl

/-- The mean-field Hamiltonian is Hermitian whenever `H` and `A` are Hermitian. -/
theorem isHermitian_meanFieldHamiltonian {H : Matrix β β ℂ} (hH : H.IsHermitian)
    {A : Matrix (β × β) (β × β) ℂ} (hA : A.IsHermitian) (N : ℕ) :
    (meanFieldHamiltonian H A N).IsHermitian := by
  rw [Matrix.IsHermitian, meanFieldHamiltonian_def, Matrix.conjTranspose_add,
    Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
  have h1 : (∑ j : Fin N, (Matrix.subsystemLift j H)ᴴ) =
      ∑ j : Fin N, Matrix.subsystemLift j H := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (Matrix.IsHermitian.subsystemLift j hH).eq
  have hstar : star (1 / (2 * (N : ℂ))) = 1 / (2 * (N : ℂ)) := by simp
  have h2 : (∑ j : Fin N, ∑ k : Fin N,
      if h : j ≠ k then Matrix.twoSiteLift j k h A else 0)ᴴ =
      ∑ j : Fin N, ∑ k : Fin N, if h : j ≠ k then Matrix.twoSiteLift j k h A else 0 := by
    simp only [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with h
    · exact (Matrix.IsHermitian.twoSiteLift h hA).eq
    · exact Matrix.conjTranspose_zero
  rw [h1, hstar, h2]

variable [Fintype β]

/-- Independent `N`-site Lindblad dissipator acting on `Fin N → β` with identical jump
operator `L` on each site. -/
@[expose] def multiSiteLindbladian (L : Matrix β β ℂ) (N : ℕ) :
    Matrix (Fin N → β) (Fin N → β) ℂ →ₗ[ℂ] Matrix (Fin N → β) (Fin N → β) ℂ :=
  lindbladian (fun j : Fin N ↦ Matrix.subsystemLift j L)

/-- Definitional expansion of `QuantumInformation.multiSiteLindbladian`. -/
theorem multiSiteLindbladian_def (L : Matrix β β ℂ) (N : ℕ) :
    multiSiteLindbladian L N = lindbladian (fun j : Fin N ↦ Matrix.subsystemLift j L) := by rfl

/-- Evaluation of `QuantumInformation.multiSiteLindbladian` at `Γ`. -/
@[simp]
theorem multiSiteLindbladian_apply (L : Matrix β β ℂ) (N : ℕ)
    (Γ : Matrix (Fin N → β) (Fin N → β) ℂ) :
    multiSiteLindbladian L N Γ =
      ∑ j : Fin N, Matrix.subsystemLift j L * Γ * (Matrix.subsystemLift j L)ᴴ -
        (1 / 2 : ℂ) •
          ((∑ j : Fin N, (Matrix.subsystemLift j L)ᴴ * Matrix.subsystemLift j L) * Γ +
            Γ * ∑ j : Fin N, (Matrix.subsystemLift j L)ᴴ * Matrix.subsystemLift j L) := by
  simp [multiSiteLindbladian_def, lindbladian_apply]

/-- Every multi-site Lindblad dissipator is traceless. -/
theorem trace_multiSiteLindbladian (L : Matrix β β ℂ) (N : ℕ)
    (Γ : Matrix (Fin N → β) (Fin N → β) ℂ) :
    (multiSiteLindbladian L N Γ).trace = 0 :=
  trace_lindbladian_eq_zero (fun j : Fin N ↦ Matrix.subsystemLift j L) Γ

/-- `QuantumInformation.multiSiteLindbladian` preserves Hermitian matrices. -/
theorem isHermitian_multiSiteLindbladian (L : Matrix β β ℂ) (N : ℕ)
    {Γ : Matrix (Fin N → β) (Fin N → β) ℂ} (hΓ : Γ.IsHermitian) :
    (multiSiteLindbladian L N Γ).IsHermitian :=
  isHermitian_lindbladian (fun j : Fin N ↦ Matrix.subsystemLift j L) hΓ

end MultiSite

/-! ### 6. Concrete `Fin 2` witnesses and sharpness separations -/

section Witnesses

/-- Concrete `Fin 2` non-degenerate positive and negative witnesses for homodyne filtering,
mean-field contractions, exchange symmetry, and sharpness of the derivative trace-norm bound. -/
theorem exists_homodyneFiltering_witnesses :
    (∃ (L ρ H : Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
        L ≠ 0 ∧ IsDensityMatrix ρ ∧ H.IsHermitian ∧ H ≠ 0 ∧
          A.IsHermitian ∧ IsExchangeSymmetricKernel A ∧ A ≠ 0 ∧
          singleLindbladian L ρ ≠ 0 ∧ (singleLindbladian L ρ).IsHermitian ∧
          (singleLindbladian L ρ).trace = 0 ∧
          homodyneInnovationOp L ρ ≠ 0 ∧ (homodyneInnovationOp L ρ).IsHermitian ∧
          (homodyneInnovationOp L ρ).trace = 0 ∧
          bipartiteMeanFieldOp A ρ ≠ 0 ∧ (bipartiteMeanFieldOp A ρ).IsHermitian ∧
          meanFieldHamiltonian H A 2 ≠ 0 ∧ (meanFieldHamiltonian H A 2).IsHermitian) ∧
      (∃ (L ρ₀ : Matrix (Fin 2) (Fin 2) ℂ),
        L ≠ 0 ∧ ρ₀.IsHermitian ∧ ρ₀.trace ≠ 1 ∧ (homodyneInnovationOp L ρ₀).trace ≠ 0) ∧
      (∃ B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        B ≠ 0 ∧ B.IsHermitian ∧ ¬ IsExchangeSymmetricKernel B) ∧
      (∃ (L γ ξ : Matrix (Fin 2) (Fin 2) ℂ),
        L ≠ 0 ∧ IsDensityMatrix γ ∧ IsDensityMatrix ξ ∧
          (homodyneInnovationDeriv L γ ξ).traceNorm =
            2 * ‖L‖ * (1 + 2 * γ.traceNorm) * ξ.traceNorm ∧
          2 * ‖L‖ * (1 + γ.traceNorm) * ξ.traceNorm <
            (homodyneInnovationDeriv L γ ξ).traceNorm) := by
  let L : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let v : Fin 2 → ℂ := fun _ ↦ ((√2 : ℝ)⁻¹ : ℂ)
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := ketbraMatrix v
  let H : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0
  let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun p q ↦ if p = q ∧ p.1 = p.2 then 1 else 0
  have hv_norm : ∑ i : Fin 2, ‖v i‖ ^ 2 = 1 := by
    simp only [v, Fin.sum_univ_two, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hρ_dm : IsDensityMatrix ρ := isDensityMatrix_ketbraMatrix hv_norm
  have hsqrt : ((√2 : ℝ)⁻¹ : ℂ) * ((√2 : ℝ)⁻¹ : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hρ_entry (i j : Fin 2) : ρ i j = 1 / 2 := by
    simp only [ρ, ketbraMatrix_apply, v, Complex.star_def, map_inv₀, Complex.conj_ofReal, hsqrt]
  have hL_ne : L ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 0) 1
    simp [L] at this
  have hH_herm : H.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, H, Matrix.of_apply]
    split_ifs <;> simp_all
  have hH_ne : H ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 0) 0
    simp [H] at this
  have hA_herm : A.IsHermitian := by
    ext p q
    simp only [Matrix.conjTranspose_apply, A, Matrix.of_apply]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd ⟨h1.1.symm, (Prod.ext_iff.mp h1.1).1.symm.trans
        (h1.2.trans (Prod.ext_iff.mp h1.1).2)⟩ h2
    · exact absurd ⟨h2.1.symm, (Prod.ext_iff.mp h2.1).1.symm.trans
        (h2.2.trans (Prod.ext_iff.mp h2.1).2)⟩ h1
    · simp
  have hA_exch : IsExchangeSymmetricKernel A := by
    rw [isExchangeSymmetricKernel_iff]
    refine ⟨fun x y x' y' ↦ ?_, fun x y x' y' ↦ ?_⟩
    · simp only [A, Matrix.of_apply, Prod.mk.injEq]
      split_ifs with h1 h2 h2 <;> try rfl
      · exact absurd ⟨⟨h1.1.2, h1.1.1⟩, h1.2.symm⟩ h2
      · exact absurd ⟨⟨h2.1.2, h2.1.1⟩, h2.2.symm⟩ h1
    · simp only [A, Matrix.of_apply]
      split_ifs with h1 h2 h2 <;> try rfl
      · exact absurd ⟨h1.1.symm, (Prod.ext_iff.mp h1.1).1.symm.trans
          (h1.2.trans (Prod.ext_iff.mp h1.1).2)⟩ h2
      · exact absurd ⟨h2.1.symm, (Prod.ext_iff.mp h2.1).1.symm.trans
          (h2.2.trans (Prod.ext_iff.mp h2.1).2)⟩ h1
  have hA_ne : A ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h (0, 0)) (0, 0)
    simp [A] at this
  have hSL_ne : singleLindbladian L ρ ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp only [singleLindbladian_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, L, Matrix.of_apply,
      hρ_entry, Matrix.zero_apply] at h00
    norm_num at h00
  have hHI_ne : homodyneInnovationOp L ρ ≠ 0 := fun h ↦ by
    have h11 := congrFun (congrFun h 1) 1
    simp only [homodyneInnovationOp_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.trace, Matrix.diag_apply, Matrix.add_apply, Fin.sum_univ_two, L, Matrix.of_apply,
      hρ_entry, Matrix.zero_apply] at h11
    norm_num at h11
  have hMF_ne : bipartiteMeanFieldOp A ρ ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp only [bipartiteMeanFieldOp_apply, Matrix.partialTraceRight_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply, A, Matrix.of_apply,
      hρ_entry, Matrix.zero_apply] at h00
    norm_num at h00
  have hHam_ne : meanFieldHamiltonian H A 2 ≠ 0 := fun h ↦ by
    let σ₀ : Fin 2 → Fin 2 := fun _ ↦ 0
    have h00 := congrFun (congrFun h σ₀) σ₀
    simp only [meanFieldHamiltonian_apply, Matrix.subsystemLift_apply, Matrix.twoSiteLift_apply,
      Fin.sum_univ_two, Matrix.zero_apply] at h00
    have hsub0 : H (σ₀ 0) (σ₀ 0) = 1 := by simp [σ₀, H]
    have hsub1 : H (σ₀ 1) (σ₀ 1) = 1 := by simp [σ₀, H]
    have hA00 : A (σ₀ 0, σ₀ 1) (σ₀ 0, σ₀ 1) = 1 := by simp [σ₀, A]
    have hA10 : A (σ₀ 1, σ₀ 0) (σ₀ 1, σ₀ 0) = 1 := by simp [σ₀, A]
    norm_num [σ₀, hsub0, hsub1, hA00, hA10] at h00
  refine ⟨⟨L, ρ, H, A, hL_ne, hρ_dm, hH_herm, hH_ne, hA_herm, hA_exch, hA_ne, hSL_ne,
    isHermitian_singleLindbladian L hρ_dm.isHermitian, trace_singleLindbladian L ρ, hHI_ne,
    isHermitian_homodyneInnovationOp L hρ_dm.isHermitian,
    trace_homodyneInnovationOp_of_trace_one L hρ_dm.trace_eq_one, hMF_ne,
    isHermitian_bipartiteMeanFieldOp hA_herm hρ_dm.isHermitian, hHam_ne,
    isHermitian_meanFieldHamiltonian hH_herm hA_herm 2⟩, ?_, ?_, ?_⟩
  · let ρ₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
    refine ⟨L, ρ₀, hL_ne, by ext i j; simp [ρ₀], ?_, ?_⟩
    · simp only [ρ₀, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Fin.sum_univ_two]
      norm_num
    · simp only [homodyneInnovationOp_def, Matrix.trace, Matrix.diag_apply, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, L, ρ₀, Matrix.of_apply]
      norm_num
  · let B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.of fun p q ↦ if p = (0, 1) ∧ q = (0, 1) then 1 else 0
    refine ⟨B, fun h ↦ by
      have := congrFun (congrFun h (0, 1)) (0, 1)
      simp [B] at this, ?_, ?_⟩
    · ext p q
      simp only [Matrix.conjTranspose_apply, B, Matrix.of_apply]
      split_ifs with h1 h2 h2 <;> simp_all
    · intro hB
      have h01 := hB.1 0 1 0 1
      simp [B] at h01
  · let Ld : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
    let γd : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]
    let ξd : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
    have hLd_ne : Ld ≠ 0 := fun h ↦ by
      have := congrFun (congrFun h 0) 0
      simp [Ld] at this
    have hγ_dm : IsDensityMatrix γd := by
      refine ⟨Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num, ?_⟩
      simp [γd, Matrix.trace, Fin.sum_univ_two]
    have hξ_dm : IsDensityMatrix ξd := by
      refine ⟨Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num, ?_⟩
      simp [ξd, Matrix.trace, Fin.sum_univ_two]
    have hLd_norm : ‖Ld‖ = 1 := by
      dsimp only [Ld]
      rw [Matrix.l2_opNorm_diagonal, Pi.norm_def]
      exact_mod_cast le_antisymm
        (Finset.sup_le fun b _ ↦ by fin_cases b <;> norm_num)
        (le_trans (by norm_num) (Finset.le_sup (Finset.mem_univ (0 : Fin 2))))
    have hγ_norm : γd.traceNorm = 1 := by
      dsimp only [γd]
      rw [Matrix.traceNorm_diagonal, Fin.sum_univ_two]
      norm_num
    have hξ_norm : ξd.traceNorm = 1 := by
      dsimp only [ξd]
      rw [Matrix.traceNorm_diagonal, Fin.sum_univ_two]
      norm_num
    have hderiv_eq : homodyneInnovationDeriv Ld γd ξd = Matrix.diagonal ![4, -2] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [homodyneInnovationDeriv_apply, Ld, γd, ξd, Matrix.trace, Fin.sum_univ_two] <;>
        norm_num
    have hderiv_norm : (homodyneInnovationDeriv Ld γd ξd).traceNorm = 6 := by
      rw [hderiv_eq, Matrix.traceNorm_diagonal, Fin.sum_univ_two]
      norm_num
    refine ⟨Ld, γd, ξd, hLd_ne, hγ_dm, hξ_dm, ?_, ?_⟩
    · rw [hderiv_norm, hLd_norm, hγ_norm, hξ_norm]; norm_num
    · rw [hderiv_norm, hLd_norm, hγ_norm, hξ_norm]; norm_num

end Witnesses

end QuantumInformation
