/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.QuantumEntropy.QuantumFisher

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Convex-Roof Variational Principle for Quantum Fisher Information

For finite-dimensional matrix algebras `Matrix n n 𝕜` over `[RCLike 𝕜]` (`ℝ` or `ℂ`), this module
proves the Tóth–Petz / Yu (2013) convex-roof characterization of quantum Fisher information on top
of `PaperLib.InformationTheory.QuantumEntropy.QuantumFisher`:
- finite pure-state decompositions `Matrix.IsPureDecomposition` and ensemble-averaged energy
  variance `Matrix.pureDecompositionVariance`;
- the Yu optimal ensemble `Matrix.yuEigenvec`, `Matrix.yuEigenval`, `Matrix.yuProb`,
  `Matrix.yuPureVec`, `Matrix.yuPureState` constructed from the eigenbasis of
  `Matrix.stateObservable ρ H`;
- the convex-roof lower bound `Matrix.quantumFisherInfo_le_four_mul_pureDecompositionVariance` and
  exact infimum identity `Matrix.sInf_pureDecompositionVariance_eq_quarter_quantumFisherInfo`;
- convexity `Matrix.quantumFisherInfo_convex` and persistence of optimality across all convex
  combinations `Matrix.pureDecompositionVariance_eq_of_convexCombination`;
- uniqueness under simple spectrum of `stateObservable ρ H`
  (`Matrix.yuEnsemble_unique_of_simpleSpectrum`, `Matrix.yuEnsemble_equiv_of_simpleSpectrum`),
  linear independence on the positive-definite cone (`Matrix.yuPureVec_linearIndependent`,
  `Matrix.yuPureState_linearIndependent`), and explicit `Fin 2` witnesses.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Matrix.IsPureDecomposition` through `Matrix.pureDecompositionVariance_unitaryConj`.
- `Matrix.yuEigenvec` through `Matrix.yuEnsemble_pureDecompositionVariance_support_eq`.
- `Matrix.quantumFisherInfo_le_four_mul_pureDecompositionVariance` through
  `Matrix.yuPureState_linearIndependent`.
- `Matrix.exists_finTwo_yuEnsemble_optimal` and
  `Matrix.exists_finTwo_nonUnique_optimalDecomposition`.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace Matrix

/-! ### 1. Pure-State Decompositions and Ensemble Energy Variance -/

section PureDecomposition

variable {𝕜 n α : Type*} [RCLike 𝕜] [Fintype n] [Fintype α]

/-- A finite **pure-state decomposition** of a matrix `ρ` consists of nonnegative weights
`p : α → ℝ` summing to `1` and unit vectors `ψ : α → n → 𝕜` such that
`∑ j, p j • pureState (ψ j) = ρ`. -/
def IsPureDecomposition (ρ : Matrix n n 𝕜) (p : α → ℝ) (ψ : α → n → 𝕜) : Prop :=
  (∀ j : α, 0 ≤ p j) ∧ (∑ j : α, p j = 1) ∧ (∀ j : α, star (ψ j) ⬝ᵥ ψ j = 1) ∧
    ∑ j : α, p j • pureState (ψ j) = ρ

/-- Definitional equality for `Matrix.IsPureDecomposition`. -/
theorem isPureDecomposition_def (ρ : Matrix n n 𝕜) (p : α → ℝ) (ψ : α → n → 𝕜) :
    IsPureDecomposition ρ p ψ = ((∀ j : α, 0 ≤ p j) ∧ (∑ j : α, p j = 1) ∧
      (∀ j : α, star (ψ j) ⬝ᵥ ψ j = 1) ∧ ∑ j : α, p j • pureState (ψ j) = ρ) := by rfl

/-- Characterization of `Matrix.IsPureDecomposition`. -/
theorem isPureDecomposition_iff {ρ : Matrix n n 𝕜} {p : α → ℝ} {ψ : α → n → 𝕜} :
    IsPureDecomposition ρ p ψ ↔ (∀ j : α, 0 ≤ p j) ∧ (∑ j : α, p j = 1) ∧
      (∀ j : α, star (ψ j) ⬝ᵥ ψ j = 1) ∧ ∑ j : α, p j • pureState (ψ j) = ρ := by rfl

/-- Weights in a pure-state decomposition are nonnegative. -/
theorem IsPureDecomposition.nonneg {ρ : Matrix n n 𝕜} {p : α → ℝ} {ψ : α → n → 𝕜}
    (h : IsPureDecomposition ρ p ψ) (j : α) : 0 ≤ p j := h.1 j

/-- Weights in a pure-state decomposition sum to `1`. -/
theorem IsPureDecomposition.sum_eq_one {ρ : Matrix n n 𝕜} {p : α → ℝ} {ψ : α → n → 𝕜}
    (h : IsPureDecomposition ρ p ψ) : ∑ j : α, p j = 1 := h.2.1

/-- Vectors in a pure-state decomposition are normalized. -/
theorem IsPureDecomposition.unit {ρ : Matrix n n 𝕜} {p : α → ℝ} {ψ : α → n → 𝕜}
    (h : IsPureDecomposition ρ p ψ) (j : α) : star (ψ j) ⬝ᵥ ψ j = 1 := h.2.2.1 j

/-- Weighted rank-one sum in a pure-state decomposition equals `ρ`. -/
theorem IsPureDecomposition.sum_pureState {ρ : Matrix n n 𝕜} {p : α → ℝ} {ψ : α → n → 𝕜}
    (h : IsPureDecomposition ρ p ψ) : ∑ j : α, p j • pureState (ψ j) = ρ := h.2.2.2

/-- Any matrix admitting a pure-state decomposition is positive semidefinite. -/
theorem IsPureDecomposition.posSemidef {ρ : Matrix n n 𝕜} {p : α → ℝ} {ψ : α → n → 𝕜}
    (h : IsPureDecomposition ρ p ψ) : ρ.PosSemidef := by
  rw [← h.sum_pureState]
  exact Finset.sum_induction (fun j ↦ p j • pureState (ψ j)) (fun A ↦ A.PosSemidef)
    (fun _ _ ha hb ↦ ha.add hb) PosSemidef.zero
    fun j _ ↦ (pureState_posSemidef (ψ j)).smul (h.nonneg j)

/-- Any matrix admitting a pure-state decomposition has unit trace. -/
theorem IsPureDecomposition.trace {ρ : Matrix n n 𝕜} {p : α → ℝ} {ψ : α → n → 𝕜}
    (h : IsPureDecomposition ρ p ψ) : ρ.trace = 1 := by
  rw [← h.sum_pureState, trace_sum]
  simp only [trace_smul, pureState_trace, RCLike.real_smul_eq_coe_mul]
  have hterm : ∀ j ∈ Finset.univ, (p j : 𝕜) * (star (ψ j) ⬝ᵥ ψ j) = (p j : 𝕜) := fun j _ ↦ by
    rw [h.unit j, mul_one]
  rw [Finset.sum_congr rfl hterm, ← RCLike.ofReal_sum, h.sum_eq_one, RCLike.ofReal_one]

/-- Any matrix admitting a pure-state decomposition is a density matrix. -/
theorem IsPureDecomposition.isDensityMatrix {ρ : Matrix n n 𝕜} {p : α → ℝ} {ψ : α → n → 𝕜}
    (h : IsPureDecomposition ρ p ψ) : ρ.IsDensityMatrix :=
  isDensityMatrix_iff.mpr ⟨h.posSemidef, h.trace⟩

private lemma mul_pureState_mul_conjTranspose' (A : Matrix n n 𝕜) (ψ : n → 𝕜) :
    A * pureState ψ * Aᴴ = pureState (A *ᵥ ψ) := by
  ext i j
  simp only [Matrix.mul_apply, pureState_apply, conjTranspose_apply, mulVec, dotProduct,
    star_sum, star_mul']
  calc ∑ x : n, (∑ y : n, A i y * (ψ y * star (ψ x))) * star (A j x)
      = ∑ x : n, ∑ y : n, A i y * ψ y * (star (A j x) * star (ψ x)) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun y _ ↦ by ring
    _ = ∑ y : n, ∑ x : n, A i y * ψ y * (star (A j x) * star (ψ x)) := Finset.sum_comm
    _ = (∑ y : n, A i y * ψ y) * ∑ x : n, star (A j x) * star (ψ x) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.mul_sum]

private lemma star_mulVec_dotProduct (A : Matrix n n 𝕜) (u v : n → 𝕜) :
    star (A *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ (Aᴴ *ᵥ v) := by
  rw [star_mulVec, dotProduct_mulVec]

end PureDecomposition

section PureDecompositionAlgebra

variable {𝕜 n α : Type*} [RCLike 𝕜] [Fintype n] [Fintype α] [DecidableEq n]

/-- Unitary conjugation preserves pure-state decompositions. -/
theorem IsPureDecomposition.unitaryConj {ρ : Matrix n n 𝕜} {p : α → ℝ} {ψ : α → n → 𝕜}
    (h : IsPureDecomposition ρ p ψ) (U : Matrix.unitaryGroup n 𝕜) :
    IsPureDecomposition ((U : Matrix n n 𝕜) * ρ * (U : Matrix n n 𝕜)ᴴ) p
      (fun j ↦ (U : Matrix n n 𝕜) *ᵥ ψ j) := by
  let Um : Matrix n n 𝕜 := (U : Matrix n n 𝕜)
  have hUU : Umᴴ * Um = 1 := Unitary.coe_star_mul_self U
  refine ⟨h.nonneg, h.sum_eq_one, fun j ↦ ?_, ?_⟩
  · calc star (Um *ᵥ ψ j) ⬝ᵥ (Um *ᵥ ψ j)
        = (pureState (Um *ᵥ ψ j)).trace := (pureState_trace _).symm
      _ = (Um * pureState (ψ j) * Umᴴ).trace := by
            rw [mul_pureState_mul_conjTranspose']
      _ = (pureState (ψ j)).trace := trace_conj_of_conjTranspose_mul_self hUU _
      _ = star (ψ j) ⬝ᵥ ψ j := pureState_trace (ψ j)
      _ = 1 := h.unit j
  · calc ∑ j : α, p j • pureState (Um *ᵥ ψ j)
        = ∑ j : α, Um * (p j • pureState (ψ j)) * Umᴴ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← mul_pureState_mul_conjTranspose' Um (ψ j), ← Matrix.smul_mul,
              ← Matrix.mul_smul]
      _ = Um * ρ * Umᴴ := by rw [← Finset.sum_mul, ← Finset.mul_sum, h.sum_pureState]

/-- Decomposition expansion of `RCLike.re (ρ * H ^ 2).trace`. -/
theorem IsPureDecomposition.re_trace_mul_sq {ρ H : Matrix n n 𝕜} {p : α → ℝ} {ψ : α → n → 𝕜}
    (h : IsPureDecomposition ρ p ψ) :
    RCLike.re (ρ * H ^ 2).trace = ∑ j : α, p j * RCLike.re (pureState (ψ j) * H ^ 2).trace := by
  rw [← h.sum_pureState, Finset.sum_mul, trace_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.smul_mul, trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]

omit [DecidableEq n] in
/-- Decomposition expansion of `Matrix.stateExpectation ρ H`. -/
theorem IsPureDecomposition.stateExpectation_eq {ρ H : Matrix n n 𝕜} {p : α → ℝ} {ψ : α → n → 𝕜}
    (h : IsPureDecomposition ρ p ψ) :
    stateExpectation ρ H = ∑ j : α, p j * stateExpectation (pureState (ψ j)) H := by
  rw [stateExpectation_def, ← h.sum_pureState, Finset.sum_mul, trace_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.smul_mul, trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul,
    stateExpectation_def]

/-- The **ensemble-averaged energy variance** `∑ j, p j * pureEnergyVariance H (ψ j)`. -/
def pureDecompositionVariance (H : Matrix n n 𝕜) (p : α → ℝ) (ψ : α → n → 𝕜) : ℝ :=
  ∑ j : α, p j * pureEnergyVariance H (ψ j)

/-- Definitional expansion of `Matrix.pureDecompositionVariance`. -/
theorem pureDecompositionVariance_def (H : Matrix n n 𝕜) (p : α → ℝ) (ψ : α → n → 𝕜) :
    pureDecompositionVariance H p ψ = ∑ j : α, p j * pureEnergyVariance H (ψ j) := by rfl

/-- Ensemble energy variance vanishes for the zero observable. -/
@[simp]
theorem pureDecompositionVariance_zero_left (p : α → ℝ) (ψ : α → n → 𝕜) :
    pureDecompositionVariance (0 : Matrix n n 𝕜) p ψ = 0 := by
  simp [pureDecompositionVariance_def, pureEnergyVariance_def, stateExpectation_def]

/-- Ensemble energy variance vanishes when all ensemble weights are zero. -/
@[simp]
theorem pureDecompositionVariance_zero_probs (H : Matrix n n 𝕜) (ψ : α → n → 𝕜) :
    pureDecompositionVariance H (0 : α → ℝ) ψ = 0 := by
  simp [pureDecompositionVariance_def]

/-- Ensemble energy variance vanishes on an empty index type. -/
@[simp]
theorem pureDecompositionVariance_of_isEmpty [IsEmpty α] (H : Matrix n n 𝕜) (p : α → ℝ)
    (ψ : α → n → 𝕜) : pureDecompositionVariance H p ψ = 0 := by
  simp [pureDecompositionVariance_def]

/-- Nonnegativity of `Matrix.pureDecompositionVariance` on pure-state decompositions of Hermitian
observables. -/
theorem pureDecompositionVariance_nonneg {ρ H : Matrix n n 𝕜} {p : α → ℝ} {ψ : α → n → 𝕜}
    (hH : H.IsHermitian) (h : IsPureDecomposition ρ p ψ) :
    0 ≤ pureDecompositionVariance H p ψ :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (h.nonneg j) (pureEnergyVariance_nonneg hH (h.unit j))

/-- Unitary invariance of `Matrix.pureDecompositionVariance`. -/
theorem pureDecompositionVariance_unitaryConj (U : Matrix.unitaryGroup n 𝕜) (H : Matrix n n 𝕜)
    (p : α → ℝ) (ψ : α → n → 𝕜) :
    pureDecompositionVariance ((U : Matrix n n 𝕜) * H * (U : Matrix n n 𝕜)ᴴ) p
      (fun j ↦ (U : Matrix n n 𝕜) *ᵥ ψ j) = pureDecompositionVariance H p ψ := by
  simp only [pureDecompositionVariance_def, pureEnergyVariance_unitaryConj]

end PureDecompositionAlgebra

/-! ### 2. The Yu Optimal Ensemble -/

section YuEnsemble

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Orthonormal eigenvectors `Ψ_i` of the state observable `stateObservable ρ H`. -/
def yuEigenvec (ρ H : Matrix n n 𝕜) (i : n) : n → 𝕜 :=
  ⇑((isHermitian_stateObservable ρ H).eigenvectorBasis i)

/-- Definitional expansion of `Matrix.yuEigenvec`. -/
theorem yuEigenvec_def (ρ H : Matrix n n 𝕜) (i : n) :
    yuEigenvec ρ H i = ⇑((isHermitian_stateObservable ρ H).eigenvectorBasis i) := by rfl

/-- Eigenvalues `E_{ρ,i}` of the state observable `stateObservable ρ H`. -/
def yuEigenval (ρ H : Matrix n n 𝕜) (i : n) : ℝ :=
  (isHermitian_stateObservable ρ H).eigenvalues i

/-- Definitional expansion of `Matrix.yuEigenval`. -/
theorem yuEigenval_def (ρ H : Matrix n n 𝕜) (i : n) :
    yuEigenval ρ H i = (isHermitian_stateObservable ρ H).eigenvalues i := by rfl

/-- Optimal ensemble weights `p_i = Re ⟨Ψ_i | ρ | Ψ_i⟩` from the eigenbasis of
`stateObservable ρ H`. -/
def yuProb (ρ H : Matrix n n 𝕜) (i : n) : ℝ :=
  RCLike.re (star (yuEigenvec ρ H i) ⬝ᵥ (ρ *ᵥ yuEigenvec ρ H i))

/-- Definitional expansion of `Matrix.yuProb`. -/
theorem yuProb_def (ρ H : Matrix n n 𝕜) (i : n) :
    yuProb ρ H i = RCLike.re (star (yuEigenvec ρ H i) ⬝ᵥ (ρ *ᵥ yuEigenvec ρ H i)) := by rfl

/-- Optimal pure-state vectors `φ_i = p_i^(-1/2) √ρ Ψ_i` (with `0⁻¹ = 0` when `p_i = 0`). -/
def yuPureVec (ρ H : Matrix n n 𝕜) (i : n) : n → 𝕜 :=
  (Real.sqrt (yuProb ρ H i))⁻¹ • (CFC.sqrt ρ *ᵥ yuEigenvec ρ H i)

/-- Definitional expansion of `Matrix.yuPureVec`. -/
theorem yuPureVec_def (ρ H : Matrix n n 𝕜) (i : n) :
    yuPureVec ρ H i = (Real.sqrt (yuProb ρ H i))⁻¹ • (CFC.sqrt ρ *ᵥ yuEigenvec ρ H i) := by rfl

/-- Optimal rank-one pure states `pureState (yuPureVec ρ H i)`. -/
def yuPureState (ρ H : Matrix n n 𝕜) (i : n) : Matrix n n 𝕜 :=
  pureState (yuPureVec ρ H i)

/-- Definitional expansion of `Matrix.yuPureState`. -/
theorem yuPureState_def (ρ H : Matrix n n 𝕜) (i : n) :
    yuPureState ρ H i = pureState (yuPureVec ρ H i) := by rfl

/-- Entrywise expansion of `Matrix.yuPureState`. -/
@[simp]
theorem yuPureState_apply (ρ H : Matrix n n 𝕜) (i a b : n) :
    yuPureState ρ H i a b = yuPureVec ρ H i a * star (yuPureVec ρ H i b) := by
  rw [yuPureState_def, pureState_apply]

/-- Weights of the Yu ensemble vanish for the zero matrix. -/
@[simp]
theorem yuProb_zero_left (H : Matrix n n 𝕜) (i : n) : yuProb (0 : Matrix n n 𝕜) H i = 0 := by
  simp [yuProb_def]

/-- Pure-state vectors of the Yu ensemble vanish for the zero matrix. -/
@[simp]
theorem yuPureVec_zero_left (H : Matrix n n 𝕜) (i : n) :
    yuPureVec (0 : Matrix n n 𝕜) H i = 0 := by
  simp [yuPureVec_def]

/-- Pure-state matrices of the Yu ensemble vanish for the zero matrix. -/
@[simp]
theorem yuPureState_zero_left (H : Matrix n n 𝕜) (i : n) :
    yuPureState (0 : Matrix n n 𝕜) H i = 0 := by
  ext a b; simp

omit [DecidableEq n] in
private lemma re_star_dotProduct_self (w : n → 𝕜) :
    RCLike.re (star w ⬝ᵥ w) = ∑ k : n, ‖w k‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

omit [DecidableEq n] in
private lemma star_dotProduct_comm (x y : n → 𝕜) :
    star (star x ⬝ᵥ y) = star y ⬝ᵥ x := by
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, mul_comm]

omit [DecidableEq n] in
private lemma star_dotProduct_mulVec_of_herm {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (v : n → 𝕜) : star v ⬝ᵥ (A *ᵥ v) = ((RCLike.re (star v ⬝ᵥ (A *ᵥ v)) : ℝ) : 𝕜) := by
  have hsa : starRingEnd 𝕜 (star v ⬝ᵥ (A *ᵥ v)) = star v ⬝ᵥ (A *ᵥ v) := by
    simp only [← RCLike.star_def, dotProduct, mulVec, Pi.star_apply, star_sum, star_mul',
      star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : star (A j i) = A i j := congrFun (congrFun hA.eq i) j
    rw [hij]; ring
  exact (RCLike.conj_eq_iff_re.mp hsa).symm

omit [DecidableEq n] in
private lemma trace_pureState_mul' (ψ : n → 𝕜) (A : Matrix n n 𝕜) :
    (pureState ψ * A).trace = star ψ ⬝ᵥ (A *ᵥ ψ) := by
  simp only [trace, diag, Matrix.mul_apply, pureState_apply, dotProduct, mulVec, Finset.mul_sum,
    Pi.star_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma yuEigenvec_dotProduct (ρ H : Matrix n n 𝕜) (i j : n) :
    star (yuEigenvec ρ H i) ⬝ᵥ yuEigenvec ρ H j = if i = j then 1 else 0 := by
  have hL := isHermitian_stateObservable ρ H
  have hinner : ⟪hL.eigenvectorBasis i, hL.eigenvectorBasis j⟫_𝕜 =
      star (yuEigenvec ρ H i) ⬝ᵥ yuEigenvec ρ H j := by
    rw [yuEigenvec_def, yuEigenvec_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [← hinner, orthonormal_iff_ite.mp hL.eigenvectorBasis.orthonormal]

private lemma sum_pureState_yuEigenvec (ρ H : Matrix n n 𝕜) :
    ∑ i : n, pureState (yuEigenvec ρ H i) = 1 := by
  have hL := isHermitian_stateObservable ρ H
  let U : Matrix n n 𝕜 := (hL.eigenvectorUnitary : Matrix n n 𝕜)
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hL.eigenvectorUnitary
  ext a b
  rw [← hUU']
  simp only [Matrix.sum_apply, pureState_apply, yuEigenvec_def, Matrix.mul_apply,
    conjTranspose_apply, IsHermitian.eigenvectorUnitary_apply, RCLike.star_def, U]

private lemma yuEigenvec_ne_zero (ρ H : Matrix n n 𝕜) (i : n) : yuEigenvec ρ H i ≠ 0 := by
  intro h0
  have h1 := yuEigenvec_dotProduct ρ H i i
  simp only [↓reduceIte, h0, dotProduct_zero] at h1
  exact zero_ne_one h1

private lemma yuProb_eq_dot_sqrt {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (H : Matrix n n 𝕜)
    (i : n) :
    yuProb ρ H i =
      RCLike.re (star (CFC.sqrt ρ *ᵥ yuEigenvec ρ H i) ⬝ᵥ (CFC.sqrt ρ *ᵥ yuEigenvec ρ H i)) := by
  have hsq_herm : (CFC.sqrt ρ).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  have heq : star (CFC.sqrt ρ *ᵥ yuEigenvec ρ H i) ⬝ᵥ (CFC.sqrt ρ *ᵥ yuEigenvec ρ H i) =
      star (yuEigenvec ρ H i) ⬝ᵥ (ρ *ᵥ yuEigenvec ρ H i) := by
    rw [star_mulVec_dotProduct, hsq_herm.eq, mulVec_mulVec, CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]
  rw [yuProb_def, heq]

/-- Every weight `yuProb ρ H i` is nonnegative when `ρ` is positive semidefinite. -/
theorem yuProb_nonneg {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (H : Matrix n n 𝕜) (i : n) :
    0 ≤ yuProb ρ H i := by
  rw [yuProb_eq_dot_sqrt hρ H i, re_star_dotProduct_self]
  exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _

/-- Every weight `yuProb ρ H i` is strictly positive when `ρ` is positive definite. -/
theorem yuProb_pos_of_posDef {ρ : Matrix n n 𝕜} (hρ : ρ.PosDef) (H : Matrix n n 𝕜) (i : n) :
    0 < yuProb ρ H i := by
  rw [yuProb_def]
  exact hρ.re_dotProduct_pos (yuEigenvec_ne_zero ρ H i)

/-- The weights `yuProb ρ H i` sum to `1` for any density matrix `ρ`. -/
theorem sum_yuProb_eq_one {ρ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) (H : Matrix n n 𝕜) :
    ∑ i : n, yuProb ρ H i = 1 := by
  simp_rw [yuProb_def, ← trace_pureState_mul']
  rw [← map_sum, ← trace_sum, ← Finset.sum_mul, sum_pureState_yuEigenvec, Matrix.one_mul,
    hρ.re_trace]

/-- Weighted rank-one relation `p_i • yuPureState ρ H i = √ρ * |Ψ_i⟩⟨Ψ_i| * √ρ`. -/
theorem yuProb_smul_yuPureState {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (H : Matrix n n 𝕜)
    (i : n) :
    yuProb ρ H i • yuPureState ρ H i =
      CFC.sqrt ρ * pureState (yuEigenvec ρ H i) * CFC.sqrt ρ := by
  have hsq_herm : (CFC.sqrt ρ).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  have hconj : CFC.sqrt ρ * pureState (yuEigenvec ρ H i) * CFC.sqrt ρ =
      pureState (CFC.sqrt ρ *ᵥ yuEigenvec ρ H i) := by
    conv_lhs => arg 2; rw [← hsq_herm.eq]
    exact mul_pureState_mul_conjTranspose' (CFC.sqrt ρ) (yuEigenvec ρ H i)
  rw [hconj, yuPureState_def, yuPureVec_def]
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) (Real.sqrt (yuProb ρ H i))⁻¹, pureState_smul]
  rcases (yuProb_nonneg hρ H i).eq_or_lt with h0 | hpos
  · have hzero : CFC.sqrt ρ *ᵥ yuEigenvec ρ H i = 0 := by
      have hs : ∑ k : n, ‖(CFC.sqrt ρ *ᵥ yuEigenvec ρ H i) k‖ ^ 2 = 0 := by
        rw [← re_star_dotProduct_self, ← yuProb_eq_dot_sqrt hρ H i, ← h0]
      ext k
      have hk := Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _) |>.mp hs k
        (Finset.mem_univ k)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hk)
    rw [← h0, zero_smul, hzero]; ext a b; simp [pureState_apply]
  · have hsqrt_pos : Real.sqrt (yuProb ρ H i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hcoeffR : yuProb ρ H i *
        ((Real.sqrt (yuProb ρ H i))⁻¹ * (Real.sqrt (yuProb ρ H i))⁻¹) = 1 := by
      have hsq : Real.sqrt (yuProb ρ H i) ^ 2 = yuProb ρ H i := Real.sq_sqrt hpos.le
      field_simp [hsqrt_pos]; rw [hsq]
    have hstar : (((Real.sqrt (yuProb ρ H i))⁻¹ : ℝ) : 𝕜) *
        star (((Real.sqrt (yuProb ρ H i))⁻¹ : ℝ) : 𝕜) =
        (((Real.sqrt (yuProb ρ H i))⁻¹ * (Real.sqrt (yuProb ρ H i))⁻¹ : ℝ) : 𝕜) := by
      rw [RCLike.star_def, RCLike.conj_ofReal, RCLike.ofReal_mul]
    rw [hstar, ← RCLike.real_smul_eq_coe_smul (K := 𝕜) ((Real.sqrt (yuProb ρ H i))⁻¹ *
      (Real.sqrt (yuProb ρ H i))⁻¹), smul_smul, hcoeffR, one_smul]

/-- Completeness of the Yu ensemble: `∑ i, yuProb ρ H i • yuPureState ρ H i = ρ`. -/
theorem sum_yuProb_smul_yuPureState {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (H : Matrix n n 𝕜) :
    ∑ i : n, yuProb ρ H i • yuPureState ρ H i = ρ := by
  simp_rw [yuProb_smul_yuPureState hρ H]
  rw [← Finset.sum_mul, ← Finset.mul_sum, sum_pureState_yuEigenvec, Matrix.mul_one,
    CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]

/-- Unit normalization of `yuPureVec ρ H i` whenever `0 < yuProb ρ H i`. -/
theorem yuPureVec_dotProduct_self_of_pos {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef)
    (H : Matrix n n 𝕜) {i : n} (hi : 0 < yuProb ρ H i) :
    star (yuPureVec ρ H i) ⬝ᵥ yuPureVec ρ H i = 1 := by
  have htr : (yuProb ρ H i • yuPureState ρ H i).trace = yuProb ρ H i := by
    have htr1 : (CFC.sqrt ρ * pureState (yuEigenvec ρ H i) * CFC.sqrt ρ).trace =
        (pureState (yuEigenvec ρ H i) * ρ).trace := by
      rw [trace_mul_cycle, CFC.sqrt_mul_sqrt_self ρ hρ.nonneg, trace_mul_comm]
    rw [yuProb_smul_yuPureState hρ H i, htr1, trace_pureState_mul',
      star_dotProduct_mulVec_of_herm hρ.isHermitian, ← yuProb_def]
  rw [trace_smul, yuPureState_def, pureState_trace, RCLike.real_smul_eq_coe_mul] at htr
  have hne : ((yuProb ρ H i : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hi.ne'
  exact mul_left_cancel₀ hne (by simpa [mul_one] using htr)

/-- When `ρ` is a positive-definite density matrix, `(yuProb ρ H, yuPureVec ρ H)` forms a
pure-state decomposition of `ρ` indexed by `n`. -/
theorem isPureDecomposition_yuEnsemble {ρ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix)
    (hρd : ρ.PosDef) (H : Matrix n n 𝕜) :
    IsPureDecomposition ρ (yuProb ρ H) (yuPureVec ρ H) :=
  ⟨yuProb_nonneg hρ.posSemidef H, sum_yuProb_eq_one hρ H,
    fun i ↦ yuPureVec_dotProduct_self_of_pos hρ.posSemidef H (yuProb_pos_of_posDef hρd H i),
    sum_yuProb_smul_yuPureState hρ.posSemidef H⟩

/-- For any density matrix `ρ` (of any rank), restricting the Yu ensemble to positive-weight
indices `{i : n // 0 < yuProb ρ H i}` gives a pure-state decomposition of `ρ`. -/
theorem isPureDecomposition_yuEnsemble_support {ρ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix)
    (H : Matrix n n 𝕜) :
    IsPureDecomposition ρ (fun i : {i : n // 0 < yuProb ρ H i} ↦ yuProb ρ H i.1)
      (fun i ↦ yuPureVec ρ H i.1) := by
  classical
  refine ⟨fun i ↦ (yuProb_nonneg hρ.posSemidef H i.1), ?_,
    fun i ↦ yuPureVec_dotProduct_self_of_pos hρ.posSemidef H i.2, ?_⟩
  · have hadd := Fintype.sum_subtype_add_sum_subtype (fun i : n ↦ 0 < yuProb ρ H i)
      (fun i : n ↦ yuProb ρ H i)
    have hrest : ∑ i : {i : n // ¬0 < yuProb ρ H i}, yuProb ρ H i.1 = 0 :=
      Finset.sum_eq_zero fun i _ ↦
        le_antisymm (not_lt.mp i.2) (yuProb_nonneg hρ.posSemidef H i.1)
    linarith [hadd, hrest, sum_yuProb_eq_one hρ H]
  · have hadd := Fintype.sum_subtype_add_sum_subtype (fun i : n ↦ 0 < yuProb ρ H i)
      (fun i : n ↦ yuProb ρ H i • yuPureState ρ H i)
    have hrest :
        ∑ i : {i : n // ¬0 < yuProb ρ H i}, yuProb ρ H i.1 • yuPureState ρ H i.1 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [le_antisymm (not_lt.mp i.2) (yuProb_nonneg hρ.posSemidef H i.1), zero_smul]
    rw [hrest, add_zero, sum_yuProb_smul_yuPureState hρ.posSemidef H] at hadd
    exact hadd

/-- Yu optimal-ensemble expectation identity: whenever `0 < yuProb ρ H i`, the expectation of
Hermitian `H` in the optimal pure state `yuPureState ρ H i` equals the `i`-th eigenvalue
`yuEigenval ρ H i` of `stateObservable ρ H`. -/
theorem stateExpectation_yuPureState {ρ H : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (hH : H.IsHermitian)
    {i : n} (hi : 0 < yuProb ρ H i) :
    stateExpectation (yuPureState ρ H i) H = yuEigenval ρ H i := by
  let L : Matrix n n 𝕜 := stateObservable ρ H
  have hL : L.IsHermitian := isHermitian_stateObservable ρ H
  have hEig : L *ᵥ yuEigenvec ρ H i = (yuEigenval ρ H i : 𝕜) • yuEigenvec ρ H i := by
    simpa [yuEigenvec_def, yuEigenval_def, RCLike.real_smul_eq_coe_smul] using
      hL.mulVec_eigenvectorBasis i
  have hdotL : ∀ w : n → 𝕜,
      star (yuEigenvec ρ H i) ⬝ᵥ (L *ᵥ w) =
        (yuEigenval ρ H i : 𝕜) * (star (yuEigenvec ρ H i) ⬝ᵥ w) := fun w ↦ by
    calc star (yuEigenvec ρ H i) ⬝ᵥ (L *ᵥ w)
        = star (L *ᵥ yuEigenvec ρ H i) ⬝ᵥ w := by
            rw [star_mulVec_dotProduct, hL.eq]
      _ = star ((yuEigenval ρ H i : 𝕜) • yuEigenvec ρ H i) ⬝ᵥ w := by rw [hEig]
      _ = (yuEigenval ρ H i : 𝕜) * (star (yuEigenvec ρ H i) ⬝ᵥ w) := by
            rw [star_smul, smul_dotProduct, RCLike.star_def, RCLike.conj_ofReal, smul_eq_mul]
  have hLHS : ((yuProb ρ H i : ℝ) : 𝕜) * (yuPureState ρ H i * H).trace =
      star (yuEigenvec ρ H i) ⬝ᵥ ((CFC.sqrt ρ * H * CFC.sqrt ρ) *ᵥ yuEigenvec ρ H i) := by
    rw [← RCLike.real_smul_eq_coe_mul, ← trace_smul, ← Matrix.smul_mul,
      yuProb_smul_yuPureState hρ H i, Matrix.mul_assoc (CFC.sqrt ρ * pureState _),
      Matrix.mul_assoc (CFC.sqrt ρ) (pureState _), trace_mul_comm (CFC.sqrt ρ),
      Matrix.mul_assoc (pureState _), trace_pureState_mul']
  have hRHS : star (yuEigenvec ρ H i) ⬝ᵥ ((CFC.sqrt ρ * H * CFC.sqrt ρ) *ᵥ yuEigenvec ρ H i) =
      ((yuProb ρ H i * yuEigenval ρ H i : ℝ) : 𝕜) := by
    rw [← anticomm_stateObservable hρ hH, smul_mulVec, dotProduct_smul, add_mulVec, dotProduct_add,
      ← mulVec_mulVec, ← mulVec_mulVec, hdotL, hEig, mulVec_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, star_dotProduct_mulVec_of_herm hρ.isHermitian, ← yuProb_def]
    push_cast; ring
  have hre := congrArg RCLike.re (hLHS.trans hRHS)
  rw [RCLike.re_ofReal_mul, RCLike.ofReal_re, ← stateExpectation_def] at hre
  exact mul_left_cancel₀ hi.ne' hre

/-- Weighted second-moment identity `∑ i, yuProb ρ H i * (yuEigenval ρ H i) ^ 2 =
RCLike.re (ρ * stateObservable ρ H ^ 2).trace`. -/
theorem sum_yuProb_mul_yuEigenval_sq {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (H : Matrix n n 𝕜) :
    ∑ i : n, yuProb ρ H i * (yuEigenval ρ H i) ^ 2 =
      RCLike.re (ρ * stateObservable ρ H ^ 2).trace := by
  let L : Matrix n n 𝕜 := stateObservable ρ H
  have hEig : ∀ i : n, L *ᵥ yuEigenvec ρ H i = (yuEigenval ρ H i : 𝕜) • yuEigenvec ρ H i :=
    fun i ↦ by
      simpa [yuEigenvec_def, yuEigenval_def, RCLike.real_smul_eq_coe_smul] using
        (isHermitian_stateObservable ρ H).mulVec_eigenvectorBasis i
  have hterm : ∀ i : n, ((yuProb ρ H i * (yuEigenval ρ H i) ^ 2 : ℝ) : 𝕜) =
      (pureState (yuEigenvec ρ H i) * (ρ * L ^ 2)).trace := fun i ↦ by
    rw [trace_pureState_mul', sq L, ← mulVec_mulVec, ← mulVec_mulVec, hEig i, mulVec_smul,
      hEig i, mulVec_smul, dotProduct_smul, mulVec_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, star_dotProduct_mulVec_of_herm hρ.isHermitian, ← yuProb_def]
    push_cast; ring
  have hsum : ((∑ i : n, yuProb ρ H i * (yuEigenval ρ H i) ^ 2 : ℝ) : 𝕜) =
      (ρ * L ^ 2).trace := by
    rw [RCLike.ofReal_sum]
    simp_rw [hterm, ← trace_sum, ← Finset.sum_mul, sum_pureState_yuEigenvec, Matrix.one_mul]
  simpa [RCLike.ofReal_re] using congrArg RCLike.re hsum

/-- The Yu ensemble achieves `4 * pureDecompositionVariance H (yuProb ρ H) (yuPureVec ρ H) =
quantumFisherInfo ρ H`. -/
theorem yuEnsemble_pureDecompositionVariance_eq {ρ H : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix)
    (hH : H.IsHermitian) :
    4 * pureDecompositionVariance H (yuProb ρ H) (yuPureVec ρ H) = quantumFisherInfo ρ H := by
  have hvar : pureDecompositionVariance H (yuProb ρ H) (yuPureVec ρ H) =
      RCLike.re (ρ * H ^ 2).trace - RCLike.re (ρ * stateObservable ρ H ^ 2).trace := by
    rw [pureDecompositionVariance_def]
    simp_rw [pureEnergyVariance_def, mul_sub, Finset.sum_sub_distrib, ← yuPureState_def]
    have hH2 : ∑ i : n, yuProb ρ H i * RCLike.re (yuPureState ρ H i * H ^ 2).trace =
        RCLike.re (ρ * H ^ 2).trace := by
      conv_rhs => rw [← sum_yuProb_smul_yuPureState hρ.posSemidef H]
      rw [Finset.sum_mul, trace_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.smul_mul, trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]
    have hE2 : ∑ i : n, yuProb ρ H i * stateExpectation (yuPureState ρ H i) H ^ 2 =
        ∑ i : n, yuProb ρ H i * (yuEigenval ρ H i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases (yuProb_nonneg hρ.posSemidef H i).eq_or_lt with h0 | hi
      · rw [← h0, zero_mul, zero_mul]
      · rw [stateExpectation_yuPureState hρ.posSemidef hH hi]
    rw [hH2, hE2, sum_yuProb_mul_yuEigenval_sq hρ.posSemidef H]
  rw [hvar, quantumFisherInfo_eq_of_posSemidef hρ.posSemidef hH]

/-- The support-restricted Yu ensemble also achieves the quantum Fisher information minimum. -/
theorem yuEnsemble_pureDecompositionVariance_support_eq {ρ H : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hH : H.IsHermitian) :
    4 * pureDecompositionVariance H (fun i : {i : n // 0 < yuProb ρ H i} ↦ yuProb ρ H i.1)
      (fun i ↦ yuPureVec ρ H i.1) = quantumFisherInfo ρ H := by
  classical
  have hsum : pureDecompositionVariance H (fun i : {i : n // 0 < yuProb ρ H i} ↦ yuProb ρ H i.1)
      (fun i ↦ yuPureVec ρ H i.1) = pureDecompositionVariance H (yuProb ρ H) (yuPureVec ρ H) := by
    have hadd := Fintype.sum_subtype_add_sum_subtype (fun i : n ↦ 0 < yuProb ρ H i)
      (fun i : n ↦ yuProb ρ H i * pureEnergyVariance H (yuPureVec ρ H i))
    have hrest : ∑ i : {i : n // ¬0 < yuProb ρ H i},
        yuProb ρ H i.1 * pureEnergyVariance H (yuPureVec ρ H i.1) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [le_antisymm (not_lt.mp i.2) (yuProb_nonneg hρ.posSemidef H i.1), zero_mul]
    rw [hrest, add_zero] at hadd
    simpa [pureDecompositionVariance_def] using hadd
  rw [hsum, yuEnsemble_pureDecompositionVariance_eq hρ hH]

end YuEnsemble

/-! ### 3. Tóth–Petz / Yu Variational Theorem, Convexity, and Uniqueness -/

section ConvexRoof

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private noncomputable def sqrtPinv (ρ : Matrix n n 𝕜) (hρ : ρ.PosSemidef) : Matrix n n 𝕜 :=
  (hρ.isHermitian.eigenvectorUnitary : Matrix n n 𝕜) *
    diagonal (fun k ↦ ((Real.sqrt (hρ.isHermitian.eigenvalues k))⁻¹ : 𝕜)) *
    (hρ.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)ᴴ

private noncomputable def rangeProj (ρ : Matrix n n 𝕜) (hρ : ρ.PosSemidef) : Matrix n n 𝕜 :=
  (hρ.isHermitian.eigenvectorUnitary : Matrix n n 𝕜) *
    diagonal (fun k ↦ if hρ.isHermitian.eigenvalues k = 0 then (0 : 𝕜) else 1) *
    (hρ.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)ᴴ

private lemma isHermitian_sqrtPinv {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) :
    (sqrtPinv ρ hρ).IsHermitian :=
  isHermitian_mul_mul_conjTranspose _ <| isHermitian_diagonal_iff.mpr fun k ↦ by
    rw [IsSelfAdjoint, RCLike.star_def, map_inv₀, RCLike.conj_ofReal]

private lemma isHermitian_rangeProj {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) :
    (rangeProj ρ hρ).IsHermitian :=
  isHermitian_mul_mul_conjTranspose _ <| isHermitian_diagonal_iff.mpr fun k ↦ by split_ifs <;> simp

private lemma conj_mul_conj_eq {U : Matrix n n 𝕜} (hUU : Uᴴ * U = 1) (A B : Matrix n n 𝕜) :
    (U * A * Uᴴ) * (U * B * Uᴴ) = U * (A * B) * Uᴴ := by
  calc (U * A * Uᴴ) * (U * B * Uᴴ) = U * A * (Uᴴ * U) * B * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (A * B) * Uᴴ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private lemma cfc_sqrt_spectral' {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) :
    CFC.sqrt ρ = (hρ.isHermitian.eigenvectorUnitary : Matrix n n 𝕜) *
      diagonal (fun k ↦ (Real.sqrt (hρ.isHermitian.eigenvalues k) : 𝕜)) *
      (hρ.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
  let U : Matrix n n 𝕜 := (hρ.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hρ.isHermitian.eigenvectorUnitary
  have hspec : ρ = U * diagonal (fun k ↦ (hρ.isHermitian.eigenvalues k : 𝕜)) * Uᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hρ.isHermitian.spectral_theorem
  have hpsd : (U * diagonal (fun k ↦ (Real.sqrt (hρ.isHermitian.eigenvalues k) : 𝕜)) *
      Uᴴ).PosSemidef :=
    (PosSemidef.diagonal fun k ↦ by simp [Real.sqrt_nonneg]).mul_mul_conjTranspose_same U
  refine CFC.sqrt_unique ?_ hpsd.nonneg
  rw [conj_mul_conj_eq hUU, diagonal_mul_diagonal]
  have hdiag : diagonal (fun k ↦ (Real.sqrt (hρ.isHermitian.eigenvalues k) : 𝕜) *
      (Real.sqrt (hρ.isHermitian.eigenvalues k) : 𝕜)) =
      diagonal (fun k ↦ (hρ.isHermitian.eigenvalues k : 𝕜)) := by
    congr 1; ext k
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (hρ.eigenvalues_nonneg k)]
  rw [hdiag, ← hspec]

private lemma cfc_sqrt_mul_sqrtPinv {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) :
    CFC.sqrt ρ * sqrtPinv ρ hρ = rangeProj ρ hρ := by
  let U : Matrix n n 𝕜 := (hρ.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hρ.isHermitian.eigenvectorUnitary
  rw [cfc_sqrt_spectral' hρ, sqrtPinv, rangeProj, conj_mul_conj_eq hUU, diagonal_mul_diagonal]
  congr 3; ext k
  by_cases hk : hρ.isHermitian.eigenvalues k = 0
  · simp [hk]
  · have hs : Real.sqrt (hρ.isHermitian.eigenvalues k) ≠ 0 :=
      (Real.sqrt_pos.mpr (lt_of_le_of_ne (hρ.eigenvalues_nonneg k) (Ne.symm hk))).ne'
    simp only [hk, ↓reduceIte]
    exact mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hs)


private lemma sqrtPinv_mul_cfc_sqrt {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) :
    sqrtPinv ρ hρ * CFC.sqrt ρ = rangeProj ρ hρ := by
  have hsq_herm : (CFC.sqrt ρ).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  have h1 := congrArg conjTranspose (cfc_sqrt_mul_sqrtPinv hρ)
  rw [conjTranspose_mul, (isHermitian_sqrtPinv hρ).eq, hsq_herm.eq,
    (isHermitian_rangeProj hρ).eq] at h1
  exact h1

private lemma rangeProj_mul_self {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) :
    rangeProj ρ hρ * rangeProj ρ hρ = rangeProj ρ hρ := by
  let U : Matrix n n 𝕜 := (hρ.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hρ.isHermitian.eigenvectorUnitary
  rw [rangeProj, conj_mul_conj_eq hUU, diagonal_mul_diagonal]
  congr 3; ext k; split_ifs <;> simp

private lemma sqrtPinv_mul_rho_mul_sqrtPinv {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) :
    sqrtPinv ρ hρ * ρ * sqrtPinv ρ hρ = rangeProj ρ hρ := by
  calc sqrtPinv ρ hρ * ρ * sqrtPinv ρ hρ
      = sqrtPinv ρ hρ * (CFC.sqrt ρ * CFC.sqrt ρ) * sqrtPinv ρ hρ := by
          rw [CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]
    _ = (sqrtPinv ρ hρ * CFC.sqrt ρ) * (CFC.sqrt ρ * sqrtPinv ρ hρ) := by
          simp only [Matrix.mul_assoc]
    _ = rangeProj ρ hρ * rangeProj ρ hρ := by rw [sqrtPinv_mul_cfc_sqrt, cfc_sqrt_mul_sqrtPinv]
    _ = rangeProj ρ hρ := rangeProj_mul_self hρ

private lemma rangeProj_mul_cfc_sqrt {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) :
    rangeProj ρ hρ * CFC.sqrt ρ = CFC.sqrt ρ := by
  let U : Matrix n n 𝕜 := (hρ.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hρ.isHermitian.eigenvectorUnitary
  rw [rangeProj, cfc_sqrt_spectral' hρ, conj_mul_conj_eq hUU, diagonal_mul_diagonal]
  congr 3; ext k; split_ifs with hk <;> simp [hk]

private lemma rangeProj_mul_sqrtPinv {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) :
    rangeProj ρ hρ * sqrtPinv ρ hρ = sqrtPinv ρ hρ := by
  let U : Matrix n n 𝕜 := (hρ.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hρ.isHermitian.eigenvectorUnitary
  rw [rangeProj, sqrtPinv, conj_mul_conj_eq hUU, diagonal_mul_diagonal]
  congr 3; ext k; split_ifs with hk <;> simp [hk]

private lemma rangeProj_mul_stateObservable {ρ H : Matrix n n 𝕜} (hρ : ρ.PosSemidef)
    (hH : H.IsHermitian) :
    rangeProj ρ hρ * stateObservable ρ H = stateObservable ρ H := by
  let U : Matrix n n 𝕜 := (hρ.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  let ev : n → ℝ := hρ.isHermitian.eigenvalues
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hρ.isHermitian.eigenvectorUnitary
  have hspec : ρ = U * diagonal (fun k ↦ (ev k : 𝕜)) * Uᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hρ.isHermitian.spectral_theorem
  have hker : ∀ v : n → 𝕜, ρ *ᵥ ((1 - rangeProj ρ hρ) *ᵥ v) = 0 := fun v ↦ by
    rw [mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one]
    have hmul : ρ * rangeProj ρ hρ = ρ := by
      conv_lhs => arg 1; rw [hspec]
      rw [rangeProj, conj_mul_conj_eq hUU, diagonal_mul_diagonal]
      have hdiag : diagonal (fun k ↦ (ev k : 𝕜) * if ev k = 0 then (0 : 𝕜) else 1) =
          diagonal (fun k ↦ (ev k : 𝕜)) := by
        congr 1; ext k; split_ifs with hk <;> simp [hk]
      rw [hdiag, ← hspec]
    rw [hmul, sub_self, zero_mulVec]
  have hL_diff : ∀ v : n → 𝕜, stateObservable ρ H *ᵥ ((1 - rangeProj ρ hρ) *ᵥ v) = 0 :=
    fun v ↦ mulVec_stateObservable_eq_zero_of_mulVec_eq_zero hρ hH (hker v)
  have hL_right : stateObservable ρ H * rangeProj ρ hρ = stateObservable ρ H := by
    have h0 : stateObservable ρ H * (1 - rangeProj ρ hρ) = 0 := by
      ext i j
      have hcol := hL_diff (Pi.single j 1)
      rw [mulVec_mulVec] at hcol
      have hi := congrFun hcol i
      rw [mulVec_single_one] at hi
      exact hi
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h0
    exact h0.symm
  have h1 := congrArg conjTranspose hL_right
  rw [conjTranspose_mul, (isHermitian_stateObservable ρ H).eq,
    (isHermitian_rangeProj hρ).eq] at h1
  exact h1

private lemma rangeProj_mulVec_of_isPureDecomposition {α : Type*} [Fintype α]
    {ρ : Matrix n n 𝕜} {p : α → ℝ} {ψ : α → n → 𝕜}
    (hdec : IsPureDecomposition ρ p ψ) {j : α} (hj : 0 < p j) :
    rangeProj ρ hdec.posSemidef *ᵥ ψ j = ψ j := by
  let P : Matrix n n 𝕜 := rangeProj ρ hdec.posSemidef
  let Q : Matrix n n 𝕜 := 1 - P
  have hQ_herm : Q.IsHermitian := isHermitian_one.sub (isHermitian_rangeProj hdec.posSemidef)
  have hQ_idem : Q * Q = Q := by
    dsimp only [Q]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      rangeProj_mul_self hdec.posSemidef]; abel
  have hPρ : P * ρ = ρ := by
    let U : Matrix n n 𝕜 := (hdec.posSemidef.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
    let ev : n → ℝ := hdec.posSemidef.isHermitian.eigenvalues
    have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
    have hspec : ρ = U * diagonal (fun k ↦ (ev k : 𝕜)) * Uᴴ := by
      simpa [Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
        Function.comp_def] using hdec.posSemidef.isHermitian.spectral_theorem
    conv_lhs => rhs; rw [hspec]
    change rangeProj ρ hdec.posSemidef * (U * diagonal (fun k ↦ (ev k : 𝕜)) * Uᴴ) = _
    rw [rangeProj, conj_mul_conj_eq hUU, diagonal_mul_diagonal]
    have hdiag : diagonal (fun k ↦ (if ev k = 0 then (0 : 𝕜) else 1) * (ev k : 𝕜)) =
        diagonal (fun k ↦ (ev k : 𝕜)) := by
      congr 1; ext k; split_ifs with hk <;> simp [hk]
    rw [hdiag, ← hspec]
  have hQρ : Q * ρ = 0 := by dsimp only [Q]; rw [Matrix.sub_mul, Matrix.one_mul, hPρ, sub_self]
  have hsum : ∑ k : α, p k * ‖star (ψ k) ⬝ᵥ (Q *ᵥ ψ j)‖ ^ 2 = 0 := by
    have h0 : RCLike.re (star (Q *ᵥ ψ j) ⬝ᵥ (ρ *ᵥ (Q *ᵥ ψ j))) = 0 := by
      rw [star_mulVec_dotProduct, hQ_herm.eq, mulVec_mulVec, mulVec_mulVec, hQρ,
        Matrix.zero_mul, zero_mulVec, dotProduct_zero, map_zero]
    have h1 : RCLike.re (star (Q *ᵥ ψ j) ⬝ᵥ (ρ *ᵥ (Q *ᵥ ψ j))) =
        ∑ k : α, p k * ‖star (ψ k) ⬝ᵥ (Q *ᵥ ψ j)‖ ^ 2 := by
      conv_lhs => rw [← hdec.sum_pureState]
      rw [sum_mulVec, dotProduct_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_mulVec, dotProduct_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]
      congr 1
      rw [pureState_mulVec, dotProduct_smul, smul_eq_mul, mul_comm,
        ← star_dotProduct_comm (ψ k) (Q *ᵥ ψ j), RCLike.star_def, RCLike.conj_mul,
        ← RCLike.ofReal_pow, RCLike.ofReal_re]
    exact h1.symm.trans h0
  have hj0 : ‖star (ψ j) ⬝ᵥ (Q *ᵥ ψ j)‖ ^ 2 = 0 :=
    (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hdec.nonneg k) (sq_nonneg _)).mp hsum j (Finset.mem_univ j))).resolve_left hj.ne'
  have hQdot : star (Q *ᵥ ψ j) ⬝ᵥ (Q *ᵥ ψ j) = 0 := by
    rw [star_mulVec_dotProduct, hQ_herm.eq, mulVec_mulVec, hQ_idem]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj0)
  have hQj : Q *ᵥ ψ j = 0 := by
    have hs : ∑ k : n, ‖(Q *ᵥ ψ j) k‖ ^ 2 = 0 := by rw [← re_star_dotProduct_self, hQdot, map_zero]
    ext k; exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hs k (Finset.mem_univ k)))
  dsimp only [Q, P] at hQj
  exact (sub_eq_zero.mp (by simpa [sub_mulVec, one_mulVec] using hQj)).symm

omit [DecidableEq n] in
private lemma re_star_dotProduct_mul_herm {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (χ : n → 𝕜) :
    RCLike.re (star χ ⬝ᵥ ((A * B) *ᵥ χ)) =
      RCLike.re (star χ ⬝ᵥ (((1 / 2 : 𝕜) • (A * B + B * A)) *ᵥ χ)) := by
  have hconj : star (star χ ⬝ᵥ ((A * B) *ᵥ χ)) = star χ ⬝ᵥ ((B * A) *ᵥ χ) := by
    calc star (star χ ⬝ᵥ ((A * B) *ᵥ χ))
        = star ((A * B) *ᵥ χ) ⬝ᵥ χ := star_dotProduct_comm χ ((A * B) *ᵥ χ)
      _ = star χ ⬝ᵥ ((A * B)ᴴ *ᵥ χ) := star_mulVec_dotProduct (A * B) χ χ
      _ = star χ ⬝ᵥ ((B * A) *ᵥ χ) := by rw [conjTranspose_mul, hB.eq, hA.eq]
  have hre : RCLike.re (star χ ⬝ᵥ ((B * A) *ᵥ χ)) = RCLike.re (star χ ⬝ᵥ ((A * B) *ᵥ χ)) := by
    rw [← hconj, RCLike.star_def, RCLike.conj_re]
  rw [smul_mulVec, dotProduct_smul, add_mulVec, dotProduct_add, smul_eq_mul,
    show (1 / 2 : 𝕜) = ((1 / 2 : ℝ) : 𝕜) by push_cast; rfl, RCLike.re_ofReal_mul, map_add, hre]
  ring

private lemma chi_norm_sq_sub_weighted_exp {ρ H : Matrix n n 𝕜} (hρ : ρ.PosSemidef)
    (hH : H.IsHermitian) {p_j : ℝ} (hpj : 0 ≤ p_j) {ψ_j : n → 𝕜}
    (hψj : star ψ_j ⬝ᵥ ψ_j = 1) (hrange : rangeProj ρ hρ *ᵥ ψ_j = ψ_j) :
    let χ : n → 𝕜 := Real.sqrt p_j • (sqrtPinv ρ hρ *ᵥ ψ_j)
    let u : n → 𝕜 := CFC.sqrt ρ *ᵥ χ
    let v : n → 𝕜 := CFC.sqrt ρ *ᵥ (stateObservable ρ H *ᵥ χ)
    let e : ℝ := stateExpectation (pureState ψ_j) H
    u = Real.sqrt p_j • ψ_j ∧ RCLike.re (star u ⬝ᵥ u) = p_j ∧
      RCLike.re (star u ⬝ᵥ v) = p_j * e ∧ 0 ≤ RCLike.re (star v ⬝ᵥ v) - p_j * e ^ 2 ∧
      (RCLike.re (star v ⬝ᵥ v) = p_j * e ^ 2 → v = (e : 𝕜) • u) := by
  intro χ u v e
  have hsq_herm := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  have hu : u = Real.sqrt p_j • ψ_j := by
    dsimp only [u, χ]; rw [mulVec_smul, mulVec_mulVec, cfc_sqrt_mul_sqrtPinv, hrange]
  have huu : RCLike.re (star u ⬝ᵥ u) = p_j := by
    rw [hu, RCLike.real_smul_eq_coe_smul (K := 𝕜), star_smul, smul_dotProduct, dotProduct_smul,
      RCLike.star_def, RCLike.conj_ofReal, smul_eq_mul, smul_eq_mul, hψj, mul_one,
      ← RCLike.ofReal_mul, RCLike.ofReal_re, Real.mul_self_sqrt hpj]
  have huv : RCLike.re (star u ⬝ᵥ v) = p_j * e := by
    have hL_herm := isHermitian_stateObservable ρ H
    have h1 : star u ⬝ᵥ v = star χ ⬝ᵥ ((ρ * stateObservable ρ H) *ᵥ χ) := by
      dsimp only [u, v]
      rw [star_mulVec_dotProduct, hsq_herm.eq, mulVec_mulVec, mulVec_mulVec,
        CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]
    have h2 : star χ ⬝ᵥ ((CFC.sqrt ρ * H * CFC.sqrt ρ) *ᵥ χ) = star u ⬝ᵥ (H *ᵥ u) := by
      dsimp only [u]; rw [star_mulVec_dotProduct, hsq_herm.eq, mulVec_mulVec, mulVec_mulVec]
    rw [h1, re_star_dotProduct_mul_herm hρ.isHermitian hL_herm,
      add_comm (ρ * stateObservable ρ H) _, anticomm_stateObservable hρ hH, h2]
    change RCLike.re (star u ⬝ᵥ (H *ᵥ u)) = p_j * e
    rw [hu, RCLike.real_smul_eq_coe_smul (K := 𝕜), star_smul, smul_dotProduct, mulVec_smul,
      dotProduct_smul, RCLike.star_def, RCLike.conj_ofReal, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← RCLike.ofReal_mul, Real.mul_self_sqrt hpj, RCLike.re_ofReal_mul,
      ← pureState_stateExpectation H ψ_j]
  let w : n → 𝕜 := v - (e : 𝕜) • u
  have hw : RCLike.re (star w ⬝ᵥ w) = RCLike.re (star v ⬝ᵥ v) - p_j * e ^ 2 := by
    have hvu : RCLike.re (star v ⬝ᵥ u) = p_j * e := by
      rw [← huv, ← star_dotProduct_comm v u, RCLike.star_def, RCLike.conj_re]
    dsimp only [w]
    simp only [star_sub, sub_dotProduct, dotProduct_sub, star_smul, smul_dotProduct,
      dotProduct_smul, RCLike.star_def, RCLike.conj_ofReal, smul_eq_mul, map_sub,
      RCLike.re_ofReal_mul, huu, huv, hvu]
    ring
  refine ⟨hu, huu, huv,
    hw ▸ (by rw [re_star_dotProduct_self]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    fun heq ↦ ?_⟩
  have hw0 : RCLike.re (star w ⬝ᵥ w) = 0 := by rw [hw, heq, sub_self]
  rw [re_star_dotProduct_self] at hw0
  exact sub_eq_zero.mp (funext fun k ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hw0 k (Finset.mem_univ k))))

private lemma sum_chi_pureState_eq_rangeProj {α : Type*} [Fintype α]
    {ρ : Matrix n n 𝕜} {p : α → ℝ} {ψ : α → n → 𝕜} (hdec : IsPureDecomposition ρ p ψ) :
    ∑ j : α, pureState (Real.sqrt (p j) • (sqrtPinv ρ hdec.posSemidef *ᵥ ψ j)) =
      rangeProj ρ hdec.posSemidef := by
  let S : Matrix n n 𝕜 := sqrtPinv ρ hdec.posSemidef
  have hterm : ∀ j : α,
      pureState (Real.sqrt (p j) • (S *ᵥ ψ j)) = S * (p j • pureState (ψ j)) * Sᴴ := fun j ↦ by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), pureState_smul, RCLike.star_def,
      RCLike.conj_ofReal, ← RCLike.ofReal_mul, Real.mul_self_sqrt (hdec.nonneg j),
      ← RCLike.real_smul_eq_coe_smul (K := 𝕜), ← mul_pureState_mul_conjTranspose' S (ψ j),
      ← Matrix.smul_mul, ← Matrix.mul_smul]
  calc ∑ j : α, pureState (Real.sqrt (p j) • (S *ᵥ ψ j))
      = ∑ j : α, S * (p j • pureState (ψ j)) * Sᴴ := Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = S * ρ * S := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, hdec.sum_pureState,
            (isHermitian_sqrtPinv hdec.posSemidef).eq]
    _ = rangeProj ρ hdec.posSemidef := sqrtPinv_mul_rho_mul_sqrtPinv hdec.posSemidef

private lemma sum_norm_sq_v_eq {α : Type*} [Fintype α] {ρ H : Matrix n n 𝕜}
    (hH : H.IsHermitian) {p : α → ℝ} {ψ : α → n → 𝕜} (hdec : IsPureDecomposition ρ p ψ) :
    ∑ j : α,
        RCLike.re (star (CFC.sqrt ρ *ᵥ (stateObservable ρ H *ᵥ
            (Real.sqrt (p j) • (sqrtPinv ρ hdec.posSemidef *ᵥ ψ j)))) ⬝ᵥ
          (CFC.sqrt ρ *ᵥ (stateObservable ρ H *ᵥ
            (Real.sqrt (p j) • (sqrtPinv ρ hdec.posSemidef *ᵥ ψ j))))) =
      RCLike.re (ρ * stateObservable ρ H ^ 2).trace := by
  let L : Matrix n n 𝕜 := stateObservable ρ H
  let S : Matrix n n 𝕜 := sqrtPinv ρ hdec.posSemidef
  have hL : L.IsHermitian := isHermitian_stateObservable ρ H
  have hsq : (CFC.sqrt ρ).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  have hterm : ∀ j : α,
      star (CFC.sqrt ρ *ᵥ (L *ᵥ (Real.sqrt (p j) • (S *ᵥ ψ j)))) ⬝ᵥ
        (CFC.sqrt ρ *ᵥ (L *ᵥ (Real.sqrt (p j) • (S *ᵥ ψ j)))) =
      (pureState (Real.sqrt (p j) • (S *ᵥ ψ j)) * (L * ρ * L)).trace := fun j ↦ by
    rw [trace_pureState_mul', star_mulVec_dotProduct, star_mulVec_dotProduct, hsq.eq, hL.eq,
      mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt ρ) (CFC.sqrt ρ),
      CFC.sqrt_mul_sqrt_self ρ hdec.posSemidef.nonneg]
  have hr : rangeProj ρ hdec.posSemidef * (L * ρ * L) = L * ρ * L := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, rangeProj_mul_stateObservable hdec.posSemidef hH]
  calc ∑ j : α, RCLike.re (star (CFC.sqrt ρ *ᵥ (L *ᵥ (Real.sqrt (p j) • (S *ᵥ ψ j)))) ⬝ᵥ
          (CFC.sqrt ρ *ᵥ (L *ᵥ (Real.sqrt (p j) • (S *ᵥ ψ j)))))
      = RCLike.re ((∑ j : α, pureState (Real.sqrt (p j) • (S *ᵥ ψ j))) * (L * ρ * L)).trace := by
          simp_rw [hterm, ← map_sum, ← trace_sum, ← Finset.sum_mul]
    _ = RCLike.re (L * ρ * L).trace := by rw [sum_chi_pureState_eq_rangeProj hdec, hr]
    _ = RCLike.re (ρ * L ^ 2).trace := by
          rw [trace_mul_comm (L * ρ) L, ← Matrix.mul_assoc, trace_mul_comm (L * L) ρ, ← sq]

/-- **Tóth–Petz / Yu convex-roof lower bound**: for any Hermitian observable `H` and any finite
pure-state decomposition `(p, ψ)` of `ρ`,
`quantumFisherInfo ρ H ≤ 4 * pureDecompositionVariance H p ψ`. -/
theorem quantumFisherInfo_le_four_mul_pureDecompositionVariance {α : Type*} [Fintype α]
    {ρ H : Matrix n n 𝕜} {p : α → ℝ} {ψ : α → n → 𝕜}
    (hH : H.IsHermitian) (hdec : IsPureDecomposition ρ p ψ) :
    quantumFisherInfo ρ H ≤ 4 * pureDecompositionVariance H p ψ := by
  have hsum_le : ∑ j : α, p j * stateExpectation (pureState (ψ j)) H ^ 2 ≤
      RCLike.re (ρ * stateObservable ρ H ^ 2).trace := by
    rw [← sum_norm_sq_v_eq hH hdec]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rcases (hdec.nonneg j).eq_or_lt with hj0 | hjpos
    · rw [← hj0, zero_mul, re_star_dotProduct_self]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · exact sub_nonneg.mp (chi_norm_sq_sub_weighted_exp hdec.posSemidef hH (hdec.nonneg j)
        (hdec.unit j) (rangeProj_mulVec_of_isPureDecomposition hdec hjpos)).2.2.2.1
  have hvar : pureDecompositionVariance H p ψ =
      RCLike.re (ρ * H ^ 2).trace - ∑ j : α, p j * stateExpectation (pureState (ψ j)) H ^ 2 := by
    rw [pureDecompositionVariance_def]
    simp_rw [pureEnergyVariance_def, mul_sub, Finset.sum_sub_distrib, ← hdec.re_trace_mul_sq]
  rw [quantumFisherInfo_eq_of_posSemidef hdec.posSemidef hH, hvar]
  linarith

private lemma isPureDecomposition_reindex {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    {ρ H : Matrix n n 𝕜} {p : β → ℝ} {ψ : β → n → 𝕜} (h : IsPureDecomposition ρ p ψ) :
    IsPureDecomposition ρ (p ∘ e) (ψ ∘ e) ∧
      pureDecompositionVariance H (p ∘ e) (ψ ∘ e) = pureDecompositionVariance H p ψ := by
  refine ⟨⟨fun i ↦ h.nonneg (e i), ?_, fun i ↦ h.unit (e i), ?_⟩, ?_⟩
  · simpa [Function.comp_apply] using (Equiv.sum_comp e p).trans h.sum_eq_one
  · simpa [Function.comp_apply] using
      (Equiv.sum_comp e (fun b ↦ p b • pureState (ψ b))).trans h.sum_pureState
  · simp only [pureDecompositionVariance_def, Function.comp_apply]
    exact Equiv.sum_comp e fun b ↦ p b * pureEnergyVariance H (ψ b)

/-- **Convex-roof exact infimum identity**: for every density matrix `ρ` and Hermitian observable
`H`, the infimum of `pureDecompositionVariance H p ψ` over all finite pure-state decompositions
of `ρ` equals `(1 / 4) * quantumFisherInfo ρ H`. -/
theorem sInf_pureDecompositionVariance_eq_quarter_quantumFisherInfo
    {ρ H : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) (hH : H.IsHermitian) :
    sInf {v : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ) (ψ : Fin m → n → 𝕜),
      IsPureDecomposition ρ p ψ ∧ pureDecompositionVariance H p ψ = v} =
      (1 / 4 : ℝ) * quantumFisherInfo ρ H := by
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · let α := {i : n // 0 < yuProb ρ H i}
    let e := Fintype.equivFin α
    have hr := isPureDecomposition_reindex e.symm (H := H)
      (isPureDecomposition_yuEnsemble_support hρ H)
    have hopt := yuEnsemble_pureDecompositionVariance_support_eq hρ hH
    refine ⟨Fintype.card α, _, _, hr.1, ?_⟩
    rw [hr.2]; linarith
  · rintro v ⟨m, p, ψ, hdec, rfl⟩
    linarith [quantumFisherInfo_le_four_mul_pureDecompositionVariance hH hdec]

/-- **Convexity of Quantum Fisher Information**: `ρ ↦ quantumFisherInfo ρ H` is convex on the
convex set of density matrices whenever `H` is Hermitian. -/
theorem quantumFisherInfo_convex {H : Matrix n n 𝕜} (hH : H.IsHermitian) :
    ConvexOn ℝ {ρ : Matrix n n 𝕜 | ρ.IsDensityMatrix} (fun ρ ↦ quantumFisherInfo ρ H) := by
  refine ⟨convex_setOf_isDensityMatrix, fun ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab ↦ ?_⟩
  have hdec₁ := isPureDecomposition_yuEnsemble_support hρ₁ H
  have hdec₂ := isPureDecomposition_yuEnsemble_support hρ₂ H
  let α₁ := {i : n // 0 < yuProb ρ₁ H i}
  let α₂ := {i : n // 0 < yuProb ρ₂ H i}
  let p : α₁ ⊕ α₂ → ℝ := Sum.elim (fun i ↦ a * yuProb ρ₁ H i.1) (fun j ↦ b * yuProb ρ₂ H j.1)
  let ψ : α₁ ⊕ α₂ → n → 𝕜 := Sum.elim (fun i ↦ yuPureVec ρ₁ H i.1) (fun j ↦ yuPureVec ρ₂ H j.1)
  have hdec : IsPureDecomposition (a • ρ₁ + b • ρ₂) p ψ := by
    refine ⟨fun x ↦ ?_, ?_, fun x ↦ ?_, ?_⟩
    · rcases x with i | j
      · exact mul_nonneg ha (hdec₁.nonneg i)
      · exact mul_nonneg hb (hdec₂.nonneg j)
    · simp only [p, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum]
      rw [hdec₁.sum_eq_one, hdec₂.sum_eq_one, mul_one, mul_one, hab]
    · rcases x with i | j
      · exact hdec₁.unit i
      · exact hdec₂.unit j
    · simp only [p, ψ, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_smul,
        ← Finset.smul_sum]
      rw [hdec₁.sum_pureState, hdec₂.sum_pureState]
  have hbound := quantumFisherInfo_le_four_mul_pureDecompositionVariance hH hdec
  have hvar : pureDecompositionVariance H p ψ =
      a * pureDecompositionVariance H (fun i : α₁ ↦ yuProb ρ₁ H i.1)
          (fun i : α₁ ↦ yuPureVec ρ₁ H i.1) +
        b * pureDecompositionVariance H (fun j : α₂ ↦ yuProb ρ₂ H j.1)
          (fun j : α₂ ↦ yuPureVec ρ₂ H j.1) := by
    simp only [pureDecompositionVariance_def, p, ψ, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, mul_assoc, ← Finset.mul_sum]
  rw [hvar] at hbound
  have h1 := yuEnsemble_pureDecompositionVariance_support_eq hρ₁ hH
  have h2 := yuEnsemble_pureDecompositionVariance_support_eq hρ₂ hH
  dsimp only; rw [smul_eq_mul, smul_eq_mul, ← h1, ← h2]
  linarith [hbound, show 4 * (a * pureDecompositionVariance H
      (fun i : α₁ ↦ yuProb ρ₁ H i.1) (fun i : α₁ ↦ yuPureVec ρ₁ H i.1) +
      b * pureDecompositionVariance H (fun j : α₂ ↦ yuProb ρ₂ H j.1)
        (fun j : α₂ ↦ yuPureVec ρ₂ H j.1)) =
    a * (4 * pureDecompositionVariance H (fun i : α₁ ↦ yuProb ρ₁ H i.1)
      (fun i : α₁ ↦ yuPureVec ρ₁ H i.1)) +
    b * (4 * pureDecompositionVariance H (fun j : α₂ ↦ yuProb ρ₂ H j.1)
      (fun j : α₂ ↦ yuPureVec ρ₂ H j.1)) by ring]

/-- **Convex-roof persistence of optimality**: if `(p, φ)` is a strictly positive-weight optimal
decomposition of `ρ` (`4 * V_H(p, φ) = F_Q(ρ, H)`), then for any probability weights `p'`, the
same family `φ` remains optimal for `∑ i, p' i • pureState (φ i)`. -/
theorem pureDecompositionVariance_eq_of_convexCombination {α : Type*} [Fintype α]
    {ρ H : Matrix n n 𝕜} {p : α → ℝ} {φ : α → n → 𝕜} (hH : H.IsHermitian)
    (hdec : IsPureDecomposition ρ p φ) (hp_pos : ∀ i : α, 0 < p i)
    (hopt : 4 * pureDecompositionVariance H p φ = quantumFisherInfo ρ H)
    {p' : α → ℝ} (hp'_nonneg : ∀ i : α, 0 ≤ p' i) (hp'_sum : ∑ i : α, p' i = 1) :
    4 * pureDecompositionVariance H p' φ =
      quantumFisherInfo (∑ i : α, p' i • pureState (φ i)) H := by
  let ρ' : Matrix n n 𝕜 := ∑ i : α, p' i • pureState (φ i)
  have hdec' : IsPureDecomposition ρ' p' φ := ⟨hp'_nonneg, hp'_sum, hdec.unit, rfl⟩
  have hle' := quantumFisherInfo_le_four_mul_pureDecompositionVariance hH hdec'
  have hne : Nonempty α := by
    by_contra hempty; have := not_nonempty_iff.mp hempty
    have hs := hdec.sum_eq_one; simp at hs
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty p
  have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hp_pos i
  have hm_le_one : m ≤ 1 := by
    obtain ⟨i₀⟩ := hne
    have h1 := Finset.single_le_sum (fun i _ ↦ hdec.nonneg i) (Finset.mem_univ i₀)
    linarith [Finset.inf'_le p (Finset.mem_univ i₀), hdec.sum_eq_one]
  let t : ℝ := m / 2
  have ht_pos : 0 < t := half_pos hm_pos
  have ht1_pos : 0 < 1 - t := by dsimp only [t]; linarith
  let p'' : α → ℝ := fun i ↦ (p i - t * p' i) / (1 - t)
  have hp''_nn : ∀ i : α, 0 ≤ p'' i := fun i ↦ div_nonneg (sub_nonneg.mpr <| by
    have h1 := Finset.single_le_sum (fun j _ ↦ hp'_nonneg j) (Finset.mem_univ i)
    have hpi : m ≤ p i := Finset.inf'_le p (Finset.mem_univ i)
    have hp1 : p' i ≤ 1 := h1.trans hp'_sum.le
    dsimp only [t]; nlinarith) ht1_pos.le
  have hp''_sum : ∑ i : α, p'' i = 1 := by
    simp only [p'', ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hdec.sum_eq_one, hp'_sum]
    field_simp [ht1_pos.ne']
  let ρ'' : Matrix n n 𝕜 := ∑ i : α, p'' i • pureState (φ i)
  have hdec'' : IsPureDecomposition ρ'' p'' φ := ⟨hp''_nn, hp''_sum, hdec.unit, rfl⟩
  have hle'' := quantumFisherInfo_le_four_mul_pureDecompositionVariance hH hdec''
  have hmix : t • ρ' + (1 - t) • ρ'' = ρ := by
    rw [← hdec.sum_pureState]
    simp only [ρ', ρ'', Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1; dsimp only [p'']; field_simp [ht1_pos.ne']; ring
  have hconv := (quantumFisherInfo_convex hH).2 hdec'.isDensityMatrix hdec''.isDensityMatrix
    ht_pos.le ht1_pos.le (by ring)
  rw [hmix] at hconv
  have hlin : t * pureDecompositionVariance H p' φ + (1 - t) * pureDecompositionVariance H p'' φ =
      pureDecompositionVariance H p φ := by
    simp only [pureDecompositionVariance_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [p'']; field_simp [ht1_pos.ne']; ring
  simp only [smul_eq_mul] at hconv
  by_contra hne_opt
  have hlt1 : quantumFisherInfo ρ' H < 4 * pureDecompositionVariance H p' φ :=
    lt_of_le_of_ne hle' fun heq ↦ hne_opt heq.symm
  have hmul1 : t * quantumFisherInfo ρ' H < t * (4 * pureDecompositionVariance H p' φ) :=
    mul_lt_mul_of_pos_left hlt1 ht_pos
  have hmul2 : (1 - t) * quantumFisherInfo ρ'' H ≤
      (1 - t) * (4 * pureDecompositionVariance H p'' φ) :=
    mul_le_mul_of_nonneg_left hle'' ht1_pos.le
  linarith

private lemma rangeProj_eq_one_of_posDef {ρ : Matrix n n 𝕜} (hρ : ρ.PosDef) :
    rangeProj ρ hρ.posSemidef = 1 := by
  let U : Matrix n n 𝕜 := (hρ.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  rw [rangeProj]
  have hdiag : diagonal (fun j ↦ if hρ.isHermitian.eigenvalues j = 0 then (0 : 𝕜) else 1) = 1 := by
    ext a b; simp only [diagonal_apply, Matrix.one_apply]
    split_ifs with hab ha0
    · subst hab; exact False.elim ((hρ.eigenvalues_pos a).ne' ha0)
    · rfl
    · rfl
  rw [hdiag, Matrix.mul_one, hUU']

/-- When `ρ` is positive definite, the Yu optimal vectors `yuPureVec ρ H` are `𝕜`-linearly
independent. -/
theorem yuPureVec_linearIndependent {ρ : Matrix n n 𝕜} (hρ : ρ.PosDef) (H : Matrix n n 𝕜) :
    LinearIndependent 𝕜 (yuPureVec ρ H) := by
  have horth : Orthonormal 𝕜 (fun i : n ↦ WithLp.toLp 2 (yuEigenvec ρ H i)) := by
    refine orthonormal_iff_ite.mpr fun i j ↦ ?_
    simpa [yuEigenvec_def] using
      (orthonormal_iff_ite.mp (isHermitian_stateObservable ρ H).eigenvectorBasis.orthonormal) i j
  have hlin_eig : LinearIndependent 𝕜 (yuEigenvec ρ H) := by
    refine linearIndependent_iff'.mpr fun s g hg i hi ↦ ?_
    exact (linearIndependent_iff'.mp horth.linearIndependent) s g
      (by ext a; simpa using congrFun hg a) i hi
  refine linearIndependent_iff'.mpr fun s g hg i hi ↦ ?_
  have hg_eig : ∑ k ∈ s, (g k * (((Real.sqrt (yuProb ρ H k))⁻¹ : ℝ) : 𝕜)) •
      yuEigenvec ρ H k = 0 := by
    have hmul : sqrtPinv ρ hρ.posSemidef *ᵥ ∑ k ∈ s, g k • yuPureVec ρ H k = 0 := by
      rw [hg, mulVec_zero]
    rw [mulVec_sum] at hmul
    have hterm : ∀ k ∈ s, sqrtPinv ρ hρ.posSemidef *ᵥ (g k • yuPureVec ρ H k) =
        (g k * (((Real.sqrt (yuProb ρ H k))⁻¹ : ℝ) : 𝕜)) • yuEigenvec ρ H k := fun k _ ↦ by
      rw [mulVec_smul, yuPureVec_def, RCLike.real_smul_eq_coe_smul (K := 𝕜), mulVec_smul,
        smul_smul, mulVec_mulVec, sqrtPinv_mul_cfc_sqrt hρ.posSemidef,
        rangeProj_eq_one_of_posDef hρ, one_mulVec]
    rwa [Finset.sum_congr rfl hterm] at hmul
  have hzero := (linearIndependent_iff'.mp hlin_eig) s _ hg_eig i hi
  have hpos : (Real.sqrt (yuProb ρ H i))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (yuProb_pos_of_posDef hρ H i)).ne'
  exact (mul_eq_zero.mp hzero).resolve_right (RCLike.ofReal_ne_zero.mpr hpos)

/-- When `ρ` is positive definite, the Yu optimal rank-one pure states `yuPureState ρ H` are
`𝕜`-linearly independent in `Matrix n n 𝕜`. -/
theorem yuPureState_linearIndependent {ρ : Matrix n n 𝕜} (hρ : ρ.PosDef) (H : Matrix n n 𝕜) :
    LinearIndependent 𝕜 (yuPureState ρ H) := by
  refine linearIndependent_iff'.mpr fun s c hc i hi ↦ ?_
  let S : Matrix n n 𝕜 := sqrtPinv ρ hρ.posSemidef
  have hS_conj : ∀ k : n,
      S * (yuProb ρ H k • yuPureState ρ H k) * S = pureState (yuEigenvec ρ H k) := fun k ↦ by
    rw [yuProb_smul_yuPureState hρ.posSemidef H k]
    calc S * (CFC.sqrt ρ * pureState (yuEigenvec ρ H k) * CFC.sqrt ρ) * S
        = (S * CFC.sqrt ρ) * pureState (yuEigenvec ρ H k) * (CFC.sqrt ρ * S) := by
            simp only [Matrix.mul_assoc]
      _ = pureState (yuEigenvec ρ H k) := by
            rw [sqrtPinv_mul_cfc_sqrt, cfc_sqrt_mul_sqrtPinv, rangeProj_eq_one_of_posDef hρ,
              Matrix.one_mul, Matrix.mul_one]
  have h0 : ∑ k ∈ s, (c k / (yuProb ρ H k : 𝕜)) • pureState (yuEigenvec ρ H k) = 0 := by
    have hmul : S * (∑ k ∈ s, c k • yuPureState ρ H k) * S = 0 := by
      rw [hc, Matrix.mul_zero, Matrix.zero_mul]
    rw [Finset.mul_sum, Finset.sum_mul] at hmul
    have hterm : ∀ k ∈ s, S * (c k • yuPureState ρ H k) * S =
        (c k / (yuProb ρ H k : 𝕜)) • pureState (yuEigenvec ρ H k) := fun k _ ↦ by
      have hpne : (yuProb ρ H k : 𝕜) ≠ 0 :=
        RCLike.ofReal_ne_zero.mpr (yuProb_pos_of_posDef hρ H k).ne'
      calc S * (c k • yuPureState ρ H k) * S
          = c k • (S * yuPureState ρ H k * S) := by rw [Matrix.mul_smul, Matrix.smul_mul]
        _ = (c k / (yuProb ρ H k : 𝕜)) • (S * (yuProb ρ H k • yuPureState ρ H k) * S) := by
              rw [Matrix.mul_smul, Matrix.smul_mul, RCLike.real_smul_eq_coe_smul (K := 𝕜),
                smul_smul, div_mul_cancel₀ _ hpne]
        _ = (c k / (yuProb ρ H k : 𝕜)) • pureState (yuEigenvec ρ H k) := by rw [hS_conj k]
    rwa [Finset.sum_congr rfl hterm] at hmul
  have hv : (∑ k ∈ s, (c k / (yuProb ρ H k : 𝕜)) • pureState (yuEigenvec ρ H k)) *ᵥ
      yuEigenvec ρ H i = 0 := by rw [h0, zero_mulVec]
  rw [sum_mulVec] at hv
  have hcol : ∀ k ∈ s,
      ((c k / (yuProb ρ H k : 𝕜)) • pureState (yuEigenvec ρ H k)) *ᵥ yuEigenvec ρ H i =
        if k = i then (c i / (yuProb ρ H i : 𝕜)) • yuEigenvec ρ H i else 0 := fun k _ ↦ by
    rw [smul_mulVec, pureState_mulVec, yuEigenvec_dotProduct]
    split_ifs with hki
    · subst hki; rw [one_smul]
    · rw [zero_smul, smul_zero]
  rw [Finset.sum_congr rfl hcol, Finset.sum_ite_eq'] at hv
  simp only [hi, ↓reduceIte] at hv
  have hdiv : c i / (yuProb ρ H i : 𝕜) = 0 :=
    (smul_eq_zero.mp hv).resolve_right (yuEigenvec_ne_zero ρ H i)
  have hpne : (yuProb ρ H i : 𝕜) ≠ 0 :=
    RCLike.ofReal_ne_zero.mpr (yuProb_pos_of_posDef hρ H i).ne'
  exact (div_eq_zero_iff.mp hdiv).resolve_right hpne

/-- **Uniqueness of the optimal decomposition under simple spectrum**: if `stateObservable ρ H`
has distinct eigenvalues (`Function.Injective (yuEigenval ρ H)`), then any optimal pure-state
decomposition `(p', ψ)` of `ρ` has the exact same set of positive-weight pure-state density
matrices as the Yu ensemble. -/
theorem yuEnsemble_unique_of_simpleSpectrum {α : Type*} [Fintype α]
    {ρ H : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) (hH : H.IsHermitian)
    (hspec : Function.Injective (yuEigenval ρ H))
    {p' : α → ℝ} {ψ : α → n → 𝕜} (hdec : IsPureDecomposition ρ p' ψ)
    (hopt : 4 * pureDecompositionVariance H p' ψ = quantumFisherInfo ρ H) :
    {P : Matrix n n 𝕜 | ∃ j : α, 0 < p' j ∧ pureState (ψ j) = P} =
      {P : Matrix n n 𝕜 | ∃ i : n, 0 < yuProb ρ H i ∧ yuPureState ρ H i = P} := by
  let L : Matrix n n 𝕜 := stateObservable ρ H
  have hL : L.IsHermitian := isHermitian_stateObservable ρ H
  let χ : α → n → 𝕜 := fun j ↦ Real.sqrt (p' j) • (sqrtPinv ρ hρ.posSemidef *ᵥ ψ j)
  let v : α → n → 𝕜 := fun j ↦ CFC.sqrt ρ *ᵥ (L *ᵥ χ j)
  have hsum_eq : ∑ j : α, p' j * stateExpectation (pureState (ψ j)) H ^ 2 =
      ∑ j : α, RCLike.re (star (v j) ⬝ᵥ v j) := by
    have hvar : pureDecompositionVariance H p' ψ =
        RCLike.re (ρ * H ^ 2).trace - ∑ j : α, p' j * stateExpectation (pureState (ψ j)) H ^ 2 := by
      rw [pureDecompositionVariance_def]
      simp_rw [pureEnergyVariance_def, mul_sub, Finset.sum_sub_distrib, ← hdec.re_trace_mul_sq]
    rw [quantumFisherInfo_eq_of_posSemidef hρ.posSemidef hH, hvar] at hopt
    rw [sum_norm_sq_v_eq hH hdec]; linarith
  have hterm_eq : ∀ j : α,
      p' j * stateExpectation (pureState (ψ j)) H ^ 2 = RCLike.re (star (v j) ⬝ᵥ v j) :=
    fun j ↦ (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun k _ ↦ by
      rcases (hdec.nonneg k).eq_or_lt with hk0 | hkpos
      · rw [← hk0, zero_mul, re_star_dotProduct_self]
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      · exact sub_nonneg.mp (chi_norm_sq_sub_weighted_exp hρ.posSemidef hH (hdec.nonneg k)
          (hdec.unit k) (rangeProj_mulVec_of_isPureDecomposition hdec hkpos)).2.2.2.1).mp
      hsum_eq j (Finset.mem_univ j)
  have hmatch : ∀ j : α, 0 < p' j → ∃ i : n, 0 < yuProb ρ H i ∧
      (∃ c : 𝕜, c ≠ 0 ∧ χ j = c • yuEigenvec ρ H i) ∧ pureState (ψ j) = yuPureState ρ H i := by
    intro j hj
    have h := chi_norm_sq_sub_weighted_exp hρ.posSemidef hH hj.le (hdec.unit j)
      (rangeProj_mulVec_of_isPureDecomposition hdec hj)
    have h1_eq : CFC.sqrt ρ *ᵥ χ j = Real.sqrt (p' j) • ψ j := h.1
    have hLχ : L *ᵥ χ j = (stateExpectation (pureState (ψ j)) H : 𝕜) • χ j := by
      have hveq : CFC.sqrt ρ *ᵥ (L *ᵥ χ j) =
          (stateExpectation (pureState (ψ j)) H : 𝕜) • (CFC.sqrt ρ *ᵥ χ j) :=
        h.2.2.2.2 (hterm_eq j).symm
      have hmul := congrArg (sqrtPinv ρ hρ.posSemidef *ᵥ ·) hveq
      have hrangeχ : rangeProj ρ hρ.posSemidef *ᵥ χ j = χ j := by
        dsimp only [χ]; rw [mulVec_smul, mulVec_mulVec, rangeProj_mul_sqrtPinv hρ.posSemidef]
      have hlhs : sqrtPinv ρ hρ.posSemidef *ᵥ (CFC.sqrt ρ *ᵥ (L *ᵥ χ j)) = L *ᵥ χ j := by
        rw [mulVec_mulVec, sqrtPinv_mul_cfc_sqrt hρ.posSemidef, mulVec_mulVec,
          rangeProj_mul_stateObservable hρ.posSemidef hH]
      have hrhs : sqrtPinv ρ hρ.posSemidef *ᵥ ((stateExpectation (pureState (ψ j)) H : 𝕜) •
          (CFC.sqrt ρ *ᵥ χ j)) = (stateExpectation (pureState (ψ j)) H : 𝕜) • χ j := by
        rw [mulVec_smul, mulVec_mulVec, sqrtPinv_mul_cfc_sqrt hρ.posSemidef, hrangeχ]
      exact hlhs.symm.trans (hmul.trans hrhs)
    let coeff : n → 𝕜 := fun i ↦ star (yuEigenvec ρ H i) ⬝ᵥ χ j
    have hχ_exp : χ j = ∑ i : n, coeff i • yuEigenvec ρ H i := by
      have hrepr := hL.eigenvectorBasis.sum_repr' (WithLp.toLp 2 (χ j))
      ext a
      have ha := congrFun (congrArg WithLp.ofLp hrepr) a
      have hinner : ∀ i : n, ⟪hL.eigenvectorBasis i, WithLp.toLp 2 (χ j)⟫_𝕜 = coeff i := fun i ↦ by
        simp only [coeff, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm,
          yuEigenvec_def, Pi.star_apply]
      simpa [hinner, yuEigenvec_def] using ha.symm
    have hχ_ne : χ j ≠ 0 := fun h0 ↦ by
      have hu0 : Real.sqrt (p' j) • ψ j = 0 := by rw [← h1_eq, h0, mulVec_zero]
      have hψ0 := (smul_eq_zero.mp hu0).resolve_left (Real.sqrt_pos.mpr hj).ne'
      have h1 := hdec.unit j; rw [hψ0, dotProduct_zero] at h1; exact zero_ne_one h1
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : n, coeff i₀ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hχ_ne (by rw [hχ_exp]; exact Finset.sum_eq_zero fun i _ ↦ by rw [hall i, zero_smul])
    have heig_eq : ∀ i : n, coeff i ≠ 0 →
        yuEigenval ρ H i = stateExpectation (pureState (ψ j)) H := fun i hi ↦ by
      have h1 : star (yuEigenvec ρ H i) ⬝ᵥ (L *ᵥ χ j) =
          (stateExpectation (pureState (ψ j)) H : 𝕜) * coeff i := by
        rw [hLχ, dotProduct_smul, smul_eq_mul]
      have h2 : star (yuEigenvec ρ H i) ⬝ᵥ (L *ᵥ χ j) = (yuEigenval ρ H i : 𝕜) * coeff i := by
        have hEi : L *ᵥ yuEigenvec ρ H i = (yuEigenval ρ H i : 𝕜) • yuEigenvec ρ H i := by
          simpa [yuEigenvec_def, yuEigenval_def, RCLike.real_smul_eq_coe_smul] using
            hL.mulVec_eigenvectorBasis i
        conv_lhs => rw [← hL.eq]
        rw [← star_mulVec_dotProduct, hEi, star_smul, smul_dotProduct, RCLike.star_def,
          RCLike.conj_ofReal, smul_eq_mul]
      have hsc :
          ((yuEigenval ρ H i - stateExpectation (pureState (ψ j)) H : ℝ) : 𝕜) * coeff i = 0 := by
        push_cast; linear_combination h2.symm.trans h1
      exact sub_eq_zero.mp (RCLike.ofReal_eq_zero.mp ((mul_eq_zero.mp hsc).resolve_right hi))
    have hχ_single : χ j = coeff i₀ • yuEigenvec ρ H i₀ := by
      rw [hχ_exp, Finset.sum_eq_single i₀ (fun i _ hne ↦ by
        have hc0 : coeff i = 0 := by_contra fun hi ↦
          hne (hspec ((heig_eq i hi).trans (heig_eq i₀ hi₀).symm))
        rw [hc0, zero_smul]) (fun hmem ↦ (hmem (Finset.mem_univ i₀)).elim)]
    have hsqrt_single : Real.sqrt (p' j) • ψ j = coeff i₀ • (CFC.sqrt ρ *ᵥ yuEigenvec ρ H i₀) := by
      rw [← h1_eq, hχ_single, mulVec_smul]
    have hprob_pos : 0 < yuProb ρ H i₀ := by
      rw [yuProb_eq_dot_sqrt hρ.posSemidef H i₀, re_star_dotProduct_self]
      have hne0 : CFC.sqrt ρ *ᵥ yuEigenvec ρ H i₀ ≠ 0 := fun h0 ↦ by
        rw [h0, smul_zero] at hsqrt_single
        have hψ0 := (smul_eq_zero.mp hsqrt_single).resolve_left (Real.sqrt_pos.mpr hj).ne'
        have h1 := hdec.unit j; rw [hψ0, dotProduct_zero] at h1; exact zero_ne_one h1
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hne0
      exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨k, Finset.mem_univ k, pow_pos (norm_pos_iff.mpr hk) 2⟩
    have hpure : pureState (ψ j) = yuPureState ρ H i₀ := by
      have hps := congrArg pureState hsqrt_single
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), pureState_smul, pureState_smul] at hps
      have hpj_ne : ((p' j : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hj.ne'
      have hleft : ((Real.sqrt (p' j) : ℝ) : 𝕜) * star ((Real.sqrt (p' j) : ℝ) : 𝕜) =
          ((p' j : ℝ) : 𝕜) := by
        rw [RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul, Real.mul_self_sqrt hj.le]
      rw [hleft] at hps
      have htr := congrArg trace hps
      rw [trace_smul, trace_smul, pureState_trace, hdec.unit j, smul_eq_mul, mul_one,
        smul_eq_mul, pureState_trace,
        show star (CFC.sqrt ρ *ᵥ yuEigenvec ρ H i₀) ⬝ᵥ (CFC.sqrt ρ *ᵥ yuEigenvec ρ H i₀) =
          (yuProb ρ H i₀ : 𝕜) by
          have hsqh := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
          rw [star_mulVec_dotProduct, hsqh.eq, mulVec_mulVec,
            CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg,
            star_dotProduct_mulVec_of_herm hρ.isHermitian, ← yuProb_def]] at htr
      have hp_yu : (yuProb ρ H i₀ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hprob_pos.ne'
      have hcs : coeff i₀ * star (coeff i₀) = (p' j : 𝕜) * (yuProb ρ H i₀ : 𝕜)⁻¹ :=
        (eq_div_of_mul_eq hp_yu htr.symm).trans (div_eq_mul_inv _ _)
      have hps_norm : pureState (ψ j) =
          (((yuProb ρ H i₀ : ℝ) : 𝕜)⁻¹) • pureState (CFC.sqrt ρ *ᵥ yuEigenvec ρ H i₀) := by
        calc pureState (ψ j) = ((p' j : 𝕜)⁻¹ * p' j) • pureState (ψ j) := by
                rw [inv_mul_cancel₀ hpj_ne, one_smul]
          _ = ((p' j : 𝕜)⁻¹) • ((p' j : 𝕜) • pureState (ψ j)) := (smul_smul _ _ _).symm
          _ = (((p' j : 𝕜)⁻¹ * (coeff i₀ * star (coeff i₀))) •
                pureState (CFC.sqrt ρ *ᵥ yuEigenvec ρ H i₀)) := by rw [hps, smul_smul]
          _ = (((yuProb ρ H i₀ : ℝ) : 𝕜)⁻¹) •
                pureState (CFC.sqrt ρ *ᵥ yuEigenvec ρ H i₀) := by
                rw [hcs, ← mul_assoc, inv_mul_cancel₀ hpj_ne, one_mul]
      rw [hps_norm, yuPureState_def, yuPureVec_def, RCLike.real_smul_eq_coe_smul (K := 𝕜),
        pureState_smul]
      congr 1
      rw [RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt hprob_pos.le, RCLike.ofReal_inv]
    exact ⟨i₀, hprob_pos, ⟨coeff i₀, hi₀, hχ_single⟩, hpure⟩
  ext P; constructor
  · rintro ⟨j, hj, rfl⟩; obtain ⟨i, hi, _, hpure⟩ := hmatch j hj; exact ⟨i, hi, hpure.symm⟩
  · rintro ⟨i, hi, rfl⟩; by_contra hnot
    have hdot_zero : ∀ j : α,
        star (yuEigenvec ρ H i) ⬝ᵥ (pureState (χ j) *ᵥ yuEigenvec ρ H i) = 0 := fun j ↦ by
      rcases (hdec.nonneg j).eq_or_lt with hj0 | hjpos
      · have hχ0 : χ j = 0 := by simp [χ, ← hj0]
        have hp0 : pureState (χ j) = 0 := by rw [hχ0]; ext a b; simp [pureState_apply]
        rw [hp0, zero_mulVec, dotProduct_zero]
      · obtain ⟨i', _, ⟨c, _, hχj⟩, hpure⟩ := hmatch j hjpos
        have hne : i' ≠ i := fun heq ↦ hnot ⟨j, hjpos, hpure.trans (congrArg _ heq)⟩
        rw [hχj, pureState_smul, smul_mulVec, dotProduct_smul, pureState_mulVec, dotProduct_smul,
          yuEigenvec_dotProduct]
        simp only [hne, ↓reduceIte, zero_smul, smul_zero]
    have hsum_zero :
        star (yuEigenvec ρ H i) ⬝ᵥ (rangeProj ρ hρ.posSemidef *ᵥ yuEigenvec ρ H i) = 0 := by
      rw [← sum_chi_pureState_eq_rangeProj hdec, sum_mulVec, dotProduct_sum]
      exact Finset.sum_eq_zero fun j _ ↦ hdot_zero j
    have hrp_herm := isHermitian_rangeProj hρ.posSemidef
    have hrp_vec : rangeProj ρ hρ.posSemidef *ᵥ yuEigenvec ρ H i = 0 := by
      have h0 : RCLike.re (star (rangeProj ρ hρ.posSemidef *ᵥ yuEigenvec ρ H i) ⬝ᵥ
          (rangeProj ρ hρ.posSemidef *ᵥ yuEigenvec ρ H i)) = 0 := by
        rw [star_mulVec_dotProduct, hrp_herm.eq, mulVec_mulVec, rangeProj_mul_self hρ.posSemidef,
          hsum_zero, map_zero]
      rw [re_star_dotProduct_self] at h0
      exact funext fun k ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0 k (Finset.mem_univ k)))
    have hsq_vec : CFC.sqrt ρ *ᵥ yuEigenvec ρ H i = 0 := by
      have hcomm := congrArg conjTranspose (rangeProj_mul_cfc_sqrt hρ.posSemidef)
      have hsqh := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
      rw [conjTranspose_mul, hsqh.eq, hrp_herm.eq] at hcomm
      rw [← hcomm, ← mulVec_mulVec, hrp_vec, mulVec_zero]
    have hprob0 : yuProb ρ H i = 0 := by
      rw [yuProb_eq_dot_sqrt hρ.posSemidef H i, hsq_vec, dotProduct_zero, map_zero]
    exact hi.ne' hprob0

/-- **Full-rank bijection uniqueness under simple spectrum**: when `ρ` is positive definite,
`stateObservable ρ H` has simple spectrum, and `Fintype.card α = Fintype.card n`, every optimal
pure-state decomposition `(p', ψ)` is a permutation of `(yuProb ρ H, yuPureState ρ H)`. -/
theorem yuEnsemble_equiv_of_simpleSpectrum {α : Type*} [Fintype α]
    {ρ H : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) (hρd : ρ.PosDef) (hH : H.IsHermitian)
    (hspec : Function.Injective (yuEigenval ρ H)) (hcard : Fintype.card α = Fintype.card n)
    {p' : α → ℝ} {ψ : α → n → 𝕜} (hdec : IsPureDecomposition ρ p' ψ)
    (hopt : 4 * pureDecompositionVariance H p' ψ = quantumFisherInfo ρ H) :
    ∃ σ : α ≃ n, ∀ j : α, pureState (ψ j) = yuPureState ρ H (σ j) ∧ p' j = yuProb ρ H (σ j) := by
  classical
  have huniq := yuEnsemble_unique_of_simpleSpectrum hρ hH hspec hdec hopt
  have hlin := yuPureState_linearIndependent hρd H
  have hmem : ∀ i : n, ∃ j : α, 0 < p' j ∧ pureState (ψ j) = yuPureState ρ H i := fun i ↦ by
    have hi : yuPureState ρ H i ∈
        {P : Matrix n n 𝕜 | ∃ k : n, 0 < yuProb ρ H k ∧ yuPureState ρ H k = P} :=
      ⟨i, yuProb_pos_of_posDef hρd H i, rfl⟩
    rwa [← huniq] at hi
  choose g hg_pos hg_eq using hmem
  have hg_inj : Function.Injective g := fun i₁ i₂ heq ↦
    hlin.injective (by rw [← hg_eq i₁, heq, hg_eq i₂])
  let τ : n ≃ α :=
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard.symm⟩)
  let σ : α ≃ n := τ.symm
  have hweights : ∀ i : n, p' (τ i) = yuProb ρ H i := fun i ↦ by
    have h1 : ∑ k : n, p' (τ k) • yuPureState ρ H k = ρ := by
      simp_rw [fun k : n ↦ show yuPureState ρ H k = pureState (ψ (τ k)) from (hg_eq k).symm]
      exact (Equiv.sum_comp τ (fun j ↦ p' j • pureState (ψ j))).trans hdec.sum_pureState
    have hsum : ∑ k : n, ((p' (τ k) - yuProb ρ H k : ℝ) : 𝕜) • yuPureState ρ H k = 0 := by
      have hdiff : ∑ k : n, (p' (τ k) - yuProb ρ H k) • yuPureState ρ H k = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, h1,
          sum_yuProb_smul_yuPureState hρ.posSemidef H, sub_self]
      simpa only [RCLike.real_smul_eq_coe_smul (K := 𝕜)] using hdiff
    exact sub_eq_zero.mp (RCLike.ofReal_eq_zero.mp
      ((linearIndependent_iff'.mp hlin) Finset.univ _ hsum i (Finset.mem_univ i)))
  refine ⟨σ, fun j ↦ ?_⟩
  have hgs := hg_eq (σ j); have hw := hweights (σ j)
  rw [show g (σ j) = τ (σ j) from rfl, τ.apply_symm_apply] at hgs
  rw [τ.apply_symm_apply] at hw
  exact ⟨hgs, hw⟩

end ConvexRoof

section Witnesses

/-- **Two-qubit non-commuting Yu optimality witness**: on `Fin 2` over `ℂ`, taking
`ρ = diag(3/4, 1/4)` and `H = σˣ` gives a positive-definite density matrix with strictly positive
quantum Fisher information, simple spectrum of `stateObservable ρ H`, linearly independent
optimal pure states, and matching variance minimum. -/
theorem exists_finTwo_yuEnsemble_optimal :
    ∃ (ρ H : Matrix (Fin 2) (Fin 2) ℂ),
      ρ.IsDensityMatrix ∧ ρ.PosDef ∧ H.IsHermitian ∧ ¬ Commute ρ H ∧
      0 < quantumFisherInfo ρ H ∧
      Function.Injective (yuEigenval ρ H) ∧
      LinearIndependent ℂ (yuPureVec ρ H) ∧
      LinearIndependent ℂ (yuPureState ρ H) ∧
      4 * pureDecompositionVariance H (yuProb ρ H) (yuPureVec ρ H) =
        quantumFisherInfo ρ H := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(3 / 4 : ℂ), (1 / 4 : ℂ)]
  let H : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0
  have hρ_pd : ρ.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hρ_dm : ρ.IsDensityMatrix := isDensityMatrix_iff.mpr ⟨hρ_pd.posSemidef, by
    simp [ρ, trace, Fin.sum_univ_two]; norm_num⟩
  have hH : H.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hncomm : ¬ Commute ρ H := fun h ↦ by
    have h01 := congrFun (congrFun h.eq 0) 1; simp [ρ, H] at h01; norm_num at h01
  have hqfi_pos : 0 < quantumFisherInfo ρ H := lt_of_le_of_ne (quantumFisherInfo_nonneg ρ H)
    fun h0 ↦ hncomm ((quantumFisherInfo_eq_zero_iff_commute hρ_dm.posSemidef hH).mp h0.symm)
  have hsqrt_ρ : CFC.sqrt ρ = diagonal ![(Real.sqrt 3 / 2 : ℂ), (1 / 2 : ℂ)] := by
    refine CFC.sqrt_unique ?_ (nonneg_iff_posSemidef.mpr (posDef_diagonal_iff.mpr fun i ↦ by
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        rw [show (Real.sqrt 3 / 2 : ℂ) = ((Real.sqrt 3 / 2 : ℝ) : ℂ) by push_cast; rfl]
        exact Complex.zero_lt_real.mpr (div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num))
      · norm_num).posSemidef)
    have h34 : (Real.sqrt 3 / 2 : ℂ) * (Real.sqrt 3 / 2 : ℂ) = 3 / 4 := by
      rw [div_mul_div_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [diagonal_mul_diagonal]; congr 1; ext i
    fin_cases i <;> [simpa using h34; norm_num]
  let c : ℝ := Real.sqrt 3 / 2
  have hL_eq : stateObservable ρ H = (c : ℂ) • H := by
    symm; refine stateObservable_eq_of_anticomm hρ_pd hH ?_
    rw [hsqrt_ρ]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, ρ, H, c] <;>
      ring
  have hspec : Function.Injective (yuEigenval ρ H) := by
    let L := stateObservable ρ H
    have hL := isHermitian_stateObservable ρ H
    have htr1 : L.trace = 0 := by
      rw [show L = (c : ℂ) • H from hL_eq]; simp [trace, Fin.sum_univ_two, H]
    have hH2 : H ^ 2 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, H]
    have htr2 : (L ^ 2).trace = (3 / 2 : ℂ) := by
      have hcsq : (c : ℂ) ^ 2 = 3 / 4 := by
        dsimp only [c]; push_cast; rw [div_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      rw [show L = (c : ℂ) • H from hL_eq, smul_pow, hH2, trace_smul, trace_one, smul_eq_mul, hcsq]
      norm_num
    have hsum1 : yuEigenval ρ H 0 + yuEigenval ρ H 1 = 0 := by
      have h1 := hL.trace_eq_sum_eigenvalues
      rw [htr1, Fin.sum_univ_two, ← yuEigenval_def, ← yuEigenval_def] at h1
      exact Complex.ofReal_eq_zero.mp (by simpa [← Complex.ofReal_add] using h1.symm)
    have hsum2 : yuEigenval ρ H 0 ^ 2 + yuEigenval ρ H 1 ^ 2 = 3 / 2 := by
      have h2 := hL.trace_pow_eq_sum_eigenvalues_pow 2
      rw [htr2, Fin.sum_univ_two, ← yuEigenval_def, ← yuEigenval_def] at h2
      exact Complex.ofReal_injective (by simpa [sq] using h2.symm)
    intro i j hij
    match i, j with
    | 0, 0 => rfl
    | 1, 1 => rfl
    | 0, 1 => exfalso; nlinarith
    | 1, 0 => exfalso; nlinarith
  exact ⟨ρ, H, hρ_dm, hρ_pd, hH, hncomm, hqfi_pos, hspec,
    yuPureVec_linearIndependent hρ_pd H, yuPureState_linearIndependent hρ_pd H,
    yuEnsemble_pureDecompositionVariance_eq hρ_dm hH⟩

/-- **Sharpness of simple-spectrum uniqueness**: for the maximally mixed state `(1 / 2) • 1`
and `H = 1` on `Fin 2` over `ℂ` (`stateObservable ρ H` is degenerate), two distinct pure-state
decompositions achieve the minimum variance `0`. -/
theorem exists_finTwo_nonUnique_optimalDecomposition :
    ∃ (ρ H : Matrix (Fin 2) (Fin 2) ℂ) (p₁ p₂ : Fin 2 → ℝ) (ψ₁ ψ₂ : Fin 2 → Fin 2 → ℂ),
      ρ.IsDensityMatrix ∧ ρ.PosDef ∧ H.IsHermitian ∧
      IsPureDecomposition ρ p₁ ψ₁ ∧ IsPureDecomposition ρ p₂ ψ₂ ∧
      4 * pureDecompositionVariance H p₁ ψ₁ = quantumFisherInfo ρ H ∧
      4 * pureDecompositionVariance H p₂ ψ₂ = quantumFisherInfo ρ H ∧
      {P : Matrix (Fin 2) (Fin 2) ℂ | ∃ j, 0 < p₁ j ∧ pureState (ψ₁ j) = P} ≠
        {P : Matrix (Fin 2) (Fin 2) ℂ | ∃ j, 0 < p₂ j ∧ pureState (ψ₂ j) = P} := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let H : Matrix (Fin 2) (Fin 2) ℂ := 1
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let ψ₁ : Fin 2 → Fin 2 → ℂ := fun | 0 => ![1, 0] | 1 => ![0, 1]
  let ψ₂ : Fin 2 → Fin 2 → ℂ := fun
    | 0 => ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹] | 1 => ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹]
  have hρ_dm : ρ.IsDensityMatrix := by
    simpa [ρ] using (isDensityMatrix_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2))
  have hρ_pd : ρ.PosDef := by
    simpa [ρ] using (posDef_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2))
  have hqfi0 : quantumFisherInfo ρ 1 = 0 :=
    (quantumFisherInfo_eq_zero_iff_commute hρ_dm.posSemidef isHermitian_one).mpr
      (Commute.one_right ρ)
  have hs2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hdec₁ : IsPureDecomposition ρ p ψ₁ := ⟨fun _ ↦ by norm_num, by simp [p],
    fun j ↦ by fin_cases j <;> simp [ψ₁, dotProduct, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [ρ, p, ψ₁, Fin.sum_univ_two, pureState_apply]⟩
  have hdec₂ : IsPureDecomposition ρ p ψ₂ := ⟨fun _ ↦ by norm_num, by simp [p],
    fun j ↦ by fin_cases j <;> simp [ψ₂, dotProduct, Fin.sum_univ_two, hs2] <;> norm_num,
    by ext i j; fin_cases i <;> fin_cases j <;>
      simp [ρ, p, ψ₂, Fin.sum_univ_two, pureState_apply, hs2] <;> norm_num⟩
  have hvar_one : ∀ v : Fin 2 → ℂ, star v ⬝ᵥ v = 1 → pureEnergyVariance H v = 0 := fun v hv ↦ by
    simp [H, pureEnergyVariance_def, stateExpectation_def, pureState_trace, hv]
  have hvar₁ : 4 * pureDecompositionVariance H p ψ₁ = quantumFisherInfo ρ H := by
    rw [hqfi0, pureDecompositionVariance_def,
      Finset.sum_eq_zero fun j _ ↦ by rw [hvar_one _ (hdec₁.unit j), mul_zero], mul_zero]
  have hvar₂ : 4 * pureDecompositionVariance H p ψ₂ = quantumFisherInfo ρ H := by
    rw [hqfi0, pureDecompositionVariance_def,
      Finset.sum_eq_zero fun j _ ↦ by rw [hvar_one _ (hdec₂.unit j), mul_zero], mul_zero]
  have hne : {P : Matrix (Fin 2) (Fin 2) ℂ | ∃ j, 0 < p j ∧ pureState (ψ₁ j) = P} ≠
      {P : Matrix (Fin 2) (Fin 2) ℂ | ∃ j, 0 < p j ∧ pureState (ψ₂ j) = P} := fun h ↦ by
    have hmem : pureState (ψ₂ 0) ∈
        {P : Matrix (Fin 2) (Fin 2) ℂ | ∃ j, 0 < p j ∧ pureState (ψ₁ j) = P} := by
      rw [h]; exact ⟨0, by norm_num, rfl⟩
    rcases hmem with ⟨j, _, hj⟩
    have h01 := congrFun (congrFun hj 0) 1
    fin_cases j <;> simp [ψ₁, ψ₂, pureState_apply, hs2] at h01
  exact ⟨ρ, H, p, p, ψ₁, ψ₂, hρ_dm, hρ_pd, isHermitian_one, hdec₁, hdec₂, hvar₁, hvar₂, hne⟩

end Witnesses

end Matrix
