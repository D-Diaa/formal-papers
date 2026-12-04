module

public import PaperLib.Analysis.Matrix.MajoranaClifford

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Trace
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Bogoliubov–de Gennes Generators and Klich's Fermionic Trace-Determinant Formula

This module characterizes complex Bogoliubov–de Gennes (BdG) Lie algebra generators
`IsBdGGenerator` under standard Lean axioms, constructs second-quantized quadratic Nambu operators
`nambuQuad`, establishes Bogoliubov conjugation of Nambu spinors by matrix exponentials, and proves
Klich's fermionic trace-determinant identities for arbitrary finite products of exponentials of
possibly non-Hermitian BdG generators.

## Main definitions

- `PaperLib.FermionicFock.bdgSigma`: the particle-hole swap involution
  $\Sigma = \begin{pmatrix} 0 & I \\ I & 0 \end{pmatrix}$ on $\iota \oplus \iota$.
- `PaperLib.FermionicFock.IsBdGGenerator`: predicate $\Sigma K^{\mathsf{T}} \Sigma = -K$
  characterizing single-particle Bogoliubov–de Gennes Lie algebra generators.
- `PaperLib.FermionicFock.nambuQuad`: the second-quantized quadratic Nambu operator
  $\widehat{K} = \frac{1}{2} \sum_{\mu, \nu} K_{\mu, \nu} \Psi_\mu^\dagger \Psi_\nu$.

## Main results

- `PaperLib.FermionicFock.nambuQuad_comm_nambuOp` and
  `PaperLib.FermionicFock.exp_neg_nambuQuad_conj_nambuOp`: commutator and matrix-exponential
  conjugation of Nambu spinors by quadratic BdG operators.
- `PaperLib.FermionicFock.klich_prod_trace_sq_eq_det`,
  `PaperLib.FermionicFock.klich_trace_sq_eq_det`,
  `PaperLib.FermionicFock.klich_fin_trace_sq_eq_det`, and
  `PaperLib.FermionicFock.klich_bdg_trace_sq_eq_det`: Klich's trace-determinant identities
  $\bigl(\mathrm{Tr}(\prod_m e^{\widehat{K}_m})\bigr)^2 = \det(I + \prod_m e^{K_m})$.

## References

- I. Klich, *A note on the full counting statistics of paired fermions*, J. Stat. Mech. Theory Exp.
  (2014), P11006, `doi:10.1088/1742-5468/2014/11/P11006`.
-/

public section

noncomputable section

namespace PaperLib.FermionicFock

open scoped Matrix ComplexOrder

/-! ### 1. BdG Generators and Nambu Commutators -/

section BdGAndNambu

/-- Particle-hole swap involution `Σ = fromBlocks 0 1 1 0` on `ι ⊕ ι`. -/
def bdgSigma (ι : Type*) [DecidableEq ι] : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.fromBlocks 0 1 1 0

/-- Squaring `bdgSigma ι` gives the identity matrix. -/
@[simp] theorem bdgSigma_mul_self (ι : Type*) [Fintype ι] [DecidableEq ι] :
    bdgSigma ι * bdgSigma ι = 1 := by rw [bdgSigma, Matrix.fromBlocks_multiply]; simp

/-- `bdgSigma ι` is symmetric. -/
@[simp] theorem bdgSigma_transpose (ι : Type*) [DecidableEq ι] :
    (bdgSigma ι)ᵀ = bdgSigma ι := by rw [bdgSigma, Matrix.fromBlocks_transpose]; simp

/-- Top-left block of `bdgSigma ι` vanishes. -/
@[simp] theorem bdgSigma_apply_inl_inl {ι : Type*} [DecidableEq ι] (i j : ι) :
    bdgSigma ι (Sum.inl i) (Sum.inl j) = 0 := by simp [bdgSigma]

/-- Top-right block of `bdgSigma ι` is the identity matrix. -/
@[simp] theorem bdgSigma_apply_inl_inr {ι : Type*} [DecidableEq ι] (i j : ι) :
    bdgSigma ι (Sum.inl i) (Sum.inr j) = if i = j then 1 else 0 := by
  simp [bdgSigma, Matrix.one_apply]

/-- Bottom-left block of `bdgSigma ι` is the identity matrix. -/
@[simp] theorem bdgSigma_apply_inr_inl {ι : Type*} [DecidableEq ι] (i j : ι) :
    bdgSigma ι (Sum.inr i) (Sum.inl j) = if i = j then 1 else 0 := by
  simp [bdgSigma, Matrix.one_apply]

/-- Bottom-right block of `bdgSigma ι` vanishes. -/
@[simp] theorem bdgSigma_apply_inr_inr {ι : Type*} [DecidableEq ι] (i j : ι) :
    bdgSigma ι (Sum.inr i) (Sum.inr j) = 0 := by simp [bdgSigma]

/-- Predicate characterizing Lie algebra generators `K` of Bogoliubov–de Gennes transformations:
`bdgSigma ι * Kᵀ * bdgSigma ι = -K`. -/
def IsBdGGenerator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) : Prop := bdgSigma ι * Kᵀ * bdgSigma ι = -K

/-- Characterization equivalence for `PaperLib.FermionicFock.IsBdGGenerator`. -/
theorem isBdGGenerator_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) :
    IsBdGGenerator K ↔ bdgSigma ι * Kᵀ * bdgSigma ι = -K := Iff.rfl

/-- Entrywise particle-hole swap symmetry characterizing `IsBdGGenerator`. -/
theorem isBdGGenerator_iff_swap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) :
    IsBdGGenerator K ↔ ∀ μ ν, K (Sum.swap ν) (Sum.swap μ) = -K μ ν := by
  have hentry : ∀ μ ν,
      (bdgSigma ι * Kᵀ * bdgSigma ι) μ ν = K (Sum.swap ν) (Sum.swap μ) := fun μ ν ↦ by
    cases μ <;> cases ν <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, bdgSigma, Matrix.one_apply, eq_comm]
  rw [isBdGGenerator_iff, ← Matrix.ext_iff]
  exact forall₂_congr fun μ ν ↦ by rw [hentry, Matrix.neg_apply]

/-- The zero matrix is a BdG generator. -/
theorem IsBdGGenerator.zero {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsBdGGenerator (0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) := by simp [isBdGGenerator_iff]

/-- Negation preserves `IsBdGGenerator`. -/
theorem IsBdGGenerator.neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ} (hK : IsBdGGenerator K) : IsBdGGenerator (-K) := by
  rw [isBdGGenerator_iff, Matrix.transpose_neg, Matrix.mul_neg, Matrix.neg_mul,
    (isBdGGenerator_iff K).mp hK]

/-- Complex scalar multiplication preserves `IsBdGGenerator`. -/
theorem IsBdGGenerator.smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℂ) {K : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ} (hK : IsBdGGenerator K) :
    IsBdGGenerator (c • K) := by
  rw [isBdGGenerator_iff, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
    (isBdGGenerator_iff K).mp hK, smul_neg]

/-- Addition preserves `IsBdGGenerator`. -/
theorem IsBdGGenerator.add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K₁ K₂ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ} (h₁ : IsBdGGenerator K₁) (h₂ : IsBdGGenerator K₂) :
    IsBdGGenerator (K₁ + K₂) := by
  rw [isBdGGenerator_iff, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul,
    (isBdGGenerator_iff K₁).mp h₁, (isBdGGenerator_iff K₂).mp h₂, neg_add]

/-- Every BdG generator is traceless. -/
theorem IsBdGGenerator.trace_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ} (hK : IsBdGGenerator K) : K.trace = 0 := by
  have hneg : K.trace = -K.trace := by
    calc K.trace = Kᵀ.trace := (Matrix.trace_transpose K).symm
      _ = (bdgSigma ι * bdgSigma ι * Kᵀ).trace := by rw [bdgSigma_mul_self, one_mul]
      _ = (bdgSigma ι * Kᵀ * bdgSigma ι).trace := by rw [← Matrix.trace_mul_cycle, mul_assoc]
      _ = (-K).trace := by rw [(isBdGGenerator_iff K).mp hK]
      _ = -K.trace := Matrix.trace_neg K
  have h2 : (2 : ℂ) * K.trace = 0 := by
    calc (2 : ℂ) * K.trace = K.trace + K.trace := two_mul _
      _ = K.trace + -K.trace := by nth_rw 2 [hneg]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Every matrix exponential of a BdG generator has determinant `1`. -/
theorem IsBdGGenerator.det_exp_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ} (hK : IsBdGGenerator K) :
    (NormedSpace.exp K).det = 1 := by
  rw [Matrix.det_exp, hK.trace_eq_zero, NormedSpace.exp_zero]

/-- Scaled BdG Hamiltonians `c • bdgMatrix A B` are BdG generators when `A` is Hermitian and
`Bᵀ = -B`. -/
theorem isBdGGenerator_smul_bdgMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℂ) {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : Bᵀ = -B) :
    IsBdGGenerator (c • bdgMatrix A B) := by
  refine IsBdGGenerator.smul c ((isBdGGenerator_iff_swap _).mpr fun μ ν ↦ ?_)
  cases μ <;> cases ν <;> simp only [Sum.swap_inl, Sum.swap_inr, bdgMatrix_apply_inl_inl,
    bdgMatrix_apply_inl_inr, bdgMatrix_apply_inr_inl, bdgMatrix_apply_inr_inr]
  · simpa [Matrix.conjTranspose_apply] using hA.apply _ _
  · simpa using congr_fun (congr_fun hB _) _
  · simpa [star_neg] using congr_arg star (congr_fun (congr_fun hB _) _)
  · simpa using (hA.apply _ _).symm

/-- Block-diagonal chemical-potential generators `diag(d, -d)` satisfy `IsBdGGenerator`. -/
theorem isBdGGenerator_diagonal_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) :
    IsBdGGenerator (Matrix.fromBlocks (Matrix.diagonal d) 0 0 (-Matrix.diagonal d)) := by
  rw [isBdGGenerator_iff, bdgSigma, Matrix.fromBlocks_transpose, Matrix.diagonal_transpose,
    Matrix.transpose_zero, Matrix.transpose_neg, Matrix.diagonal_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]; simp

/-- Second-quantized quadratic Nambu operator
`(1 / 2) • ∑ μ ν, K μ ν • (nambuAdjOp μ * nambuOp ν)` associated to `K`. -/
def nambuQuad {ι : Type*} [Fintype ι] [LinearOrder ι] (K : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) :
    Matrix (Finset ι) (Finset ι) ℂ :=
  (1 / 2 : ℂ) • ∑ μ : ι ⊕ ι, ∑ ν : ι ⊕ ι, K μ ν • (nambuAdjOp μ * nambuOp ν)

/-- Explicit bilinear Nambu expansion of `PaperLib.FermionicFock.nambuQuad`. -/
theorem nambuQuad_eq_sum {ι : Type*} [Fintype ι] [LinearOrder ι]
    (K : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) :
    nambuQuad K =
      (1 / 2 : ℂ) • ∑ μ : ι ⊕ ι, ∑ ν : ι ⊕ ι, K μ ν • (nambuAdjOp μ * nambuOp ν) := by rfl

/-- `nambuQuad 0 = 0`. -/
@[simp] theorem nambuQuad_zero {ι : Type*} [Fintype ι] [LinearOrder ι] :
    nambuQuad (0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) = 0 := by simp [nambuQuad]

/-- `nambuQuad (-K) = -nambuQuad K`. -/
@[simp] theorem nambuQuad_neg {ι : Type*} [Fintype ι] [LinearOrder ι]
    (K : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) : nambuQuad (-K) = -nambuQuad K := by
  rw [nambuQuad, nambuQuad]
  simp_rw [Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib, smul_neg]

/-- `nambuQuad` preserves addition. -/
@[simp] theorem nambuQuad_add {ι : Type*} [Fintype ι] [LinearOrder ι]
    (K₁ K₂ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) : nambuQuad (K₁ + K₂) = nambuQuad K₁ + nambuQuad K₂ := by
  rw [nambuQuad, nambuQuad, nambuQuad]
  simp_rw [Matrix.add_apply, add_smul, Finset.sum_add_distrib, smul_add]

/-- `nambuQuad` is `ℂ`-homogeneous. -/
@[simp] theorem nambuQuad_smul {ι : Type*} [Fintype ι] [LinearOrder ι]
    (c : ℂ) (K : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) : nambuQuad (c • K) = c • nambuQuad K := by
  rw [nambuQuad, nambuQuad]
  simp_rw [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
  rw [smul_comm]

/-- Quadratic Hamiltonian `quadHam A B` in terms of `nambuQuad (bdgMatrix A B)`. -/
theorem quadHam_eq_nambuQuad {ι : Type*} [Fintype ι] [LinearOrder ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (B : Matrix ι ι ℂ) :
    quadHam A B = nambuQuad (bdgMatrix A B) + ((1 / 2 : ℂ) * A.trace) • 1 := by
  rw [quadHam_eq_nambu hA B, nambuQuad]

/-- Evaluation of `nambuQuad` on a block-diagonal pair `diag(d, -d)`. -/
theorem nambuQuad_diagonal_pair {ι : Type*} [Fintype ι] [LinearOrder ι] (d : ι → ℂ) :
    nambuQuad (Matrix.fromBlocks (Matrix.diagonal d) 0 0 (-Matrix.diagonal d)) =
      (∑ i : ι, d i • numberOp i) - ((1 / 2 : ℂ) * ∑ i : ι, d i) • 1 := by
  rw [nambuQuad]
  have hsum : (∑ μ : ι ⊕ ι, ∑ ν : ι ⊕ ι,
      Matrix.fromBlocks (Matrix.diagonal d) 0 0 (-Matrix.diagonal d) μ ν •
        (nambuAdjOp μ * nambuOp ν)) = (2 : ℂ) • (∑ i : ι, d i • numberOp i) -
        (∑ i : ι, d i) • (1 : Matrix (Finset ι) (Finset ι) ℂ) := by
    simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_smul,
      Finset.sum_const_zero, add_zero, zero_add, Matrix.neg_apply, Matrix.diagonal_apply,
      nambuAdjOp_inl, nambuAdjOp_inr, nambuOp_inl, nambuOp_inr, creationOp_mul_annihilationOp,
      annihilationOp_mul_creationOp, ite_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      neg_smul, smul_sub, Finset.sum_neg_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [two_smul]; abel
  rw [hsum, smul_sub, ← smul_assoc, smul_eq_mul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul,
    ← smul_assoc, smul_eq_mul]

private lemma nambuAdjOp_eq_nambuOp_swap {ι : Type*} [LinearOrder ι] (μ : ι ⊕ ι) :
    nambuAdjOp μ = nambuOp (Sum.swap μ) := by cases μ <;> simp

/-- Anticommutation relation `{nambuOp μ, nambuOp ν} = δ_{μ, swap ν}`. -/
theorem nambuOp_anticomm {ι : Type*} [Fintype ι] [LinearOrder ι] (μ ν : ι ⊕ ι) :
    nambuOp μ * nambuOp ν + nambuOp ν * nambuOp μ = if μ = Sum.swap ν then 1 else 0 := by
  cases μ <;> cases ν <;> simp [annihilationOp_anticomm, annihilationOp_creationOp_anticomm,
    creationOp_anticomm, add_comm, eq_comm]

/-- Anticommutation relation `{nambuAdjOp μ, nambuOp ν} = δ_{μ, ν}`. -/
theorem nambuAdjOp_nambuOp_anticomm {ι : Type*} [Fintype ι] [LinearOrder ι] (μ ν : ι ⊕ ι) :
    nambuAdjOp μ * nambuOp ν + nambuOp ν * nambuAdjOp μ = if μ = ν then 1 else 0 := by
  rw [nambuAdjOp_eq_nambuOp_swap, nambuOp_anticomm]; cases μ <;> cases ν <;> simp

/-- Action of `majoranaReverse` on `nambuQuad K`. -/
theorem majoranaReverse_nambuQuad {ι : Type*} [Fintype ι] [LinearOrder ι]
    (K : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) :
    majoranaReverse (nambuQuad K) = ((1 / 2 : ℂ) * K.trace) • 1 - nambuQuad K := by
  rw [nambuQuad, map_smul]; simp_rw [map_sum, map_smul, majoranaReverse_mul,
    majoranaReverse_nambuOp, majoranaReverse_nambuAdjOp]
  have hswap : ∀ μ ν : ι ⊕ ι,
      nambuOp ν * nambuAdjOp μ = (if μ = ν then 1 else 0) - nambuAdjOp μ * nambuOp ν :=
    fun μ ν ↦ eq_sub_of_add_eq (add_comm (nambuAdjOp μ * nambuOp ν) _ ▸
      nambuAdjOp_nambuOp_anticomm μ ν)
  simp_rw [hswap, smul_sub, Finset.sum_sub_distrib]
  have htr : ∑ μ : ι ⊕ ι, ∑ ν : ι ⊕ ι,
      K μ ν • (if μ = ν then (1 : Matrix (Finset ι) (Finset ι) ℂ) else 0) =
      K.trace • (1 : Matrix (Finset ι) (Finset ι) ℂ) := by
    simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      ← Finset.sum_smul]; rfl
  rw [htr, smul_sub, ← smul_assoc, smul_eq_mul, ← nambuQuad]

/-- `majoranaReverse` negates `nambuQuad K` whenever `K` is a BdG generator. -/
theorem majoranaReverse_nambuQuad_of_isBdGGenerator {ι : Type*} [Fintype ι] [LinearOrder ι]
    {K : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ} (hK : IsBdGGenerator K) :
    majoranaReverse (nambuQuad K) = -nambuQuad K := by
  rw [majoranaReverse_nambuQuad, hK.trace_eq_zero, mul_zero, zero_smul, zero_sub]

/-- `majoranaReverse (exp (nambuQuad K)) = exp (-nambuQuad K)` for any BdG generator `K`. -/
theorem majoranaReverse_exp_nambuQuad {ι : Type*} [Fintype ι] [LinearOrder ι]
    {K : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ} (hK : IsBdGGenerator K) :
    majoranaReverse (NormedSpace.exp (nambuQuad K)) = NormedSpace.exp (-nambuQuad K) := by
  rw [majoranaReverse_exp, majoranaReverse_nambuQuad_of_isBdGGenerator hK]

/-- Commutator `[nambuQuad K, nambuOp α] = -∑ β, K α β • nambuOp β` for any BdG generator `K`. -/
theorem nambuQuad_comm_nambuOp {ι : Type*} [Fintype ι] [LinearOrder ι]
    {K : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ} (hK : IsBdGGenerator K) (α : ι ⊕ ι) :
    nambuQuad K * nambuOp α - nambuOp α * nambuQuad K = -∑ β : ι ⊕ ι, K α β • nambuOp β := by
  have hcomm : ∀ μ ν : ι ⊕ ι,
      (nambuAdjOp μ * nambuOp ν) * nambuOp α - nambuOp α * (nambuAdjOp μ * nambuOp ν) =
        (if ν = Sum.swap α then nambuAdjOp μ else 0) -
          (if μ = α then nambuOp ν else 0) := fun μ ν ↦ by
    have hid : (nambuAdjOp μ * nambuOp ν) * nambuOp α - nambuOp α * (nambuAdjOp μ * nambuOp ν) =
        nambuAdjOp μ * (nambuOp ν * nambuOp α + nambuOp α * nambuOp ν) -
          (nambuAdjOp μ * nambuOp α + nambuOp α * nambuAdjOp μ) * nambuOp ν := by noncomm_ring
    rw [hid, nambuOp_anticomm ν α, nambuAdjOp_nambuOp_anticomm μ α]; split_ifs <;> simp
  rw [nambuQuad, smul_mul_assoc, mul_smul_comm, ← smul_sub]
  simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← Finset.sum_sub_distrib,
    ← smul_sub, hcomm, smul_sub, Finset.sum_sub_distrib]
  have hs1 : ∑ μ : ι ⊕ ι, ∑ ν : ι ⊕ ι, K μ ν • (if ν = Sum.swap α then nambuAdjOp μ else 0) =
      -∑ β : ι ⊕ ι, K α β • nambuOp β := by
    simp only [smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Equiv.sum_comp (Equiv.sumComm ι ι), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Equiv.sumComm_apply, nambuAdjOp_eq_nambuOp_swap, Sum.swap_swap,
      (isBdGGenerator_iff_swap K).mp hK, neg_smul]
  have hs2 : ∑ μ : ι ⊕ ι, ∑ ν : ι ⊕ ι, K μ ν • (if μ = α then nambuOp ν else 0) =
      ∑ β : ι ⊕ ι, K α β • nambuOp β := by
    rw [Finset.sum_comm]
    simp only [smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hs1, hs2, show (-∑ β : ι ⊕ ι, K α β • nambuOp β) - ∑ β : ι ⊕ ι, K α β • nambuOp β =
    (2 : ℂ) • (-∑ β : ι ⊕ ι, K α β • nambuOp β) from by rw [two_smul]; abel,
    ← smul_assoc, smul_eq_mul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]

private lemma exp_op_neg_nambuQuad_conj_nambuOp {ι : Type*} [Fintype ι] [LinearOrder ι]
    {K : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ} (hK : IsBdGGenerator K) (α : ι ⊕ ι) :
    open scoped Matrix.Norms.Operator in
    NormedSpace.exp (-nambuQuad K) * nambuOp α * NormedSpace.exp (nambuQuad K) =
      ∑ β : ι ⊕ ι, NormedSpace.exp K α β • nambuOp β := by
  open scoped Matrix.Norms.Operator in
  let H := nambuQuad K
  let πₗ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ →ₗ[ℂ] Matrix (Finset ι) (Finset ι) ℂ :=
    { toFun := fun X ↦ ∑ β : ι ⊕ ι, X α β • nambuOp β
      map_add' := fun X Y ↦ by simp_rw [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c X ↦ by
        simp_rw [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, ← Finset.smul_sum] }
  let π : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ →L[ℂ] Matrix (Finset ι) (Finset ι) ℂ :=
    ⟨πₗ, πₗ.continuous_of_finiteDimensional⟩
  have hπ : ∀ X, π X = ∑ β : ι ⊕ ι, X α β • nambuOp β := fun _ ↦ rfl
  let φ : ℂ → Matrix (Finset ι) (Finset ι) ℂ :=
    fun t ↦ NormedSpace.exp (t • H) * π (NormedSpace.exp (t • K)) * NormedSpace.exp (t • (-H))
  have hcomm_deriv :
      ∀ X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ, H * π X - π X * H + π (X * K) = 0 := fun X ↦ by
    have h1 : H * π X - π X * H = ∑ γ : ι ⊕ ι, X α γ • (H * nambuOp γ - nambuOp γ * H) := by
      simp_rw [hπ, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
        ← Finset.sum_sub_distrib, smul_sub]
    have h2 : ∑ γ : ι ⊕ ι, X α γ • (H * nambuOp γ - nambuOp γ * H) = -π (X * K) := by
      have hsub : ∀ γ : ι ⊕ ι, X α γ • (H * nambuOp γ - nambuOp γ * H) =
          -(X α γ • ∑ β : ι ⊕ ι, K γ β • nambuOp β) := fun γ ↦ by
        dsimp only [H]; rw [nambuQuad_comm_nambuOp hK, smul_neg]
      simp_rw [hsub, Finset.sum_neg_distrib]
      congr 1; rw [hπ]
      calc ∑ γ : ι ⊕ ι, X α γ • ∑ β : ι ⊕ ι, K γ β • nambuOp β
          = ∑ γ : ι ⊕ ι, ∑ β : ι ⊕ ι, (X α γ * K γ β) • nambuOp β := by
            refine Finset.sum_congr rfl fun γ _ ↦ ?_
            rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun β _ ↦ smul_smul _ _ _
        _ = ∑ β : ι ⊕ ι, ∑ γ : ι ⊕ ι, (X α γ * K γ β) • nambuOp β := Finset.sum_comm
        _ = ∑ β : ι ⊕ ι, (X * K) α β • nambuOp β := by
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            rw [Matrix.mul_apply, Finset.sum_smul]
    rw [h1, h2, neg_add_cancel]
  have hderiv : ∀ t : ℂ, HasDerivAt φ 0 t := fun t ↦ by
    have hA := hasDerivAt_exp_smul_const (𝕂 := ℂ) H t
    have hM := π.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const (𝕂 := ℂ) K t)
    have hB := hasDerivAt_exp_smul_const' (𝕂 := ℂ) (-H) t
    refine ((hA.mul hM).mul hB).congr_deriv ?_
    dsimp only [Pi.mul_apply, Function.comp_apply]
    calc _ = NormedSpace.exp (t • H) *
            (H * π (NormedSpace.exp (t • K)) - π (NormedSpace.exp (t • K)) * H +
              π (NormedSpace.exp (t • K) * K)) * NormedSpace.exp (t • (-H)) := by
          simp only [mul_add, add_mul, neg_mul, mul_neg, mul_assoc, sub_eq_add_neg, add_assoc]
          congr 1; exact add_comm _ _
      _ = 0 := by rw [hcomm_deriv, mul_zero, zero_mul]
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt)
    (fun t ↦ (hderiv t).deriv) 1 0
  have hφ0 : φ 0 = nambuOp α := by
    simp only [φ, hπ, zero_smul, NormedSpace.exp_zero, one_mul, mul_one, Matrix.one_apply,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hφ1 : φ 1 = NormedSpace.exp H * (∑ β, NormedSpace.exp K α β • nambuOp β) *
      NormedSpace.exp (-H) := by simp only [φ, hπ, one_smul]
  rw [hφ1, hφ0] at hconst
  calc NormedSpace.exp (-H) * nambuOp α * NormedSpace.exp H
      = NormedSpace.exp (-H) * (NormedSpace.exp H * (∑ β, NormedSpace.exp K α β • nambuOp β) *
          NormedSpace.exp (-H)) * NormedSpace.exp H := by rw [hconst]
    _ = ∑ β, NormedSpace.exp K α β • nambuOp β := by
        simp only [mul_assoc, Matrix.exp_neg_mul_exp_mul, Matrix.exp_neg_mul_exp, mul_one]

/-- Bogoliubov conjugation of Nambu spinors by `NormedSpace.exp (nambuQuad K)` (`-K` side). -/
theorem exp_neg_nambuQuad_conj_nambuOp {ι : Type*} [Fintype ι] [LinearOrder ι]
    {K : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ} (hK : IsBdGGenerator K) (α : ι ⊕ ι) :
    NormedSpace.exp (-nambuQuad K) * nambuOp α * NormedSpace.exp (nambuQuad K) =
      ∑ β : ι ⊕ ι, NormedSpace.exp K α β • nambuOp β :=
  exp_op_neg_nambuQuad_conj_nambuOp hK α

/-- Bogoliubov conjugation of Nambu spinors by `NormedSpace.exp (-nambuQuad K)` (`+K` side). -/
theorem exp_nambuQuad_conj_nambuOp {ι : Type*} [Fintype ι] [LinearOrder ι]
    {K : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ} (hK : IsBdGGenerator K) (α : ι ⊕ ι) :
    NormedSpace.exp (nambuQuad K) * nambuOp α * NormedSpace.exp (-nambuQuad K) =
      ∑ β : ι ⊕ ι, NormedSpace.exp (-K) α β • nambuOp β := by
  simpa [nambuQuad_neg] using exp_neg_nambuQuad_conj_nambuOp hK.neg α

end BdGAndNambu

/-! ### 2. Klich's Fermionic Trace-Determinant Identity -/

section KlichIdentity

private lemma list_exp_nambuQuad_inv {ι : Type*} [Fintype ι] [LinearOrder ι]
    (Ks : List (Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)) :
    (Ks.map fun K ↦ NormedSpace.exp (nambuQuad K)).prod *
        (Ks.reverse.map fun K ↦ NormedSpace.exp (-nambuQuad K)).prod = 1 ∧
      (Ks.reverse.map fun K ↦ NormedSpace.exp (-nambuQuad K)).prod *
        (Ks.map fun K ↦ NormedSpace.exp (nambuQuad K)).prod = 1 := by
  induction Ks with
  | nil => simp
  | cons K Ks ih =>
    simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.map_nil,
      List.prod_append, List.prod_nil, mul_one]
    exact ⟨by rw [mul_assoc, ← mul_assoc (Ks.map _).prod, ih.1, one_mul, Matrix.exp_mul_exp_neg],
      by rw [mul_assoc, ← mul_assoc (NormedSpace.exp (-nambuQuad K)), Matrix.exp_neg_mul_exp,
        one_mul, ih.2]⟩

private lemma majoranaReverse_prod_exp_nambuQuad {ι : Type*} [Fintype ι] [LinearOrder ι]
    {Ks : List (Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)} (hKs : ∀ K ∈ Ks, IsBdGGenerator K) :
    majoranaReverse (Ks.map fun K ↦ NormedSpace.exp (nambuQuad K)).prod =
      (Ks.reverse.map fun K ↦ NormedSpace.exp (-nambuQuad K)).prod := by
  induction Ks with
  | nil => simp
  | cons K Ks ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hKs
    simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.map_nil,
      List.prod_append, List.prod_nil, mul_one, majoranaReverse_mul,
      majoranaReverse_exp_nambuQuad hKs.1, ih hKs.2]

private lemma list_conj_nambuOp {ι : Type*} [Fintype ι] [LinearOrder ι]
    {Ks : List (Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)} (hKs : ∀ K ∈ Ks, IsBdGGenerator K) (α : ι ⊕ ι) :
    (Ks.reverse.map fun K ↦ NormedSpace.exp (-nambuQuad K)).prod * nambuOp α *
        (Ks.map fun K ↦ NormedSpace.exp (nambuQuad K)).prod =
      ∑ β : ι ⊕ ι, (Ks.map NormedSpace.exp).prod α β • nambuOp β := by
  induction Ks generalizing α with
  | nil =>
    simp only [List.reverse_nil, List.map_nil, List.prod_nil, one_mul, mul_one, Matrix.one_apply,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  | cons K Ks ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hKs
    simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.map_nil,
      List.prod_append, List.prod_nil, mul_one]
    calc _ = (Ks.reverse.map fun L ↦ NormedSpace.exp (-nambuQuad L)).prod *
            (NormedSpace.exp (-nambuQuad K) * nambuOp α * NormedSpace.exp (nambuQuad K)) *
            (Ks.map fun L ↦ NormedSpace.exp (nambuQuad L)).prod := by simp only [mul_assoc]
      _ = ∑ γ : ι ⊕ ι, NormedSpace.exp K α γ •
            ((Ks.reverse.map fun L ↦ NormedSpace.exp (-nambuQuad L)).prod * nambuOp γ *
              (Ks.map fun L ↦ NormedSpace.exp (nambuQuad L)).prod) := by
          rw [exp_neg_nambuQuad_conj_nambuOp hKs.1]
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
      _ = ∑ β : ι ⊕ ι, (NormedSpace.exp K * (Ks.map NormedSpace.exp).prod) α β • nambuOp β := by
          simp_rw [ih hKs.2, Finset.smul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          simp_rw [Matrix.mul_apply, Finset.sum_smul, smul_smul]

private lemma span_majoranaOp_eq_span_nambuOp {ι : Type*} [LinearOrder ι] :
    Submodule.span ℂ (Set.range (majoranaOp (ι := ι))) =
      Submodule.span ℂ (Set.range (nambuOp (ι := ι))) := by
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨⟨i, b⟩, rfl⟩; cases b
    · rw [show majoranaOp (i, false) = nambuOp (Sum.inr i) + nambuOp (Sum.inl i) by
        simp [majoranaOp_false]]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩)
    · rw [show majoranaOp (i, true) = Complex.I • (nambuOp (Sum.inr i) - nambuOp (Sum.inl i)) by
        simp [majoranaOp_true]]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩))
  · rw [Submodule.span_le]; rintro _ ⟨i | i, rfl⟩
    · rw [show nambuOp (Sum.inl i) =
          (1 / 2 : ℂ) • (majoranaOp (i, false) + Complex.I • majoranaOp (i, true)) by
        simp only [nambuOp_inl, majoranaOp_false, majoranaOp_true, smul_sub, smul_smul,
          Complex.I_mul_I, neg_one_smul]; ext S T; simp; ring]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.subset_span ⟨_, rfl⟩) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)))
    · rw [show nambuOp (Sum.inr i) =
          (1 / 2 : ℂ) • (majoranaOp (i, false) - Complex.I • majoranaOp (i, true)) by
        simp only [nambuOp_inr, majoranaOp_false, majoranaOp_true, smul_sub, smul_smul,
          Complex.I_mul_I, neg_one_smul]; ext S T; simp; ring]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.subset_span ⟨_, rfl⟩) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)))

private lemma linearMap_trace_conj {κ : Type*} [Fintype κ] (A B : Matrix κ κ ℂ) :
    LinearMap.trace ℂ (Matrix κ κ ℂ)
      { toFun := fun X ↦ A * X * B
        map_add' := fun X Y ↦ by simp only [mul_add, add_mul]
        map_smul' := fun c X ↦ by simp only [mul_smul_comm, smul_mul_assoc]; rfl } =
      A.trace * B.trace := by
  classical
  let bstd := Matrix.stdBasis ℂ κ κ
  have hrepr : ∀ X p, bstd.repr X p = X p.1 p.2 := fun X p ↦ by
    have hX : X = ∑ q : κ × κ, X q.1 q.2 • bstd q := by
      calc X = ∑ i : κ, ∑ j : κ, Matrix.single i j (X i j) := Matrix.matrix_eq_sum_single X
        _ = ∑ q : κ × κ, X q.1 q.2 • bstd q := by
          rw [← Fintype.sum_prod_type']; refine Finset.sum_congr rfl fun q _ ↦ ?_
          dsimp only [bstd]
          rw [Matrix.stdBasis_eq_single, Matrix.smul_single, smul_eq_mul, mul_one]
    conv_lhs => rw [hX]
    rw [← bstd.coord_apply, map_sum]
    simp only [map_smul, bstd.coord_apply, Finsupp.smul_apply, bstd.repr_self_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [LinearMap.trace_eq_matrix_trace ℂ bstd]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, hrepr,
    LinearMap.coe_mk, AddHom.coe_mk]
  have hentry : ∀ p : κ × κ, (A * bstd p * B) p.1 p.2 = A p.1 p.1 * B p.2 p.2 := fun ⟨i, j⟩ ↦ by
    have hb : bstd (i, j) = Matrix.single i j (1 : ℂ) := Matrix.stdBasis_eq_single ℂ i j
    rw [hb]; simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
  simp_rw [hentry]; rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- **Klich's trace-determinant identity** for finite products of exponentials of BdG generators:
`(Matrix.trace ((Ks.map fun K ↦ NormedSpace.exp (nambuQuad K)).prod)) ^ 2 =
  (1 + (Ks.map NormedSpace.exp).prod).det`. -/
theorem klich_prod_trace_sq_eq_det {ι : Type*} [Fintype ι] [LinearOrder ι]
    (Ks : List (Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)) (hKs : ∀ K ∈ Ks, IsBdGGenerator K) :
    (Matrix.trace ((Ks.map fun K ↦ NormedSpace.exp (nambuQuad K)).prod)) ^ 2 =
      (1 + (Ks.map NormedSpace.exp).prod).det := by
  let T : Matrix (Finset ι) (Finset ι) ℂ := (Ks.map fun K ↦ NormedSpace.exp (nambuQuad K)).prod
  let Tinv : Matrix (Finset ι) (Finset ι) ℂ :=
    (Ks.reverse.map fun K ↦ NormedSpace.exp (-nambuQuad K)).prod
  let R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := (Ks.map NormedSpace.exp).prod
  have hTTinv : T * Tinv = 1 ∧ Tinv * T = 1 := list_exp_nambuQuad_inv Ks
  have htrTinv : Tinv.trace = T.trace := by
    dsimp only [Tinv, T]; rw [← majoranaReverse_prod_exp_nambuQuad hKs, trace_majoranaReverse]
  let Φ : Matrix (Finset ι) (Finset ι) ℂ →ₗ[ℂ] Matrix (Finset ι) (Finset ι) ℂ :=
    { toFun := fun X ↦ Tinv * X * T
      map_add' := fun X Y ↦ by simp only [mul_add, add_mul]
      map_smul' := fun c X ↦ by simp only [mul_smul_comm, smul_mul_assoc]; rfl }
  have hΦ_one : Φ 1 = 1 := by simp [Φ, hTTinv.2]
  have hΦ_mul : ∀ X Y, Φ (X * Y) = Φ X * Φ Y := fun X Y ↦ by
    calc Tinv * (X * Y) * T = Tinv * X * 1 * Y * T := by simp only [mul_assoc, mul_one]
      _ = Tinv * X * (T * Tinv) * Y * T := by rw [hTTinv.1]
      _ = (Tinv * X * T) * (Tinv * Y * T) := by simp only [mul_assoc]
  have htr_std : LinearMap.trace ℂ (Matrix (Finset ι) (Finset ι) ℂ) Φ = T.trace ^ 2 := by
    simpa [Φ, htrTinv, sq] using linearMap_trace_conj Tinv T
  let V : Submodule ℂ (Matrix (Finset ι) (Finset ι) ℂ) :=
    Submodule.span ℂ (Set.range (majoranaOp (ι := ι)))
  have hV_eq : V = Submodule.span ℂ (Set.range (nambuOp (ι := ι))) :=
    span_majoranaOp_eq_span_nambuOp
  have hli_nam : LinearIndependent ℂ (nambuOp (ι := ι)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc μ
    have h1 : nambuAdjOp μ * (∑ α, c α • nambuOp α) + (∑ α, c α • nambuOp α) * nambuAdjOp μ =
        0 := by rw [hc, mul_zero, zero_mul, add_zero]
    have h2 : nambuAdjOp μ * (∑ α, c α • nambuOp α) + (∑ α, c α • nambuOp α) * nambuAdjOp μ =
        c μ • (1 : Matrix (Finset ι) (Finset ι) ℂ) := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
        ← Finset.sum_add_distrib, ← smul_add, nambuAdjOp_nambuOp_anticomm]; simp
    rw [h2] at h1
    exact (smul_eq_zero.mp h1).resolve_right (fun h ↦ by
      have h0 := congr_fun (congr_fun h ∅) ∅; simp at h0)
  let b_maj : Module.Basis (ι × Bool) ℂ V := Module.Basis.span linearIndependent_majoranaOp
  let b_nam : Module.Basis (ι ⊕ ι) ℂ V :=
    (Module.Basis.span hli_nam).map (LinearEquiv.ofEq _ _ hV_eq.symm)
  have hΦ_mem : ∀ X ∈ V, Φ X ∈ V := fun X hX ↦ by
    rw [hV_eq] at hX ⊢
    induction hX using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨α, rfl⟩ := h; change Tinv * nambuOp α * T ∈ _
      rw [list_conj_nambuOp hKs α]
      exact Submodule.sum_mem _ fun β _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩)
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  let Φ_V : V →ₗ[ℂ] V := Φ.restrict hΦ_mem
  let M : Matrix (ι × Bool) (ι × Bool) ℂ := LinearMap.toMatrix b_maj b_maj Φ_V
  have hdet_M : (1 + M).det = (1 + R).det := by
    have hnam_mat : LinearMap.toMatrix b_nam b_nam Φ_V = Rᵀ := by
      ext β α
      have hconj : Φ_V (b_nam α) = ∑ γ : ι ⊕ ι, R α γ • b_nam γ := by
        apply Subtype.ext
        have hbn : ∀ γ : ι ⊕ ι, (b_nam γ : Matrix (Finset ι) (Finset ι) ℂ) = nambuOp γ :=
          fun γ ↦ by simp [b_nam, Module.Basis.span_apply]
        rw [← Submodule.coe_subtype, map_sum]; simp_rw [map_smul, Submodule.coe_subtype, hbn]
        change Tinv * (b_nam α : Matrix (Finset ι) (Finset ι) ℂ) * T =
          ∑ γ : ι ⊕ ι, R α γ • nambuOp γ
        rw [hbn α]; exact list_conj_nambuOp hKs α
      rw [LinearMap.toMatrix_apply, hconj, ← b_nam.coord_apply, map_sum]
      simp only [map_smul, b_nam.coord_apply, Finsupp.smul_apply, b_nam.repr_self_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Matrix.transpose_apply]
    have h1 : (1 + M).det = LinearMap.det (LinearMap.id + Φ_V) := by
      rw [← LinearMap.toMatrix_id b_maj, ← map_add, LinearMap.det_toMatrix]
    have h2 : (1 + Rᵀ).det = LinearMap.det (LinearMap.id + Φ_V) := by
      rw [← hnam_mat, ← LinearMap.toMatrix_id b_nam, ← map_add, LinearMap.det_toMatrix]
    rw [h1, ← h2, ← Matrix.det_transpose, Matrix.transpose_add, Matrix.transpose_one,
      Matrix.transpose_transpose]
  have hΦ_maj : ∀ a : ι × Bool, Φ (majoranaOp a) = ∑ b : ι × Bool, M b a • majoranaOp b :=
    fun a ↦ by
      have hbm : ∀ x : ι × Bool, (b_maj x : Matrix (Finset ι) (Finset ι) ℂ) = majoranaOp x :=
        fun x ↦ by dsimp only [b_maj]; rw [Module.Basis.span_apply]
      have hV : Φ_V (b_maj a) = ∑ b : ι × Bool, M b a • b_maj b := by
        calc Φ_V (b_maj a) = ∑ b : ι × Bool, b_maj.repr (Φ_V (b_maj a)) b • b_maj b :=
              (b_maj.sum_repr _).symm
          _ = ∑ b : ι × Bool, M b a • b_maj b := by
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [show M b a = LinearMap.toMatrix b_maj b_maj Φ_V b a from rfl,
                LinearMap.toMatrix_apply]
      have hsub := congr_arg Subtype.val hV
      rw [← Submodule.coe_subtype, map_sum] at hsub
      simp_rw [map_smul, Submodule.coe_subtype, hbm] at hsub
      simpa only [Φ_V, LinearMap.restrict_apply, hbm] using hsub
  rw [← htr_std, trace_linearMap_eq_det_one_add_of_majorana Φ hΦ_one hΦ_mul M hΦ_maj, hdet_M]

/-- **Klich's trace-determinant identity** for a single BdG generator `K`. -/
theorem klich_trace_sq_eq_det {ι : Type*} [Fintype ι] [LinearOrder ι]
    {K : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ} (hK : IsBdGGenerator K) :
    (Matrix.trace (NormedSpace.exp (nambuQuad K))) ^ 2 = (1 + NormedSpace.exp K).det := by
  simpa using klich_prod_trace_sq_eq_det [K] (fun _ h ↦ by
    simp only [List.mem_singleton] at h; rw [h]; exact hK)

/-- Indexed-family version of Klich's trace-determinant identity over `m : Fin M`. -/
theorem klich_fin_trace_sq_eq_det {ι : Type*} [Fintype ι] [LinearOrder ι] (M : ℕ)
    (K : Fin M → Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (hK : ∀ m, IsBdGGenerator (K m)) :
    (Matrix.trace ((List.ofFn fun m ↦ NormedSpace.exp (nambuQuad (K m))).prod)) ^ 2 =
      (1 + (List.ofFn fun m ↦ NormedSpace.exp (K m)).prod).det := by
  have h := klich_prod_trace_sq_eq_det (List.ofFn K) (fun X hX ↦ by
    obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hX; exact hK m)
  simpa [List.map_ofFn, Function.comp_def] using h

private lemma exp_add_smul_one {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix m m ℂ) (c : ℂ) :
    NormedSpace.exp (X + c • (1 : Matrix m m ℂ)) = Complex.exp c • NormedSpace.exp X := by
  have h1 : (c • (1 : Matrix m m ℂ)) = Matrix.diagonal fun _ : m ↦ c := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [add_comm, Matrix.exp_add_of_commute _ _ ((Commute.one_left X).smul_left c), h1,
    Matrix.exp_diagonal]
  ext i j; simp [Matrix.mul_apply, Matrix.diagonal_apply, ← Complex.exp_eq_exp_ℂ]

/-- **Klich's trace-determinant identity for Strang-split BdG and diagonal field layers** on
`Fin M`, matching quadratic Hamiltonians `quadHam A B` and auxiliary-field number layers
`∑ i, d m i • numberOp i`. -/
theorem klich_bdg_trace_sq_eq_det {ι : Type*} [Fintype ι] [LinearOrder ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : Bᵀ = -B) (ε : ℂ) (M : ℕ)
    (d : Fin M → ι → ℂ) :
    (Matrix.trace ((List.ofFn fun m : Fin M ↦
        NormedSpace.exp (-((1 / 2 : ℂ) * ε) • quadHam A B) *
          NormedSpace.exp (∑ i : ι, d m i • numberOp i) *
          NormedSpace.exp (-((1 / 2 : ℂ) * ε) • quadHam A B)).prod)) ^ 2 =
      Complex.exp (-(M : ℂ) * ε * A.trace + ∑ m : Fin M, ∑ i : ι, d m i) *
        (1 + (List.ofFn fun m : Fin M ↦
          NormedSpace.exp (-((1 / 2 : ℂ) * ε) • bdgMatrix A B) *
            NormedSpace.exp
              (Matrix.fromBlocks (Matrix.diagonal (d m)) 0 0 (-Matrix.diagonal (d m))) *
            NormedSpace.exp (-((1 / 2 : ℂ) * ε) • bdgMatrix A B)).prod).det := by
  let c₀ : ℂ := -((1 / 2 : ℂ) * ε)
  let K₀ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := c₀ • bdgMatrix A B
  let D : Fin M → Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := fun m ↦
    Matrix.fromBlocks (Matrix.diagonal (d m)) 0 0 (-Matrix.diagonal (d m))
  have hK₀ : IsBdGGenerator K₀ := isBdGGenerator_smul_bdgMatrix c₀ hA hB
  have hD : ∀ m, IsBdGGenerator (D m) := fun m ↦ isBdGGenerator_diagonal_pair (d m)
  have hquad : NormedSpace.exp (c₀ • quadHam A B) =
      Complex.exp (c₀ * ((1 / 2 : ℂ) * A.trace)) • NormedSpace.exp (nambuQuad K₀) := by
    rw [quadHam_eq_nambuQuad hA B, smul_add, ← smul_assoc, smul_eq_mul, ← nambuQuad_smul]
    exact exp_add_smul_one (nambuQuad K₀) _
  have hfield : ∀ m : Fin M, NormedSpace.exp (∑ i : ι, d m i • numberOp i) =
      Complex.exp ((1 / 2 : ℂ) * ∑ i : ι, d m i) • NormedSpace.exp (nambuQuad (D m)) := fun m ↦ by
    rw [show (∑ i : ι, d m i • numberOp i) =
      nambuQuad (D m) + ((1 / 2 : ℂ) * ∑ i : ι, d m i) • 1 by rw [nambuQuad_diagonal_pair]; abel]
    exact exp_add_smul_one (nambuQuad (D m)) _
  let α : Fin M → ℂ := fun m ↦
    Complex.exp (-(1 / 2 : ℂ) * ε * A.trace + (1 / 2 : ℂ) * ∑ i : ι, d m i)
  have hlayer : ∀ m : Fin M,
      NormedSpace.exp (c₀ • quadHam A B) * NormedSpace.exp (∑ i : ι, d m i • numberOp i) *
          NormedSpace.exp (c₀ • quadHam A B) =
        α m • (NormedSpace.exp (nambuQuad K₀) * NormedSpace.exp (nambuQuad (D m)) *
          NormedSpace.exp (nambuQuad K₀)) := fun m ↦ by
    rw [hquad, hfield m]; simp only [smul_mul_assoc, mul_smul_comm, ← smul_assoc, smul_eq_mul]
    congr 1; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; simp only [c₀]; ring
  dsimp only [c₀] at hlayer
  simp_rw [hlayer]
  have hprod_smul : ∀ (l : List (Fin M)) (f : Fin M → ℂ)
      (g : Fin M → Matrix (Finset ι) (Finset ι) ℂ),
      (l.map fun m ↦ f m • g m).prod = (l.map f).prod • (l.map g).prod := fun l f g ↦ by
    induction l with
    | nil => simp
    | cons x xs ih => simp [ih, ← smul_assoc, smul_eq_mul, mul_comm]
  rw [List.ofFn_eq_map, hprod_smul, Matrix.trace_smul, smul_eq_mul, mul_pow]
  let Ks : List (Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) :=
    ((List.finRange M).map fun m ↦ [K₀, D m, K₀]).flatten
  have hKs : ∀ K ∈ Ks, IsBdGGenerator K := by
    intro K hK
    simp only [Ks, List.mem_flatten, List.mem_map, List.mem_finRange, true_and] at hK
    rcases hK with ⟨l, ⟨m, rfl⟩, hm⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> [exact hK₀; exact hD m; exact hK₀]
  have hprod_nambu : ((List.finRange M).map fun m ↦ NormedSpace.exp (nambuQuad K₀) *
      NormedSpace.exp (nambuQuad (D m)) * NormedSpace.exp (nambuQuad K₀)).prod =
      (Ks.map fun K ↦ NormedSpace.exp (nambuQuad K)).prod := by
    dsimp only [Ks]; rw [List.map_flatten, List.prod_flatten, List.map_map]
    simp [Function.comp_def, mul_assoc]
  have hprod_bdg : (List.ofFn fun m : Fin M ↦ NormedSpace.exp K₀ * NormedSpace.exp (D m) *
      NormedSpace.exp K₀).prod = (Ks.map NormedSpace.exp).prod := by
    rw [List.ofFn_eq_map]; dsimp only [Ks]
    rw [List.map_flatten, List.prod_flatten, List.map_map]; simp [Function.comp_def, mul_assoc]
  rw [hprod_nambu, klich_prod_trace_sq_eq_det Ks hKs, ← hprod_bdg]
  congr 1
  have hα_prod : ((List.finRange M).map α).prod =
      Complex.exp (∑ m : Fin M, (-(1 / 2 : ℂ) * ε * A.trace + (1 / 2 : ℂ) * ∑ i : ι, d m i)) := by
    rw [← List.ofFn_eq_map, Fin.prod_ofFn]; simp [α, ← Complex.exp_sum]
  rw [hα_prod, ← Complex.exp_nat_mul, Nat.cast_ofNat]; congr 1
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_add, ← Finset.mul_sum]; ring

end KlichIdentity

end PaperLib.FermionicFock

end
