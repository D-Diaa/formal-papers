module

public import PaperLib.LinearAlgebra.QuantumInformation.QuantumChannel.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.QuantumChannel.HilbertSchmidtNorm
public import PaperLib.LinearAlgebra.QuantumInformation.MajoranaMonomials

import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Majorana Superoperator Basis and Chi-Coefficient Norm Bounds

This module develops the canonical Majorana superoperator basis
$\{\mathcal{E}_{A, B}\}_{A, B \subseteq \{0, \dots, 2m - 1\}}$ on the $m$-mode fermionic operator
space $\mathrm{End}(\mathcal{F}_m)$, defined by $\mathcal{E}_{A, B}(X) = \Gamma_A X \Gamma_B$.
We establish superoperator Frobenius orthogonality, the canonical $\chi$-coefficient expansion
$T(X) = \sum_{A, B} \chi_{A, B}(T)\,\Gamma_A X \Gamma_B$, symmetry characterizations of parity
covariance, Hilbert–Schmidt adjoints, and Hermiticity preservation, the superoperator Parseval
identity, and $\ell^2$ and $\ell^1$ bounds on $\chi$-coefficients in terms of the Hilbert–Schmidt
operator norm, all under standard Lean axioms.

## Main declarations

- `QuantumInformation.majoranaSuperop`, `QuantumInformation.majoranaSuperop_def`,
  `QuantumInformation.majoranaSuperop_apply`, `QuantumInformation.hsAdjoint_majoranaSuperop`,
  `QuantumInformation.parityConj_majoranaSuperop`,
  `QuantumInformation.isParityCovariant_majoranaSuperop_iff`:
  Majorana superoperator basis elements $\mathcal{E}_{A, B}(X) = \Gamma_A X \Gamma_B$, their
  self-adjointness, and their fermion parity conjugation law.
- `QuantumInformation.sum_trace_conjTranspose_leftRightMul_single`,
  `QuantumInformation.sum_trace_conjTranspose_majoranaSuperop_single`:
  superoperator Frobenius inner product identity for left-right multiplications and Frobenius
  orthogonality of $\{\mathcal{E}_{A, B}\}$.
- `QuantumInformation.majoranaChiCoeff`, `QuantumInformation.majoranaChiCoeff_def`,
  `QuantumInformation.majoranaChiCoeff_zero`, `QuantumInformation.majoranaChiCoeff_add`,
  `QuantumInformation.majoranaChiCoeff_neg`, `QuantumInformation.majoranaChiCoeff_sub`,
  `QuantumInformation.majoranaChiCoeff_smul`, `QuantumInformation.majoranaChiCoeff_sum`,
  `QuantumInformation.majoranaChiCoeff_majoranaSuperop`,
  `QuantumInformation.linearIndependent_majoranaSuperop`,
  `QuantumInformation.majoranaSuperopBasis`, `QuantumInformation.majoranaSuperopBasis_apply`,
  `QuantumInformation.majoranaSuperopBasis_repr_apply`,
  `QuantumInformation.eq_sum_majoranaSuperop`, `QuantumInformation.eq_sum_majoranaSuperop_apply`,
  `QuantumInformation.majoranaChiCoeff_eq_of_eq_sum`:
  canonical $\chi$-coefficients, basis construction, and unique Majorana superoperator expansion.
- `QuantumInformation.isParityCovariant_iff_majoranaChiCoeff`,
  `QuantumInformation.majoranaChiCoeff_hsAdjoint`,
  `QuantumInformation.isHermitianPreserving_iff_majoranaChiCoeff`:
  characterizations of parity covariance, Hilbert–Schmidt adjoints, and Hermiticity preservation
  in terms of $\chi$-coefficients.
- `QuantumInformation.sum_hsNorm_sq_single_eq_sum_sq_norm_majoranaChiCoeff`,
  `QuantumInformation.sum_sq_norm_majoranaChiCoeff_le_hsOpNorm_sq`,
  `QuantumInformation.sum_norm_majoranaChiCoeff_le_of_support`,
  `QuantumInformation.sum_norm_majoranaChiCoeff_le_of_modeSupport`,
  `QuantumInformation.sum_norm_majoranaChiCoeff_le_hsOpNorm`:
  superoperator Parseval identity and $\ell^2$/$\ell^1$ Hilbert–Schmidt operator norm bounds.
- `QuantumInformation.exists_parityCovariant_majoranaSuperop_witness`:
  concrete single-mode parity-covariant Hermiticity-preserving superoperator witness.
-/

public section

open scoped Matrix

namespace QuantumInformation

/-! ### Section 1: Majorana Superoperator Basis Elements -/

section MajoranaSuperopBasisElements

/-- Majorana superoperator basis element $\mathcal{E}_{A, B}(X) = \Gamma_A X \Gamma_B$ acting on
the $m$-mode fermionic operator space `FockOp m`. -/
def majoranaSuperop (m : ℕ) (A B : Finset (Fin (2 * m))) : FockOp m →ₗ[ℂ] FockOp m :=
  PaperLib.QuantumChannel.leftRightMul (majoranaMonomial m A) (majoranaMonomial m B)

/-- Definitional formula for `majoranaSuperop`. -/
theorem majoranaSuperop_def (m : ℕ) (A B : Finset (Fin (2 * m))) :
    majoranaSuperop m A B =
      PaperLib.QuantumChannel.leftRightMul (majoranaMonomial m A) (majoranaMonomial m B) := by
  rfl

/-- Action of a Majorana superoperator basis element:
$\mathcal{E}_{A, B}(X) = \Gamma_A X \Gamma_B$. -/
@[simp] theorem majoranaSuperop_apply (m : ℕ) (A B : Finset (Fin (2 * m))) (X : FockOp m) :
    majoranaSuperop m A B X = majoranaMonomial m A * X * majoranaMonomial m B := by
  rw [majoranaSuperop_def, PaperLib.QuantumChannel.leftRightMul_apply]

/-- Every Majorana superoperator basis element $\mathcal{E}_{A, B}$ is Hilbert–Schmidt
self-adjoint because $\Gamma_A$ and $\Gamma_B$ are Hermitian. -/
theorem hsAdjoint_majoranaSuperop (m : ℕ) (A B : Finset (Fin (2 * m))) :
    PaperLib.QuantumChannel.hsAdjoint (majoranaSuperop m A B) = majoranaSuperop m A B := by
  rw [majoranaSuperop_def, PaperLib.QuantumChannel.hsAdjoint_leftRightMul,
    (majoranaMonomial_isHermitian m A).eq, (majoranaMonomial_isHermitian m B).eq]

/-- Conjugating a Majorana superoperator basis element by fermion parity multiplies it by the
relative parity sign $\chi(\pi(A) + \pi(B))$. -/
theorem parityConj_majoranaSuperop (m : ℕ) (A B : Finset (Fin (2 * m))) (X : FockOp m) :
    fermionParityOp m * majoranaSuperop m A B (fermionParityOp m * X * fermionParityOp m) *
      fermionParityOp m =
      paritySign (majoranaParity A + majoranaParity B) • majoranaSuperop m A B X := by
  have hA := fermionParityOp_conj_majoranaMonomial m A
  have hB := fermionParityOp_conj_majoranaMonomial m B
  simp only [majoranaSuperop_apply]
  calc
    fermionParityOp m *
        (majoranaMonomial m A * (fermionParityOp m * X * fermionParityOp m) *
          majoranaMonomial m B) * fermionParityOp m
      = (fermionParityOp m * majoranaMonomial m A * fermionParityOp m) * X *
          (fermionParityOp m * majoranaMonomial m B * fermionParityOp m) := by
          simp only [Matrix.mul_assoc]
    _ = (paritySign (majoranaParity A) • majoranaMonomial m A) * X *
          (paritySign (majoranaParity B) • majoranaMonomial m B) := by
          rw [hA, hB]
    _ = (paritySign (majoranaParity A) * paritySign (majoranaParity B)) •
          (majoranaMonomial m A * X * majoranaMonomial m B) := by
          simp [smul_smul, mul_comm]
    _ = paritySign (majoranaParity A + majoranaParity B) •
          (majoranaMonomial m A * X * majoranaMonomial m B) := by
          rw [paritySign_add]

private theorem two_pow_sq_ne_zero (m : ℕ) : ((2 ^ m : ℂ) ^ 2) ≠ 0 :=
  pow_ne_zero 2 (pow_ne_zero m (by norm_num))

private theorem majoranaSuperop_ne_zero (m : ℕ) (A B : Finset (Fin (2 * m))) :
    majoranaSuperop m A B ≠ 0 := by
  intro h0
  have h1 : majoranaSuperop m A B (majoranaMonomial m A * majoranaMonomial m B) = 0 := by
    rw [h0]; rfl
  have hcalc : majoranaSuperop m A B (majoranaMonomial m A * majoranaMonomial m B) = 1 := by
    rw [majoranaSuperop_apply, ← Matrix.mul_assoc, majoranaMonomial_sq, Matrix.one_mul,
      majoranaMonomial_sq]
  rw [hcalc] at h1
  have htr : ((1 : FockOp m).trace) = 0 := by rw [h1, Matrix.trace_zero]
  simp [Matrix.trace] at htr

private theorem paritySign_eq_one_iff (p q : ZMod 2) : paritySign (p + q) = 1 ↔ p = q := by
  fin_cases p <;> fin_cases q
  · change paritySign (0 + 0) = 1 ↔ (0 : ZMod 2) = 0
    rw [zero_add, paritySign_zero]
    simp
  · change paritySign (0 + 1) = 1 ↔ (0 : ZMod 2) = 1
    rw [zero_add, paritySign_one]
    constructor
    · intro h; exfalso; norm_num at h
    · intro h; exact (by decide : (0 : ZMod 2) ≠ 1) h |>.elim
  · change paritySign (1 + 0) = 1 ↔ (1 : ZMod 2) = 0
    rw [add_zero, paritySign_one]
    constructor
    · intro h; exfalso; norm_num at h
    · intro h; exact (by decide : (1 : ZMod 2) ≠ 0) h |>.elim
  · change paritySign (1 + 1) = 1 ↔ (1 : ZMod 2) = 1
    have h : (1 + 1 : ZMod 2) = 0 := by decide
    rw [h, paritySign_zero]
    simp

/-- A Majorana superoperator basis element $\mathcal{E}_{A, B}$ is parity-covariant if and only if
$A$ and $B$ have the same parity. -/
theorem isParityCovariant_majoranaSuperop_iff (m : ℕ) (A B : Finset (Fin (2 * m))) :
    IsParityCovariant m (majoranaSuperop m A B) ↔ majoranaParity A = majoranaParity B := by
  rw [isParityCovariant_iff, ← paritySign_eq_one_iff]
  constructor
  · intro hcov
    have hmul :
        ∀ X : FockOp m,
          paritySign (majoranaParity A + majoranaParity B) • majoranaSuperop m A B X =
            majoranaSuperop m A B X := by
      intro X
      rw [← parityConj_majoranaSuperop, hcov X, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        fermionParityOp_sq, Matrix.one_mul, Matrix.mul_assoc, fermionParityOp_sq, Matrix.mul_one]
    have hmap :
        (paritySign (majoranaParity A + majoranaParity B) - 1) • majoranaSuperop m A B = 0 := by
      ext X i j
      have hX := hmul X
      have hsub :
          (paritySign (majoranaParity A + majoranaParity B) - 1) • majoranaSuperop m A B X = 0 := by
        rw [sub_smul, one_smul, hX, sub_self]
      simpa using congrArg (fun M : FockOp m ↦ M i j) hsub
    exact sub_eq_zero.mp ((smul_eq_zero.mp hmap).resolve_right (majoranaSuperop_ne_zero m A B))
  · intro hsign X
    have hconj := parityConj_majoranaSuperop m A B X
    rw [hsign, one_smul] at hconj
    calc
      majoranaSuperop m A B (fermionParityOp m * X * fermionParityOp m)
        = fermionParityOp m *
            (fermionParityOp m *
              majoranaSuperop m A B (fermionParityOp m * X * fermionParityOp m) *
              fermionParityOp m) * fermionParityOp m := by
            simp only [← Matrix.mul_assoc, fermionParityOp_sq, Matrix.one_mul]
            simp only [Matrix.mul_assoc, fermionParityOp_sq, Matrix.mul_one]
      _ = fermionParityOp m * majoranaSuperop m A B X * fermionParityOp m := by
            rw [hconj]

end MajoranaSuperopBasisElements

/-! ### Section 2: Superoperator Frobenius Orthogonality -/

section FrobeniusOrthogonality

private theorem leftRightMul_single_apply {α : Type*} [Fintype α] [DecidableEq α]
    (P Q : Matrix α α ℂ) (i j r s : α) :
    PaperLib.QuantumChannel.leftRightMul P Q (Matrix.single i j (1 : ℂ)) r s = P r i * Q j s := by
  rw [PaperLib.QuantumChannel.leftRightMul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single j]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [Matrix.single]
    · intro k _ hki
      simp [Matrix.single, hki.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · intro l _ hlj
    rw [Matrix.mul_apply]
    have hzero : ∀ k ∈ Finset.univ, P r k * Matrix.single i j (1 : ℂ) k l = 0 := by
      intro k _
      simp [Matrix.single, Ne.symm hlj]
    rw [Finset.sum_eq_zero hzero, zero_mul]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Superoperator Frobenius inner product identity for left-right multiplications:
$\sum_{i, j} \mathrm{tr}\bigl((P E_{ij} Q)^* (R E_{ij} S)\bigr) =
\mathrm{tr}(P^* R)\,\mathrm{tr}(S Q^*)$. -/
theorem sum_trace_conjTranspose_leftRightMul_single {α : Type*} [Fintype α] [DecidableEq α]
    (P Q R S : Matrix α α ℂ) :
    ∑ i : α, ∑ j : α,
      ((PaperLib.QuantumChannel.leftRightMul P Q (Matrix.single i j (1 : ℂ)))ᴴ *
        PaperLib.QuantumChannel.leftRightMul R S (Matrix.single i j (1 : ℂ))).trace =
      (Pᴴ * R).trace * (S * Qᴴ).trace := by
  have hterm : ∀ i j : α,
      ((PaperLib.QuantumChannel.leftRightMul P Q (Matrix.single i j (1 : ℂ)))ᴴ *
        PaperLib.QuantumChannel.leftRightMul R S (Matrix.single i j (1 : ℂ))).trace =
      (∑ r : α, star (P r i) * R r i) * (∑ s : α, S j s * star (Q j s)) := by
    intro i j
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      leftRightMul_single_apply, star_mul']
    rw [Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  simp_rw [hterm]
  rw [← Finset.sum_mul_sum]
  have hPR : (Pᴴ * R).trace = ∑ i : α, ∑ r : α, star (P r i) * R r i := by
    simp [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hSQ : (S * Qᴴ).trace = ∑ j : α, ∑ s : α, S j s * star (Q j s) := by
    simp [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hPR, hSQ]

/-- Superoperator Frobenius orthogonality of the Majorana superoperator basis:
$\sum_{\mu, \nu} \mathrm{tr}\bigl((\mathcal{E}_{A, B}(E_{\mu\nu}))^*
\mathcal{E}_{A', B'}(E_{\mu\nu})\bigr) = (2^m)^2 \delta_{A, A'} \delta_{B, B'}$. -/
theorem sum_trace_conjTranspose_majoranaSuperop_single (m : ℕ)
    (A B A' B' : Finset (Fin (2 * m))) :
    ∑ μ : FockIndex m, ∑ ν : FockIndex m,
      ((majoranaSuperop m A B (Matrix.single μ ν (1 : ℂ)))ᴴ *
        majoranaSuperop m A' B' (Matrix.single μ ν (1 : ℂ))).trace =
      if A = A' ∧ B = B' then ((2 ^ m : ℂ) ^ 2) else 0 := by
  simp only [majoranaSuperop_def]
  rw [sum_trace_conjTranspose_leftRightMul_single, (majoranaMonomial_isHermitian m A).eq,
    (majoranaMonomial_isHermitian m B).eq, trace_majoranaMonomial_mul, trace_majoranaMonomial_mul]
  by_cases hA : A = A' <;> by_cases hB : B = B'
  · subst hA; subst hB
    simp [sq]
  · simp [hA, hB, Ne.symm hB]
  · simp [hA, hB]
  · simp [hA, hB]

end FrobeniusOrthogonality

/-! ### Section 3: Canonical χ-Coefficients and Basis Expansion -/

section MajoranaChiCoeff

/-- Canonical Majorana $\chi$-coefficient of a superoperator $T$ on `FockOp m`, defined by the
normalized superoperator Frobenius inner product with $\mathcal{E}_{A, B}$. -/
noncomputable def majoranaChiCoeff (m : ℕ) (T : FockOp m →ₗ[ℂ] FockOp m)
    (A B : Finset (Fin (2 * m))) : ℂ :=
  ((2 ^ m : ℂ) ^ 2)⁻¹ *
    ∑ μ : FockIndex m, ∑ ν : FockIndex m,
      ((majoranaSuperop m A B (Matrix.single μ ν (1 : ℂ)))ᴴ *
        T (Matrix.single μ ν (1 : ℂ))).trace

/-- Definitional formula for `majoranaChiCoeff`. -/
theorem majoranaChiCoeff_def (m : ℕ) (T : FockOp m →ₗ[ℂ] FockOp m)
    (A B : Finset (Fin (2 * m))) :
    majoranaChiCoeff m T A B =
      ((2 ^ m : ℂ) ^ 2)⁻¹ *
        ∑ μ : FockIndex m, ∑ ν : FockIndex m,
          ((majoranaSuperop m A B (Matrix.single μ ν (1 : ℂ)))ᴴ *
            T (Matrix.single μ ν (1 : ℂ))).trace := by
  rfl

/-- The $\chi$-coefficients of the zero superoperator vanish identically. -/
@[simp] theorem majoranaChiCoeff_zero (m : ℕ) (A B : Finset (Fin (2 * m))) :
    majoranaChiCoeff m 0 A B = 0 := by
  simp [majoranaChiCoeff_def]

/-- Additivity of $\chi$-coefficients in the superoperator argument. -/
theorem majoranaChiCoeff_add (m : ℕ) (S T : FockOp m →ₗ[ℂ] FockOp m)
    (A B : Finset (Fin (2 * m))) :
    majoranaChiCoeff m (S + T) A B = majoranaChiCoeff m S A B + majoranaChiCoeff m T A B := by
  simp only [majoranaChiCoeff_def, LinearMap.add_apply, Matrix.trace_add,
    Finset.sum_add_distrib, mul_add]

/-- Negation law for $\chi$-coefficients in the superoperator argument. -/
theorem majoranaChiCoeff_neg (m : ℕ) (T : FockOp m →ₗ[ℂ] FockOp m)
    (A B : Finset (Fin (2 * m))) :
    majoranaChiCoeff m (-T) A B = -majoranaChiCoeff m T A B := by
  simp only [majoranaChiCoeff_def, LinearMap.neg_apply, Matrix.trace_neg,
    Finset.sum_neg_distrib, mul_neg]

/-- Subtractivity of $\chi$-coefficients in the superoperator argument. -/
theorem majoranaChiCoeff_sub (m : ℕ) (S T : FockOp m →ₗ[ℂ] FockOp m)
    (A B : Finset (Fin (2 * m))) :
    majoranaChiCoeff m (S - T) A B = majoranaChiCoeff m S A B - majoranaChiCoeff m T A B := by
  rw [sub_eq_add_neg, majoranaChiCoeff_add, majoranaChiCoeff_neg, ← sub_eq_add_neg]

/-- Homogeneity of $\chi$-coefficients under complex scalar multiplication. -/
theorem majoranaChiCoeff_smul (m : ℕ) (c : ℂ) (T : FockOp m →ₗ[ℂ] FockOp m)
    (A B : Finset (Fin (2 * m))) :
    majoranaChiCoeff m (c • T) A B = c * majoranaChiCoeff m T A B := by
  simp only [majoranaChiCoeff_def, LinearMap.smul_apply, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, ← Finset.mul_sum]
  ring

/-- Finite-sum linearity of $\chi$-coefficients in the superoperator argument. -/
theorem majoranaChiCoeff_sum {ι : Type*} (m : ℕ) (s : Finset ι)
    (f : ι → FockOp m →ₗ[ℂ] FockOp m) (A B : Finset (Fin (2 * m))) :
    majoranaChiCoeff m (∑ i ∈ s, f i) A B = ∑ i ∈ s, majoranaChiCoeff m (f i) A B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, majoranaChiCoeff_add, ih, Finset.sum_insert ha]

/-- Orthogonality of $\chi$-coefficients on the Majorana superoperator basis:
$\chi_{A, B}(\mathcal{E}_{A', B'}) = \delta_{A, A'} \delta_{B, B'}$. -/
theorem majoranaChiCoeff_majoranaSuperop (m : ℕ) (A B A' B' : Finset (Fin (2 * m))) :
    majoranaChiCoeff m (majoranaSuperop m A' B') A B = if A = A' ∧ B = B' then 1 else 0 := by
  rw [majoranaChiCoeff_def, sum_trace_conjTranspose_majoranaSuperop_single]
  split_ifs
  · exact inv_mul_cancel₀ (two_pow_sq_ne_zero m)
  · rw [mul_zero]

/-- The Majorana superoperator basis elements $\{\mathcal{E}_{A, B}\}$ are linearly independent
over $\mathbb{C}$. -/
theorem linearIndependent_majoranaSuperop (m : ℕ) :
    LinearIndependent ℂ
      (fun p : Finset (Fin (2 * m)) × Finset (Fin (2 * m)) ↦ majoranaSuperop m p.1 p.2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc p
  have h0 : majoranaChiCoeff m
      (∑ q : Finset (Fin (2 * m)) × Finset (Fin (2 * m)), c q • majoranaSuperop m q.1 q.2)
      p.1 p.2 = 0 := by
    rw [hc, majoranaChiCoeff_zero]
  rw [majoranaChiCoeff_sum, Finset.sum_eq_single p] at h0
  · rw [majoranaChiCoeff_smul, majoranaChiCoeff_majoranaSuperop,
      ite_eq_left_iff.mpr fun h ↦ (h ⟨rfl, rfl⟩).elim, mul_one] at h0
    exact h0
  · intro q _ hqp
    have hneq : ¬(p.1 = q.1 ∧ p.2 = q.2) := by
      rintro ⟨h1, h2⟩
      exact hqp (Prod.ext h1.symm h2.symm)
    rw [majoranaChiCoeff_smul, majoranaChiCoeff_majoranaSuperop,
      ite_eq_right_iff.mpr fun h ↦ (hneq h).elim, mul_zero]
  · intro hmem; exact (hmem (Finset.mem_univ p)).elim

private theorem card_finset_prod_eq_finrank_end_fockOp (m : ℕ) :
    Fintype.card (Finset (Fin (2 * m)) × Finset (Fin (2 * m))) =
      Module.finrank ℂ (FockOp m →ₗ[ℂ] FockOp m) := by
  rw [Fintype.card_prod, Module.finrank_linearMap, card_finset_eq_finrank_fockOp]

/-- The Majorana superoperator basis $\{\mathcal{E}_{A, B}\}$ of the superoperator space
`FockOp m →ₗ[ℂ] FockOp m`. -/
noncomputable def majoranaSuperopBasis (m : ℕ) :
    Module.Basis (Finset (Fin (2 * m)) × Finset (Fin (2 * m))) ℂ (FockOp m →ₗ[ℂ] FockOp m) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_majoranaSuperop m)
    (card_finset_prod_eq_finrank_end_fockOp m)

/-- Evaluation of `majoranaSuperopBasis` at a label pair $(A, B)$. -/
@[simp] theorem majoranaSuperopBasis_apply (m : ℕ)
    (p : Finset (Fin (2 * m)) × Finset (Fin (2 * m))) :
    majoranaSuperopBasis m p = majoranaSuperop m p.1 p.2 := by
  simp [majoranaSuperopBasis]

/-- Coordinates of a superoperator $T$ in `majoranaSuperopBasis` coincide with its canonical
$\chi$-coefficients $\chi_{A, B}(T)$. -/
theorem majoranaSuperopBasis_repr_apply (m : ℕ) (T : FockOp m →ₗ[ℂ] FockOp m)
    (p : Finset (Fin (2 * m)) × Finset (Fin (2 * m))) :
    (majoranaSuperopBasis m).repr T p = majoranaChiCoeff m T p.1 p.2 := by
  have hexp :
      T = ∑ q : Finset (Fin (2 * m)) × Finset (Fin (2 * m)),
        (majoranaSuperopBasis m).repr T q • majoranaSuperop m q.1 q.2 := by
    simpa [majoranaSuperopBasis_apply] using ((majoranaSuperopBasis m).sum_repr T).symm
  conv_rhs => rw [hexp]
  rw [majoranaChiCoeff_sum, Finset.sum_eq_single p]
  · rw [majoranaChiCoeff_smul, majoranaChiCoeff_majoranaSuperop,
      ite_eq_left_iff.mpr fun h ↦ (h ⟨rfl, rfl⟩).elim, mul_one]
  · intro q _ hqp
    have hneq : ¬(p.1 = q.1 ∧ p.2 = q.2) := by
      rintro ⟨h1, h2⟩
      exact hqp (Prod.ext h1.symm h2.symm)
    rw [majoranaChiCoeff_smul, majoranaChiCoeff_majoranaSuperop,
      ite_eq_right_iff.mpr fun h ↦ (hneq h).elim, mul_zero]
  · intro hmem; exact (hmem (Finset.mem_univ p)).elim

/-- Canonical Majorana superoperator expansion:
$T = \sum_{A, B} \chi_{A, B}(T)\,\mathcal{E}_{A, B}$. -/
theorem eq_sum_majoranaSuperop (m : ℕ) (T : FockOp m →ₗ[ℂ] FockOp m) :
    T = ∑ A : Finset (Fin (2 * m)), ∑ B : Finset (Fin (2 * m)),
      majoranaChiCoeff m T A B • majoranaSuperop m A B := by
  conv_lhs => rw [← (majoranaSuperopBasis m).sum_repr T]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
  rw [majoranaSuperopBasis_repr_apply, majoranaSuperopBasis_apply]

/-- Pointwise Majorana superoperator expansion:
$T(X) = \sum_{A, B} \chi_{A, B}(T)\,\Gamma_A X \Gamma_B$. -/
theorem eq_sum_majoranaSuperop_apply (m : ℕ) (T : FockOp m →ₗ[ℂ] FockOp m) (X : FockOp m) :
    T X = ∑ A : Finset (Fin (2 * m)), ∑ B : Finset (Fin (2 * m)),
      majoranaChiCoeff m T A B • (majoranaMonomial m A * X * majoranaMonomial m B) := by
  conv_lhs => rw [eq_sum_majoranaSuperop m T]
  simp [LinearMap.sum_apply, majoranaSuperop_apply]

/-- Uniqueness of $\chi$-coefficients: if $T = \sum_{A, B} c_{A, B}\,\mathcal{E}_{A, B}$, then
$\chi_{A, B}(T) = c_{A, B}$. -/
theorem majoranaChiCoeff_eq_of_eq_sum (m : ℕ) {T : FockOp m →ₗ[ℂ] FockOp m}
    {c : Finset (Fin (2 * m)) → Finset (Fin (2 * m)) → ℂ}
    (hT : T = ∑ A, ∑ B, c A B • majoranaSuperop m A B) (A B : Finset (Fin (2 * m))) :
    majoranaChiCoeff m T A B = c A B := by
  rw [hT, majoranaChiCoeff_sum, Finset.sum_eq_single A]
  · rw [majoranaChiCoeff_sum, Finset.sum_eq_single B]
    · rw [majoranaChiCoeff_smul, majoranaChiCoeff_majoranaSuperop,
        ite_eq_left_iff.mpr fun h ↦ (h ⟨rfl, rfl⟩).elim, mul_one]
    · intro B' _ hB'
      have hne : ¬(A = A ∧ B = B') := fun h ↦ hB' h.2.symm
      rw [majoranaChiCoeff_smul, majoranaChiCoeff_majoranaSuperop,
        ite_eq_right_iff.mpr fun h ↦ (hne h).elim, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ B)).elim
  · intro A' _ hA'
    rw [majoranaChiCoeff_sum]
    refine Finset.sum_eq_zero fun B' _ ↦ ?_
    have hne : ¬(A = A' ∧ B = B') := fun h ↦ hA' h.1.symm
    rw [majoranaChiCoeff_smul, majoranaChiCoeff_majoranaSuperop,
      ite_eq_right_iff.mpr fun h ↦ (hne h).elim, mul_zero]
  · intro hmem; exact (hmem (Finset.mem_univ A)).elim

end MajoranaChiCoeff

/-! ### Section 4: Symmetries of χ-Coefficients -/

section ChiSymmetries

/-- A superoperator $T$ on `FockOp m` is parity-covariant if and only if all cross-parity
$\chi$-coefficients vanish: $\chi_{A, B}(T) = 0$ whenever $\pi(A) \neq \pi(B)$. -/
theorem isParityCovariant_iff_majoranaChiCoeff (m : ℕ) (T : FockOp m →ₗ[ℂ] FockOp m) :
    IsParityCovariant m T ↔
      ∀ A B : Finset (Fin (2 * m)),
        majoranaParity A ≠ majoranaParity B → majoranaChiCoeff m T A B = 0 := by
  constructor
  · intro hcov A B hne
    let S : FockOp m →ₗ[ℂ] FockOp m :=
      (PaperLib.QuantumChannel.leftRightMul (fermionParityOp m) (fermionParityOp m)).comp
        (T.comp (PaperLib.QuantumChannel.leftRightMul (fermionParityOp m) (fermionParityOp m)))
    have hST : S = T := by
      ext X i j
      have hX : S X = T X := by
        change fermionParityOp m * T (fermionParityOp m * X * fermionParityOp m) *
            fermionParityOp m = T X
        rw [(isParityCovariant_iff m T).mp hcov X, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          fermionParityOp_sq, Matrix.one_mul, Matrix.mul_assoc, fermionParityOp_sq, Matrix.mul_one]
      exact congrArg (fun M : FockOp m ↦ M i j) hX
    have hSsum :
        S = ∑ A' : Finset (Fin (2 * m)), ∑ B' : Finset (Fin (2 * m)),
          (paritySign (majoranaParity A' + majoranaParity B') * majoranaChiCoeff m T A' B') •
            majoranaSuperop m A' B' := by
      ext X i j
      have hX :
          S X = (∑ A' : Finset (Fin (2 * m)), ∑ B' : Finset (Fin (2 * m)),
            (paritySign (majoranaParity A' + majoranaParity B') * majoranaChiCoeff m T A' B') •
              majoranaSuperop m A' B') X := by
        change fermionParityOp m * T (fermionParityOp m * X * fermionParityOp m) *
            fermionParityOp m = _
        conv_lhs => rw [eq_sum_majoranaSuperop m T]
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, Matrix.mul_sum, Matrix.sum_mul,
          Matrix.mul_smul, Matrix.smul_mul]
        refine Finset.sum_congr rfl fun A' _ ↦ Finset.sum_congr rfl fun B' _ ↦ ?_
        rw [parityConj_majoranaSuperop, smul_smul, mul_comm]
      exact congrArg (fun M : FockOp m ↦ M i j) hX
    have hcoeff :
        majoranaChiCoeff m T A B =
          paritySign (majoranaParity A + majoranaParity B) * majoranaChiCoeff m T A B := by
      calc
        majoranaChiCoeff m T A B = majoranaChiCoeff m S A B := by rw [hST]
        _ = paritySign (majoranaParity A + majoranaParity B) * majoranaChiCoeff m T A B :=
              majoranaChiCoeff_eq_of_eq_sum m hSsum A B
    have hsign : paritySign (majoranaParity A + majoranaParity B) = -1 := by
      have hp : majoranaParity A ≠ majoranaParity B := hne
      generalize h1 : majoranaParity A = p at hp ⊢
      generalize h2 : majoranaParity B = q at hp ⊢
      fin_cases p <;> fin_cases q
      · exact (hp rfl).elim
      · change paritySign (0 + 1) = -1
        rw [zero_add, paritySign_one]
      · change paritySign (1 + 0) = -1
        rw [add_zero, paritySign_one]
      · exact (hp rfl).elim
    rw [hsign, neg_one_mul] at hcoeff
    have h2 : (2 : ℂ) * majoranaChiCoeff m T A B = 0 := by linear_combination hcoeff
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  · intro hzero
    rw [eq_sum_majoranaSuperop m T]
    refine isParityCovariant_sum Finset.univ _ fun A _ ↦
      isParityCovariant_sum Finset.univ _ fun B _ ↦ ?_
    by_cases hpar : majoranaParity A = majoranaParity B
    · exact ((isParityCovariant_majoranaSuperop_iff m A B).mpr hpar).smul _
    · rw [hzero A B hpar, zero_smul]
      exact isParityCovariant_zero m

private theorem hsAdjoint_sum {α β : Type*} [Fintype β] [DecidableEq α] {ι : Type*}
    (s : Finset ι) (f : ι → Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    PaperLib.QuantumChannel.hsAdjoint (∑ i ∈ s, f i) =
      ∑ i ∈ s, PaperLib.QuantumChannel.hsAdjoint (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PaperLib.QuantumChannel.hsAdjoint_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, PaperLib.QuantumChannel.hsAdjoint_add, ih, Finset.sum_insert ha]

/-- Taking the Hilbert–Schmidt adjoint of a superoperator complex-conjugates all of its
$\chi$-coefficients: $\chi_{A, B}(T^\dagger) = \overline{\chi_{A, B}(T)}$. -/
theorem majoranaChiCoeff_hsAdjoint (m : ℕ) (T : FockOp m →ₗ[ℂ] FockOp m)
    (A B : Finset (Fin (2 * m))) :
    majoranaChiCoeff m (PaperLib.QuantumChannel.hsAdjoint T) A B =
      star (majoranaChiCoeff m T A B) := by
  have hadj :
      PaperLib.QuantumChannel.hsAdjoint T =
        ∑ A' : Finset (Fin (2 * m)), ∑ B' : Finset (Fin (2 * m)),
          star (majoranaChiCoeff m T A' B') • majoranaSuperop m A' B' := by
    conv_lhs => rw [eq_sum_majoranaSuperop m T]
    rw [hsAdjoint_sum]
    refine Finset.sum_congr rfl fun A' _ ↦ ?_
    rw [hsAdjoint_sum]
    refine Finset.sum_congr rfl fun B' _ ↦ ?_
    rw [PaperLib.QuantumChannel.hsAdjoint_smul, hsAdjoint_majoranaSuperop]
  exact majoranaChiCoeff_eq_of_eq_sum m hadj A B

/-- A superoperator $T$ on `FockOp m` is Hermiticity-preserving if and only if its
$\chi$-coefficient matrix is Hermitian:
$\overline{\chi_{A, B}(T)} = \chi_{B, A}(T)$ for all $A, B$. -/
theorem isHermitianPreserving_iff_majoranaChiCoeff (m : ℕ) (T : FockOp m →ₗ[ℂ] FockOp m) :
    PaperLib.QuantumChannel.IsHermitianPreserving T ↔
      ∀ A B : Finset (Fin (2 * m)),
        star (majoranaChiCoeff m T A B) = majoranaChiCoeff m T B A := by
  rw [PaperLib.QuantumChannel.isHermitianPreserving_iff_map_conjTranspose]
  constructor
  · intro hhp A B
    let Tdag : FockOp m →ₗ[ℂ] FockOp m :=
      ∑ A' : Finset (Fin (2 * m)), ∑ B' : Finset (Fin (2 * m)),
        star (majoranaChiCoeff m T B' A') • majoranaSuperop m A' B'
    have hTdag : T = Tdag := by
      ext X i j
      have hX : T X = Tdag X := by
        have h1 : T X = (T Xᴴ)ᴴ := by
          rw [hhp X, Matrix.conjTranspose_conjTranspose]
        rw [h1]
        conv_lhs => rw [eq_sum_majoranaSuperop_apply m T Xᴴ]
        simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, (majoranaMonomial_isHermitian m _).eq,
          Matrix.mul_assoc]
        rw [Finset.sum_comm]
        simp [Tdag, LinearMap.sum_apply, majoranaSuperop_apply, Matrix.mul_assoc]
      exact congrArg (fun M : FockOp m ↦ M i j) hX
    have hcoeff := majoranaChiCoeff_eq_of_eq_sum m hTdag B A
    exact hcoeff.symm
  · intro hsym X
    rw [eq_sum_majoranaSuperop_apply m T Xᴴ, eq_sum_majoranaSuperop_apply m T X]
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      (majoranaMonomial_isHermitian m _).eq, Matrix.mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
    rw [← hsym B A, star_star]

end ChiSymmetries

/-! ### Section 5: Parseval Identity and ℓ² / ℓ¹ Hilbert-Schmidt Norm Bounds -/

section ParsevalAndNormBounds

private theorem sum_trace_conjTranspose_self_eq (m : ℕ) (T : FockOp m →ₗ[ℂ] FockOp m) :
    ∑ μ : FockIndex m, ∑ ν : FockIndex m,
      ((T (Matrix.single μ ν (1 : ℂ)))ᴴ * T (Matrix.single μ ν (1 : ℂ))).trace =
      ((2 ^ m : ℂ) ^ 2) *
        ∑ A : Finset (Fin (2 * m)), ∑ B : Finset (Fin (2 * m)),
          star (majoranaChiCoeff m T A B) * majoranaChiCoeff m T A B := by
  have hexp :
      ∀ μ ν : FockIndex m,
        ((T (Matrix.single μ ν (1 : ℂ)))ᴴ * T (Matrix.single μ ν (1 : ℂ))).trace =
          ∑ A : Finset (Fin (2 * m)), ∑ B : Finset (Fin (2 * m)),
            ∑ A' : Finset (Fin (2 * m)), ∑ B' : Finset (Fin (2 * m)),
              (star (majoranaChiCoeff m T A B) * majoranaChiCoeff m T A' B') *
                ((majoranaSuperop m A B (Matrix.single μ ν (1 : ℂ)))ᴴ *
                  majoranaSuperop m A' B' (Matrix.single μ ν (1 : ℂ))).trace := by
    intro μ ν
    conv_lhs => rw [eq_sum_majoranaSuperop m T]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Matrix.conjTranspose_sum,
      Matrix.conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    simp_rw [Finset.mul_sum]
    calc
      ∑ A', ∑ B', ∑ A, ∑ B,
          majoranaChiCoeff m T A' B' *
            (star (majoranaChiCoeff m T A B) *
              ((majoranaSuperop m A B (Matrix.single μ ν (1 : ℂ)))ᴴ *
                majoranaSuperop m A' B' (Matrix.single μ ν (1 : ℂ))).trace)
        = ∑ A', ∑ A, ∑ B, ∑ B',
            majoranaChiCoeff m T A' B' *
              (star (majoranaChiCoeff m T A B) *
                ((majoranaSuperop m A B (Matrix.single μ ν (1 : ℂ)))ᴴ *
                  majoranaSuperop m A' B' (Matrix.single μ ν (1 : ℂ))).trace) := by
            refine Finset.sum_congr rfl fun A' _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_comm
      _ = ∑ A, ∑ B, ∑ A', ∑ B',
            star (majoranaChiCoeff m T A B) * majoranaChiCoeff m T A' B' *
              ((majoranaSuperop m A B (Matrix.single μ ν (1 : ℂ)))ᴴ *
                majoranaSuperop m A' B' (Matrix.single μ ν (1 : ℂ))).trace := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun A _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun A' _ ↦
              Finset.sum_congr rfl fun B' _ ↦ ?_
            ring
  simp_rw [hexp]
  have hswap :
      ∀ f : FockIndex m → FockIndex m → Finset (Fin (2 * m)) → Finset (Fin (2 * m)) →
          Finset (Fin (2 * m)) → Finset (Fin (2 * m)) → ℂ,
        ∑ μ : FockIndex m, ∑ ν : FockIndex m,
          ∑ A : Finset (Fin (2 * m)), ∑ B : Finset (Fin (2 * m)),
            ∑ A' : Finset (Fin (2 * m)), ∑ B' : Finset (Fin (2 * m)), f μ ν A B A' B' =
        ∑ A : Finset (Fin (2 * m)), ∑ B : Finset (Fin (2 * m)),
          ∑ A' : Finset (Fin (2 * m)), ∑ B' : Finset (Fin (2 * m)),
            ∑ μ : FockIndex m, ∑ ν : FockIndex m, f μ ν A B A' B' := by
    intro f
    calc
      ∑ μ, ∑ ν, ∑ A, ∑ B, ∑ A', ∑ B', f μ ν A B A' B'
        = ∑ μ, ∑ A, ∑ B, ∑ A', ∑ B', ∑ ν, f μ ν A B A' B' := by
            refine Finset.sum_congr rfl fun μ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun A _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun B _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun A' _ ↦ ?_
            rw [Finset.sum_comm]
      _ = ∑ A, ∑ B, ∑ A', ∑ B', ∑ μ, ∑ ν, f μ ν A B A' B' := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun A _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun B _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun A' _ ↦ ?_
            rw [Finset.sum_comm]
  rw [hswap]
  have hfactor :
      ∑ A : Finset (Fin (2 * m)), ∑ B : Finset (Fin (2 * m)),
        ∑ A' : Finset (Fin (2 * m)), ∑ B' : Finset (Fin (2 * m)),
          ∑ μ : FockIndex m, ∑ ν : FockIndex m,
            (star (majoranaChiCoeff m T A B) * majoranaChiCoeff m T A' B') *
              ((majoranaSuperop m A B (Matrix.single μ ν (1 : ℂ)))ᴴ *
                majoranaSuperop m A' B' (Matrix.single μ ν (1 : ℂ))).trace =
      ∑ A : Finset (Fin (2 * m)), ∑ B : Finset (Fin (2 * m)),
        ∑ A' : Finset (Fin (2 * m)), ∑ B' : Finset (Fin (2 * m)),
          (star (majoranaChiCoeff m T A B) * majoranaChiCoeff m T A' B') *
            ∑ μ : FockIndex m, ∑ ν : FockIndex m,
              ((majoranaSuperop m A B (Matrix.single μ ν (1 : ℂ)))ᴴ *
                majoranaSuperop m A' B' (Matrix.single μ ν (1 : ℂ))).trace := by
    refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦
      Finset.sum_congr rfl fun A' _ ↦ Finset.sum_congr rfl fun B' _ ↦ ?_
    simp_rw [← Finset.mul_sum]
  rw [hfactor]
  simp_rw [sum_trace_conjTranspose_majoranaSuperop_single]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [Finset.sum_eq_single A]
  · rw [Finset.sum_eq_single B]
    · simp [mul_comm]
    · intro B' _ hB'
      simp [Ne.symm hB']
    · intro hmem; exact (hmem (Finset.mem_univ B)).elim
  · intro A' _ hA'
    refine Finset.sum_eq_zero fun B' _ ↦ ?_
    simp [Ne.symm hA']
  · intro hmem; exact (hmem (Finset.mem_univ A)).elim

/-- Superoperator Parseval identity: the squared Frobenius norm of $T$ across matrix units
equals $(2^m)^2$ times the squared $\ell^2$-norm of its Majorana $\chi$-coefficients. -/
theorem sum_hsNorm_sq_single_eq_sum_sq_norm_majoranaChiCoeff (m : ℕ)
    (T : FockOp m →ₗ[ℂ] FockOp m) :
    ∑ μ : FockIndex m, ∑ ν : FockIndex m,
      PaperLib.QuantumChannel.hsNorm (T (Matrix.single μ ν (1 : ℂ))) ^ 2 =
      (2 ^ m : ℝ) ^ 2 *
        ∑ A : Finset (Fin (2 * m)), ∑ B : Finset (Fin (2 * m)),
          ‖majoranaChiCoeff m T A B‖ ^ 2 := by
  have hre := congrArg Complex.re (sum_trace_conjTranspose_self_eq m T)
  simp only [Complex.re_sum, ← PaperLib.QuantumChannel.hsNorm_sq_eq_re_trace] at hre
  rw [hre]
  have hcast : ((2 ^ m : ℂ) ^ 2) = (((2 ^ m : ℝ) ^ 2 : ℝ) : ℂ) := by norm_cast
  rw [hcast, Complex.re_ofReal_mul, Complex.re_sum]
  refine congrArg (_ * ·) ?_
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- The squared $\ell^2$-norm of the Majorana $\chi$-coefficients of $T$ is bounded above by the
squared Hilbert–Schmidt operator norm $\|T\|_{2 \to 2}^2$. -/
theorem sum_sq_norm_majoranaChiCoeff_le_hsOpNorm_sq (m : ℕ) (T : FockOp m →ₗ[ℂ] FockOp m) :
    ∑ A : Finset (Fin (2 * m)), ∑ B : Finset (Fin (2 * m)),
      ‖majoranaChiCoeff m T A B‖ ^ 2 ≤ PaperLib.QuantumChannel.hsOpNorm T ^ 2 := by
  have hle := PaperLib.QuantumChannel.sum_hsNorm_sq_single_le T
  rw [card_fockIndex, Nat.cast_pow, Nat.cast_ofNat,
    sum_hsNorm_sq_single_eq_sum_sq_norm_majoranaChiCoeff] at hle
  have hpos : (0 : ℝ) < (2 ^ m : ℝ) ^ 2 := by positivity
  exact le_of_mul_le_mul_left hle hpos

/-- Cauchy–Schwarz $\ell^1$ bound for $\chi$-coefficients supported on a finite set $S$ of label
pairs: $\sum_{A, B} |\chi_{A, B}(T)| \le \sqrt{|S|}\,\|T\|_{2 \to 2}$. -/
theorem sum_norm_majoranaChiCoeff_le_of_support (m : ℕ) (T : FockOp m →ₗ[ℂ] FockOp m)
    (S : Finset (Finset (Fin (2 * m)) × Finset (Fin (2 * m))))
    (hS : ∀ A B, (A, B) ∉ S → majoranaChiCoeff m T A B = 0) :
    ∑ A : Finset (Fin (2 * m)), ∑ B : Finset (Fin (2 * m)),
      ‖majoranaChiCoeff m T A B‖ ≤ Real.sqrt (S.card : ℝ) * PaperLib.QuantumChannel.hsOpNorm T := by
  have hsum_eq :
      ∑ A : Finset (Fin (2 * m)), ∑ B : Finset (Fin (2 * m)), ‖majoranaChiCoeff m T A B‖ =
        ∑ p ∈ S, ‖majoranaChiCoeff m T p.1 p.2‖ := by
    have hprod :
        ∑ A : Finset (Fin (2 * m)), ∑ B : Finset (Fin (2 * m)), ‖majoranaChiCoeff m T A B‖ =
          ∑ p : Finset (Fin (2 * m)) × Finset (Fin (2 * m)), ‖majoranaChiCoeff m T p.1 p.2‖ :=
      (Fintype.sum_prod_type (fun p : Finset (Fin (2 * m)) × Finset (Fin (2 * m)) ↦
        ‖majoranaChiCoeff m T p.1 p.2‖)).symm
    rw [hprod]
    symm
    refine Finset.sum_subset (Finset.subset_univ S) ?_
    intro p _ hp
    rw [hS p.1 p.2 hp, norm_zero]
  rw [hsum_eq]
  have hcs :
      (∑ p ∈ S, ‖majoranaChiCoeff m T p.1 p.2‖) ^ 2 ≤
        (S.card : ℝ) * ∑ p ∈ S, ‖majoranaChiCoeff m T p.1 p.2‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ))
      (fun p ↦ ‖majoranaChiCoeff m T p.1 p.2‖)
    simpa [Finset.sum_const, nsmul_eq_mul] using h
  have hsub :
      ∑ p ∈ S, ‖majoranaChiCoeff m T p.1 p.2‖ ^ 2 ≤ PaperLib.QuantumChannel.hsOpNorm T ^ 2 := by
    calc
      ∑ p ∈ S, ‖majoranaChiCoeff m T p.1 p.2‖ ^ 2
        ≤ ∑ p : Finset (Fin (2 * m)) × Finset (Fin (2 * m)),
            ‖majoranaChiCoeff m T p.1 p.2‖ ^ 2 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) ?_
            intro p _ _
            positivity
      _ = ∑ A : Finset (Fin (2 * m)), ∑ B : Finset (Fin (2 * m)),
            ‖majoranaChiCoeff m T A B‖ ^ 2 :=
            Fintype.sum_prod_type (fun p : Finset (Fin (2 * m)) × Finset (Fin (2 * m)) ↦
              ‖majoranaChiCoeff m T p.1 p.2‖ ^ 2)
      _ ≤ PaperLib.QuantumChannel.hsOpNorm T ^ 2 := sum_sq_norm_majoranaChiCoeff_le_hsOpNorm_sq m T
  have hsq :
      (∑ p ∈ S, ‖majoranaChiCoeff m T p.1 p.2‖) ^ 2 ≤
        (Real.sqrt (S.card : ℝ) * PaperLib.QuantumChannel.hsOpNorm T) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg S.card)]
    exact hcs.trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg S.card))
  have hrhs_nonneg : 0 ≤ Real.sqrt (S.card : ℝ) * PaperLib.QuantumChannel.hsOpNorm T :=
    mul_nonneg (Real.sqrt_nonneg _) (PaperLib.QuantumChannel.hsOpNorm_nonneg T)
  nlinarith [sq_nonneg ((∑ p ∈ S, ‖majoranaChiCoeff m T p.1 p.2‖) -
    Real.sqrt (S.card : ℝ) * PaperLib.QuantumChannel.hsOpNorm T),
    Finset.sum_nonneg (s := S) (f := fun p ↦ ‖majoranaChiCoeff m T p.1 p.2‖)
      (fun p _ ↦ norm_nonneg _)]

/-- Mode-supported $\ell^1$ bound for $\chi$-coefficients: if $\chi_{A, B}(T)$ vanishes outside
subsets $A, B \subseteq \mathcal{M}(e)$, then
$\sum_{A, B} |\chi_{A, B}(T)| \le 4^{|e|} \|T^\dagger\|_{2 \to 2}$. -/
theorem sum_norm_majoranaChiCoeff_le_of_modeSupport (m : ℕ) (e : Finset (Fin m))
    (T : FockOp m →ₗ[ℂ] FockOp m)
    (hS : ∀ A B, ¬(A ⊆ majoranaLabelSet e ∧ B ⊆ majoranaLabelSet e) →
      majoranaChiCoeff m T A B = 0) :
    ∑ A : Finset (Fin (2 * m)), ∑ B : Finset (Fin (2 * m)),
      ‖majoranaChiCoeff m T A B‖ ≤
      (4 ^ e.card : ℝ) *
        PaperLib.QuantumChannel.hsOpNorm (PaperLib.QuantumChannel.hsAdjoint T) := by
  let S : Finset (Finset (Fin (2 * m)) × Finset (Fin (2 * m))) :=
    (majoranaLabelSet e).powerset ×ˢ (majoranaLabelSet e).powerset
  have hsupp : ∀ A B, (A, B) ∉ S → majoranaChiCoeff m T A B = 0 := by
    intro A B hnot
    apply hS A B
    intro hmem
    exact hnot (Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hmem.1,
      Finset.mem_powerset.mpr hmem.2⟩)
  have hcard : (S.card : ℝ) = ((4 ^ e.card : ℝ) ^ 2) := by
    have hnat : S.card = (4 ^ e.card) ^ 2 := by
      rw [Finset.card_product, Finset.card_powerset, card_majoranaLabelSet]
      have hpow : 2 ^ (2 * e.card) = 4 ^ e.card := by
        rw [pow_mul]
        norm_num
      rw [hpow, sq]
    exact_mod_cast hnat
  have hbound := sum_norm_majoranaChiCoeff_le_of_support m T S hsupp
  rw [hcard, Real.sqrt_sq (by positivity), ← PaperLib.QuantumChannel.hsOpNorm_hsAdjoint T] at hbound
  exact hbound

/-- Global $\ell^1$ bound for Majorana $\chi$-coefficients:
$\sum_{A, B} |\chi_{A, B}(T)| \le 4^m \|T^\dagger\|_{2 \to 2}$. -/
theorem sum_norm_majoranaChiCoeff_le_hsOpNorm (m : ℕ) (T : FockOp m →ₗ[ℂ] FockOp m) :
    ∑ A : Finset (Fin (2 * m)), ∑ B : Finset (Fin (2 * m)),
      ‖majoranaChiCoeff m T A B‖ ≤
      (4 ^ m : ℝ) * PaperLib.QuantumChannel.hsOpNorm (PaperLib.QuantumChannel.hsAdjoint T) := by
  have h := sum_norm_majoranaChiCoeff_le_of_modeSupport m (Finset.univ : Finset (Fin m)) T
    (fun A B hnot ↦ by
      exfalso
      apply hnot
      rw [majoranaLabelSet_univ]
      exact ⟨Finset.subset_univ A, Finset.subset_univ B⟩)
  simpa [Finset.card_univ, Fintype.card_fin] using h

end ParsevalAndNormBounds

/-! ### Section 6: Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete single-mode witness of a parity-covariant, Hermiticity-preserving superoperator with
explicit nonzero Majorana $\chi$-coefficients
$\chi_{\{0\}, \{0\}}(T) = \chi_{\emptyset, \emptyset}(T) = 1$. -/
theorem exists_parityCovariant_majoranaSuperop_witness :
    ∃ T : FockOp 1 →ₗ[ℂ] FockOp 1,
      IsParityCovariant 1 T ∧
      PaperLib.QuantumChannel.IsHermitianPreserving T ∧
      majoranaChiCoeff 1 T {0} {0} = 1 ∧
      majoranaChiCoeff 1 T ∅ ∅ = 1 := by
  let T : FockOp 1 →ₗ[ℂ] FockOp 1 := majoranaSuperop 1 ∅ ∅ + majoranaSuperop 1 {0} {0}
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · exact ((isParityCovariant_majoranaSuperop_iff 1 ∅ ∅).mpr rfl).add
      ((isParityCovariant_majoranaSuperop_iff 1 {0} {0}).mpr rfl)
  · rw [isHermitianPreserving_iff_majoranaChiCoeff]
    intro A B
    simp only [T, majoranaChiCoeff_add, majoranaChiCoeff_majoranaSuperop]
    by_cases h1 : A = ∅ ∧ B = ∅ <;> by_cases h2 : A = ({0} : Finset (Fin 2)) ∧ B = {0}
    · rcases h1 with ⟨rfl, rfl⟩
      rcases h2 with ⟨h0, _⟩
      exact (Finset.singleton_ne_empty (0 : Fin 2) h0.symm).elim
    · rcases h1 with ⟨rfl, rfl⟩
      simp
    · rcases h2 with ⟨rfl, rfl⟩
      simp
    · have h1' : ¬(B = ∅ ∧ A = ∅) := fun h ↦ h1 ⟨h.2, h.1⟩
      have h2' : ¬(B = ({0} : Finset (Fin 2)) ∧ A = {0}) := fun h ↦ h2 ⟨h.2, h.1⟩
      simp [h1, h2, h1', h2']
  · simp [T, majoranaChiCoeff_add, majoranaChiCoeff_majoranaSuperop]
  · simp [T, majoranaChiCoeff_add, majoranaChiCoeff_majoranaSuperop]

end NonVacuityWitness

end QuantumInformation
