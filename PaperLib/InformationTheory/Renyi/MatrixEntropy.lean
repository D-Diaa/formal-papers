module

public import PaperLib.Analysis.Matrix.FractionalPower
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.Renyi.Entropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.Analysis.PositiveDefinite.StrictPosDef
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Matrix-Based Rényi Entropy, Hadamard Joint Entropy, and Mutual Information

For finite-dimensional real matrices `Matrix ι ι ℝ`, this module develops trace normalization,
matrix-based Rényi $\alpha$-order entropy $S_\alpha(A) = \frac{1}{1 - \alpha} \log_2
\mathrm{tr}(A^\alpha)$, Hadamard joint entropy $S_\alpha(A, B) = S_\alpha(A \odot B /
\mathrm{tr}(A \odot B))$, and matrix-based mutual information
$I_\alpha(A; B) = S_\alpha(A) + S_\alpha(B) - S_\alpha(A, B)$, proved under standard Lean
axioms:

1. **Trace normalization**: `PaperLib.Matrix.traceNormalize`, scaling invariance for positive
   scalars, idempotence, preservation of Hermiticity, positive semidefiniteness, positive
   definiteness, and unit-trace density-matrix membership.
2. **Matrix-based Rényi $\alpha$-order entropy**: `PaperLib.Matrix.renyiEntropy`, zero-matrix and
   $\alpha = 1$ boundary identities, spectral eigenvalue expansion for $\alpha > 0$, quadratic
   collision-entropy ($\alpha = 2$) Frobenius trace formulas, orthogonal conjugation invariance,
   exact bridge `PaperLib.Matrix.IsDensityMatrix.renyiEntropy_eq_pmfRenyiEntropy_div_log_two` to
   `InformationTheory.pmfRenyiEntropy` of the eigenvalue probability mass function, nonnegativity,
   maximal-entropy attainment $\log_2 |\iota|$ at the maximally mixed state, and vanishing on
   pure constant-vector rank-one states.
3. **Hadamard joint entropy and mutual information**: `PaperLib.Matrix.renyiJointEntropy` and
   `PaperLib.Matrix.renyiMutualInfo`, symmetry in $(A, B)$, strict trace positivity and
   density-matrix preservation for Hadamard products of positive semidefinite matrices with positive
   diagonal, positive-definiteness preservation via Schur–Oppenheim Hadamard strictness, global
   range bounds $0 \le S_\alpha(A, B) \le \log_2 |\iota|$, and vanishing mutual information when
   paired with a pure constant-vector rank-one state.

## Main declarations

- **Trace normalization**: `PaperLib.Matrix.traceNormalize`, `PaperLib.Matrix.traceNormalize_def`,
  `PaperLib.Matrix.traceNormalize_apply`, `PaperLib.Matrix.traceNormalize_zero`,
  `PaperLib.Matrix.traceNormalize_smul_of_pos`, `PaperLib.Matrix.traceNormalize_idem`,
  `PaperLib.Matrix.IsHermitian.traceNormalize`, `PaperLib.Matrix.PosSemidef.traceNormalize`,
  `PaperLib.Matrix.PosDef.traceNormalize`, `PaperLib.Matrix.trace_traceNormalize_eq_one`,
  `PaperLib.Matrix.PosSemidef.isDensityMatrix_traceNormalize`,
  `PaperLib.Matrix.PosSemidef.isDensityMatrix_traceNormalize_of_ne_zero`,
  `PaperLib.Matrix.IsDensityMatrix.traceNormalize_eq`.
- **Matrix-based Rényi entropy**: `PaperLib.Matrix.renyiEntropy`,
  `PaperLib.Matrix.renyiEntropy_def`, `PaperLib.Matrix.renyiEntropy_zero_matrix`,
  `PaperLib.Matrix.renyiEntropy_one_param`,
  `PaperLib.Matrix.IsHermitian.trace_posSemidefRpow_eq_sum_eigenvalues`,
  `PaperLib.Matrix.PosSemidef.renyiEntropy_eq_sum_eigenvalues`,
  `PaperLib.Matrix.PosSemidef.renyiEntropy_two_eq`,
  `PaperLib.Matrix.PosSemidef.renyiEntropy_two_traceNormalize_eq`,
  `PaperLib.Matrix.renyiEntropy_conj_unitary`,
  `PaperLib.Matrix.IsDensityMatrix.sum_ofReal_eigenvalues_eq_one`,
  `PaperLib.Matrix.IsDensityMatrix.renyiEntropy_nonneg`,
  `PaperLib.Matrix.renyiEntropy_inv_card_smul_one`,
  `PaperLib.Matrix.IsDensityMatrix.renyiEntropy_le_logb_card`,
  `PaperLib.Matrix.renyiEntropy_const_rankOne_eq_zero`,
  `PaperLib.Matrix.IsDensityMatrix.renyiEntropy_eq_pmfRenyiEntropy_div_log_two`.
- **Hadamard joint entropy and mutual information**:
  `PaperLib.Matrix.PosSemidef.trace_hadamard_pos`,
  `PaperLib.Matrix.PosSemidef.isDensityMatrix_traceNormalize_hadamard`,
  `PaperLib.Matrix.PosDef.posDef_traceNormalize_hadamard`, `PaperLib.Matrix.renyiJointEntropy`,
  `PaperLib.Matrix.renyiJointEntropy_def`, `PaperLib.Matrix.renyiJointEntropy_comm`,
  `PaperLib.Matrix.PosSemidef.renyiJointEntropy_nonneg`,
  `PaperLib.Matrix.PosSemidef.renyiJointEntropy_le_logb_card`, `PaperLib.Matrix.renyiMutualInfo`,
  `PaperLib.Matrix.renyiMutualInfo_def`, `PaperLib.Matrix.renyiMutualInfo_comm`,
  `PaperLib.Matrix.IsDensityMatrix.renyiMutualInfo_const_rankOne_right`.

## References

- L. G. Sanchez Giraldo, M. Rao, and J. C. Principe, *Measures of Entropy From Data Using
  Infinitely Divisible Kernels*, IEEE Trans. Inform. Theory (2015),
  `doi:10.1109/tit.2014.2370058`.
- J. C. Principe, *Information Theoretic Learning: Renyi's Entropy and Kernel Perspectives*,
  Springer, New York, 2010, `doi:10.1007/978-1-4419-1570-2`, ISBN `978-1-4419-1570-2`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  `doi:10.1017/cbo9781139020411`, ISBN `978-0-521-54823-6`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal MatrixOrder
open InformationTheory Matrix

namespace PaperLib.Matrix

/-! ### Section 1: Trace Normalization and Hadamard Density-Matrix Preservation -/

section TraceNormalize

variable {ι : Type*} [Fintype ι]

/-- Trace-normalizes a square real matrix `G` to `(G.trace)⁻¹ • G` (with Lean's `0⁻¹ = 0`
returning `0` when `G.trace = 0`). -/
def traceNormalize (G : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (G.trace)⁻¹ • G

/-- Definitional unfolding of `PaperLib.Matrix.traceNormalize`. -/
theorem traceNormalize_def (G : Matrix ι ι ℝ) :
    traceNormalize G = (G.trace)⁻¹ • G := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.traceNormalize`. -/
@[grind =]
theorem traceNormalize_apply (G : Matrix ι ι ℝ) (i j : ι) :
    traceNormalize G i j = (G.trace)⁻¹ * G i j := by rfl

/-- Trace-normalizing the zero matrix yields the zero matrix. -/
@[simp]
theorem traceNormalize_zero : traceNormalize (0 : Matrix ι ι ℝ) = 0 := by
  simp [traceNormalize_def]

/-- Trace normalization is invariant under scaling by a strictly positive real scalar. -/
theorem traceNormalize_smul_of_pos {c : ℝ} (hc : 0 < c) (G : Matrix ι ι ℝ) :
    traceNormalize (c • G) = traceNormalize G := by
  rw [traceNormalize_def, traceNormalize_def, trace_smul, smul_eq_mul, mul_comm c G.trace,
    mul_inv, smul_smul, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- Whenever `G.trace ≠ 0`, `traceNormalize G` has unit trace. -/
theorem trace_traceNormalize_eq_one {G : Matrix ι ι ℝ} (htr : G.trace ≠ 0) :
    (traceNormalize G).trace = 1 := by
  rw [traceNormalize_def, trace_smul, smul_eq_mul, inv_mul_cancel₀ htr]

/-- Trace normalization is idempotent: `traceNormalize (traceNormalize G) = traceNormalize G`. -/
@[simp]
theorem traceNormalize_idem (G : Matrix ι ι ℝ) :
    traceNormalize (traceNormalize G) = traceNormalize G := by
  by_cases htr : G.trace = 0
  · simp [traceNormalize_def, htr]
  · conv_lhs => rw [traceNormalize_def, trace_traceNormalize_eq_one htr, inv_one, one_smul]

/-- Trace normalization preserves Hermiticity (symmetry). -/
theorem IsHermitian.traceNormalize {G : Matrix ι ι ℝ} (hG : G.IsHermitian) :
    (traceNormalize G).IsHermitian :=
  hG.smul (IsSelfAdjoint.all G.trace⁻¹)

/-- Trace normalization preserves positive semidefiniteness. -/
theorem PosSemidef.traceNormalize {G : Matrix ι ι ℝ} (hG : G.PosSemidef) :
    (traceNormalize G).PosSemidef :=
  hG.smul (inv_nonneg.mpr (Finset.sum_nonneg fun _ _ ↦ hG.diag_nonneg))

/-- On a nonempty finite index type, trace normalization preserves positive definiteness. -/
theorem PosDef.traceNormalize [Nonempty ι] {G : Matrix ι ι ℝ} (hG : G.PosDef) :
    (traceNormalize G).PosDef :=
  hG.smul (inv_pos.mpr (Finset.sum_pos (fun _ _ ↦ hG.diag_pos) Finset.univ_nonempty))

/-- Trace-normalizing a positive semidefinite matrix with nonzero trace yields a density matrix. -/
theorem PosSemidef.isDensityMatrix_traceNormalize {G : Matrix ι ι ℝ} (hG : G.PosSemidef)
    (htr : G.trace ≠ 0) : (PaperLib.Matrix.traceNormalize G).IsDensityMatrix :=
  isDensityMatrix_iff.mpr ⟨PosSemidef.traceNormalize hG, trace_traceNormalize_eq_one htr⟩

/-- Trace-normalizing a nonzero positive semidefinite matrix yields a density matrix. -/
theorem PosSemidef.isDensityMatrix_traceNormalize_of_ne_zero {G : Matrix ι ι ℝ}
    (hG : G.PosSemidef) (hne : G ≠ 0) : (PaperLib.Matrix.traceNormalize G).IsDensityMatrix :=
  PosSemidef.isDensityMatrix_traceNormalize hG
    (by simpa using (hG.re_trace_pos_of_ne_zero hne).ne')

/-- Trace-normalizing an existing density matrix leaves it unchanged. -/
@[simp]
theorem IsDensityMatrix.traceNormalize_eq {A : Matrix ι ι ℝ} (hA : A.IsDensityMatrix) :
    traceNormalize A = A := by
  rw [traceNormalize_def, hA.trace, inv_one, one_smul]

/-- On a nonempty finite index type, the Hadamard product `A ⊙ B` of two positive semidefinite
matrices with strictly positive diagonal entries has strictly positive trace. -/
theorem PosSemidef.trace_hadamard_pos [Nonempty ι] {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hA_diag : ∀ i, 0 < A i i) (hB_diag : ∀ i, 0 < B i i) :
    0 < (A ⊙ B).trace := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hne : A ⊙ B ≠ 0 := fun h0 ↦ by
    have hii := congrFun (congrFun h0 i₀) i₀
    simp only [hadamard_apply, Matrix.zero_apply] at hii
    exact (mul_pos (hA_diag i₀) (hB_diag i₀)).ne' hii
  simpa using (hA.hadamard hB).re_trace_pos_of_ne_zero hne

/-- On a nonempty finite index type, trace-normalizing the Hadamard product `A ⊙ B` of two
positive semidefinite matrices with strictly positive diagonal entries yields a density matrix. -/
theorem PosSemidef.isDensityMatrix_traceNormalize_hadamard [Nonempty ι] {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hA_diag : ∀ i, 0 < A i i) (hB_diag : ∀ i, 0 < B i i) :
    (PaperLib.Matrix.traceNormalize (A ⊙ B)).IsDensityMatrix :=
  PosSemidef.isDensityMatrix_traceNormalize (hA.hadamard hB)
    (PosSemidef.trace_hadamard_pos hA hB hA_diag hB_diag).ne'

/-- On a nonempty finite index type, if `A` is positive definite and `B` is positive semidefinite
with strictly positive diagonal entries, then `traceNormalize (A ⊙ B)` is positive definite. -/
theorem PosDef.posDef_traceNormalize_hadamard [Nonempty ι] {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) (hdiag : ∀ i, 0 < B i i) :
    (PaperLib.Matrix.traceNormalize (A ⊙ B)).PosDef :=
  PosDef.traceNormalize (hA.hadamard_posSemidef hB fun i ↦ by simpa using hdiag i)

end TraceNormalize

/-! ### Section 2: Matrix-Based Rényi $\alpha$-Order Entropy -/

section RenyiEntropy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix-based Rényi entropy $S_\alpha(A) = \frac{1}{1 - \alpha} \log_2 \mathrm{tr}(A^\alpha)$
of order $\alpha \in \mathbb{R}$ for a real matrix `A`, defined via `Matrix.posSemidefRpow α A`. -/
def renyiEntropy (α : ℝ) (A : Matrix ι ι ℝ) : ℝ :=
  (1 - α)⁻¹ * Real.logb 2 (posSemidefRpow α A).trace

/-- Definitional unfolding of `PaperLib.Matrix.renyiEntropy`. -/
theorem renyiEntropy_def (α : ℝ) (A : Matrix ι ι ℝ) :
    renyiEntropy α A = (1 - α)⁻¹ * Real.logb 2 (posSemidefRpow α A).trace := by rfl

/-- The matrix-based Rényi entropy of the zero matrix vanishes for every order `α`. -/
@[simp]
theorem renyiEntropy_zero_matrix (α : ℝ) :
    renyiEntropy α (0 : Matrix ι ι ℝ) = 0 := by
  rw [renyiEntropy_def, posSemidefRpow_zero_matrix, trace_zero, Real.logb_zero, mul_zero]

/-- At parameter `α = 1`, the totalized formula `(1 - α)⁻¹ * logb 2 (tr (A^α))` evaluates to `0`.
-/
@[simp]
theorem renyiEntropy_one_param (A : Matrix ι ι ℝ) :
    renyiEntropy 1 A = 0 := by
  simp [renyiEntropy_def]

/-- For a symmetric (Hermitian) real matrix `A` and `α > 0`, the trace of `posSemidefRpow α A`
equals the sum of the `α`-th powers of its eigenvalues. -/
theorem IsHermitian.trace_posSemidefRpow_eq_sum_eigenvalues {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) {α : ℝ} (hα : 0 < α) :
    (posSemidefRpow α A).trace = ∑ i, hA.eigenvalues i ^ α := by
  rw [posSemidefRpow_def, hA.trace_cfc]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : hA.eigenvalues i = 0
  · simp [hi, Real.zero_rpow hα.ne']
  · simp [hi]

/-- Eigenvalue formula for the matrix-based Rényi entropy of a positive semidefinite matrix `A` at
order `α > 0`: $S_\alpha(A) = (1 - \alpha)^{-1} \log_2 \sum_i \lambda_i(A)^\alpha$. -/
theorem PosSemidef.renyiEntropy_eq_sum_eigenvalues {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {α : ℝ} (hα : 0 < α) :
    renyiEntropy α A = (1 - α)⁻¹ * Real.logb 2 (∑ i, hA.isHermitian.eigenvalues i ^ α) := by
  rw [renyiEntropy_def, IsHermitian.trace_posSemidefRpow_eq_sum_eigenvalues hA.isHermitian hα]

/-- Collision-entropy formula ($\alpha = 2$) for a positive semidefinite matrix `A`:
$S_2(A) = -\log_2 \mathrm{tr}(A^2)$. -/
theorem PosSemidef.renyiEntropy_two_eq {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    renyiEntropy 2 A = -Real.logb 2 (A ^ 2).trace := by
  have hpow : posSemidefRpow 2 A = A ^ 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, ← posSemidefRpow_mul_posSemidefRpow hA 1 1,
      posSemidefRpow_one hA.isHermitian, sq]
  rw [renyiEntropy_def, hpow]
  norm_num

/-- Collision-entropy ($\alpha = 2$) formula for the trace-normalized Gram matrix `traceNormalize G`
when `G` is positive semidefinite with `G.trace = Fintype.card ι`:
$S_2(\mathrm{traceNormalize}(G)) = -\log_2\bigl(|\iota|^{-2} \mathrm{tr}(G^\top G)\bigr)$. -/
theorem PosSemidef.renyiEntropy_two_traceNormalize_eq {G : Matrix ι ι ℝ}
    (hG : G.PosSemidef) (htr : G.trace = (Fintype.card ι : ℝ)) :
    renyiEntropy 2 (PaperLib.Matrix.traceNormalize G) =
      -Real.logb 2 ((Fintype.card ι : ℝ)⁻¹ ^ 2 * (Gᵀ * G).trace) := by
  rw [PosSemidef.renyiEntropy_two_eq (PosSemidef.traceNormalize hG), traceNormalize_def, htr, sq,
    smul_mul_smul_comm, ← sq, trace_smul, smul_eq_mul]
  nth_rw 1 [← hG.isHermitian.isSymm.eq]

/-- Matrix-based Rényi entropy is invariant under orthogonal (unitary) conjugation
`A ↦ U * A * star U`. -/
theorem renyiEntropy_conj_unitary {U : Matrix ι ι ℝ} (hU : U ∈ unitary (Matrix ι ι ℝ))
    (α : ℝ) (A : Matrix ι ι ℝ) :
    renyiEntropy α (U * A * star U) = renyiEntropy α A := by
  have hW : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU
  have hf0 : (if (0 : ℝ) = 0 then (0 : ℝ) else (0 : ℝ) ^ α) = 0 := by simp
  rw [renyiEntropy_def, renyiEntropy_def, star_eq_conjTranspose, posSemidefRpow_def,
    posSemidefRpow_def, cfc_conj_of_conjTranspose_mul_self hW hf0 A,
    trace_conj_of_conjTranspose_mul_self hW]

/-- The extended-nonnegative eigenvalues of a density matrix sum to `1`. -/
theorem IsDensityMatrix.sum_ofReal_eigenvalues_eq_one {A : Matrix ι ι ℝ} (hA : A.IsDensityMatrix) :
    ∑ i : ι, ENNReal.ofReal (hA.isHermitian.eigenvalues i) = 1 := by
  have htr : ∑ i : ι, hA.isHermitian.eigenvalues i = 1 := by
    simpa using hA.isHermitian.trace_eq_sum_eigenvalues.symm.trans hA.trace
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hA.posSemidef.eigenvalues_nonneg i,
    htr, ENNReal.ofReal_one]

private lemma IsDensityMatrix.one_sub_inv_mul_log_sum_eigenvalues_rpow_nonneg
    {A : Matrix ι ι ℝ} (hA : A.IsDensityMatrix) {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    0 ≤ (1 - α)⁻¹ * Real.log (∑ i, hA.isHermitian.eigenvalues i ^ α) := by
  let lam := hA.isHermitian.eigenvalues
  have hnn : ∀ i, 0 ≤ lam i := hA.posSemidef.eigenvalues_nonneg
  have hsum1 : ∑ i, lam i = 1 := by
    simpa using hA.isHermitian.trace_eq_sum_eigenvalues.symm.trans hA.trace
  have hle1 : ∀ i, lam i ≤ 1 := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)).trans_eq hsum1
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum1 ▸ one_ne_zero)
  have hi₀_pos : 0 < lam i₀ := lt_of_le_of_ne (hnn i₀) (Ne.symm hi₀)
  have hsum_pos : 0 < ∑ i, lam i ^ α :=
    (Real.rpow_pos_of_pos hi₀_pos α).trans_le
      (Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (hnn j) α) (Finset.mem_univ i₀))
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · have hge1 : 1 ≤ ∑ i, lam i ^ α := by
      rw [← hsum1]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rcases (hnn i).eq_or_lt with h0 | hpos
      · simp [← h0, Real.zero_rpow hα.ne']
      · exact (Real.rpow_one (lam i)).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_ge hpos (hle1 i) hlt.le)
    exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hlt.le)) (Real.log_nonneg hge1)
  · have hle_one : ∑ i, lam i ^ α ≤ 1 := by
      rw [← hsum1]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rcases (hnn i).eq_or_lt with h0 | hpos
      · simp [← h0, Real.zero_rpow hα.ne']
      · exact (Real.rpow_le_rpow_of_exponent_ge hpos (hle1 i) hgt.le).trans_eq
          (Real.rpow_one (lam i))
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (sub_nonpos.mpr hgt.le))
      (Real.log_nonpos hsum_pos.le hle_one)

/-- For any density matrix `A`, `PaperLib.Matrix.renyiEntropy α A` at order `α > 0` (`α ≠ 1`)
equals `InformationTheory.pmfRenyiEntropy` of its eigenvalue probability mass function divided by
`Real.log 2`. -/
theorem IsDensityMatrix.renyiEntropy_eq_pmfRenyiEntropy_div_log_two {A : Matrix ι ι ℝ}
    (hA : A.IsDensityMatrix) {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    renyiEntropy α A =
      (pmfRenyiEntropy (ENNReal.ofReal α)
        (PMF.ofFintype (fun i ↦ ENNReal.ofReal (hA.isHermitian.eigenvalues i))
          (IsDensityMatrix.sum_ofReal_eigenvalues_eq_one hA))).toReal / Real.log 2 := by
  let p : PMF ι := PMF.ofFintype (fun i ↦ ENNReal.ofReal (hA.isHermitian.eigenvalues i))
    (IsDensityMatrix.sum_ofReal_eigenvalues_eq_one hA)
  have h0 : ENNReal.ofReal α ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hα
  have h1 : ENNReal.ofReal α ≠ 1 := fun h ↦
    hα1 (by simpa [ENNReal.toReal_ofReal hα.le] using congrArg ENNReal.toReal h)
  have hp_fintype := pmfRenyiEntropy_fintype h0 h1 ENNReal.ofReal_ne_top p
  have hp_toReal : ∀ i, (p i).toReal = hA.isHermitian.eigenvalues i := fun i ↦ by
    simp [p, ENNReal.toReal_ofReal (hA.posSemidef.eigenvalues_nonneg i)]
  simp_rw [ENNReal.toReal_ofReal hα.le, hp_toReal] at hp_fintype
  rw [hp_fintype,
    ENNReal.toReal_ofReal (IsDensityMatrix.one_sub_inv_mul_log_sum_eigenvalues_rpow_nonneg
      hA hα hα1),
    PosSemidef.renyiEntropy_eq_sum_eigenvalues hA.posSemidef hα, ← Real.log_div_log]
  ring

/-- The matrix-based Rényi entropy of any density matrix is nonnegative for all orders `α > 0`
with `α ≠ 1`. -/
theorem IsDensityMatrix.renyiEntropy_nonneg {A : Matrix ι ι ℝ} (hA : A.IsDensityMatrix)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) : 0 ≤ renyiEntropy α A := by
  rw [IsDensityMatrix.renyiEntropy_eq_pmfRenyiEntropy_div_log_two hA hα hα1]
  exact div_nonneg ENNReal.toReal_nonneg (Real.log_pos one_lt_two).le

/-- The matrix-based Rényi entropy of any density matrix on `ι` is bounded above by
`Real.logb 2 (Fintype.card ι)` for all orders `α > 0` with `α ≠ 1`. -/
theorem IsDensityMatrix.renyiEntropy_le_logb_card {A : Matrix ι ι ℝ} (hA : A.IsDensityMatrix)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    renyiEntropy α A ≤ Real.logb 2 (Fintype.card ι) := by
  have : Nonempty ι := hA.nonempty
  let p : PMF ι := PMF.ofFintype (fun i ↦ ENNReal.ofReal (hA.isHermitian.eigenvalues i))
    (IsDensityMatrix.sum_ofReal_eigenvalues_eq_one hA)
  have hle : pmfRenyiEntropy (ENNReal.ofReal α) p ≤ ENNReal.ofReal (Real.log (Fintype.card ι)) :=
    pmfRenyiEntropy_le_log_card (ENNReal.ofReal α) p
  have hlog_nn : 0 ≤ Real.log (Fintype.card ι) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  rw [IsDensityMatrix.renyiEntropy_eq_pmfRenyiEntropy_div_log_two hA hα hα1, ← Real.log_div_log]
  exact div_le_div_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal hlog_nn hle)
    (Real.log_pos one_lt_two).le

private lemma IsHermitian.eigenvectorBasis_coe_ne_zero {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (i : ι) : (hA.eigenvectorBasis i : ι → ℝ) ≠ 0 := fun h0 ↦ by
  have hnorm := hA.eigenvectorBasis.orthonormal.1 i
  have hv0 : hA.eigenvectorBasis i = 0 := PiLp.ext fun j ↦ congrFun h0 j
  rw [hv0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- On a nonempty finite index type `ι`, the maximally mixed density matrix
`(Fintype.card ι : ℝ)⁻¹ • 1` achieves the maximal Rényi entropy `Real.logb 2 (Fintype.card ι)`
for every order `α > 0` with `α ≠ 1`. -/
@[simp]
theorem renyiEntropy_inv_card_smul_one [Nonempty ι] {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    renyiEntropy α ((Fintype.card ι : ℝ)⁻¹ • (1 : Matrix ι ι ℝ)) =
      Real.logb 2 (Fintype.card ι) := by
  let A : Matrix ι ι ℝ := (Fintype.card ι : ℝ)⁻¹ • (1 : Matrix ι ι ℝ)
  have hA : A.IsDensityMatrix := isDensityMatrix_inv_card_smul_one
  have heig : ∀ i : ι, hA.isHermitian.eigenvalues i = (Fintype.card ι : ℝ)⁻¹ := fun i ↦ by
    have hmul : A *ᵥ (hA.isHermitian.eigenvectorBasis i : ι → ℝ) =
        (Fintype.card ι : ℝ)⁻¹ • (hA.isHermitian.eigenvectorBasis i : ι → ℝ) := by
      simp [A, smul_mulVec]
    rw [hA.isHermitian.mulVec_eigenvectorBasis i] at hmul
    exact smul_left_injective ℝ (IsHermitian.eigenvectorBasis_coe_ne_zero hA.isHermitian i) hmul
  let p : PMF ι := PMF.ofFintype (fun i ↦ ENNReal.ofReal (hA.isHermitian.eigenvalues i))
    (IsDensityMatrix.sum_ofReal_eigenvalues_eq_one hA)
  let u : PMF ι := PMF.ofFintype (Function.const ι (Fintype.card ι : ℝ≥0∞)⁻¹)
    (by dsimp only [Function.const]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)])
  have hpu : p = u := by
    ext i
    simp [p, u, heig i, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos)]
  rw [IsDensityMatrix.renyiEntropy_eq_pmfRenyiEntropy_div_log_two hA hα hα1]
  change (pmfRenyiEntropy (ENNReal.ofReal α) p).toReal / Real.log 2 = _
  rw [hpu, pmfRenyiEntropy_uniform_ofFintype (ENNReal.ofReal α),
    ENNReal.toReal_ofReal (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)),
    Real.log_div_log]

/-- On a nonempty finite index type `ι`, the pure constant-vector rank-one density matrix
`(Fintype.card ι : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ 1)` has zero matrix-based Rényi entropy for
every order `α > 0` with `α ≠ 1`. -/
theorem renyiEntropy_const_rankOne_eq_zero [Nonempty ι] {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    renyiEntropy α ((Fintype.card ι : ℝ)⁻¹ • Matrix.of (fun _ _ : ι ↦ (1 : ℝ))) = 0 := by
  have heq : ((Fintype.card ι : ℝ)⁻¹ • Matrix.of (fun _ _ : ι ↦ (1 : ℝ))) = constProj ι := by
    simp [constProj_def, one_div]
  rw [heq]
  have hP_psd : (constProj ι).PosSemidef := by
    have hmul : (constProj ι)ᴴ * constProj ι = constProj ι := by
      rw [conjTranspose_eq_transpose_of_trivial, isSymm_constProj.eq, constProj_mul_constProj]
    exact hmul ▸ posSemidef_conjTranspose_mul_self (constProj ι)
  have hP_tr : (constProj ι).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, constProj_apply, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, one_div]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hP_dm : (constProj ι).IsDensityMatrix := isDensityMatrix_iff.mpr ⟨hP_psd, hP_tr⟩
  let lam := hP_dm.isHermitian.eigenvalues
  have h01 : ∀ i : ι, lam i = 0 ∨ lam i = 1 := fun i ↦ by
    let v : ι → ℝ := hP_dm.isHermitian.eigenvectorBasis i
    have hv_ne : v ≠ 0 := IsHermitian.eigenvectorBasis_coe_ne_zero hP_dm.isHermitian i
    have hmul1 : constProj ι *ᵥ v = lam i • v := hP_dm.isHermitian.mulVec_eigenvectorBasis i
    have hmul2 : constProj ι *ᵥ (constProj ι *ᵥ v) = (lam i * lam i) • v := by
      rw [hmul1, mulVec_smul, hmul1, smul_smul]
    rw [mulVec_mulVec, constProj_mul_constProj, hmul1] at hmul2
    have hsq : lam i * lam i = lam i := (smul_left_injective ℝ hv_ne hmul2).symm
    have hfac : lam i * (lam i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hsum1 : ∑ i : ι, lam i = 1 := by
    simpa using hP_dm.isHermitian.trace_eq_sum_eigenvalues.symm.trans hP_tr
  obtain ⟨i₀, -, hi₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum1 ▸ one_ne_zero)
  have hi₀ : lam i₀ = 1 := (h01 i₀).resolve_left hi₀_ne
  have hij : ∀ j : ι, j ≠ i₀ → lam j = 0 := fun j hj ↦ by
    have hle : lam i₀ + lam j ≤ ∑ i : ι, lam i := by
      rw [← Finset.add_sum_erase Finset.univ lam (Finset.mem_univ i₀)]
      exact add_le_add le_rfl (Finset.single_le_sum (fun k _ ↦ hP_psd.eigenvalues_nonneg k)
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))
    have hnonpos : lam j ≤ 0 := by linarith
    exact le_antisymm hnonpos (hP_psd.eigenvalues_nonneg j)
  have hpmf : PMF.ofFintype (fun i ↦ ENNReal.ofReal (lam i))
      (IsDensityMatrix.sum_ofReal_eigenvalues_eq_one hP_dm) = PMF.pure i₀ := by
    ext j
    by_cases hj : j = i₀ <;> simp [hj, hi₀, hij]
  rw [IsDensityMatrix.renyiEntropy_eq_pmfRenyiEntropy_div_log_two hP_dm hα hα1]
  change (pmfRenyiEntropy (ENNReal.ofReal α)
    (PMF.ofFintype (fun i ↦ ENNReal.ofReal (lam i))
      (IsDensityMatrix.sum_ofReal_eigenvalues_eq_one hP_dm))).toReal / Real.log 2 = 0
  rw [hpmf, pmfRenyiEntropy_pure, ENNReal.toReal_zero, zero_div]

end RenyiEntropy

/-! ### Section 3: Hadamard Joint Entropy and Matrix-Based Mutual Information -/

section JointAndMutualInfo

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix-based Rényi joint entropy
$S_\alpha(A, B) = S_\alpha(\mathrm{traceNormalize}(A \odot B))$ of order $\alpha \in \mathbb{R}$
for real matrices `A` and `B`. -/
def renyiJointEntropy (α : ℝ) (A B : Matrix ι ι ℝ) : ℝ :=
  renyiEntropy α (traceNormalize (A ⊙ B))

/-- Definitional unfolding of `PaperLib.Matrix.renyiJointEntropy`. -/
theorem renyiJointEntropy_def (α : ℝ) (A B : Matrix ι ι ℝ) :
    renyiJointEntropy α A B = renyiEntropy α (traceNormalize (A ⊙ B)) := by rfl

/-- Matrix-based Rényi joint entropy is symmetric in its two matrix arguments:
`renyiJointEntropy α A B = renyiJointEntropy α B A`. -/
theorem renyiJointEntropy_comm (α : ℝ) (A B : Matrix ι ι ℝ) :
    renyiJointEntropy α A B = renyiJointEntropy α B A := by
  rw [renyiJointEntropy_def, renyiJointEntropy_def, hadamard_comm]

/-- The matrix-based Rényi joint entropy of any two positive semidefinite matrices `A` and `B`
is nonnegative for all orders `α > 0` with `α ≠ 1`. -/
theorem PosSemidef.renyiJointEntropy_nonneg {A B : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    0 ≤ renyiJointEntropy α A B := by
  rw [renyiJointEntropy_def]
  by_cases h0 : A ⊙ B = 0
  · simp [h0]
  · exact IsDensityMatrix.renyiEntropy_nonneg
      (PosSemidef.isDensityMatrix_traceNormalize_of_ne_zero (hA.hadamard hB) h0) hα hα1

/-- The matrix-based Rényi joint entropy of any two positive semidefinite matrices `A` and `B` on
`ι` is bounded above by `Real.logb 2 (Fintype.card ι)` for all orders `α > 0` with `α ≠ 1`. -/
theorem PosSemidef.renyiJointEntropy_le_logb_card {A B : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    renyiJointEntropy α A B ≤ Real.logb 2 (Fintype.card ι) := by
  rw [renyiJointEntropy_def]
  by_cases h0 : A ⊙ B = 0
  · rw [h0, traceNormalize_zero, renyiEntropy_zero_matrix]
    rcases isEmpty_or_nonempty ι with hemp | _
    · simp
    · exact Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr Fintype.card_pos)
  · exact IsDensityMatrix.renyiEntropy_le_logb_card
      (PosSemidef.isDensityMatrix_traceNormalize_of_ne_zero (hA.hadamard hB) h0) hα hα1

/-- Matrix-based Rényi mutual information
$I_\alpha(A; B) = S_\alpha(A) + S_\alpha(B) - S_\alpha(A, B)$ of order $\alpha \in \mathbb{R}$
for real matrices `A` and `B`. -/
def renyiMutualInfo (α : ℝ) (A B : Matrix ι ι ℝ) : ℝ :=
  renyiEntropy α A + renyiEntropy α B - renyiJointEntropy α A B

/-- Definitional unfolding of `PaperLib.Matrix.renyiMutualInfo`. -/
theorem renyiMutualInfo_def (α : ℝ) (A B : Matrix ι ι ℝ) :
    renyiMutualInfo α A B = renyiEntropy α A + renyiEntropy α B - renyiJointEntropy α A B := by rfl

/-- Matrix-based Rényi mutual information is symmetric in its two matrix arguments:
`renyiMutualInfo α A B = renyiMutualInfo α B A`. -/
theorem renyiMutualInfo_comm (α : ℝ) (A B : Matrix ι ι ℝ) :
    renyiMutualInfo α A B = renyiMutualInfo α B A := by
  rw [renyiMutualInfo_def, renyiMutualInfo_def, add_comm (renyiEntropy α A), renyiJointEntropy_comm]

/-- Pairing any density matrix `A` with the pure constant-vector rank-one density matrix
`(Fintype.card ι : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ 1)` yields zero matrix-based Rényi mutual
information for every order `α > 0` with `α ≠ 1`. -/
theorem IsDensityMatrix.renyiMutualInfo_const_rankOne_right {A : Matrix ι ι ℝ}
    (hA : A.IsDensityMatrix) {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    renyiMutualInfo α A ((Fintype.card ι : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ))) = 0 := by
  have : Nonempty ι := hA.nonempty
  let B : Matrix ι ι ℝ := (Fintype.card ι : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ))
  have hB_ent : renyiEntropy α B = 0 := renyiEntropy_const_rankOne_eq_zero hα hα1
  have hAB : A ⊙ B = (Fintype.card ι : ℝ)⁻¹ • A := by
    ext i j
    simp [B, mul_comm]
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hnorm : traceNormalize (A ⊙ B) = A := by
    rw [hAB, traceNormalize_smul_of_pos hcard_pos, IsDensityMatrix.traceNormalize_eq hA]
  rw [renyiMutualInfo_def, renyiJointEntropy_def, hnorm, hB_ent, add_zero, sub_self]

end JointAndMutualInfo

/-! ### Section 4: Concrete `Fin 2` Nontrivial Witness and Sharpness Checks -/

section Witnesses

private theorem exists_posDef_densityMatrix_renyi_witness :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.PosDef ∧ A.IsDensityMatrix ∧ A 0 1 ≠ 0 ∧
      renyiEntropy 2 A = Real.logb 2 (8 / 5) ∧
      0 < renyiEntropy 2 A ∧ renyiEntropy 2 A < Real.logb 2 (Fintype.card (Fin 2)) ∧
      renyiJointEntropy 2 A A = Real.logb 2 (32 / 17) ∧
      renyiMutualInfo 2 A A = Real.logb 2 (34 / 25) ∧ 0 < renyiMutualInfo 2 A A ∧
      renyiEntropy 1 A = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 / 2 else 1 / 4
  have hA_herm : A.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hA_pd : A.PosDef := by
    refine posDef_iff_dotProduct_mulVec.mpr ⟨hA_herm, fun x hx ↦ ?_⟩
    rw [star_trivial]
    have hquad : x ⬝ᵥ (A *ᵥ x) = (x 0 + x 1) ^ 2 / 4 + (x 0 ^ 2 + x 1 ^ 2) / 4 := by
      simp [A, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [hquad]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    fin_cases i₀
    · have hsq : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hi₀
      positivity
    · have hsq : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hi₀
      positivity
  have hA_tr : A.trace = 1 := by
    simp [A, Matrix.trace]
  have hA_dm : A.IsDensityMatrix := isDensityMatrix_iff.mpr ⟨hA_pd.posSemidef, hA_tr⟩
  have hA01 : A 0 1 ≠ 0 := by norm_num [A]
  have hS2A : renyiEntropy 2 A = Real.logb 2 (8 / 5) := by
    rw [PosSemidef.renyiEntropy_two_eq hA_pd.posSemidef]
    have htr2 : (A ^ 2).trace = 5 / 8 := by
      rw [sq]
      simp [A, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    rw [htr2, ← Real.logb_inv]
    norm_num
  have hS2A_pos : 0 < renyiEntropy 2 A := by
    rw [hS2A]
    exact Real.logb_pos one_lt_two (by norm_num)
  have hS2A_lt : renyiEntropy 2 A < Real.logb 2 (Fintype.card (Fin 2)) := by
    rw [hS2A, Fintype.card_fin]
    exact Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
  have hSAA : renyiJointEntropy 2 A A = Real.logb 2 (32 / 17) := by
    rw [renyiJointEntropy_def,
      PosSemidef.renyiEntropy_two_eq
        (PosSemidef.traceNormalize (hA_pd.posSemidef.hadamard hA_pd.posSemidef))]
    have htrAA : (traceNormalize (A ⊙ A) ^ 2).trace = 17 / 32 := by
      have htr1 : (A ⊙ A).trace = 1 / 2 := by
        simp [A, Matrix.trace]
      rw [sq, traceNormalize_def, htr1, smul_mul_smul_comm, trace_smul, smul_eq_mul]
      have hsq : ((A ⊙ A) * (A ⊙ A)).trace = 17 / 128 := by
        simp [A, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
        norm_num
      rw [hsq]
      norm_num
    rw [htrAA, ← Real.logb_inv]
    norm_num
  have hIAA : renyiMutualInfo 2 A A = Real.logb 2 (34 / 25) := by
    rw [renyiMutualInfo_def, hS2A, hSAA, ← Real.logb_mul (by norm_num) (by norm_num),
      ← Real.logb_div (by norm_num) (by norm_num)]
    norm_num
  have hIAA_pos : 0 < renyiMutualInfo 2 A A := by
    rw [hIAA]
    exact Real.logb_pos one_lt_two (by norm_num)
  exact ⟨A, hA_pd, hA_dm, hA01, hS2A, hS2A_pos, hS2A_lt, hSAA, hIAA, hIAA_pos,
    renyiEntropy_one_param A⟩

private theorem exists_noncommuting_posDef_renyi_pair_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      A.PosDef ∧ B.PosDef ∧ A.IsDensityMatrix ∧ B.IsDensityMatrix ∧ A * B ≠ B * A ∧
      (traceNormalize (A ⊙ B)).PosDef ∧
      renyiEntropy 2 A = Real.logb 2 (8 / 5) ∧
      renyiEntropy 2 B = Real.logb 2 (18 / 11) ∧
      renyiJointEntropy 2 A B = Real.logb 2 (72 / 41) ∧
      renyiMutualInfo 2 A B = Real.logb 2 (82 / 55) ∧ 0 < renyiMutualInfo 2 A B := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 / 2 else 1 / 4
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 2 / 3 else 1 / 6) else (if j = 0 then 1 / 6 else 1 / 3)
  have hA_herm : A.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hB_herm : B.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  have hA_pd : A.PosDef := by
    refine posDef_iff_dotProduct_mulVec.mpr ⟨hA_herm, fun x hx ↦ ?_⟩
    rw [star_trivial]
    have hquad : x ⬝ᵥ (A *ᵥ x) = (x 0 + x 1) ^ 2 / 4 + (x 0 ^ 2 + x 1 ^ 2) / 4 := by
      simp [A, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [hquad]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    fin_cases i₀
    · have hsq : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hi₀
      positivity
    · have hsq : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hi₀
      positivity
  have hB_pd : B.PosDef := by
    refine posDef_iff_dotProduct_mulVec.mpr ⟨hB_herm, fun x hx ↦ ?_⟩
    rw [star_trivial]
    have hquad : x ⬝ᵥ (B *ᵥ x) = (x 0 + x 1) ^ 2 / 6 + x 0 ^ 2 / 2 + x 1 ^ 2 / 6 := by
      simp [B, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [hquad]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    fin_cases i₀
    · have hsq : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hi₀
      positivity
    · have hsq : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hi₀
      positivity
  have hA_dm : A.IsDensityMatrix :=
    isDensityMatrix_iff.mpr ⟨hA_pd.posSemidef, by simp [A, Matrix.trace]⟩
  have hB_dm : B.IsDensityMatrix :=
    isDensityMatrix_iff.mpr ⟨hB_pd.posSemidef, by simp [B, Matrix.trace]; norm_num⟩
  have hnc : A * B ≠ B * A := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  have hAB_pd : (traceNormalize (A ⊙ B)).PosDef :=
    PosDef.posDef_traceNormalize_hadamard hA_pd hB_pd.posSemidef fun i ↦ hB_pd.diag_pos
  have hS2A : renyiEntropy 2 A = Real.logb 2 (8 / 5) := by
    rw [PosSemidef.renyiEntropy_two_eq hA_pd.posSemidef]
    have htr2 : (A ^ 2).trace = 5 / 8 := by
      rw [sq]
      simp [A, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    rw [htr2, ← Real.logb_inv]
    norm_num
  have hS2B : renyiEntropy 2 B = Real.logb 2 (18 / 11) := by
    rw [PosSemidef.renyiEntropy_two_eq hB_pd.posSemidef]
    have htr2 : (B ^ 2).trace = 11 / 18 := by
      rw [sq]
      simp [B, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    rw [htr2, ← Real.logb_inv]
    norm_num
  have hSAB : renyiJointEntropy 2 A B = Real.logb 2 (72 / 41) := by
    rw [renyiJointEntropy_def, PosSemidef.renyiEntropy_two_eq hAB_pd.posSemidef]
    have htrAB : (traceNormalize (A ⊙ B) ^ 2).trace = 41 / 72 := by
      have htr1 : (A ⊙ B).trace = 1 / 2 := by
        simp [A, B, Matrix.trace]
        norm_num
      rw [sq, traceNormalize_def, htr1, smul_mul_smul_comm, trace_smul, smul_eq_mul]
      have hsq : ((A ⊙ B) * (A ⊙ B)).trace = 41 / 288 := by
        simp [A, B, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
        norm_num
      rw [hsq]
      norm_num
    rw [htrAB, ← Real.logb_inv]
    norm_num
  have hIAB : renyiMutualInfo 2 A B = Real.logb 2 (82 / 55) := by
    rw [renyiMutualInfo_def, hS2A, hS2B, hSAB, ← Real.logb_mul (by norm_num) (by norm_num),
      ← Real.logb_div (by norm_num) (by norm_num)]
    norm_num
  have hIAB_pos : 0 < renyiMutualInfo 2 A B := by
    rw [hIAB]
    exact Real.logb_pos one_lt_two (by norm_num)
  exact ⟨A, B, hA_pd, hB_pd, hA_dm, hB_dm, hnc, hAB_pd, hS2A, hS2B, hSAB, hIAB, hIAB_pos⟩

private theorem exists_hadamard_zero_trace_and_zero_matrix_sharpness :
    (0 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
      ¬(0 : Matrix (Fin 2) (Fin 2) ℝ).IsDensityMatrix ∧
      (∀ α : ℝ, renyiEntropy α (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0) ∧
      ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
        A.IsDensityMatrix ∧ B.IsDensityMatrix ∧ A ⊙ B = 0 ∧ (A ⊙ B).trace = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 1]
  have hA : A.IsDensityMatrix := by
    refine isDensityMatrix_iff.mpr ⟨PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    simp [A]
  have hB : B.IsDensityMatrix := by
    refine isDensityMatrix_iff.mpr ⟨PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    simp [B]
  have hAB : A ⊙ B = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B]
  refine ⟨PosSemidef.zero, fun h0 ↦ ?_, renyiEntropy_zero_matrix, A, B, hA, hB, hAB, by simp [hAB]⟩
  have htr := h0.trace
  simp at htr

end Witnesses

end PaperLib.Matrix

end
