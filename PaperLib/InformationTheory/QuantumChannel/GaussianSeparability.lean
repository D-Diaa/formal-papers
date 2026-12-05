module

public import PaperLib.Analysis.Matrix.SymplecticEigenvalues
public import PaperLib.InformationTheory.QuantumChannel.GaussianState

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Partial Transposition, Separability, and Simon's Criterion for Bosonic Gaussian States

This module develops partial transposition, Gaussian separability, and the Simon–Werner–Wolf
separability criterion for finite-mode continuous-variable bosonic Gaussian quantum states:

1. **Multi-mode partial transposition and Gaussian separability**:
   `QuantumInformation.bipartiteTimeRev` ($I_{2N_A} \oplus \Sigma_{N_B}$),
   `QuantumInformation.sympFormPT` ($\Omega_A \oplus (-\Omega_B)$),
   `QuantumInformation.GaussianState.partialTransposeCov`,
   the positive-partial-transpose predicate `QuantumInformation.GaussianState.IsPPT`, and
   `QuantumInformation.GaussianState.IsGaussianSeparable` ($\Gamma \ge \Gamma_A \oplus \Gamma_B$).
   We prove `QuantumInformation.GaussianState.IsGaussianSeparable.isPPT` for all finite mode
   pairs, symmetry under `GaussianState.swap`, and violation of PPT (and hence separability) by
   every nonzero-squeezing `GaussianState.twoModeSqueezed` state.
2. **Williamson spectral uncertainty criterion and Simon's criterion**: for any positive definite
   matrix $P$, $P + i J_n \ge 0$ if and only if every symplectic eigenvalue satisfies
   $\nu_i(P) \ge 1$. For two-mode Gaussian states (`Fin 1 ⊕ Fin 1`), we define the block
   extractors `covBlockA`, `covBlockB`, `covBlockC`, and invariants `simonInvariant` and
   `simonHalfInvariant`, and prove Simon's criterion
   `QuantumInformation.GaussianState.isPPT_fin_one_iff_simon` and its half-covariance form
   `QuantumInformation.GaussianState.isPPT_fin_one_iff_simonHalf`.
3. **Simon–Werner–Wolf sufficiency**: every two-mode PPT Gaussian state is Gaussian separable
   (`QuantumInformation.GaussianState.isGaussianSeparable_fin_one_iff_isPPT`), proved via
   $2 \times 2$ symplectic Cholesky symmetrization, elementary $\mathrm{SO}(2)$ singular-value
   diagonalization, and the explicit quadratic-vertex covariance witnesses.

References: Simon (2000), *Phys. Rev. Lett.* 84, 2726–2729; Werner and Wolf (2001),
*Phys. Rev. Lett.* 86, 3658–3661; Serafini (2017), *Quantum Continuous Variables*, CRC Press.
-/

public section

open Matrix Complex
open scoped ComplexConjugate ComplexOrder Matrix

namespace QuantumInformation

/-! ### 1. Partial Transposition and General Bipartite Separability -/

section PartialTransposition

private lemma isSymm_of_posDef {ι : Type*} {A : Matrix ι ι ℝ} (hA : A.PosDef) : A.IsSymm := by
  simpa only [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq

private lemma submatrix_equiv_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (M N : Matrix κ κ ℝ) :
    M.submatrix e e * N.submatrix e e = (M * N).submatrix e e := by
  ext p q; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact e.sum_comp fun k ↦ M (e p) k * N k (e q)

private lemma matrix_map_mul_ofReal {m n o : Type*} [Fintype n]
    (L : Matrix m n ℝ) (M : Matrix n o ℝ) :
    (L * M).map Complex.ofReal = L.map Complex.ofReal * M.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

private lemma posSemidef_ofReal_add_I_smul_cong {ι κ : Type*} [Fintype ι] [Finite κ]
    {A B : Matrix ι ι ℝ} (K : Matrix ι κ ℝ)
    (h : (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal).PosSemidef) :
    ((Kᵀ * A * K).map Complex.ofReal +
      Complex.I • (Kᵀ * B * K).map Complex.ofReal).PosSemidef := by
  have hconj : (K.map Complex.ofReal)ᴴ = Kᵀ.map Complex.ofReal := by ext i j; simp
  have hmul :
      (Kᵀ * A * K).map Complex.ofReal + Complex.I • (Kᵀ * B * K).map Complex.ofReal =
        (K.map Complex.ofReal)ᴴ * (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal) *
          K.map Complex.ofReal := by
    simp only [matrix_map_mul_ofReal, hconj, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [hmul]; exact h.conjTranspose_mul_mul_same (K.map Complex.ofReal)

private lemma posSemidef_ofReal_add_I_smul_submatrix_iff {ι κ : Type*} (e : ι ≃ κ)
    {A B : Matrix κ κ ℝ} :
    ((A.submatrix e e).map Complex.ofReal +
        Complex.I • (B.submatrix e e).map Complex.ofReal).PosSemidef ↔
      (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal).PosSemidef := by
  have hsub :
      (A.submatrix e e).map Complex.ofReal + Complex.I • (B.submatrix e e).map Complex.ofReal =
        (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal).submatrix e e := by
    ext i j; simp
  rw [hsub]
  refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix e⟩
  convert h.submatrix e.symm; ext i j; simp

private lemma posSemidef_ofReal_add_I_smul_neg_skew {ι : Type*} [Finite ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : Bᵀ = -B)
    (h : (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal).PosSemidef) :
    (A.map Complex.ofReal + Complex.I • (-B).map Complex.ofReal).PosSemidef := by
  have : Fintype ι := Fintype.ofFinite ι
  have hBneg : (-B)ᵀ = -(-B) := by rw [Matrix.transpose_neg, hB]
  rw [posSemidef_ofReal_add_I_smul_iff hA hBneg]
  have h0 := (posSemidef_ofReal_add_I_smul_iff hA hB).mp h
  intro w; simpa [Matrix.map_neg, Matrix.neg_mulVec, dotProduct_neg, norm_neg] using h0 w

/-- Bipartite partial time-reversal matrix $I_{2N_A} \oplus \Sigma_{N_B}$ on
`((μ ⊕ ν) × Fin 2)`. -/
def bipartiteTimeRev (μ ν : Type*) [DecidableEq μ] [DecidableEq ν] :
    Matrix ((μ ⊕ ν) × Fin 2) ((μ ⊕ ν) × Fin 2) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then
    Sum.elim (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) p.2 q.2)
      (fun _ ↦ sigmaBlock p.2 q.2) p.1 else 0

theorem bipartiteTimeRev_def (μ ν : Type*) [DecidableEq μ] [DecidableEq ν] :
    bipartiteTimeRev μ ν = Matrix.of fun p q ↦ if p.1 = q.1 then
      Sum.elim (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) p.2 q.2)
        (fun _ ↦ sigmaBlock p.2 q.2) p.1 else 0 := by rfl

@[simp]
theorem bipartiteTimeRev_apply (μ ν : Type*) [DecidableEq μ] [DecidableEq ν]
    (p q : (μ ⊕ ν) × Fin 2) :
    bipartiteTimeRev μ ν p q = if p.1 = q.1 then
      Sum.elim (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) p.2 q.2)
        (fun _ ↦ sigmaBlock p.2 q.2) p.1 else 0 := by rfl

private lemma bipartiteTimeRev_eq_fromBlocks (μ ν : Type*) [DecidableEq μ] [DecidableEq ν] :
    bipartiteTimeRev μ ν =
      (Matrix.fromBlocks (1 : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) 0 0 (timeRev ν)).submatrix
        (bipartitePhaseEquiv μ ν) (bipartitePhaseEquiv μ ν) := by
  ext ⟨i | i, a⟩ ⟨j | j, b⟩ <;> simp [Matrix.one_apply]
  by_cases hij : i = j <;> simp [hij]

@[simp]
theorem bipartiteTimeRev_transpose (μ ν : Type*) [DecidableEq μ] [DecidableEq ν] :
    (bipartiteTimeRev μ ν)ᵀ = bipartiteTimeRev μ ν := by
  ext ⟨i | i, a⟩ ⟨j | j, b⟩
  · by_cases hij : i = j <;> fin_cases a <;> fin_cases b <;> simp [hij, eq_comm]
  · simp
  · simp
  · by_cases hij : i = j <;> fin_cases a <;> fin_cases b <;> simp [hij, eq_comm]

@[simp]
theorem bipartiteTimeRev_mul_self (μ ν : Type*) [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] :
    bipartiteTimeRev μ ν * bipartiteTimeRev μ ν = 1 := by
  rw [bipartiteTimeRev_eq_fromBlocks, submatrix_equiv_mul, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    timeRev_mul_self, Matrix.fromBlocks_one]
  ext p q; simp [Matrix.one_apply]

private lemma isUnit_bipartiteTimeRev (μ ν : Type*) [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] : IsUnit (bipartiteTimeRev μ ν) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr <| isUnit_iff_exists_inv.mpr ⟨(bipartiteTimeRev μ ν).det,
    by rw [← Matrix.det_mul, bipartiteTimeRev_mul_self, Matrix.det_one]⟩

/-- Partially transposed bipartite symplectic form $\Omega_A \oplus (-\Omega_B)$ on
`((μ ⊕ ν) × Fin 2)`. -/
def sympFormPT (μ ν : Type*) [DecidableEq μ] [DecidableEq ν] :
    Matrix ((μ ⊕ ν) × Fin 2) ((μ ⊕ ν) × Fin 2) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then
    Sum.elim (fun _ ↦ omegaBlock p.2 q.2) (fun _ ↦ -omegaBlock p.2 q.2) p.1 else 0

theorem sympFormPT_def (μ ν : Type*) [DecidableEq μ] [DecidableEq ν] :
    sympFormPT μ ν = Matrix.of fun p q ↦ if p.1 = q.1 then
      Sum.elim (fun _ ↦ omegaBlock p.2 q.2) (fun _ ↦ -omegaBlock p.2 q.2) p.1 else 0 := by rfl

@[simp]
theorem sympFormPT_apply (μ ν : Type*) [DecidableEq μ] [DecidableEq ν]
    (p q : (μ ⊕ ν) × Fin 2) :
    sympFormPT μ ν p q = if p.1 = q.1 then
      Sum.elim (fun _ ↦ omegaBlock p.2 q.2) (fun _ ↦ -omegaBlock p.2 q.2) p.1 else 0 := by rfl

private lemma sympFormPT_eq_fromBlocks (μ ν : Type*) [DecidableEq μ] [DecidableEq ν] :
    sympFormPT μ ν = (Matrix.fromBlocks (sympForm μ) 0 0 (-sympForm ν)).submatrix
      (bipartitePhaseEquiv μ ν) (bipartitePhaseEquiv μ ν) := by
  ext ⟨i | i, a⟩ ⟨j | j, b⟩ <;> simp
  by_cases hij : i = j <;> simp [hij]

private lemma sympForm_sum_eq_fromBlocks (μ ν : Type*) [DecidableEq μ] [DecidableEq ν] :
    sympForm (μ ⊕ ν) = (Matrix.fromBlocks (sympForm μ) 0 0 (sympForm ν)).submatrix
      (bipartitePhaseEquiv μ ν) (bipartitePhaseEquiv μ ν) := by
  ext ⟨i | i, a⟩ ⟨j | j, b⟩ <;> simp

/-- Conjugating `sympForm (μ ⊕ ν)` by `bipartiteTimeRev μ ν` yields `sympFormPT μ ν`. -/
theorem sympFormPT_eq_mul (μ ν : Type*) [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] :
    sympFormPT μ ν = bipartiteTimeRev μ ν * sympForm (μ ⊕ ν) * bipartiteTimeRev μ ν := by
  rw [sympFormPT_eq_fromBlocks, bipartiteTimeRev_eq_fromBlocks, sympForm_sum_eq_fromBlocks,
    submatrix_equiv_mul, submatrix_equiv_mul, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    timeRev_mul_sympForm_mul_timeRev]

@[simp]
theorem sympFormPT_transpose (μ ν : Type*) [DecidableEq μ] [DecidableEq ν] :
    (sympFormPT μ ν)ᵀ = -sympFormPT μ ν := by
  ext ⟨i | i, a⟩ ⟨j | j, b⟩
  · by_cases h : i = j
    · subst h; fin_cases a <;> fin_cases b <;> simp
    · simp [h, Ne.symm h]
  · simp
  · simp
  · by_cases h : i = j
    · subst h; fin_cases a <;> fin_cases b <;> simp
    · simp [h, Ne.symm h]

@[simp]
theorem sympFormPT_mul_self (μ ν : Type*) [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] :
    sympFormPT μ ν * sympFormPT μ ν = -1 := by
  rw [sympFormPT_eq_fromBlocks, submatrix_equiv_mul, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_mul_neg, sympForm_mul_self]
  ext ⟨i | i, a⟩ ⟨j | j, b⟩ <;> simp [Matrix.one_apply, Prod.mk.injEq, eq_comm]

/-- Partial transposition of the covariance matrix of a bipartite Gaussian state on `μ ⊕ ν`,
acting as time reversal on the second subsystem `ν`:
$\tilde{\Gamma} = (I_{2N_A} \oplus \Sigma_{N_B}) \Gamma (I_{2N_A} \oplus \Sigma_{N_B})$. -/
def GaussianState.partialTransposeCov {μ ν : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] (ρ : GaussianState (μ ⊕ ν)) :
    Matrix ((μ ⊕ ν) × Fin 2) ((μ ⊕ ν) × Fin 2) ℝ :=
  bipartiteTimeRev μ ν * ρ.cov * bipartiteTimeRev μ ν

theorem GaussianState.partialTransposeCov_def {μ ν : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] (ρ : GaussianState (μ ⊕ ν)) :
    ρ.partialTransposeCov = bipartiteTimeRev μ ν * ρ.cov * bipartiteTimeRev μ ν := by rfl

private lemma bipartiteTimeRev_eq_diagonal (μ ν : Type*) [DecidableEq μ] [DecidableEq ν] :
    bipartiteTimeRev μ ν = Matrix.diagonal fun p : (μ ⊕ ν) × Fin 2 ↦
      Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ if p.2 = 0 then 1 else -1) p.1 := by
  ext ⟨i | i, a⟩ ⟨j | j, b⟩ <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.diagonal_apply, Prod.mk.injEq, and_comm]

@[simp]
theorem GaussianState.partialTransposeCov_apply {μ ν : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] (ρ : GaussianState (μ ⊕ ν)) (p q : (μ ⊕ ν) × Fin 2) :
    ρ.partialTransposeCov p q =
      Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ if p.2 = 0 then 1 else -1) p.1 * ρ.cov p q *
        Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ if q.2 = 0 then 1 else -1) q.1 := by
  rw [GaussianState.partialTransposeCov_def, bipartiteTimeRev_eq_diagonal]
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_assoc]

/-- The partially transposed covariance matrix of any bipartite Gaussian state is symmetric. -/
theorem GaussianState.partialTransposeCov_isSymm {μ ν : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] (ρ : GaussianState (μ ⊕ ν)) :
    ρ.partialTransposeCov.IsSymm := by
  rw [GaussianState.partialTransposeCov_def, Matrix.IsSymm, Matrix.transpose_mul,
    Matrix.transpose_mul, bipartiteTimeRev_transpose, ρ.isSymm.eq, Matrix.mul_assoc]

/-- The partially transposed covariance matrix of any bipartite Gaussian state is strictly
positive definite. -/
theorem GaussianState.partialTransposeCov_posDef {μ ν : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] (ρ : GaussianState (μ ⊕ ν)) :
    ρ.partialTransposeCov.PosDef := by
  rw [GaussianState.partialTransposeCov_def]
  have h := ρ.cov_posDef.conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_of_isUnit (isUnit_bipartiteTimeRev μ ν))
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, bipartiteTimeRev_transpose] using h

/-- **Positive Partial Transpose (PPT)** condition for a bipartite Gaussian state `ρ`:
$\tilde{\Gamma} + i\Omega_{\mu \oplus \nu} \ge 0$. -/
def GaussianState.IsPPT {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (ρ : GaussianState (μ ⊕ ν)) : Prop :=
  (ρ.partialTransposeCov.map Complex.ofReal +
    Complex.I • (sympForm (μ ⊕ ν)).map Complex.ofReal).PosSemidef

theorem GaussianState.isPPT_def {μ ν : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] (ρ : GaussianState (μ ⊕ ν)) :
    ρ.IsPPT = (ρ.partialTransposeCov.map Complex.ofReal +
      Complex.I • (sympForm (μ ⊕ ν)).map Complex.ofReal).PosSemidef := by rfl

@[simp]
theorem GaussianState.isPPT_iff {μ ν : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] (ρ : GaussianState (μ ⊕ ν)) :
    ρ.IsPPT ↔ (ρ.partialTransposeCov.map Complex.ofReal +
      Complex.I • (sympForm (μ ⊕ ν)).map Complex.ofReal).PosSemidef :=
  Iff.rfl

/-- Equivalent PPT condition on the untransposed covariance matrix using `sympFormPT`:
$\Gamma + i(\Omega_\mu \oplus (-\Omega_\nu)) \ge 0$. -/
theorem GaussianState.isPPT_iff_sympFormPT {μ ν : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] (ρ : GaussianState (μ ⊕ ν)) :
    ρ.IsPPT ↔ (ρ.cov.map Complex.ofReal +
      Complex.I • (sympFormPT μ ν).map Complex.ofReal).PosSemidef := by
  let J := bipartiteTimeRev μ ν
  have hJt : Jᵀ = J := bipartiteTimeRev_transpose μ ν
  have hJJ : J * J = 1 := bipartiteTimeRev_mul_self μ ν
  have hJ_cov' : Jᵀ * ρ.partialTransposeCov * J = ρ.cov := by
    simp only [J, hJt, GaussianState.partialTransposeCov_def, ← Matrix.mul_assoc, hJJ,
      Matrix.one_mul]; rw [Matrix.mul_assoc, hJJ, Matrix.mul_one]
  have hJ_symp : Jᵀ * sympFormPT μ ν * J = sympForm (μ ⊕ ν) := by
    simp only [J, hJt, sympFormPT_eq_mul, ← Matrix.mul_assoc, hJJ, Matrix.one_mul]
    rw [Matrix.mul_assoc, hJJ, Matrix.mul_one]
  have hJ_cov : Jᵀ * ρ.cov * J = ρ.partialTransposeCov := by rw [hJt]; rfl
  have hJ_symp' : Jᵀ * sympForm (μ ⊕ ν) * J = sympFormPT μ ν := by
    rw [hJt, sympFormPT_eq_mul]
  rw [GaussianState.isPPT_iff]
  exact ⟨fun h ↦ by simpa only [hJ_cov', hJ_symp'] using posSemidef_ofReal_add_I_smul_cong J h,
    fun h ↦ by simpa only [hJ_cov, hJ_symp] using posSemidef_ofReal_add_I_smul_cong J h⟩

/-- **Gaussian separability**: a bipartite Gaussian state `ρ` on `μ ⊕ ν` is Gaussian separable
if its covariance matrix dominates a product covariance matrix $\Gamma_A \oplus \Gamma_B$ of two
Gaussian states $\rho_A$ and $\rho_B$ ($\Gamma - (\Gamma_A \oplus \Gamma_B) \ge 0$). -/
def GaussianState.IsGaussianSeparable {μ ν : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] (ρ : GaussianState (μ ⊕ ν)) : Prop :=
  ∃ (ρA : GaussianState μ) (ρB : GaussianState ν), (ρ.cov - (ρA.prod ρB).cov).PosSemidef

theorem GaussianState.isGaussianSeparable_def {μ ν : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] (ρ : GaussianState (μ ⊕ ν)) :
    ρ.IsGaussianSeparable = ∃ (ρA : GaussianState μ) (ρB : GaussianState ν),
      (ρ.cov - (ρA.prod ρB).cov).PosSemidef := by rfl

@[simp]
theorem GaussianState.isGaussianSeparable_iff {μ ν : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] (ρ : GaussianState (μ ⊕ ν)) :
    ρ.IsGaussianSeparable ↔ ∃ (ρA : GaussianState μ) (ρB : GaussianState ν),
      (ρ.cov - (ρA.prod ρB).cov).PosSemidef :=
  Iff.rfl

private lemma re_quadForm_le_of_posSemidef_sub {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} (hAB : (A - B).PosSemidef) (w : ι → ℂ) :
    (star w ⬝ᵥ B.map Complex.ofReal *ᵥ w).re ≤
      (star w ⬝ᵥ A.map Complex.ofReal *ᵥ w).re := by
  have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hAB).2 (fun i ↦ (w i).re)
  have h2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hAB).2 (fun i ↦ (w i).im)
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at h1 h2
  rw [re_dotProduct_mulVec_ofReal, re_dotProduct_mulVec_ofReal]; exact add_le_add h1 h2

/-- **PPT criterion (necessary condition for separability)**: every Gaussian separable state on
`μ ⊕ ν` has positive partial transpose (`IsPPT`). -/
theorem GaussianState.IsGaussianSeparable.isPPT {μ ν : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] {ρ : GaussianState (μ ⊕ ν)}
    (hsep : ρ.IsGaussianSeparable) : ρ.IsPPT := by
  rcases hsep with ⟨ρA, ρB, hdiff⟩
  rw [GaussianState.isPPT_iff_sympFormPT,
    posSemidef_ofReal_add_I_smul_iff ρ.isSymm (sympFormPT_transpose μ ν)]
  have hA := (posSemidef_ofReal_add_I_smul_iff ρA.isSymm (sympForm_transpose μ)).mp ρA.uncertainty
  have hB := (posSemidef_ofReal_add_I_smul_iff ρB.isSymm (sympForm_transpose ν)).mp ρB.uncertainty
  intro w
  let wA : μ × Fin 2 → ℂ := fun p ↦ w (Sum.inl p.1, p.2)
  let wB : ν × Fin 2 → ℂ := fun q ↦ w (Sum.inr q.1, q.2)
  have hprod_re :
      (star w ⬝ᵥ (ρA.prod ρB).cov.map Complex.ofReal *ᵥ w).re =
        (star wA ⬝ᵥ ρA.cov.map Complex.ofReal *ᵥ wA).re +
          (star wB ⬝ᵥ ρB.cov.map Complex.ofReal *ᵥ wB).re := by
    rw [re_dotProduct_mulVec_ofReal, re_dotProduct_mulVec_ofReal, re_dotProduct_mulVec_ofReal]
    simp only [GaussianState.prod_cov, Matrix.submatrix_apply, dotProduct, Matrix.mulVec,
      Fintype.sum_prod_type, Fintype.sum_sum_type, bipartitePhaseEquiv_inl,
      bipartitePhaseEquiv_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, wA, wB]
    ring
  have hsymp_pt :
      star w ⬝ᵥ (sympFormPT μ ν).map Complex.ofReal *ᵥ w =
        star wA ⬝ᵥ (sympForm μ).map Complex.ofReal *ᵥ wA -
          star wB ⬝ᵥ (sympForm ν).map Complex.ofReal *ᵥ wB := by
    rw [dotProduct_mulVec_skew_complex (sympFormPT_transpose μ ν),
      dotProduct_mulVec_skew_complex (sympForm_transpose μ),
      dotProduct_mulVec_skew_complex (sympForm_transpose ν)]
    have hs :
        (fun i ↦ (w i).re) ⬝ᵥ sympFormPT μ ν *ᵥ (fun i ↦ (w i).im) =
          (fun i ↦ (wA i).re) ⬝ᵥ sympForm μ *ᵥ (fun i ↦ (wA i).im) -
            (fun i ↦ (wB i).re) ⬝ᵥ sympForm ν *ᵥ (fun i ↦ (wB i).im) := by
      simp [wA, wB, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
        Finset.sum_add_distrib]; ring
    rw [hs]; push_cast; ring
  calc ‖star w ⬝ᵥ (sympFormPT μ ν).map Complex.ofReal *ᵥ w‖
      = ‖star wA ⬝ᵥ (sympForm μ).map Complex.ofReal *ᵥ wA -
          star wB ⬝ᵥ (sympForm ν).map Complex.ofReal *ᵥ wB‖ := by rw [hsymp_pt]
    _ ≤ ‖star wA ⬝ᵥ (sympForm μ).map Complex.ofReal *ᵥ wA‖ +
          ‖star wB ⬝ᵥ (sympForm ν).map Complex.ofReal *ᵥ wB‖ := norm_sub_le _ _
    _ ≤ (star wA ⬝ᵥ ρA.cov.map Complex.ofReal *ᵥ wA).re +
          (star wB ⬝ᵥ ρB.cov.map Complex.ofReal *ᵥ wB).re := add_le_add (hA wA) (hB wB)
    _ = (star w ⬝ᵥ (ρA.prod ρB).cov.map Complex.ofReal *ᵥ w).re := hprod_re.symm
    _ ≤ (star w ⬝ᵥ ρ.cov.map Complex.ofReal *ᵥ w).re :=
          re_quadForm_le_of_posSemidef_sub hdiff w

/-- Every tensor product of two Gaussian states is Gaussian separable. -/
theorem GaussianState.prod_isGaussianSeparable {μ ν : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] (ρA : GaussianState μ) (ρB : GaussianState ν) :
    (ρA.prod ρB).IsGaussianSeparable :=
  ⟨ρA, ρB, by rw [sub_self]; exact Matrix.PosSemidef.zero⟩

/-- Every tensor product of two Gaussian states has positive partial transpose. -/
theorem GaussianState.prod_isPPT {μ ν : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] (ρA : GaussianState μ) (ρB : GaussianState ν) :
    (ρA.prod ρB).IsPPT :=
  (GaussianState.prod_isGaussianSeparable ρA ρB).isPPT

/-- PPT is preserved under swapping the two parties `μ` and `ν`. -/
theorem GaussianState.IsPPT.swap {μ ν : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] {ρ : GaussianState (μ ⊕ ν)} (hρ : ρ.IsPPT) :
    ρ.swap.IsPPT := by
  let e : (ν ⊕ μ) × Fin 2 ≃ (μ ⊕ ν) × Fin 2 :=
    Equiv.prodCongr (Equiv.sumComm ν μ) (.refl _)
  have hsymp : sympFormPT ν μ = -((sympFormPT μ ν).submatrix e e) := by
    ext ⟨i | i, a⟩ ⟨j | j, b⟩
    · by_cases hij : i = j <;> simp [e, hij]
    · simp [e]
    · simp [e]
    · by_cases hij : i = j <;> simp [e, hij]
  have hcov_symm : (ρ.cov.submatrix e e).IsSymm := by
    rw [← GaussianState.swap_cov]; exact ρ.swap.isSymm
  have hpt_skew : ((sympFormPT μ ν).submatrix e e)ᵀ = -(sympFormPT μ ν).submatrix e e := by
    rw [Matrix.transpose_submatrix, sympFormPT_transpose]; ext p q; simp
  rw [GaussianState.isPPT_iff_sympFormPT, GaussianState.swap_cov, hsymp]
  exact posSemidef_ofReal_add_I_smul_neg_skew hcov_symm hpt_skew
    ((posSemidef_ofReal_add_I_smul_submatrix_iff e).mpr (ρ.isPPT_iff_sympFormPT.mp hρ))

/-- Gaussian separability is preserved under swapping the two parties `μ` and `ν`. -/
theorem GaussianState.IsGaussianSeparable.swap {μ ν : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] {ρ : GaussianState (μ ⊕ ν)}
    (hsep : ρ.IsGaussianSeparable) : ρ.swap.IsGaussianSeparable := by
  rcases hsep with ⟨ρA, ρB, hdiff⟩
  refine ⟨ρB, ρA, ?_⟩
  let e : (ν ⊕ μ) × Fin 2 ≃ (μ ⊕ ν) × Fin 2 :=
    Equiv.prodCongr (Equiv.sumComm ν μ) (.refl _)
  have hsub : ρ.swap.cov - (ρB.prod ρA).cov = (ρ.cov - (ρA.prod ρB).cov).submatrix e e := by
    ext ⟨i | i, a⟩ ⟨j | j, b⟩ <;> simp [e]
  rw [hsub]; exact hdiff.submatrix e

private lemma cosh_sub_abs_sinh_lt_one {r : ℝ} (hr : r ≠ 0) :
    Real.cosh (2 * r) - |Real.sinh (2 * r)| < 1 := by
  have hexp : Real.exp (-|2 * r|) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr (mul_ne_zero two_ne_zero hr)))
  rcases le_or_gt 0 r with hr_nn | hr_neg
  · have hsinh : 0 ≤ Real.sinh (2 * r) := by
      rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -(2 * r) ≤ 2 * r)]
    rw [abs_of_nonneg (by linarith : 0 ≤ 2 * r)] at hexp; rw [abs_of_nonneg hsinh]
    linarith [show Real.cosh (2 * r) - Real.sinh (2 * r) = Real.exp (-(2 * r)) by
      rw [Real.cosh_eq, Real.sinh_eq]; ring]
  · have hsinh : Real.sinh (2 * r) < 0 := by
      rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by linarith : 2 * r < -(2 * r))]
    rw [abs_of_neg (by linarith : 2 * r < 0), neg_neg] at hexp
    rw [abs_of_neg hsinh, sub_neg_eq_add]
    linarith [show Real.cosh (2 * r) + Real.sinh (2 * r) = Real.exp (2 * r) by
      rw [Real.cosh_eq, Real.sinh_eq]; ring]

private lemma sum_pair_ite_right {α : Type*} [Fintype α] [DecidableEq α]
    (a b : α) (hab : a ≠ b) (c₁ c₂ : ℝ) (f : α → ℝ) :
    (∑ x : α, f x * (if x = a then c₁ else if x = b then c₂ else 0)) =
      f a * c₁ + f b * c₂ := by
  have h1 : ∀ x : α, f x * (if x = a then c₁ else if x = b then c₂ else 0) =
      (if x = a then f a * c₁ else 0) + (if x = b then f b * c₂ else 0) := fun x ↦ by
    by_cases hxa : x = a
    · subst hxa; simp [hab]
    · by_cases hxb : x = b
      · subst hxb; simp [hxa]
      · simp [hxa, hxb]
  simp [h1, Finset.sum_add_distrib, Finset.sum_ite_eq']

private lemma sum_pair_ite_left {α : Type*} [Fintype α] [DecidableEq α]
    (a b : α) (hab : a ≠ b) (c₁ c₂ : ℝ) (f : α → ℝ) :
    (∑ x : α, (if x = a then c₁ else if x = b then c₂ else 0) * f x) =
      c₁ * f a + c₂ * f b := by
  simp_rw [mul_comm _ (f _), sum_pair_ite_right a b hab c₁ c₂ f]

/-- Every two-mode squeezed Gaussian state with nonzero squeezing parameter $r \ne 0$ violates the
PPT condition, and is therefore entangled. -/
theorem GaussianState.not_isPPT_twoModeSqueezed {μ : Type*} [Fintype μ] [DecidableEq μ]
    [Nonempty μ] {r : ℝ} (hr : r ≠ 0) :
    ¬ (GaussianState.twoModeSqueezed μ r).IsPPT := by
  rw [GaussianState.isPPT_iff_sympFormPT,
    posSemidef_ofReal_add_I_smul_iff (GaussianState.twoModeSqueezed μ r).isSymm
      (sympFormPT_transpose μ μ)]
  intro hle
  obtain ⟨k₀⟩ := ‹Nonempty μ›
  let s : ℝ := if 0 < Real.sinh (2 * r) then 1 else -1
  have hs_sq : s * s = 1 := by by_cases h : 0 < Real.sinh (2 * r) <;> simp [s, h]
  have hs_sinh : s * Real.sinh (2 * r) = |Real.sinh (2 * r)| := by
    by_cases h : 0 < Real.sinh (2 * r) <;> simp [s, h, abs_of_pos, abs_of_nonpos, le_of_not_gt]
  let w : (μ ⊕ μ) × Fin 2 → ℂ := fun p ↦
    if p = (Sum.inl k₀, 0) then 1 else if p = (Sum.inr k₀, 0) then ((-s : ℝ) : ℂ)
    else if p = (Sum.inl k₀, 1) then Complex.I
    else if p = (Sum.inr k₀, 1) then (s : ℂ) * Complex.I else 0
  have hw_re : (fun p ↦ (w p).re) = fun p ↦
      if p = (Sum.inl k₀, 0) then (1 : ℝ) else if p = (Sum.inr k₀, 0) then -s else 0 := by
    ext ⟨k | k, a⟩ <;> fin_cases a <;> by_cases hk : k = k₀ <;> simp [w, hk]
  have hw_im : (fun p ↦ (w p).im) = fun p ↦
      if p = (Sum.inl k₀, 1) then (1 : ℝ) else if p = (Sum.inr k₀, 1) then s else 0 := by
    ext ⟨k | k, a⟩ <;> fin_cases a <;> by_cases hk : k = k₀ <;> simp [w, hk]
  have hne0 : (Sum.inl k₀, (0 : Fin 2)) ≠ (Sum.inr k₀, 0) := by simp
  have hne1 : (Sum.inl k₀, (1 : Fin 2)) ≠ (Sum.inr k₀, 1) := by simp
  have hnorm : ‖star w ⬝ᵥ (sympFormPT μ μ).map Complex.ofReal *ᵥ w‖ = 4 := by
    have hskew : (fun p ↦ (w p).re) ⬝ᵥ sympFormPT μ μ *ᵥ (fun p ↦ (w p).im) = 2 := by
      rw [hw_re, hw_im, dotProduct]
      simp_rw [Matrix.mulVec, dotProduct, sum_pair_ite_right _ _ hne1]
      rw [sum_pair_ite_left _ _ hne0]; simp [hs_sq]; ring
    rw [dotProduct_mulVec_skew_complex (sympFormPT_transpose μ μ), hskew]; norm_num
  have hquad0 :
      (fun p ↦ (w p).re) ⬝ᵥ (GaussianState.twoModeSqueezed μ r).cov *ᵥ (fun p ↦ (w p).re) =
        Real.cosh (2 * r) * (1 ^ 2 + (-s) ^ 2) + 2 * Real.sinh (2 * r) * (1 * (-s)) := by
    rw [hw_re, dotProduct]; simp_rw [Matrix.mulVec, dotProduct, sum_pair_ite_right _ _ hne0]
    rw [sum_pair_ite_left _ _ hne0]; simp; ring
  have hquad1 :
      (fun p ↦ (w p).im) ⬝ᵥ (GaussianState.twoModeSqueezed μ r).cov *ᵥ (fun p ↦ (w p).im) =
        Real.cosh (2 * r) * (1 ^ 2 + s ^ 2) - 2 * Real.sinh (2 * r) * (1 * s) := by
    rw [hw_im, dotProduct]; simp_rw [Matrix.mulVec, dotProduct, sum_pair_ite_right _ _ hne1]
    rw [sum_pair_ite_left _ _ hne1]; simp; ring
  have hre : (star w ⬝ᵥ (GaussianState.twoModeSqueezed μ r).cov.map Complex.ofReal *ᵥ w).re =
      4 * (Real.cosh (2 * r) - |Real.sinh (2 * r)|) := by
    have hs2 : s ^ 2 = 1 := by nlinarith [hs_sq]
    have hns2 : (-s) ^ 2 = 1 := by nlinarith [hs_sq]
    rw [re_dotProduct_mulVec_ofReal, hquad0, hquad1, ← hs_sinh, hs2, hns2]; ring
  have hw := hle w; rw [hnorm, hre] at hw; linarith [cosh_sub_abs_sinh_lt_one hr]

/-- Every two-mode squeezed Gaussian state with nonzero squeezing parameter $r \ne 0$ is not
Gaussian separable. -/
theorem GaussianState.not_isGaussianSeparable_twoModeSqueezed {μ : Type*} [Fintype μ]
    [DecidableEq μ] [Nonempty μ] {r : ℝ} (hr : r ≠ 0) :
    ¬ (GaussianState.twoModeSqueezed μ r).IsGaussianSeparable :=
  fun hsep ↦ GaussianState.not_isPPT_twoModeSqueezed hr hsep.isPPT

end PartialTransposition

/-! ### 2. Two-Mode Blocks, Williamson Uncertainty, and Simon's Criterion -/

section TwoModeBlocksAndSimon

/-- Mode-1 (`Sum.inl 0`) $2 \times 2$ covariance block of a two-mode matrix on
`((Fin 1 ⊕ Fin 1) × Fin 2)`. -/
def covBlockA (M : Matrix ((Fin 1 ⊕ Fin 1) × Fin 2) ((Fin 1 ⊕ Fin 1) × Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b ↦ M (Sum.inl 0, a) (Sum.inl 0, b)

/-- Mode-2 (`Sum.inr 0`) $2 \times 2$ covariance block of a two-mode matrix on
`((Fin 1 ⊕ Fin 1) × Fin 2)`. -/
def covBlockB (M : Matrix ((Fin 1 ⊕ Fin 1) × Fin 2) ((Fin 1 ⊕ Fin 1) × Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b ↦ M (Sum.inr 0, a) (Sum.inr 0, b)

/-- Cross-correlation $2 \times 2$ covariance block between modes `Sum.inl 0` and `Sum.inr 0`. -/
def covBlockC (M : Matrix ((Fin 1 ⊕ Fin 1) × Fin 2) ((Fin 1 ⊕ Fin 1) × Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b ↦ M (Sum.inl 0, a) (Sum.inr 0, b)

theorem covBlockA_def (M : Matrix ((Fin 1 ⊕ Fin 1) × Fin 2) ((Fin 1 ⊕ Fin 1) × Fin 2) ℝ) :
    covBlockA M = Matrix.of fun a b ↦ M (Sum.inl 0, a) (Sum.inl 0, b) := by rfl

theorem covBlockB_def (M : Matrix ((Fin 1 ⊕ Fin 1) × Fin 2) ((Fin 1 ⊕ Fin 1) × Fin 2) ℝ) :
    covBlockB M = Matrix.of fun a b ↦ M (Sum.inr 0, a) (Sum.inr 0, b) := by rfl

theorem covBlockC_def (M : Matrix ((Fin 1 ⊕ Fin 1) × Fin 2) ((Fin 1 ⊕ Fin 1) × Fin 2) ℝ) :
    covBlockC M = Matrix.of fun a b ↦ M (Sum.inl 0, a) (Sum.inr 0, b) := by rfl

@[simp] theorem covBlockA_apply
    (M : Matrix ((Fin 1 ⊕ Fin 1) × Fin 2) ((Fin 1 ⊕ Fin 1) × Fin 2) ℝ) (a b : Fin 2) :
    covBlockA M a b = M (Sum.inl 0, a) (Sum.inl 0, b) := by rfl

@[simp] theorem covBlockB_apply
    (M : Matrix ((Fin 1 ⊕ Fin 1) × Fin 2) ((Fin 1 ⊕ Fin 1) × Fin 2) ℝ) (a b : Fin 2) :
    covBlockB M a b = M (Sum.inr 0, a) (Sum.inr 0, b) := by rfl

@[simp] theorem covBlockC_apply
    (M : Matrix ((Fin 1 ⊕ Fin 1) × Fin 2) ((Fin 1 ⊕ Fin 1) × Fin 2) ℝ) (a b : Fin 2) :
    covBlockC M a b = M (Sum.inl 0, a) (Sum.inr 0, b) := by rfl

/-- Simon's $\mathrm{Sp}(2, \mathbb{R}) \times \mathrm{Sp}(2, \mathbb{R})$ invariant for two-mode
covariance blocks $(A, B, C)$ in the convention $\Gamma + i\Omega \ge 0$:
$\det A \det B + (1 - |\det C|)^2 - \mathrm{tr}(A\Omega C\Omega B\Omega C^{\mathrm{T}}\Omega) -
(\det A + \det B)$. -/
def simonInvariant (A B C : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  A.det * B.det + (1 - |C.det|) ^ 2 -
    (A * omegaBlock * C * omegaBlock * B * omegaBlock * Cᵀ * omegaBlock).trace -
    (A.det + B.det)

theorem simonInvariant_def (A B C : Matrix (Fin 2) (Fin 2) ℝ) :
    simonInvariant A B C = A.det * B.det + (1 - |C.det|) ^ 2 -
      (A * omegaBlock * C * omegaBlock * B * omegaBlock * Cᵀ * omegaBlock).trace -
      (A.det + B.det) := by rfl

/-- Half-covariance ($\sigma = \frac{1}{2}\Gamma$) variant of Simon's invariant:
$\det V_{11} \det V_{22} + (\frac{1}{4} - |\det V_{12}|)^2 -
\mathrm{tr}(V_{11}\Omega V_{12}\Omega V_{22}\Omega V_{12}^{\mathrm{T}}\Omega) -
\frac{1}{4}(\det V_{11} + \det V_{22})$. -/
noncomputable def simonHalfInvariant (V₁₁ V₂₂ V₁₂ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  V₁₁.det * V₂₂.det + (1 / 4 - |V₁₂.det|) ^ 2 -
    (V₁₁ * omegaBlock * V₁₂ * omegaBlock * V₂₂ * omegaBlock * V₁₂ᵀ * omegaBlock).trace -
    (1 / 4 : ℝ) * (V₁₁.det + V₂₂.det)

theorem simonHalfInvariant_def (V₁₁ V₂₂ V₁₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    simonHalfInvariant V₁₁ V₂₂ V₁₂ = V₁₁.det * V₂₂.det + (1 / 4 - |V₁₂.det|) ^ 2 -
      (V₁₁ * omegaBlock * V₁₂ * omegaBlock * V₂₂ * omegaBlock * V₁₂ᵀ * omegaBlock).trace -
      (1 / 4 : ℝ) * (V₁₁.det + V₂₂.det) := by rfl

/-- Rescaling $(A, B, C)$ by $1/2$ scales `simonHalfInvariant` to
$(1/16) \cdot \mathrm{simonInvariant}$. -/
theorem simonHalfInvariant_half_smul (A B C : Matrix (Fin 2) (Fin 2) ℝ) :
    simonHalfInvariant ((1 / 2 : ℝ) • A) ((1 / 2 : ℝ) • B) ((1 / 2 : ℝ) • C) =
      (1 / 16 : ℝ) * simonInvariant A B C := by
  rw [simonHalfInvariant_def, simonInvariant_def]
  have hdet : ∀ X : Matrix (Fin 2) (Fin 2) ℝ, ((1 / 2 : ℝ) • X).det = (1 / 4 : ℝ) * X.det :=
    fun X ↦ by rw [Matrix.det_smul, Fintype.card_fin]; norm_num
  have htr :
      (((1 / 2 : ℝ) • A) * omegaBlock * ((1 / 2 : ℝ) • C) * omegaBlock *
          ((1 / 2 : ℝ) • B) * omegaBlock * ((1 / 2 : ℝ) • C)ᵀ * omegaBlock).trace =
        (1 / 16 : ℝ) *
          (A * omegaBlock * C * omegaBlock * B * omegaBlock * Cᵀ * omegaBlock).trace := by
    rw [Matrix.transpose_smul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring
  rw [hdet A, hdet B, hdet C, htr, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; ring

/-- Equivalence exchanging `(mode, quadrature) : Fin 2 × Fin 2` with Williamson block order
`(quadrature, mode) : Fin 2 ⊕ Fin 2`. -/
def phasePermEquiv : Fin 2 × Fin 2 ≃ Fin 2 ⊕ Fin 2 where
  toFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  invFun
    | Sum.inl i => (i, 0)
    | Sum.inr i => (i, 1)
  left_inv p := by rcases p with ⟨i, a⟩; fin_cases a <;> rfl
  right_inv x := by rcases x with i | i <;> rfl

theorem phasePermEquiv_def :
    phasePermEquiv =
      { toFun := fun p ↦ if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
        invFun := Sum.elim (fun i ↦ (i, 0)) (fun i ↦ (i, 1))
        left_inv := fun ⟨i, a⟩ ↦ by fin_cases a <;> rfl
        right_inv := fun x ↦ by cases x <;> rfl } := by
  ext ⟨i, a⟩; fin_cases a <;> rfl

@[simp] theorem phasePermEquiv_apply_zero (i : Fin 2) :
    phasePermEquiv (i, 0) = Sum.inl i := by rfl

@[simp] theorem phasePermEquiv_apply_one (i : Fin 2) :
    phasePermEquiv (i, 1) = Sum.inr i := by rfl

@[simp] theorem phasePermEquiv_symm_inl (i : Fin 2) :
    phasePermEquiv.symm (Sum.inl i) = (i, 0) := by rfl

@[simp] theorem phasePermEquiv_symm_inr (i : Fin 2) :
    phasePermEquiv.symm (Sum.inr i) = (i, 1) := by rfl

/-- Canonical equivalence reindexing two-mode phase space `((Fin 1 ⊕ Fin 1) × Fin 2)` into
Williamson block coordinates `(Fin 2 ⊕ Fin 2)`. -/
def finOneSumEquiv : (Fin 1 ⊕ Fin 1) × Fin 2 ≃ Fin 2 ⊕ Fin 2 where
  toFun
    | (Sum.inl _, a) => if a = 0 then Sum.inl 0 else Sum.inr 0
    | (Sum.inr _, a) => if a = 0 then Sum.inl 1 else Sum.inr 1
  invFun
    | Sum.inl i => if i = 0 then (Sum.inl 0, 0) else (Sum.inr 0, 0)
    | Sum.inr i => if i = 0 then (Sum.inl 0, 1) else (Sum.inr 0, 1)
  left_inv := by rintro ⟨i | i, a⟩ <;> fin_cases i <;> fin_cases a <;> rfl
  right_inv := by rintro (i | i) <;> fin_cases i <;> rfl

theorem finOneSumEquiv_def :
    finOneSumEquiv =
      (Equiv.prodCongr
        { toFun := Sum.elim (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ : Fin 1 ↦ 1)
          invFun := fun i ↦ if i = 0 then Sum.inl 0 else Sum.inr 0
          left_inv := fun x ↦ by rcases x with i | i <;> fin_cases i <;> rfl
          right_inv := fun i ↦ by fin_cases i <;> rfl }
        (.refl (Fin 2))).trans phasePermEquiv := by
  ext ⟨x, a⟩; rcases x with i | i <;> fin_cases i <;> fin_cases a <;> rfl

@[simp] theorem finOneSumEquiv_inl_zero : finOneSumEquiv (Sum.inl 0, 0) = Sum.inl 0 := by rfl

@[simp] theorem finOneSumEquiv_inr_zero : finOneSumEquiv (Sum.inr 0, 0) = Sum.inl 1 := by rfl

@[simp] theorem finOneSumEquiv_inl_one : finOneSumEquiv (Sum.inl 0, 1) = Sum.inr 0 := by rfl

@[simp] theorem finOneSumEquiv_inr_one : finOneSumEquiv (Sum.inr 0, 1) = Sum.inr 1 := by rfl

@[simp] theorem finOneSumEquiv_symm_inl_zero :
    finOneSumEquiv.symm (Sum.inl 0) = (Sum.inl 0, 0) := by rfl

@[simp] theorem finOneSumEquiv_symm_inl_one :
    finOneSumEquiv.symm (Sum.inl 1) = (Sum.inr 0, 0) := by rfl

@[simp] theorem finOneSumEquiv_symm_inr_zero :
    finOneSumEquiv.symm (Sum.inr 0) = (Sum.inl 0, 1) := by rfl

@[simp] theorem finOneSumEquiv_symm_inr_one :
    finOneSumEquiv.symm (Sum.inr 1) = (Sum.inr 0, 1) := by rfl

private lemma sympForm_fin_one_submatrix_finOneSumEquiv :
    (sympForm (Fin 1 ⊕ Fin 1)).submatrix finOneSumEquiv.symm finOneSumEquiv.symm =
      Matrix.symplecticJ 2 := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [Matrix.symplecticJ_def]

/-- **Williamson spectral uncertainty criterion**: a `2n × 2n` real positive definite matrix `P`
satisfies $P + i J_n \ge 0$ if and only if all its symplectic eigenvalues satisfy
$d_i(P) \ge 1$. -/
theorem posDef_add_I_smul_symplecticJ_iff_one_le_symplecticEigenvalues {n : ℕ}
    {P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hP : P.PosDef) :
    (P.map Complex.ofReal + Complex.I • (Matrix.symplecticJ n).map Complex.ofReal).PosSemidef ↔
      ∀ i : Fin n, 1 ≤ hP.symplecticEigenvalues i := by
  let M := hP.williamsonMatrix; let d := hP.symplecticEigenvalues
  have hMPM : Mᵀ * P * M = Matrix.williamsonDiag d := hP.transpose_williamsonMatrix_mul_mul
  have hMJM : Mᵀ * Matrix.symplecticJ n * M = Matrix.symplecticJ n :=
    Matrix.mem_symplecticGroup_iff_transpose_mul_symplecticJ_mul.mp
      hP.williamsonMatrix_mem_symplecticGroup
  have huM : IsUnit M.det := by
    have hdet := congrArg Matrix.det hMJM
    simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_symplecticJ, mul_one] at hdet
    exact isUnit_iff_exists_inv.mpr ⟨M.det, hdet⟩
  have hred :
      (P.map Complex.ofReal +
          Complex.I • (Matrix.symplecticJ n).map Complex.ofReal).PosSemidef ↔
        ((Matrix.williamsonDiag d).map Complex.ofReal +
          Complex.I • (Matrix.symplecticJ n).map Complex.ofReal).PosSemidef := by
    refine ⟨fun h ↦ by simpa only [hMPM, hMJM] using posSemidef_ofReal_add_I_smul_cong M h,
      fun h ↦ ?_⟩
    have hM_Minv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M huM
    have hcong : ∀ X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
        M⁻¹ᵀ * (Mᵀ * X * M) * M⁻¹ = X := fun X ↦ by
      calc M⁻¹ᵀ * (Mᵀ * X * M) * M⁻¹
          = (M⁻¹ᵀ * Mᵀ) * X * (M * M⁻¹) := by simp only [Matrix.mul_assoc]
        _ = X := by
            rw [← Matrix.transpose_mul, hM_Minv, Matrix.transpose_one,
              Matrix.one_mul, Matrix.mul_one]
    have hP_eq := hcong P; rw [hMPM] at hP_eq
    have hJ_eq := hcong (Matrix.symplecticJ n); rw [hMJM] at hJ_eq
    simpa only [hP_eq, hJ_eq] using posSemidef_ofReal_add_I_smul_cong M⁻¹ h
  have hW_symm : (Matrix.williamsonDiag d).IsSymm := by
    rw [Matrix.IsSymm, Matrix.williamsonDiag_transpose]
  rw [hred, posSemidef_ofReal_add_I_smul_iff hW_symm (Matrix.symplecticJ_transpose n)]
  constructor
  · intro h i
    let u : Fin n ⊕ Fin n → ℂ := fun x ↦
      if x = Sum.inl i then 1 else if x = Sum.inr i then Complex.I else 0
    have hu_re : (fun x ↦ (u x).re) = fun x ↦ if x = Sum.inl i then (1 : ℝ) else 0 := by
      ext (j | j) <;> by_cases hj : j = i <;> simp [u, hj]
    have hu_im : (fun x ↦ (u x).im) = fun x ↦ if x = Sum.inr i then (1 : ℝ) else 0 := by
      ext (j | j) <;> by_cases hj : j = i <;> simp [u, hj]
    have hre : (star u ⬝ᵥ (Matrix.williamsonDiag d).map Complex.ofReal *ᵥ u).re = 2 * d i := by
      rw [re_dotProduct_mulVec_ofReal, hu_re, hu_im, Matrix.williamsonDiag_eq_diagonal_sumElim]
      simp [dotProduct, Matrix.mulVec, two_mul]
    have hnorm : ‖star u ⬝ᵥ (Matrix.symplecticJ n).map Complex.ofReal *ᵥ u‖ = 2 := by
      have hskew : (fun x ↦ (u x).re) ⬝ᵥ Matrix.symplecticJ n *ᵥ (fun x ↦ (u x).im) = 1 := by
        rw [hu_re, hu_im]; simp [dotProduct, Matrix.mulVec, Matrix.symplecticJ_def]
      rw [dotProduct_mulVec_skew_complex (Matrix.symplecticJ_transpose n), hskew]; norm_num
    linarith [h u]
  · intro hd u
    let x := fun k ↦ (u k).re; let y := fun k ↦ (u k).im
    have hre : (star u ⬝ᵥ (Matrix.williamsonDiag d).map Complex.ofReal *ᵥ u).re =
        ∑ i : Fin n, d i * (x (Sum.inl i) ^ 2 + x (Sum.inr i) ^ 2 +
          y (Sum.inl i) ^ 2 + y (Sum.inr i) ^ 2) := by
      rw [re_dotProduct_mulVec_ofReal, Matrix.williamsonDiag_eq_diagonal_sumElim]
      simp only [dotProduct, Matrix.mulVec_diagonal, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change x (Sum.inl i) * (d i * x (Sum.inl i)) + x (Sum.inr i) * (d i * x (Sum.inr i)) +
          (y (Sum.inl i) * (d i * y (Sum.inl i)) + y (Sum.inr i) * (d i * y (Sum.inr i))) = _
      ring
    have hskew : x ⬝ᵥ Matrix.symplecticJ n *ᵥ y =
        ∑ i : Fin n, (x (Sum.inl i) * y (Sum.inr i) - x (Sum.inr i) * y (Sum.inl i)) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.symplecticJ_def,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, Matrix.neg_apply,
        zero_mul, zero_add, add_zero, ite_mul, one_mul, neg_mul, Finset.sum_neg_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    have hnorm : ‖star u ⬝ᵥ (Matrix.symplecticJ n).map Complex.ofReal *ᵥ u‖ =
        2 * |∑ i : Fin n, (x (Sum.inl i) * y (Sum.inr i) - x (Sum.inr i) * y (Sum.inl i))| := by
      rw [dotProduct_mulVec_skew_complex (Matrix.symplecticJ_transpose n), ← hskew, norm_mul,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, Nat.abs_ofNat]
    rw [hnorm, hre]
    calc 2 * |∑ i : Fin n, (x (Sum.inl i) * y (Sum.inr i) - x (Sum.inr i) * y (Sum.inl i))|
        ≤ ∑ i : Fin n, 2 * |x (Sum.inl i) * y (Sum.inr i) - x (Sum.inr i) * y (Sum.inl i)| := by
            rw [← Finset.mul_sum]; gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, d i * (x (Sum.inl i) ^ 2 + x (Sum.inr i) ^ 2 +
            y (Sum.inl i) ^ 2 + y (Sum.inr i) ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hsq : 2 * |x (Sum.inl i) * y (Sum.inr i) - x (Sum.inr i) * y (Sum.inl i)| ≤
              x (Sum.inl i) ^ 2 + x (Sum.inr i) ^ 2 + y (Sum.inl i) ^ 2 + y (Sum.inr i) ^ 2 := by
            rcases abs_choice (x (Sum.inl i) * y (Sum.inr i) - x (Sum.inr i) * y (Sum.inl i)) with
              h | h <;> rw [h] <;> nlinarith [sq_nonneg (x (Sum.inl i) - y (Sum.inr i)),
                sq_nonneg (x (Sum.inr i) + y (Sum.inl i)),
                sq_nonneg (x (Sum.inl i) + y (Sum.inr i)),
                sq_nonneg (x (Sum.inr i) - y (Sum.inl i))]
          exact le_trans hsq (le_mul_of_one_le_left (by positivity) (hd i))

private lemma posDef_zero_zero_pos {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) :
    0 < A 0 0 := by
  have h := hA.dotProduct_mulVec_pos (x := ![1, 0]) fun hx ↦ by
    have := congrFun hx 0; norm_num at this
  simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h

private lemma one_le_det_of_posDef_add_I_smul_omegaBlock
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef)
    (hunc : (A.map Complex.ofReal + Complex.I • omegaBlock.map Complex.ofReal).PosSemidef) :
    1 ≤ A.det := by
  have hAsymm := isSymm_of_posDef hA; have h00_pos := posDef_zero_zero_pos hA
  have hle := (posSemidef_ofReal_add_I_smul_iff hAsymm omegaBlock_transpose).mp hunc
  let w : Fin 2 → ℂ := ![((1 : ℝ) : ℂ) - ((A 0 1 : ℝ) : ℂ) * Complex.I,
    ((A 0 0 : ℝ) : ℂ) * Complex.I]
  have hw_re : (fun i ↦ (w i).re) = ![1, 0] := by ext i; fin_cases i <;> simp [w]
  have hw_im : (fun i ↦ (w i).im) = ![-A 0 1, A 0 0] := by ext i; fin_cases i <;> simp [w]
  have hre : (star w ⬝ᵥ A.map Complex.ofReal *ᵥ w).re = A 0 0 * (1 + A.det) := by
    rw [re_dotProduct_mulVec_ofReal, hw_re, hw_im, Matrix.det_fin_two]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, hAsymm.apply 0 1]; ring
  have hnorm : ‖star w ⬝ᵥ omegaBlock.map Complex.ofReal *ᵥ w‖ = 2 * A 0 0 := by
    have hskew : (fun i ↦ (w i).re) ⬝ᵥ omegaBlock *ᵥ (fun i ↦ (w i).im) = A 0 0 := by
      rw [hw_re, hw_im]; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [dotProduct_mulVec_skew_complex omegaBlock_transpose, hskew, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, Nat.abs_ofNat, abs_of_pos h00_pos]
  have hw := hle w; rw [hre, hnorm] at hw; nlinarith [h00_pos]

private def twoModeBlockEquiv : (Fin 1 ⊕ Fin 1) × Fin 2 ≃ Fin 2 ⊕ Fin 2 where
  toFun | (Sum.inl _, a) => Sum.inl a | (Sum.inr _, a) => Sum.inr a
  invFun | Sum.inl a => (Sum.inl 0, a) | Sum.inr a => (Sum.inr 0, a)
  left_inv := by rintro ⟨i | i, a⟩ <;> fin_cases i <;> rfl
  right_inv := by rintro (a | a) <;> rfl

private lemma submatrix_twoModeBlockEquiv_eq_fromBlocks
    (M : Matrix ((Fin 1 ⊕ Fin 1) × Fin 2) ((Fin 1 ⊕ Fin 1) × Fin 2) ℝ) (hM : M.IsSymm) :
    M.submatrix twoModeBlockEquiv.symm twoModeBlockEquiv.symm =
      Matrix.fromBlocks (covBlockA M) (covBlockC M) (covBlockC M)ᵀ (covBlockB M) := by
  ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp [twoModeBlockEquiv, hM.apply]

private lemma sympForm_submatrix_twoModeBlockEquiv :
    (sympForm (Fin 1 ⊕ Fin 1)).submatrix twoModeBlockEquiv.symm twoModeBlockEquiv.symm =
      Matrix.fromBlocks omegaBlock 0 0 omegaBlock := by
  ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp [twoModeBlockEquiv]

private lemma sympFormPT_submatrix_twoModeBlockEquiv :
    (sympFormPT (Fin 1) (Fin 1)).submatrix twoModeBlockEquiv.symm twoModeBlockEquiv.symm =
      Matrix.fromBlocks omegaBlock 0 0 (-omegaBlock) := by
  ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp [twoModeBlockEquiv]

private lemma neg_omegaBlock_mul_transpose_mul_omegaBlock (X : Matrix (Fin 2) (Fin 2) ℝ) :
    -(omegaBlock * Xᵀ * omegaBlock) = X.adjugate := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.adjugate_fin_two]

private lemma det_sub_two_by_two (X Y : Matrix (Fin 2) (Fin 2) ℝ) :
    (X - Y).det = X.det + Y.det + (X * omegaBlock * Yᵀ * omegaBlock).trace := by
  simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.transpose_apply, omegaBlock_apply, Fin.sum_univ_two]
  norm_num; ring

private lemma det_submatrix_finOneSumEquiv_eq
    {M : Matrix ((Fin 1 ⊕ Fin 1) × Fin 2) ((Fin 1 ⊕ Fin 1) × Fin 2) ℝ} (hM : M.PosDef) :
    let A := covBlockA M; let B := covBlockB M; let C := covBlockC M
    (M.submatrix finOneSumEquiv.symm finOneSumEquiv.symm).det =
      A.det * B.det + C.det ^ 2 -
        (A * omegaBlock * C * omegaBlock * B * omegaBlock * Cᵀ * omegaBlock).trace := by
  intro A B C
  have hdet_eq : (M.submatrix finOneSumEquiv.symm finOneSumEquiv.symm).det =
      (Matrix.fromBlocks A C Cᵀ B).det := by
    rw [Matrix.det_submatrix_equiv_self,
      ← submatrix_twoModeBlockEquiv_eq_fromBlocks M (isSymm_of_posDef hM),
      Matrix.det_submatrix_equiv_self]
  have hA_pos : A.PosDef :=
    hM.submatrix (e := fun a ↦ (Sum.inl 0, a)) fun _ _ h ↦ by simpa using h
  have hA_symm := isSymm_of_posDef hA_pos; have hA_ne : A.det ≠ 0 := hA_pos.det_pos.ne'
  have hinvA : Invertible A := Matrix.invertibleOfIsUnitDet A hA_ne.isUnit
  have hinvA_eq : ⅟A = -(A.det)⁻¹ • (omegaBlock * A * omegaBlock) := invOf_eq_right_inv <| by
    have hadj := neg_omegaBlock_mul_transpose_mul_omegaBlock A; rw [hA_symm.eq] at hadj
    rw [Matrix.mul_smul, neg_smul, ← smul_neg, ← Matrix.mul_neg, hadj, Matrix.mul_adjugate,
      smul_smul, inv_mul_cancel₀ hA_ne, one_smul]
  rw [hdet_eq, Matrix.det_fromBlocks₁₁, hinvA_eq]
  set Z : Matrix (Fin 2) (Fin 2) ℝ := Cᵀ * (-(A.det)⁻¹ • (omegaBlock * A * omegaBlock)) * C
  have hZ_eq : Z = (-(A.det)⁻¹) • (Cᵀ * omegaBlock * A * omegaBlock * C) := by
    simp only [Z, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hZ_det : Z.det = C.det ^ 2 / A.det := by
    rw [hZ_eq, Matrix.det_smul, Fintype.card_fin]
    simp only [Matrix.det_mul, Matrix.det_transpose]
    have hω : omegaBlock.det = 1 := by rw [Matrix.det_fin_two]; norm_num
    rw [hω]; field_simp [hA_ne]
  have hZ_tr : (B * omegaBlock * Zᵀ * omegaBlock).trace = -(A.det)⁻¹ *
      (A * omegaBlock * C * omegaBlock * B * omegaBlock * Cᵀ * omegaBlock).trace := by
    have hZT : Zᵀ = (-(A.det)⁻¹) • (Cᵀ * omegaBlock * A * omegaBlock * C) := by
      rw [hZ_eq, Matrix.transpose_smul]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, omegaBlock_transpose,
        Matrix.neg_mul, Matrix.mul_neg, neg_neg, hA_symm.eq, Matrix.mul_assoc]
    rw [hZT, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; congr 1
    simpa only [Matrix.mul_assoc] using
      Matrix.trace_mul_comm (B * omegaBlock * Cᵀ * omegaBlock) (A * omegaBlock * C * omegaBlock)
  rw [det_sub_two_by_two B Z, hZ_det, hZ_tr, mul_add, mul_add]; field_simp [hA_ne]; ring

private lemma trace_neg_mul_two_by_two_omega (X : Matrix (Fin 2) (Fin 2) ℝ) :
    -(X * omegaBlock * (Xᵀ * omegaBlock)).trace = 2 * X.det := by
  have h1 : -(X * omegaBlock * (Xᵀ * omegaBlock)) = X * X.adjugate := by
    rw [← neg_omegaBlock_mul_transpose_mul_omegaBlock X]; noncomm_ring
  rw [← Matrix.trace_neg, h1, Matrix.mul_adjugate]; simp [Matrix.trace, two_mul]

private lemma trace_neg_mul_symplecticJ_sq_finOneSumEquiv_eq
    {M : Matrix ((Fin 1 ⊕ Fin 1) × Fin 2) ((Fin 1 ⊕ Fin 1) × Fin 2) ℝ} (hMsymm : M.IsSymm) :
    let A := covBlockA M; let B := covBlockB M; let C := covBlockC M
    let P := M.submatrix finOneSumEquiv.symm finOneSumEquiv.symm
    (-(P * Matrix.symplecticJ 2 * (P * Matrix.symplecticJ 2))).trace / 2 =
      A.det + B.det + 2 * C.det := by
  intro A B C P
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 2 ⊕ Fin 2 := finOneSumEquiv.symm.trans twoModeBlockEquiv
  have hPe : P.submatrix e.symm e.symm = Matrix.fromBlocks A C Cᵀ B := by
    rw [← submatrix_twoModeBlockEquiv_eq_fromBlocks M hMsymm]; ext i j; simp [P, e]
  have hJe : (Matrix.symplecticJ 2).submatrix e.symm e.symm =
      Matrix.fromBlocks omegaBlock 0 0 omegaBlock := by
    rw [← sympForm_submatrix_twoModeBlockEquiv, ← sympForm_fin_one_submatrix_finOneSumEquiv]
    ext i j; simp [e]
  have htr_sub : ∀ X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ,
      X.trace = (X.submatrix e.symm e.symm).trace := fun X ↦ by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    exact (Equiv.sum_comp e.symm fun k ↦ X k k).symm
  have hblk :
      (-(P * Matrix.symplecticJ 2 * (P * Matrix.symplecticJ 2))).submatrix e.symm e.symm =
        -(Matrix.fromBlocks A C Cᵀ B * Matrix.fromBlocks omegaBlock 0 0 omegaBlock *
          (Matrix.fromBlocks A C Cᵀ B * Matrix.fromBlocks omegaBlock 0 0 omegaBlock)) := by
    rw [show (-(P * Matrix.symplecticJ 2 * (P * Matrix.symplecticJ 2))).submatrix e.symm e.symm =
        -((P * Matrix.symplecticJ 2 * (P * Matrix.symplecticJ 2)).submatrix e.symm e.symm)
        from rfl, ← submatrix_equiv_mul e.symm, ← submatrix_equiv_mul e.symm, hPe, hJe]
  rw [htr_sub, hblk]
  have hAsymm : A.IsSymm := by
    ext a b; simpa [A] using hMsymm.apply (Sum.inl 0, a) (Sum.inl 0, b)
  have hBsymm : B.IsSymm := by
    ext a b; simpa [B] using hMsymm.apply (Sum.inr 0, a) (Sum.inr 0, b)
  have htA : -(A * omegaBlock * (A * omegaBlock)).trace = 2 * A.det := by
    simpa only [hAsymm.eq] using trace_neg_mul_two_by_two_omega A
  have htB : -(B * omegaBlock * (B * omegaBlock)).trace = 2 * B.det := by
    simpa only [hBsymm.eq] using trace_neg_mul_two_by_two_omega B
  have htC : -(C * omegaBlock * (Cᵀ * omegaBlock)).trace = 2 * C.det :=
    trace_neg_mul_two_by_two_omega C
  have htCt : -(Cᵀ * omegaBlock * (C * omegaBlock)).trace = 2 * C.det := by
    simpa only [Matrix.transpose_transpose, Matrix.det_transpose] using
      trace_neg_mul_two_by_two_omega Cᵀ
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add,
    Matrix.fromBlocks_neg, Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply,
    Finset.sum_neg_distrib]
  simp only [Matrix.trace, Matrix.diag_apply] at htA htB htC htCt
  simp only [Matrix.add_apply, Finset.sum_add_distrib] at *; linarith

private lemma covBlockA_partialTransposeCov (ρ : GaussianState (Fin 1 ⊕ Fin 1)) :
    covBlockA ρ.partialTransposeCov = covBlockA ρ.cov := by
  ext a b; fin_cases a <;> fin_cases b <;> simp

private lemma covBlockB_partialTransposeCov (ρ : GaussianState (Fin 1 ⊕ Fin 1)) :
    covBlockB ρ.partialTransposeCov = sigmaBlock * covBlockB ρ.cov * sigmaBlock := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]

private lemma covBlockC_partialTransposeCov (ρ : GaussianState (Fin 1 ⊕ Fin 1)) :
    covBlockC ρ.partialTransposeCov = covBlockC ρ.cov * sigmaBlock := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]

private lemma det_sigmaBlock : sigmaBlock.det = -1 := by
  rw [Matrix.det_fin_two]; norm_num

/-- **Simon's criterion**: a two-mode bosonic Gaussian state `ρ` on `Fin 1 ⊕ Fin 1` has positive
partial transpose (`IsPPT`) if and only if its Simon invariant is nonnegative:
`0 ≤ simonInvariant (covBlockA ρ.cov) (covBlockB ρ.cov) (covBlockC ρ.cov)`. -/
theorem GaussianState.isPPT_fin_one_iff_simon (ρ : GaussianState (Fin 1 ⊕ Fin 1)) :
    ρ.IsPPT ↔
      0 ≤ simonInvariant (covBlockA ρ.cov) (covBlockB ρ.cov) (covBlockC ρ.cov) := by
  let M := ρ.cov.submatrix finOneSumEquiv.symm finOneSumEquiv.symm
  let Mpt := ρ.partialTransposeCov.submatrix finOneSumEquiv.symm finOneSumEquiv.symm
  have hM : M.PosDef := ρ.cov_posDef.submatrix finOneSumEquiv.symm.injective
  have hMpt : Mpt.PosDef := ρ.partialTransposeCov_posDef.submatrix finOneSumEquiv.symm.injective
  have hM_unc : (M.map Complex.ofReal +
      Complex.I • (Matrix.symplecticJ 2).map Complex.ofReal).PosSemidef := by
    rw [← sympForm_fin_one_submatrix_finOneSumEquiv, posSemidef_ofReal_add_I_smul_submatrix_iff]
    exact ρ.uncertainty
  have hν_ge : ∀ i : Fin 2, 1 ≤ hM.symplecticEigenvalues i :=
    (posDef_add_I_smul_symplecticJ_iff_one_le_symplecticEigenvalues hM).mp hM_unc
  have hMpt_iff : ρ.IsPPT ↔ (Mpt.map Complex.ofReal +
      Complex.I • (Matrix.symplecticJ 2).map Complex.ofReal).PosSemidef := by
    rw [GaussianState.isPPT_iff, ← sympForm_fin_one_submatrix_finOneSumEquiv,
      posSemidef_ofReal_add_I_smul_submatrix_iff]
  rw [hMpt_iff, posDef_add_I_smul_symplecticJ_iff_one_le_symplecticEigenvalues hMpt]
  set A := covBlockA ρ.cov; set B := covBlockB ρ.cov; set C := covBlockC ρ.cov
  let ν₀ := hM.symplecticEigenvalues 0; let ν₁ := hM.symplecticEigenvalues 1
  let μ₀ := hMpt.symplecticEigenvalues 0; let μ₁ := hMpt.symplecticEigenvalues 1
  have hdet_eq : Mpt.det = M.det := by
    have hdetJ : (bipartiteTimeRev (Fin 1) (Fin 1)).det ^ 2 = 1 := by
      rw [sq, ← Matrix.det_mul, bipartiteTimeRev_mul_self, Matrix.det_one]
    simp only [M, Mpt, Matrix.det_submatrix_equiv_self, GaussianState.partialTransposeCov_def,
      Matrix.det_mul]
    linear_combination ρ.cov.det * hdetJ
  have hM_det : M.det = ν₀ ^ 2 * ν₁ ^ 2 := by
    simpa [Fin.prod_univ_two, ν₀, ν₁] using hM.det_eq_prod_symplecticEigenvalues_sq
  have hMpt_det : Mpt.det = μ₀ ^ 2 * μ₁ ^ 2 := by
    simpa [Fin.prod_univ_two, μ₀, μ₁] using hMpt.det_eq_prod_symplecticEigenvalues_sq
  have hM_tr : (-(M * Matrix.symplecticJ 2 * (M * Matrix.symplecticJ 2))).trace / 2 =
      ν₀ ^ 2 + ν₁ ^ 2 := by
    have h := hM.trace_neg_mul_symplecticJ_sq_eq
    rw [Fin.sum_univ_two] at h; linarith
  have hMpt_tr : (-(Mpt * Matrix.symplecticJ 2 * (Mpt * Matrix.symplecticJ 2))).trace / 2 =
      μ₀ ^ 2 + μ₁ ^ 2 := by
    have h := hMpt.trace_neg_mul_symplecticJ_sq_eq
    rw [Fin.sum_univ_two] at h; linarith
  have hM_det_blk := det_submatrix_finOneSumEquiv_eq ρ.cov_posDef
  have hM_tr_blk := trace_neg_mul_symplecticJ_sq_finOneSumEquiv_eq ρ.isSymm
  have hMpt_tr_blk := trace_neg_mul_symplecticJ_sq_finOneSumEquiv_eq ρ.partialTransposeCov_isSymm
  have hApt_det : (covBlockA ρ.partialTransposeCov).det = A.det := by
    rw [covBlockA_partialTransposeCov]
  have hBpt_det : (covBlockB ρ.partialTransposeCov).det = B.det := by
    rw [covBlockB_partialTransposeCov, Matrix.det_mul, Matrix.det_mul, det_sigmaBlock]; ring
  have hCpt_det : (covBlockC ρ.partialTransposeCov).det = -C.det := by
    rw [covBlockC_partialTransposeCov, Matrix.det_mul, det_sigmaBlock]; ring
  have hprod_ge : 1 ≤ μ₀ ^ 2 * μ₁ ^ 2 := by
    rw [← hMpt_det, hdet_eq, hM_det]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (hν_ge 0)) (one_le_pow₀ (hν_ge 1))
  have hμ_mono : μ₀ ≤ μ₁ := hMpt.symplecticEigenvalues_mono (by decide)
  have hμ0_pos : 0 < μ₀ := hMpt.symplecticEigenvalues_pos 0
  have hμ_iff : (∀ i : Fin 2, 1 ≤ hMpt.symplecticEigenvalues i) ↔
      0 ≤ (μ₀ ^ 2 - 1) * (μ₁ ^ 2 - 1) := by
    refine ⟨fun h ↦ mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (h 0)))
      (sub_nonneg.mpr (one_le_pow₀ (h 1))), fun hprod i ↦ ?_⟩
    have h0 : 1 ≤ μ₀ := by
      by_contra! hlt
      have hμ1_gt : 1 < μ₁ := by
        by_contra! hle1
        have hlt1 : μ₀ * μ₁ < 1 := by nlinarith
        have hsq : μ₀ ^ 2 * μ₁ ^ 2 = (μ₀ * μ₁) ^ 2 := by ring
        nlinarith [mul_pos hμ0_pos (hμ0_pos.trans_le hμ_mono)]
      have hneg := mul_neg_of_neg_of_pos (by nlinarith [hμ0_pos] : μ₀ ^ 2 - 1 < 0)
        (by nlinarith : 0 < μ₁ ^ 2 - 1)
      linarith
    fin_cases i <;> [exact h0; exact h0.trans hμ_mono]
  rw [hμ_iff]
  have hν_prod : 0 ≤ (ν₀ ^ 2 - 1) * (ν₁ ^ 2 - 1) :=
    mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (hν_ge 0))) (sub_nonneg.mpr (one_le_pow₀ (hν_ge 1)))
  have hν_eq : (ν₀ ^ 2 - 1) * (ν₁ ^ 2 - 1) = A.det * B.det + (1 - C.det) ^ 2 -
      (A * omegaBlock * C * omegaBlock * B * omegaBlock * Cᵀ * omegaBlock).trace -
      (A.det + B.det) := by
    rw [show (ν₀ ^ 2 - 1) * (ν₁ ^ 2 - 1) = M.det - (ν₀ ^ 2 + ν₁ ^ 2) + 1 by rw [hM_det]; ring,
      hM_det_blk, ← hM_tr, hM_tr_blk]; ring
  have hμ_eq : (μ₀ ^ 2 - 1) * (μ₁ ^ 2 - 1) = A.det * B.det + (1 + C.det) ^ 2 -
      (A * omegaBlock * C * omegaBlock * B * omegaBlock * Cᵀ * omegaBlock).trace -
      (A.det + B.det) := by
    rw [show (μ₀ ^ 2 - 1) * (μ₁ ^ 2 - 1) = Mpt.det - (μ₀ ^ 2 + μ₁ ^ 2) + 1 by rw [hMpt_det]; ring,
      hdet_eq, hM_det_blk, ← hMpt_tr, hMpt_tr_blk, hApt_det, hBpt_det, hCpt_det]; ring
  rcases le_or_gt 0 C.det with hC | hC
  · have hS_eq : simonInvariant A B C = (ν₀ ^ 2 - 1) * (ν₁ ^ 2 - 1) := by
      rw [simonInvariant_def, abs_of_nonneg hC, hν_eq]
    have hμ_ge : 0 ≤ (μ₀ ^ 2 - 1) * (μ₁ ^ 2 - 1) := by rw [hμ_eq]; linarith [hν_eq, hν_prod]
    exact ⟨fun _ ↦ hS_eq.symm ▸ hν_prod, fun _ ↦ hμ_ge⟩
  · have hS_eq : simonInvariant A B C = (μ₀ ^ 2 - 1) * (μ₁ ^ 2 - 1) := by
      rw [simonInvariant_def, abs_of_neg hC, hμ_eq]; ring
    rw [hS_eq]

/-- Half-covariance ($\sigma = \frac{1}{2}\Gamma$) form of Simon's PPT criterion for two-mode
bosonic Gaussian states. -/
theorem GaussianState.isPPT_fin_one_iff_simonHalf (ρ : GaussianState (Fin 1 ⊕ Fin 1)) :
    ρ.IsPPT ↔
      0 ≤ simonHalfInvariant ((1 / 2 : ℝ) • covBlockA ρ.cov)
        ((1 / 2 : ℝ) • covBlockB ρ.cov) ((1 / 2 : ℝ) • covBlockC ρ.cov) := by
  rw [GaussianState.isPPT_fin_one_iff_simon, simonHalfInvariant_half_smul]
  exact ⟨fun h ↦ by positivity, fun h ↦ by linarith⟩

end TwoModeBlocksAndSimon

/-! ### 3. Simon–Werner–Wolf Sufficiency for Two-Mode Gaussian States -/

section WernerWolfSufficiency

private lemma exists_sl2_congruence_smul_one_of_posDef
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) :
    ∃ S : Matrix (Fin 2) (Fin 2) ℝ,
      S.det = 1 ∧ Sᵀ * A * S = Real.sqrt A.det • (1 : Matrix _ _ ℝ) := by
  have hAsymm := isSymm_of_posDef hA; have hA10 : A 1 0 = A 0 1 := hAsymm.apply 0 1
  have h00_pos := posDef_zero_zero_pos hA; have hdet_pos : 0 < A.det := hA.det_pos
  let a00 := Real.sqrt (A 0 0); let d := Real.sqrt A.det; let u := Real.sqrt d
  have ha00_pos : 0 < a00 := Real.sqrt_pos.mpr h00_pos
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hdet_pos
  have ha00_sq : a00 ^ 2 = A 0 0 := Real.sq_sqrt h00_pos.le
  have hd_sq : d ^ 2 = A.det := Real.sq_sqrt hdet_pos.le
  have hu_sq : u ^ 2 = d := Real.sq_sqrt hd_pos.le
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => u / a00 | 0, 1 => -u * A 0 1 / (a00 * d) | 1, 0 => 0 | 1, 1 => u * a00 / d
  have ha00_ne : a00 ≠ 0 := ha00_pos.ne'; have hd_ne : d ≠ 0 := hd_pos.ne'
  refine ⟨S, ?_, ?_⟩
  · rw [Matrix.det_fin_two]; simp only [S, Matrix.of_apply]
    field_simp [ha00_ne, hd_ne]; ring_nf; rw [hu_sq]; ring
  · have hdet_expr : A.det = A 0 0 * A 1 1 - A 0 1 ^ 2 := by rw [Matrix.det_fin_two, hA10]; ring
    have hd3 : d ^ 3 = d * A.det := by nlinarith [hd_sq]
    ext i j; change (Sᵀ * A * S) i j = (d • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j
    fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [ha00_ne, hd_ne]
    · rw [hu_sq, ha00_sq]; ring
    · rw [ha00_sq]; ring
    · left; rw [ha00_sq, hA10]; ring
    · rw [hu_sq, hd3, ha00_sq, hA10, hdet_expr]; ring

private noncomputable def rotMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos θ | 0, 1 => -Real.sin θ | 1, 0 => Real.sin θ | 1, 1 => Real.cos θ

private lemma rotMatrix_det (θ : ℝ) : (rotMatrix θ).det = 1 := by
  rw [Matrix.det_fin_two]; simp only [rotMatrix, Matrix.of_apply]
  nlinarith [Real.cos_sq_add_sin_sq θ]

private lemma rotMatrix_transpose_mul_self (θ : ℝ) : (rotMatrix θ)ᵀ * rotMatrix θ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · nlinarith [Real.cos_sq_add_sin_sq θ]
  · ring
  · ring
  · nlinarith [Real.cos_sq_add_sin_sq θ]

private lemma exists_so2_svd (C₀ : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ R₁ R₂ : Matrix (Fin 2) (Fin 2) ℝ,
      R₁ᵀ * R₁ = 1 ∧ R₁.det = 1 ∧ R₂ᵀ * R₂ = 1 ∧ R₂.det = 1 ∧
      ∃ c₁ c₂ : ℝ, |c₂| ≤ c₁ ∧ R₁ᵀ * C₀ * R₂ = Matrix.diagonal ![c₁, c₂] := by
  let p := (C₀ 0 0 + C₀ 1 1) / 2; let q := (C₀ 1 0 - C₀ 0 1) / 2
  let u := (C₀ 0 0 - C₀ 1 1) / 2; let v := (C₀ 0 1 + C₀ 1 0) / 2
  let zP : ℂ := ⟨p, -q⟩; let zM : ℂ := ⟨u, v⟩
  let rP := ‖zP‖; let rM := ‖zM‖; let θP := zP.arg; let θM := zM.arg
  let α := (θM - θP) / 2; let β := (θM + θP) / 2
  have hp : p = rP * Real.cos θP := (Complex.norm_mul_cos_arg zP).symm
  have hq : -q = rP * Real.sin θP := (Complex.norm_mul_sin_arg zP).symm
  have hu : u = rM * Real.cos θM := (Complex.norm_mul_cos_arg zM).symm
  have hv : v = rM * Real.sin θM := (Complex.norm_mul_sin_arg zM).symm
  have hα : Real.sin α ^ 2 = 1 - Real.cos α ^ 2 := by linarith [Real.cos_sq_add_sin_sq α]
  have hβ : Real.sin β ^ 2 = 1 - Real.cos β ^ 2 := by linarith [Real.cos_sq_add_sin_sq β]
  refine ⟨rotMatrix α, rotMatrix β, rotMatrix_transpose_mul_self α, rotMatrix_det α,
    rotMatrix_transpose_mul_self β, rotMatrix_det β, rP + rM, rP - rM, ?_, ?_⟩
  · have hrP := norm_nonneg zP; have hrM := norm_nonneg zM
    rcases abs_choice (rP - rM) with h | h <;> rw [h] <;> linarith
  · have hC00 : C₀ 0 0 = p + u := by simp [p, u]; ring
    have hC01 : C₀ 0 1 = -q + v := by simp [q, v]; ring
    have hC10 : C₀ 1 0 = q + v := by simp [q, v]; ring
    have hC11 : C₀ 1 1 = p - u := by simp [p, u]; ring
    have hq' : q = -(rP * Real.sin θP) := by linarith
    have hθP : θP = β - α := by ring
    have hθM : θM = α + β := by ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two,
        rotMatrix, Fin.isValue, Fin.zero_eta, Fin.mk_one, Nat.succ_eq_add_one, Nat.reduceAdd,
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
        not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    all_goals rw [hC00, hC01, hC10, hC11, hp, hq', hu, hv, hθP, hθM,
      Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add]
    · ring_nf; rw [hα, hβ]; ring
    · ring
    · ring
    · ring_nf; rw [hα, hβ]; ring

private lemma posSemidef_diag_inv_add_I_omegaBlock {r : ℝ} (hr : 0 < r) :
    ((Matrix.diagonal ![r, r⁻¹]).map Complex.ofReal +
      Complex.I • omegaBlock.map Complex.ofReal).PosSemidef := by
  rw [posSemidef_ofReal_add_I_smul_iff (Matrix.isSymm_diagonal _) omegaBlock_transpose]
  intro w
  let x0 := (w 0).re; let y0 := (w 0).im; let x1 := (w 1).re; let y1 := (w 1).im
  have hre : (star w ⬝ᵥ (Matrix.diagonal ![r, r⁻¹]).map Complex.ofReal *ᵥ w).re =
      r * (x0 ^ 2 + y0 ^ 2) + r⁻¹ * (x1 ^ 2 + y1 ^ 2) := by
    rw [re_dotProduct_mulVec_ofReal]
    simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, x0, y0, x1, y1]; ring
  have hnorm : ‖star w ⬝ᵥ omegaBlock.map Complex.ofReal *ᵥ w‖ = 2 * |x0 * y1 - x1 * y0| := by
    have hskew : (fun i ↦ (w i).re) ⬝ᵥ omegaBlock *ᵥ (fun i ↦ (w i).im) = x0 * y1 - x1 * y0 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, x0, y0, x1, y1]; ring
    rw [dotProduct_mulVec_skew_complex omegaBlock_transpose, hskew, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, Nat.abs_ofNat]
  rw [hre, hnorm]
  have hid : r * (r * (x0 ^ 2 + y0 ^ 2) + r⁻¹ * (x1 ^ 2 + y1 ^ 2)) =
      r ^ 2 * (x0 ^ 2 + y0 ^ 2) + (x1 ^ 2 + y1 ^ 2) := by field_simp [hr.ne']
  have hmul : 2 * r * |x0 * y1 - x1 * y0| ≤ r ^ 2 * (x0 ^ 2 + y0 ^ 2) + (x1 ^ 2 + y1 ^ 2) := by
    rcases abs_choice (x0 * y1 - x1 * y0) with h | h <;> rw [h]
    · nlinarith [sq_nonneg (r * x0 - y1), sq_nonneg (r * y0 + x1)]
    · nlinarith [sq_nonneg (r * x0 + y1), sq_nonneg (r * y0 - x1)]
  nlinarith

private lemma posSemidef_twoByTwo_of_bounds {u v c : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hdet : c ^ 2 ≤ u * v) (x y : ℝ) :
    0 ≤ u * x ^ 2 + 2 * c * x * y + v * y ^ 2 := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have hc0 : c = 0 := by nlinarith [sq_nonneg c]
    rw [hc0]; nlinarith [sq_nonneg y]
  · have hmul : 0 ≤ u * (u * x ^ 2 + 2 * c * x * y + v * y ^ 2) := by
      rw [show u * (u * x ^ 2 + 2 * c * x * y + v * y ^ 2) =
        (u * x + c * y) ^ 2 + (u * v - c ^ 2) * y ^ 2 by ring]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg _))
    nlinarith

private lemma simonInvariant_normalForm (a b c₁ c₂ : ℝ) :
    simonInvariant (a • 1) (b • 1) (Matrix.diagonal ![c₁, c₂]) =
      (a * b - c₁ ^ 2) * (a * b - c₂ ^ 2) + 1 - a ^ 2 - b ^ 2 - 2 * |c₁ * c₂| := by
  rw [simonInvariant_def]
  have ha : (a • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = a ^ 2 := by simp
  have hb : (b • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = b ^ 2 := by simp
  have hc : (Matrix.diagonal ![c₁, c₂]).det = c₁ * c₂ := by simp [Fin.prod_univ_two]
  have htr : ((a • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * omegaBlock * Matrix.diagonal ![c₁, c₂] *
      omegaBlock * (b • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * omegaBlock *
      (Matrix.diagonal ![c₁, c₂])ᵀ * omegaBlock).trace = a * b * (c₁ ^ 2 + c₂ ^ 2) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.diagonal_transpose, Matrix.trace_smul, smul_eq_mul]
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [ha, hb, hc, htr]
  nlinarith [show |c₁ * c₂| ^ 2 = c₁ ^ 2 * c₂ ^ 2 by rw [sq_abs]; ring]

private lemma normalForm_separable {a b c₁ c₂ : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : |c₂| ≤ c₁) (hpd : c₁ ^ 2 < a * b)
    (hsimon : 0 ≤ simonInvariant (a • 1) (b • 1) (Matrix.diagonal ![c₁, c₂])) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ r ≤ a ∧ r⁻¹ ≤ a ∧ s ≤ b ∧ s⁻¹ ≤ b ∧
      c₁ ^ 2 ≤ (a - r) * (b - s) ∧ c₂ ^ 2 ≤ (a - r⁻¹) * (b - s⁻¹) := by
  have hc1_nn : 0 ≤ c₁ := (abs_nonneg c₂).trans hc
  let k₂ : ℝ := |c₂|; have hk2_sq : k₂ ^ 2 = c₂ ^ 2 := sq_abs c₂
  have habs_prod : |c₁ * c₂| = c₁ * k₂ := by rw [abs_mul, abs_of_nonneg hc1_nn]
  let D : ℝ := (a * b - c₁ ^ 2) * (a * b - k₂ ^ 2) + 1 - a ^ 2 - b ^ 2
  have hD_ge : 2 * c₁ * k₂ ≤ D := by
    have hs := hsimon; rw [simonInvariant_normalForm, habs_prod, ← hk2_sq] at hs
    dsimp only [D]; linarith
  have hD_nn : 0 ≤ D := by nlinarith [abs_nonneg c₂]
  by_cases hc1_zero : c₁ = 0
  · have hc2_zero : c₂ = 0 := abs_eq_zero.mp (le_antisymm (hc1_zero ▸ hc) (abs_nonneg c₂))
    exact ⟨1, 1, one_pos, one_pos, ha, by simpa using ha, hb, by simpa using hb,
      by rw [hc1_zero]; nlinarith,
      by rw [hc2_zero]; simpa using mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)⟩
  · have hc1_pos : 0 < c₁ := lt_of_le_of_ne hc1_nn (Ne.symm hc1_zero)
    have hb_gt_one : 1 < b := by
      rcases eq_or_lt_of_le hb with rfl | hgt
      · have hD_eq : D = -(a * c₁ ^ 2 + (a - c₁ ^ 2) * k₂ ^ 2) := by dsimp only [D]; ring
        nlinarith [sq_pos_of_pos hc1_pos, sq_nonneg k₂]
      · exact hgt
    have hb2_pos : 0 < b ^ 2 - 1 := by nlinarith
    let Aq := a * (b ^ 2 - 1) - b * k₂ ^ 2; let Bq := D + 2 * (b ^ 2 - 1)
    let Cq := a * (b ^ 2 - 1) - b * c₁ ^ 2
    have hAq_pos : 0 < Aq := by
      have hk2_le_c1 : k₂ ^ 2 ≤ c₁ ^ 2 := by nlinarith [abs_nonneg c₂]
      have hfactor_pos : 0 < a * b - k₂ ^ 2 := by linarith
      have hsq_ge : a ^ 2 + b ^ 2 - 1 ≤ (a * b - k₂ ^ 2) ^ 2 := by
        dsimp only [D] at hD_nn; nlinarith
      have hsq : a ^ 2 < (a * b - k₂ ^ 2) ^ 2 := by nlinarith [hb_gt_one]
      have hlt : a < a * b - k₂ ^ 2 := by nlinarith [ha, hfactor_pos, hsq]
      have h1 : 0 < b * ((a * b - k₂ ^ 2) - a) := mul_pos (by linarith) (by linarith)
      have h2 : 0 < a * b - a := by nlinarith [ha, hb_gt_one]
      have hdiff : Aq = b * ((a * b - k₂ ^ 2) - a) + (a * b - a) := by dsimp only [Aq]; ring
      linarith
    let r : ℝ := Bq / (2 * Aq)
    have hr_ge_inv_a : 1 / a ≤ r := by
      have hnn : 0 ≤ a * Bq - 2 * Aq := by
        rw [show a * Bq - 2 * Aq = a * D + 2 * b * k₂ ^ 2 by dsimp only [Aq, Bq, D]; ring]
        positivity
      rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
    have hr_pos : 0 < r := lt_of_lt_of_le (div_pos one_pos (by linarith)) hr_ge_inv_a
    have hr_lt_upper : r < a - c₁ ^ 2 / b := by
      have hpos : 0 < 2 * Aq * (a * b - c₁ ^ 2) - b * Bq := by
        rw [show 2 * Aq * (a * b - c₁ ^ 2) - b * Bq = b * D + 2 * a * c₁ ^ 2 by
          dsimp only [Aq, Bq, D]; ring]
        exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hD_nn) (by positivity)
      have hlt1 : Bq / (2 * Aq) < (a * b - c₁ ^ 2) / b := by
        rw [div_lt_div_iff₀ (by positivity) (by linarith)]; linarith
      rwa [← show (a * b - c₁ ^ 2) / b = a - c₁ ^ 2 / b by field_simp [show b ≠ 0 by linarith]]
    have har_pos : 0 < a - r := by
      have := div_pos (sq_pos_of_pos hc1_pos) (by linarith : 0 < b); linarith
    have hrinv_le_a : r⁻¹ ≤ a := by
      rw [inv_le_iff_one_le_mul₀ hr_pos, mul_comm]
      exact (div_le_iff₀ (by linarith : 0 < a)).mp hr_ge_inv_a
    let s : ℝ := b - c₁ ^ 2 / (a - r)
    have hs_ge_inv_b : 1 / b ≤ s := by
      have hnn : 0 ≤ 2 * Aq * Cq - (b ^ 2 - 1) * Bq := by
        rw [show 2 * Aq * Cq - (b ^ 2 - 1) * Bq = (b ^ 2 - 1) * D + 2 * c₁ ^ 2 * k₂ ^ 2 by
          dsimp only [Aq, Bq, Cq, D]; ring]
        positivity
      have h1 : (b ^ 2 - 1) * r ≤ Cq := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
      have h2 : b * c₁ ^ 2 ≤ (b ^ 2 - 1) * (a - r) := by
        have hCq : Cq = a * (b ^ 2 - 1) - b * c₁ ^ 2 := rfl; linarith
      have h3 : c₁ ^ 2 / (a - r) ≤ (b ^ 2 - 1) / b := by
        rw [div_le_div_iff₀ har_pos (by linarith)]; linarith
      have h4 : b - (b ^ 2 - 1) / b = 1 / b := by field_simp [show b ≠ 0 by linarith]; ring
      dsimp only [s]; linarith
    have hs_pos : 0 < s := lt_of_lt_of_le (div_pos one_pos (by linarith)) hs_ge_inv_b
    have hs_le_b : s ≤ b := by
      have hpos : 0 ≤ c₁ ^ 2 / (a - r) := div_nonneg (sq_nonneg c₁) har_pos.le
      dsimp only [s]; linarith
    have hsinv_le_b : s⁻¹ ≤ b := by
      rw [inv_le_iff_one_le_mul₀ hs_pos, mul_comm]
      exact (div_le_iff₀ (by linarith : 0 < b)).mp hs_ge_inv_b
    have hq_eq : (a - r) * (b - s) = c₁ ^ 2 := by
      dsimp only [s]; rw [sub_sub_cancel]; exact mul_div_cancel₀ _ har_pos.ne'
    have hp_ge : c₂ ^ 2 ≤ (a - r⁻¹) * (b - s⁻¹) := by
      have hdisc_nn : 0 ≤ Bq ^ 2 - 4 * Aq * Cq := by
        rw [show Bq ^ 2 - 4 * Aq * Cq = (D - 2 * c₁ * k₂) * (D + 2 * c₁ * k₂) by
          dsimp only [Aq, Bq, Cq, D]; ring]
        exact mul_nonneg (by linarith) (by nlinarith [abs_nonneg c₂])
      have hquad_nn : 0 ≤ -Aq * r ^ 2 + Bq * r - Cq := by
        rw [show -Aq * r ^ 2 + Bq * r - Cq = (Bq ^ 2 - 4 * Aq * Cq) / (4 * Aq) by
          dsimp only [r]; field_simp [hAq_pos.ne']; ring]
        exact div_nonneg hdisc_nn (by positivity)
      have hscale : r * s * (a - r) * ((a - r⁻¹) * (b - s⁻¹) - c₂ ^ 2) =
          -Aq * r ^ 2 + Bq * r - Cq := by
        have hr_ne : r ≠ 0 := hr_pos.ne'; have hs_ne : s ≠ 0 := hs_pos.ne'
        have har_ne : a - r ≠ 0 := har_pos.ne'
        rw [← hk2_sq]; field_simp; dsimp only [s]; field_simp
        dsimp only [Aq, Bq, Cq, D]; ring
      have hdiff_nn : 0 ≤ (a - r⁻¹) * (b - s⁻¹) - c₂ ^ 2 :=
        nonneg_of_mul_nonneg_right (by linarith [hquad_nn, hscale])
          (mul_pos (mul_pos hr_pos hs_pos) har_pos)
      linarith
    exact ⟨r, s, hr_pos, hs_pos, sub_nonneg.mp har_pos.le, hrinv_le_a, hs_le_b, hsinv_le_b,
      hq_eq.ge, hp_ge⟩

private lemma det_eq_one_symp_mul_omegaBlock {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.det = 1) :
    Kᵀ * omegaBlock * K = omegaBlock := by
  ext i j
  have hdet : K 0 0 * K 1 1 - K 0 1 * K 1 0 = 1 := by simpa [Matrix.det_fin_two] using hK
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ring
  · linear_combination hdet
  · linear_combination -hdet
  · ring

private lemma gaussianState_finOne_cong_diag {r : ℝ} (hr : 0 < r)
    {T : Matrix (Fin 2) (Fin 2) ℝ} (hT : T.det = 1) :
    ∃ σ : GaussianState (Fin 1),
      σ.cov = ((T⁻¹)ᵀ * Matrix.diagonal ![r, r⁻¹] * T⁻¹).submatrix Prod.snd Prod.snd := by
  have hTinv_det : (T⁻¹).det = 1 := by
    have h := congrArg Matrix.det (Matrix.mul_nonsing_inv T (hT.symm ▸ isUnit_one))
    rwa [Matrix.det_mul, hT, one_mul, Matrix.det_one] at h
  let A := (T⁻¹)ᵀ * Matrix.diagonal ![r, r⁻¹] * T⁻¹
  have hAsymm : A.IsSymm := by
    simp only [A, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose,
      (Matrix.isSymm_diagonal ![r, r⁻¹]).eq, Matrix.mul_assoc]
  have hAunc : (A.map Complex.ofReal + Complex.I • omegaBlock.map Complex.ofReal).PosSemidef := by
    simpa only [det_eq_one_symp_mul_omegaBlock hTinv_det] using
      posSemidef_ofReal_add_I_smul_cong T⁻¹ (posSemidef_diag_inv_add_I_omegaBlock hr)
  let e : Fin 1 × Fin 2 ≃ Fin 2 :=
    { toFun := Prod.snd, invFun := fun a ↦ (0, a),
      left_inv := fun ⟨i, a⟩ ↦ by fin_cases i; rfl, right_inv := fun _ ↦ rfl }
  have hsymp : sympForm (Fin 1) = omegaBlock.submatrix e e := by
    ext ⟨i, a⟩ ⟨j, b⟩; fin_cases i; fin_cases j; simp [e]
  exact ⟨⟨A.submatrix e e, 0, by ext ⟨i, a⟩ ⟨j, b⟩; exact hAsymm.apply a b, by
    rw [hsymp]; exact (posSemidef_ofReal_add_I_smul_submatrix_iff e).mpr hAunc⟩, rfl⟩

private lemma one_le_scale_of_block_unc {ρ' : GaussianState (Fin 1 ⊕ Fin 1)} {a : ℝ}
    (f : Fin 2 → (Fin 1 ⊕ Fin 1) × Fin 2) (hf_inj : Function.Injective f)
    (hcov : ρ'.cov.submatrix f f = a • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (hsymp : (sympForm (Fin 1 ⊕ Fin 1)).submatrix f f = omegaBlock) : 1 ≤ a := by
  have hAunc' : ((a • (1 : Matrix (Fin 2) (Fin 2) ℝ)).map Complex.ofReal +
      Complex.I • omegaBlock.map Complex.ofReal).PosSemidef := by
    convert ρ'.uncertainty.submatrix f using 1; rw [← hcov, ← hsymp]; ext i j; simp
  have hdet := one_le_det_of_posDef_add_I_smul_omegaBlock
    (hcov ▸ ρ'.cov_posDef.submatrix hf_inj) hAunc'
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hdet
  nlinarith [show 0 < a by
    have h := posDef_zero_zero_pos (hcov ▸ ρ'.cov_posDef.submatrix hf_inj); simpa using h]

/-- **Simon–Werner–Wolf criterion**: a two-mode bosonic Gaussian state `ρ` on `Fin 1 ⊕ Fin 1` is
Gaussian separable (`IsGaussianSeparable`) if and only if it has positive partial transpose
(`IsPPT`). -/
theorem GaussianState.isGaussianSeparable_fin_one_iff_isPPT (ρ : GaussianState (Fin 1 ⊕ Fin 1)) :
    ρ.IsGaussianSeparable ↔ ρ.IsPPT := by
  refine ⟨fun h ↦ h.isPPT, fun hPPT ↦ ?_⟩
  let A := covBlockA ρ.cov; let B := covBlockB ρ.cov; let C := covBlockC ρ.cov
  have hA_pos : A.PosDef :=
    ρ.cov_posDef.submatrix (e := fun a ↦ (Sum.inl 0, a)) fun _ _ h ↦ by simpa using h
  have hB_pos : B.PosDef :=
    ρ.cov_posDef.submatrix (e := fun a ↦ (Sum.inr 0, a)) fun _ _ h ↦ by simpa using h
  obtain ⟨S₁, hS₁_det, hS₁_eq⟩ := exists_sl2_congruence_smul_one_of_posDef hA_pos
  obtain ⟨S₂, hS₂_det, hS₂_eq⟩ := exists_sl2_congruence_smul_one_of_posDef hB_pos
  let a := Real.sqrt A.det; let b := Real.sqrt B.det
  obtain ⟨R₁, R₂, hR₁_orth, hR₁_det, hR₂_orth, hR₂_det, c₁, c₂, hc_le, hC_svd⟩ :=
    exists_so2_svd (S₁ᵀ * C * S₂)
  let T₁ := S₁ * R₁; let T₂ := S₂ * R₂
  have hT₁_det : T₁.det = 1 := by simp [T₁, hS₁_det, hR₁_det]
  have hT₂_det : T₂.det = 1 := by simp [T₂, hS₂_det, hR₂_det]
  have hA' : T₁ᵀ * A * T₁ = a • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [show T₁ᵀ * A * T₁ = R₁ᵀ * (S₁ᵀ * A * S₁) * R₁ by simp [T₁, Matrix.mul_assoc], hS₁_eq]
    simp [a, hR₁_orth]
  have hB' : T₂ᵀ * B * T₂ = b • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [show T₂ᵀ * B * T₂ = R₂ᵀ * (S₂ᵀ * B * S₂) * R₂ by simp [T₂, Matrix.mul_assoc], hS₂_eq]
    simp [b, hR₂_orth]
  have hC' : T₁ᵀ * C * T₂ = Matrix.diagonal ![c₁, c₂] := by
    rw [show T₁ᵀ * C * T₂ = R₁ᵀ * (S₁ᵀ * C * S₂) * R₂ by simp [T₁, T₂, Matrix.mul_assoc], hC_svd]
  have hCt' : T₂ᵀ * Cᵀ * T₁ = Matrix.diagonal ![c₁, c₂] := by
    simpa [Matrix.transpose_mul, Matrix.mul_assoc] using congrArg Matrix.transpose hC'
  let Kblk := Matrix.fromBlocks T₁ 0 0 T₂
  let K := Kblk.submatrix twoModeBlockEquiv twoModeBlockEquiv
  have hK_diag : ∀ X Y : Matrix (Fin 2) (Fin 2) ℝ,
      T₁ᵀ * X * T₁ = X → T₂ᵀ * Y * T₂ = Y →
      Kᵀ * (Matrix.fromBlocks X 0 0 Y).submatrix twoModeBlockEquiv twoModeBlockEquiv * K =
        (Matrix.fromBlocks X 0 0 Y).submatrix twoModeBlockEquiv twoModeBlockEquiv :=
    fun X Y hX hY ↦ by
      simp only [K, Matrix.transpose_submatrix, submatrix_equiv_mul, Kblk,
        Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.transpose_zero,
        Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hX, hY]
  have hK_symp : Kᵀ * sympForm (Fin 1 ⊕ Fin 1) * K = sympForm (Fin 1 ⊕ Fin 1) := by
    rw [show sympForm (Fin 1 ⊕ Fin 1) =
        (Matrix.fromBlocks omegaBlock 0 0 omegaBlock).submatrix
          twoModeBlockEquiv twoModeBlockEquiv by
      rw [← sympForm_submatrix_twoModeBlockEquiv]; ext; simp]
    exact hK_diag _ _ (det_eq_one_symp_mul_omegaBlock hT₁_det)
      (det_eq_one_symp_mul_omegaBlock hT₂_det)
  have hK_sympPT : Kᵀ * sympFormPT (Fin 1) (Fin 1) * K = sympFormPT (Fin 1) (Fin 1) := by
    rw [show sympFormPT (Fin 1) (Fin 1) =
        (Matrix.fromBlocks omegaBlock 0 0 (-omegaBlock)).submatrix
          twoModeBlockEquiv twoModeBlockEquiv by
      rw [← sympFormPT_submatrix_twoModeBlockEquiv]; ext; simp]
    exact hK_diag _ _ (det_eq_one_symp_mul_omegaBlock hT₁_det) (by
      rw [Matrix.mul_neg, Matrix.neg_mul, det_eq_one_symp_mul_omegaBlock hT₂_det])
  let Γ' := Kᵀ * ρ.cov * K
  have hΓ'_symm : Γ'.IsSymm := by
    simp only [Γ', Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, ρ.isSymm.eq,
      Matrix.mul_assoc]
  let ρ' : GaussianState (Fin 1 ⊕ Fin 1) := ⟨Γ', 0, hΓ'_symm, by
    rw [← hK_symp]; exact posSemidef_ofReal_add_I_smul_cong K ρ.uncertainty⟩
  have hρ'_PPT : ρ'.IsPPT := by
    rw [GaussianState.isPPT_iff_sympFormPT, ← hK_sympPT]
    exact posSemidef_ofReal_add_I_smul_cong K (ρ.isPPT_iff_sympFormPT.mp hPPT)
  have hKsub : K.submatrix twoModeBlockEquiv.symm twoModeBlockEquiv.symm = Kblk := by
    ext p q; simp [K]
  let normBlk := Matrix.fromBlocks (a • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (Matrix.diagonal ![c₁, c₂]) (Matrix.diagonal ![c₁, c₂]) (b • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  have hΓ'_blk : Γ'.submatrix twoModeBlockEquiv.symm twoModeBlockEquiv.symm = normBlk := by
    have h1 : Γ'.submatrix twoModeBlockEquiv.symm twoModeBlockEquiv.symm =
        Kblkᵀ * Matrix.fromBlocks A C Cᵀ B * Kblk := by
      rw [← submatrix_twoModeBlockEquiv_eq_fromBlocks ρ.cov ρ.isSymm]
      simp only [Γ', ← submatrix_equiv_mul, ← Matrix.transpose_submatrix, hKsub]
    rw [h1]; simp [normBlk, Kblk, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      hA', hB', hC', hCt']
  have hcovA' : covBlockA ρ'.cov = a • 1 := by
    ext i j; simpa [ρ', twoModeBlockEquiv, normBlk] using
      congrFun (congrFun hΓ'_blk (Sum.inl i)) (Sum.inl j)
  have hcovB' : covBlockB ρ'.cov = b • 1 := by
    ext i j; simpa [ρ', twoModeBlockEquiv, normBlk] using
      congrFun (congrFun hΓ'_blk (Sum.inr i)) (Sum.inr j)
  have hcovC' : covBlockC ρ'.cov = Matrix.diagonal ![c₁, c₂] := by
    ext i j; simpa [ρ', twoModeBlockEquiv, normBlk] using
      congrFun (congrFun hΓ'_blk (Sum.inl i)) (Sum.inr j)
  have hsimon' : 0 ≤ simonInvariant (a • 1) (b • 1) (Matrix.diagonal ![c₁, c₂]) := by
    have hs := (GaussianState.isPPT_fin_one_iff_simon ρ').mp hρ'_PPT
    rwa [hcovA', hcovB', hcovC'] at hs
  have ha_ge : 1 ≤ a := one_le_scale_of_block_unc (fun k ↦ (Sum.inl 0, k))
    (fun _ _ h ↦ by simpa using h) (by ext i j; simpa using congrFun (congrFun hcovA' i) j)
    (by ext i j; simp)
  have hb_ge : 1 ≤ b := one_le_scale_of_block_unc (fun k ↦ (Sum.inr 0, k))
    (fun _ _ h ↦ by simpa using h) (by ext i j; simpa using congrFun (congrFun hcovB' i) j)
    (by ext i j; simp)
  have hc1_pd : c₁ ^ 2 < a * b := by
    let x : Fin 2 ⊕ Fin 2 → ℝ := fun | Sum.inl 0 => b | Sum.inr 0 => -c₁ | _ => 0
    have hx_ne : x ≠ 0 := fun hx ↦ by
      have h0 := congrFun hx (Sum.inl 0); simp only [x, Pi.zero_apply] at h0; linarith
    have hpd' : normBlk.PosDef :=
      hΓ'_blk ▸ ρ'.cov_posDef.submatrix twoModeBlockEquiv.symm.injective
    have hpos := hpd'.dotProduct_mulVec_pos hx_ne
    have hval : star x ⬝ᵥ normBlk *ᵥ x = b * (a * b - c₁ ^ 2) := by
      simp [x, normBlk, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two]; ring
    rw [hval] at hpos; nlinarith [show 0 < b by linarith]
  obtain ⟨r, s, hr_pos, hs_pos, hra, hria, hsb, hsib, hq_le, hp_le⟩ :=
    normalForm_separable ha_ge hb_ge hc_le hc1_pd hsimon'
  let A₀ := Matrix.diagonal ![r, r⁻¹]; let B₀ := Matrix.diagonal ![s, s⁻¹]
  let sepBlk := Matrix.fromBlocks A₀ 0 0 B₀
  obtain ⟨ρA, hρA⟩ := gaussianState_finOne_cong_diag hr_pos hT₁_det
  obtain ⟨ρB, hρB⟩ := gaussianState_finOne_cong_diag hs_pos hT₂_det
  refine ⟨ρA, ρB, ?_⟩
  have hnorm_psd : (normBlk - sepBlk).PosSemidef := by
    have hsymm : (normBlk - sepBlk).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_sub]; simp [normBlk, sepBlk, A₀, B₀, Matrix.fromBlocks_transpose]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨hsymm, fun z ↦ ?_⟩
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
    have hexp : z ⬝ᵥ normBlk *ᵥ z - z ⬝ᵥ sepBlk *ᵥ z =
        ((a - r) * z (Sum.inl 0) ^ 2 + 2 * c₁ * z (Sum.inl 0) * z (Sum.inr 0) +
          (b - s) * z (Sum.inr 0) ^ 2) +
        ((a - r⁻¹) * z (Sum.inl 1) ^ 2 + 2 * c₂ * z (Sum.inl 1) * z (Sum.inr 1) +
          (b - s⁻¹) * z (Sum.inr 1) ^ 2) := by
      simp [normBlk, sepBlk, A₀, B₀, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
        Fin.sum_univ_two]; ring
    rw [hexp]; exact add_nonneg
      (posSemidef_twoByTwo_of_bounds (sub_nonneg.mpr hra) (sub_nonneg.mpr hsb) hq_le _ _)
      (posSemidef_twoByTwo_of_bounds (sub_nonneg.mpr hria) (sub_nonneg.mpr hsib) hp_le _ _)
  let KinvBlk := Matrix.fromBlocks T₁⁻¹ 0 0 T₂⁻¹
  have hprod_sub : ((ρA.prod ρB).cov).submatrix twoModeBlockEquiv.symm twoModeBlockEquiv.symm =
      KinvBlkᵀ * sepBlk * KinvBlk := by
    have hL : ((ρA.prod ρB).cov).submatrix twoModeBlockEquiv.symm twoModeBlockEquiv.symm =
        Matrix.fromBlocks ((T₁⁻¹)ᵀ * A₀ * T₁⁻¹) 0 0 ((T₂⁻¹)ᵀ * B₀ * T₂⁻¹) := by
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [twoModeBlockEquiv, hρA, hρB, A₀, B₀]
    rw [hL]; simp [sepBlk, KinvBlk, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  have hcov_sub : ρ.cov.submatrix twoModeBlockEquiv.symm twoModeBlockEquiv.symm =
      KinvBlkᵀ * normBlk * KinvBlk := by
    have h1 : Γ'.submatrix twoModeBlockEquiv.symm twoModeBlockEquiv.symm =
        Kblkᵀ * (ρ.cov.submatrix twoModeBlockEquiv.symm twoModeBlockEquiv.symm) * Kblk := by
      simp only [Γ', ← submatrix_equiv_mul, ← Matrix.transpose_submatrix, hKsub]
    have hKI : Kblk * KinvBlk = 1 := by
      simp [Kblk, KinvBlk, Matrix.fromBlocks_multiply,
        Matrix.mul_nonsing_inv T₁ (hT₁_det.symm ▸ isUnit_one),
        Matrix.mul_nonsing_inv T₂ (hT₂_det.symm ▸ isUnit_one), Matrix.fromBlocks_one]
    have hIKt : KinvBlkᵀ * Kblkᵀ = 1 := by rw [← Matrix.transpose_mul, hKI, Matrix.transpose_one]
    rw [← hΓ'_blk, h1]; simp only [← Matrix.mul_assoc, hIKt, Matrix.one_mul]
    simp only [Matrix.mul_assoc, hKI, Matrix.mul_one]
  have hdiff_blk : ((ρ.cov - (ρA.prod ρB).cov).submatrix
      twoModeBlockEquiv.symm twoModeBlockEquiv.symm).PosSemidef := by
    have hsub : (ρ.cov - (ρA.prod ρB).cov).submatrix
          twoModeBlockEquiv.symm twoModeBlockEquiv.symm =
        KinvBlkᵀ * (normBlk - sepBlk) * (KinvBlkᵀ)ᴴ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
      change ρ.cov.submatrix _ _ - (ρA.prod ρB).cov.submatrix _ _ = _
      rw [hcov_sub, hprod_sub]; simp only [Matrix.mul_sub, Matrix.sub_mul]
    rw [hsub]; exact hnorm_psd.mul_mul_conjTranspose_same KinvBlkᵀ
  convert hdiff_blk.submatrix twoModeBlockEquiv; ext p q; simp

end WernerWolfSufficiency

end QuantumInformation
