module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Centered Discrete Fourier Transform and Kronecker Harmonic Balance Operators

This module develops the discrete spectral collocation calculus on centered $(2M+1)$-point
trigonometric grids in `PaperLib.Dynamics`, under standard Lean axioms, including:

- Centered harmonic mode indexing $\kappa_M(i) = i - M$, the mode-reversal involution
  $\sigma_M(i) = 2M - i$, collocation sample instants $t_n = \kappa_M(n) T / (2M + 1)$, and
  angular frequencies $\omega_p = 2\pi \kappa_M(p) / T$.
- The symmetric $(2M+1) \times (2M+1)$ centered Vandermonde discrete Fourier transform (DFT)
  matrix $S_M$, its scaled conjugate inverse $S_M^{-1}$, diagonal spectral differentiation
  $L_M(T, \mu)$ and delay-shift $\Gamma_M(T, \tau)$ multipliers, and generic block-diagonal
  matrices `PaperLib.Dynamics.blockDiagMatrix`.
- Complex symmetry $S_M^{\mathsf{T}} = S_M$, exact two-sided DFT inversion
  $S_M S_M^{-1} = I_{2M+1} = S_M^{-1} S_M$, and the transpose mode-reversal identity
  $S_M^{\mathsf{T}} S_M = (2M + 1) J_{\mathrm{rev}}$.
- Trigonometric polynomial evaluation `PaperLib.Dynamics.trigPolyEval`, Hermitian reality
  characterization, termwise differentiation, Kronecker synthesis/analysis, spectral
  differentiation, and spectral delay/advance identities on collocation grids.
- Row-transpose mode-reversal identities for right-multiplied Kronecker spectral operators.

## Main definitions

* `PaperLib.Dynamics.centeredModeIndex`, `PaperLib.Dynamics.revCenteredMode`,
  `PaperLib.Dynamics.revCenteredModeEquiv`, `PaperLib.Dynamics.hbSampleTime`,
  `PaperLib.Dynamics.hbHarmonicFreq`: centered mode indexing, reversal involution, and
  collocation grid.
* `PaperLib.Dynamics.centeredDFT`, `PaperLib.Dynamics.centeredDFTInv`,
  `PaperLib.Dynamics.hbDiffDiag`, `PaperLib.Dynamics.hbDelayDiag`,
  `PaperLib.Dynamics.blockDiagMatrix`: Vandermonde DFT matrices, spectral multipliers, and
  block-diagonal operators.
* `PaperLib.Dynamics.trigPolyEval`: evaluation of a $\mathbb{C}^m$-valued centered trigonometric
  polynomial.

## Main results

* `PaperLib.Dynamics.centeredDFT_transpose`, `PaperLib.Dynamics.centeredDFTInv_transpose`,
  `PaperLib.Dynamics.centeredDFT_mul_centeredDFTInv`,
  `PaperLib.Dynamics.centeredDFTInv_mul_centeredDFT`,
  `PaperLib.Dynamics.centeredDFT_transpose_mul_centeredDFT`: DFT symmetry, exact two-sided
  inversion, and mode-reversal transpose product.
* `PaperLib.Dynamics.trigPolyEval_im_eq_zero`, `PaperLib.Dynamics.trigPolyEval_real_iff`,
  `PaperLib.Dynamics.hasDerivAt_trigPolyEval`, `PaperLib.Dynamics.deriv_trigPolyEval`: Hermitian
  reality characterization and termwise differentiation of centered trigonometric polynomials.
* `PaperLib.Dynamics.hbSample_eq_kronecker_mulVec`,
  `PaperLib.Dynamics.hbCoeffs_eq_kronecker_mulVec`,
  `PaperLib.Dynamics.hbCoeffs_eq_kronecker_mulVec_of_sample`,
  `PaperLib.Dynamics.hbDiff_kronecker_mulVec`, `PaperLib.Dynamics.hbDelay_kronecker_mulVec`,
  `PaperLib.Dynamics.hbAdvance_kronecker_mulVec`: Kronecker synthesis/analysis, spectral
  differentiation, and spectral delay/advance identities on collocation grids.
* `PaperLib.Dynamics.hbRowTranspose_inv_diagonal_mul`,
  `PaperLib.Dynamics.hbRowTranspose_fwd_diagonal_mul`,
  `PaperLib.Dynamics.hbRowTranspose_diagonal_mul`: row-transpose mode-reversal identities.

## References

* W. L. Briggs and V. E. Henson, *The DFT: An Owner's Manual for the Discrete Fourier Transform*,
  Society for Industrial and Applied Mathematics, 1995, doi:10.1137/1.9781611971514.
* M. Krack and J. Gross, *Harmonic Balance for Nonlinear Vibration Problems*, Mathematical
  Engineering, Springer, 2019, doi:10.1007/978-3-030-14023-6.
* R. Nicks, R. Allen, and S. Coombes, *Phase and amplitude responses for delay equations using
  harmonic balance*, Physical Review E **110** (2024), L012202,
  doi:10.1103/physreve.110.l012202.
-/

public section

open scoped Matrix Kronecker

namespace PaperLib.Dynamics

/-! ### Centered Harmonic Mode Indexing and Grid Frequencies -/

/-- Centered integer harmonic mode index $\kappa_M(i) = i - M \in \{-M, \dots, M\}$ for
$i \in \{0, \dots, 2M\}$. -/
def centeredModeIndex (M : ℕ) (i : Fin (2 * M + 1)) : ℤ :=
  (i : ℤ) - M

theorem centeredModeIndex_def (M : ℕ) (i : Fin (2 * M + 1)) :
    centeredModeIndex M i = (i : ℤ) - M := by rfl

/-- The centered mode index map $i \mapsto i - M$ is injective on `Fin (2 * M + 1)`. -/
theorem centeredModeIndex_injective (M : ℕ) :
    Function.Injective (centeredModeIndex M) := by
  intro i j hij
  ext
  simp only [centeredModeIndex] at hij
  omega

@[simp]
theorem centeredModeIndex_eq_iff (M : ℕ) (i j : Fin (2 * M + 1)) :
    centeredModeIndex M i = centeredModeIndex M j ↔ i = j :=
  (centeredModeIndex_injective M).eq_iff

/-- Mode-reversal involution $\sigma_M(i) = 2M - i$ on $\{0, \dots, 2M\}$, satisfying
$\kappa_M(\sigma_M(i)) = -\kappa_M(i)$. -/
def revCenteredMode (M : ℕ) (i : Fin (2 * M + 1)) : Fin (2 * M + 1) :=
  ⟨2 * M - i.1, by omega⟩

theorem revCenteredMode_def (M : ℕ) (i : Fin (2 * M + 1)) :
    revCenteredMode M i = ⟨2 * M - i.1, by omega⟩ := by rfl

@[simp]
theorem val_revCenteredMode (M : ℕ) (i : Fin (2 * M + 1)) :
    (revCenteredMode M i : ℕ) = 2 * M - i.1 := by rfl

/-- Mode reversal $\sigma_M$ is an involution on `Fin (2 * M + 1)`. -/
@[simp, grind =]
theorem revCenteredMode_revCenteredMode (M : ℕ) (i : Fin (2 * M + 1)) :
    revCenteredMode M (revCenteredMode M i) = i := by
  ext
  simp only [val_revCenteredMode]
  omega

/-- Reversing the centered mode negates its signed integer index:
$\kappa_M(\sigma_M(i)) = -\kappa_M(i)$. -/
@[simp, grind =]
theorem centeredModeIndex_revCenteredMode (M : ℕ) (i : Fin (2 * M + 1)) :
    centeredModeIndex M (revCenteredMode M i) = -centeredModeIndex M i := by
  simp only [centeredModeIndex, val_revCenteredMode]
  omega

/-- Mode reversal $\sigma_M$ is injective on `Fin (2 * M + 1)`. -/
theorem revCenteredMode_injective (M : ℕ) :
    Function.Injective (revCenteredMode M) := by
  intro i j hij
  simpa using congrArg (revCenteredMode M) hij

@[simp]
theorem revCenteredMode_eq_iff (M : ℕ) (i j : Fin (2 * M + 1)) :
    revCenteredMode M i = revCenteredMode M j ↔ i = j :=
  (revCenteredMode_injective M).eq_iff

theorem eq_revCenteredMode_iff (M : ℕ) (i j : Fin (2 * M + 1)) :
    i = revCenteredMode M j ↔ revCenteredMode M i = j :=
  ⟨fun h ↦ by subst h; simp, fun h ↦ by subst h; simp⟩

/-- Self-inverse permutation on `Fin (2 * M + 1)` induced by `revCenteredMode M`. -/
def revCenteredModeEquiv (M : ℕ) : Fin (2 * M + 1) ≃ Fin (2 * M + 1) where
  toFun := revCenteredMode M
  invFun := revCenteredMode M
  left_inv := revCenteredMode_revCenteredMode M
  right_inv := revCenteredMode_revCenteredMode M

@[simp]
theorem revCenteredModeEquiv_apply (M : ℕ) (i : Fin (2 * M + 1)) :
    revCenteredModeEquiv M i = revCenteredMode M i := by rfl

/-- Centered collocation sample instant $t_n = \kappa_M(n) T / (2M + 1)$. -/
noncomputable def hbSampleTime (T : ℝ) (M : ℕ) (n : Fin (2 * M + 1)) : ℝ :=
  (centeredModeIndex M n : ℝ) * T / (2 * M + 1 : ℝ)

theorem hbSampleTime_def (T : ℝ) (M : ℕ) (n : Fin (2 * M + 1)) :
    hbSampleTime T M n = (centeredModeIndex M n : ℝ) * T / (2 * M + 1 : ℝ) := by rfl

@[simp, grind =]
theorem hbSampleTime_revCenteredMode (T : ℝ) (M : ℕ) (n : Fin (2 * M + 1)) :
    hbSampleTime T M (revCenteredMode M n) = -hbSampleTime T M n := by
  simp only [hbSampleTime, centeredModeIndex_revCenteredMode, Int.cast_neg]
  ring

/-- Centered harmonic angular frequency $\omega_p = 2\pi \kappa_M(p) / T$. -/
noncomputable def hbHarmonicFreq (T : ℝ) (M : ℕ) (p : Fin (2 * M + 1)) : ℝ :=
  2 * Real.pi * (centeredModeIndex M p : ℝ) / T

theorem hbHarmonicFreq_def (T : ℝ) (M : ℕ) (p : Fin (2 * M + 1)) :
    hbHarmonicFreq T M p = 2 * Real.pi * (centeredModeIndex M p : ℝ) / T := by rfl

/-- Reversing the harmonic mode negates the angular frequency:
$\omega_{\sigma_M(p)} = -\omega_p$. -/
@[simp, grind =]
theorem hbHarmonicFreq_revCenteredMode (T : ℝ) (M : ℕ) (p : Fin (2 * M + 1)) :
    hbHarmonicFreq T M (revCenteredMode M p) = -hbHarmonicFreq T M p := by
  simp only [hbHarmonicFreq, centeredModeIndex_revCenteredMode, Int.cast_neg]
  ring

theorem hbHarmonicFreq_mul_hbSampleTime {T : ℝ} (hT : T ≠ 0) (M : ℕ)
    (n p : Fin (2 * M + 1)) :
    hbHarmonicFreq T M p * hbSampleTime T M n =
      2 * Real.pi * (centeredModeIndex M n : ℝ) * (centeredModeIndex M p : ℝ) /
        (2 * M + 1 : ℝ) := by
  simp only [hbHarmonicFreq, hbSampleTime]
  field_simp [hT]

/-! ### Centered Vandermonde DFT Matrix and Kronecker Block Operators -/

/-- Centered $(2M+1) \times (2M+1)$ symmetric Vandermonde DFT matrix with entries
$(S_M)_{n, p} = \exp(2\pi i \kappa_M(n) \kappa_M(p) / (2M + 1))$. -/
noncomputable def centeredDFT (M : ℕ) :
    Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℂ :=
  Matrix.of fun n p ↦
    Complex.exp (2 * Real.pi * Complex.I * (centeredModeIndex M n : ℂ) *
      (centeredModeIndex M p : ℂ) / (2 * M + 1 : ℂ))

theorem centeredDFT_def (M : ℕ) :
    centeredDFT M = Matrix.of fun n p ↦
      Complex.exp (2 * Real.pi * Complex.I * (centeredModeIndex M n : ℂ) *
        (centeredModeIndex M p : ℂ) / (2 * M + 1 : ℂ)) := by rfl

@[simp, grind =]
theorem centeredDFT_apply (M : ℕ) (n p : Fin (2 * M + 1)) :
    centeredDFT M n p =
      Complex.exp (2 * Real.pi * Complex.I * (centeredModeIndex M n : ℂ) *
        (centeredModeIndex M p : ℂ) / (2 * M + 1 : ℂ)) := by rfl

/-- Scaled conjugate inverse $(S_M^{-1})_{p, n} = (2M + 1)^{-1} \overline{(S_M)_{p, n}}$
of the centered Vandermonde DFT matrix. -/
noncomputable def centeredDFTInv (M : ℕ) :
    Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℂ :=
  ((2 * M + 1 : ℂ)⁻¹) • (centeredDFT M).map star

theorem centeredDFTInv_def (M : ℕ) :
    centeredDFTInv M = ((2 * M + 1 : ℂ)⁻¹) • (centeredDFT M).map star := by rfl

@[simp, grind =]
theorem centeredDFTInv_apply (M : ℕ) (p n : Fin (2 * M + 1)) :
    centeredDFTInv M p n =
      ((2 * M + 1 : ℂ)⁻¹) * star (centeredDFT M p n) := by rfl

/-- Diagonal spectral differentiation multiplier
$L_M(T, \mu)_{p, q} = \delta_{p, q} (\mu + i \omega_p)$. -/
noncomputable def hbDiffDiag (T μ : ℝ) (M : ℕ) :
    Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℂ :=
  Matrix.diagonal fun p ↦ (μ : ℂ) + Complex.I * (hbHarmonicFreq T M p : ℂ)

theorem hbDiffDiag_def (T μ : ℝ) (M : ℕ) :
    hbDiffDiag T μ M =
      Matrix.diagonal fun p ↦ (μ : ℂ) + Complex.I * (hbHarmonicFreq T M p : ℂ) := by rfl

@[simp, grind =]
theorem hbDiffDiag_apply (T μ : ℝ) (M : ℕ) (p q : Fin (2 * M + 1)) :
    hbDiffDiag T μ M p q =
      if p = q then (μ : ℂ) + Complex.I * (hbHarmonicFreq T M p : ℂ) else 0 :=
  Matrix.diagonal_apply _ p q

/-- Diagonal spectral delay-shift multiplier
$\Gamma_M(T, \tau)_{p, q} = \delta_{p, q} e^{-i \omega_p \tau}$. -/
noncomputable def hbDelayDiag (T τ : ℝ) (M : ℕ) :
    Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℂ :=
  Matrix.diagonal fun p ↦ Complex.exp (-Complex.I * (hbHarmonicFreq T M p : ℂ) * (τ : ℂ))

theorem hbDelayDiag_def (T τ : ℝ) (M : ℕ) :
    hbDelayDiag T τ M =
      Matrix.diagonal fun p ↦
        Complex.exp (-Complex.I * (hbHarmonicFreq T M p : ℂ) * (τ : ℂ)) := by rfl

@[simp, grind =]
theorem hbDelayDiag_apply (T τ : ℝ) (M : ℕ) (p q : Fin (2 * M + 1)) :
    hbDelayDiag T τ M p q =
      if p = q then Complex.exp (-Complex.I * (hbHarmonicFreq T M p : ℂ) * (τ : ℂ)) else 0 :=
  Matrix.diagonal_apply _ p q

theorem hbDelayDiag_map_star (T τ : ℝ) (M : ℕ) :
    (hbDelayDiag T τ M).map star = hbDelayDiag T (-τ) M := by
  ext p q
  simp only [Matrix.map_apply, hbDelayDiag_apply]
  split_ifs with hpq
  · subst hpq
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [mul_comm]
  · simp

@[simp, grind =]
theorem hbDelayDiag_map_conj (T τ : ℝ) (M : ℕ) :
    (hbDelayDiag T τ M).map (starRingEnd ℂ) = hbDelayDiag T (-τ) M :=
  hbDelayDiag_map_star T τ M

/-- Block-diagonal matrix $\mathrm{Blockdiag}(B)$ with block entry
$\mathrm{Blockdiag}(B)_{(i_1, i_2), (j_1, j_2)} = \delta_{i_1, j_1} B_{i_1}(i_2, j_2)$. -/
def blockDiagMatrix {l n α : Type*} [DecidableEq l] [Zero α]
    (B : l → Matrix n n α) : Matrix (l × n) (l × n) α :=
  Matrix.of fun i j ↦ if i.1 = j.1 then B i.1 i.2 j.2 else 0

theorem blockDiagMatrix_def {l n α : Type*} [DecidableEq l] [Zero α]
    (B : l → Matrix n n α) :
    blockDiagMatrix B =
      Matrix.of fun i j ↦ if i.1 = j.1 then B i.1 i.2 j.2 else 0 := by rfl

@[simp, grind =]
theorem blockDiagMatrix_apply {l n α : Type*} [DecidableEq l] [Zero α]
    (B : l → Matrix n n α) (i j : l × n) :
    blockDiagMatrix B i j = if i.1 = j.1 then B i.1 i.2 j.2 else 0 := by rfl

theorem blockDiagMatrix_mulVec {l n α : Type*} [Fintype l] [Fintype n]
    [DecidableEq l] [NonUnitalNonAssocSemiring α]
    (B : l → Matrix n n α) (v : l × n → α) (i : l) (αIdx : n) :
    (blockDiagMatrix B *ᵥ v) (i, αIdx) = ∑ βIdx : n, B i αIdx βIdx * v (i, βIdx) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockDiagMatrix_apply]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun βIdx _ ↦ ?_
    split_ifs with h
    · rfl
    · exact absurd rfl h
  · intro j _ hj
    simp [Ne.symm hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-! ### DFT Symmetry, Exact Inversion, and Mode-Reversal Identities -/

private lemma sum_exp_centeredModeIndex (M : ℕ) (k : ℤ) :
    (∑ p : Fin (2 * M + 1),
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (centeredModeIndex M p : ℂ) /
        (2 * M + 1 : ℂ))) =
      if ((2 * M + 1 : ℤ) ∣ k) then (2 * M + 1 : ℂ) else 0 := by
  let N : ℕ := 2 * M + 1
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_ne' : (2 * M + 1 : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * M + 1 ≠ 0)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))
  have hterm : ∀ p : Fin (2 * M + 1),
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (centeredModeIndex M p : ℂ) /
        (2 * M + 1 : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (M : ℂ) / (N : ℂ)) *
          ζ ^ (p : ℕ) := by
    intro p
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    simp only [centeredModeIndex, N]
    push_cast
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun p : ℕ ↦ ζ ^ p)]
  split_ifs with hk
  · obtain ⟨q, rfl⟩ := hk
    have hζ : ζ = 1 := by
      dsimp only [ζ]
      rw [show 2 * Real.pi * Complex.I * (((2 * M + 1 : ℤ) * q : ℤ) : ℂ) / (N : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) by
        dsimp only [N]; push_cast; field_simp [hN_ne']]
      exact Complex.exp_int_mul_two_pi_mul_I q
    have hpre :
        Complex.exp (-2 * Real.pi * Complex.I * (((2 * M + 1 : ℤ) * q : ℤ) : ℂ) *
          (M : ℂ) / (N : ℂ)) = 1 := by
      rw [show -2 * Real.pi * Complex.I * (((2 * M + 1 : ℤ) * q : ℤ) : ℂ) *
          (M : ℂ) / (N : ℂ) = ((-q * M : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        dsimp only [N]; push_cast; field_simp [hN_ne']]
      exact Complex.exp_int_mul_two_pi_mul_I (-q * M)
    rw [hζ, hpre, one_mul]
    simp
  · have hζ_ne : ζ ≠ 1 := by
      intro hζ_one
      obtain ⟨q, hq⟩ := Iff.mp Complex.exp_eq_one_iff hζ_one
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hk_eq : (k : ℂ) = ((2 * M + 1 : ℤ) * q : ℂ) := by
        have hmul := congrArg (· * (N : ℂ)) hq
        rw [div_mul_cancel₀ _ hN_ne] at hmul
        have hmul' : (2 * Real.pi * Complex.I) * (k : ℂ) =
            (2 * Real.pi * Complex.I) * ((2 * M + 1 : ℤ) * q : ℂ) := by
          dsimp only [N] at hmul
          push_cast at hmul ⊢
          linear_combination hmul
        exact mul_left_cancel₀ h2pi hmul'
      have hk_int : k = (2 * M + 1 : ℤ) * q := by exact_mod_cast hk_eq
      exact hk ⟨q, hk_int⟩
    rw [geom_sum_eq hζ_ne N]
    have hζ_pow : ζ ^ N = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul,
        show (N : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hN_ne]]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [hζ_pow, sub_self, zero_div, mul_zero]

/-- The centered Vandermonde DFT matrix is complex symmetric: $S_M^{\mathsf{T}} = S_M$. -/
@[simp, grind =]
theorem centeredDFT_transpose (M : ℕ) : (centeredDFT M)ᵀ = centeredDFT M := by
  ext n p
  simp only [Matrix.transpose_apply, centeredDFT_apply]
  congr 1
  ring

/-- The scaled conjugate matrix $S_M^{-1}$ is also complex symmetric:
$(S_M^{-1})^{\mathsf{T}} = S_M^{-1}$. -/
@[simp, grind =]
theorem centeredDFTInv_transpose (M : ℕ) : (centeredDFTInv M)ᵀ = centeredDFTInv M := by
  ext p n
  simp only [Matrix.transpose_apply, centeredDFTInv_apply]
  rw [← Matrix.transpose_apply (centeredDFT M) p n, centeredDFT_transpose]

/-- Right inversion of the centered Vandermonde DFT matrix: $S_M S_M^{-1} = I_{2M+1}$. -/
@[simp, grind =]
theorem centeredDFT_mul_centeredDFTInv (M : ℕ) :
    centeredDFT M * centeredDFTInv M = 1 := by
  ext n q
  simp only [Matrix.mul_apply, centeredDFTInv_apply, Matrix.one_apply]
  have hN_ne : (2 * M + 1 : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * M + 1 ≠ 0)
  have hprod : ∀ p : Fin (2 * M + 1),
      centeredDFT M n p * ((2 * M + 1 : ℂ)⁻¹ * star (centeredDFT M p q)) =
        (2 * M + 1 : ℂ)⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I *
            ((centeredModeIndex M n - centeredModeIndex M q : ℤ) : ℂ) *
            (centeredModeIndex M p : ℂ) / (2 * M + 1 : ℂ)) := by
    intro p
    simp only [centeredDFT_apply, Complex.star_def]
    rw [← Complex.exp_conj, mul_left_comm, ← Complex.exp_add]
    congr 2
    simp only [map_div₀, map_mul, map_add, map_one, map_ofNat, map_intCast, map_natCast,
      Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  simp_rw [hprod, ← Finset.mul_sum, sum_exp_centeredModeIndex]
  have hdvd : ((2 * M + 1 : ℤ) ∣ centeredModeIndex M n - centeredModeIndex M q) ↔ n = q := by
    simp only [centeredModeIndex, sub_sub_sub_cancel_right]
    constructor
    · rintro ⟨c, hc⟩
      have hn : (n : ℤ) < 2 * (M : ℤ) + 1 := by exact_mod_cast n.isLt
      have hq : (q : ℤ) < 2 * (M : ℤ) + 1 := by exact_mod_cast q.isLt
      have hc0 : c = 0 := by
        by_contra hc_ne
        rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
        · have hle : (2 * (M : ℤ) + 1) * c ≤ -(2 * (M : ℤ) + 1) := by nlinarith
          linarith [Int.natCast_nonneg n]
        · have hge : (2 * (M : ℤ) + 1) ≤ (2 * (M : ℤ) + 1) * c := by nlinarith
          linarith [Int.natCast_nonneg q]
      subst hc0
      simp only [mul_zero] at hc
      ext
      omega
    · rintro rfl
      simp
  split_ifs with h1 h2 h2
  · exact inv_mul_cancel₀ hN_ne
  · exact absurd (hdvd.mp h1) h2
  · exact absurd (hdvd.mpr h2) h1
  · ring

/-- Left inversion of the centered Vandermonde DFT matrix: $S_M^{-1} S_M = I_{2M+1}$. -/
@[simp, grind =]
theorem centeredDFTInv_mul_centeredDFT (M : ℕ) :
    centeredDFTInv M * centeredDFT M = 1 := by
  have hT := congrArg Matrix.transpose (centeredDFT_mul_centeredDFTInv M)
  rw [Matrix.transpose_mul, centeredDFT_transpose, centeredDFTInv_transpose,
    Matrix.transpose_one] at hT
  exact hT

/-- Mode-reversal transpose product identity:
$(S_M^{\mathsf{T}} S_M)_{p, q} = (2M + 1)\,\delta_{p, \sigma_M(q)}$. -/
theorem centeredDFT_transpose_mul_centeredDFT (M : ℕ) :
    (centeredDFT M)ᵀ * centeredDFT M =
      ((2 * M + 1 : ℂ)) • Matrix.of fun p q ↦ if p = revCenteredMode M q then 1 else 0 := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul]
  have hprod : ∀ n : Fin (2 * M + 1),
      centeredDFT M n p * centeredDFT M n q =
        Complex.exp (2 * Real.pi * Complex.I *
          ((centeredModeIndex M p + centeredModeIndex M q : ℤ) : ℂ) *
          (centeredModeIndex M n : ℂ) / (2 * M + 1 : ℂ)) := by
    intro n
    simp only [centeredDFT_apply, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hprod, sum_exp_centeredModeIndex]
  have hdvd : ((2 * M + 1 : ℤ) ∣ centeredModeIndex M p + centeredModeIndex M q) ↔
      p = revCenteredMode M q := by
    simp only [centeredModeIndex, revCenteredMode]
    constructor
    · rintro ⟨c, hc⟩
      have hp : (p : ℤ) < 2 * (M : ℤ) + 1 := by exact_mod_cast p.isLt
      have hq : (q : ℤ) < 2 * (M : ℤ) + 1 := by exact_mod_cast q.isLt
      have hc0 : c = 0 := by
        by_contra hc_ne
        rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
        · have hle : (2 * (M : ℤ) + 1) * c ≤ -(2 * (M : ℤ) + 1) := by nlinarith
          linarith [Int.natCast_nonneg p, Int.natCast_nonneg q]
        · have hge : (2 * (M : ℤ) + 1) ≤ (2 * (M : ℤ) + 1) * c := by nlinarith
          linarith
      subst hc0
      simp only [mul_zero] at hc
      ext
      simp only
      omega
    · intro hpq
      have hval : p.1 = 2 * M - q.1 := congrArg Fin.val hpq
      have hzero : (p : ℤ) - M + ((q : ℤ) - M) = 0 := by omega
      rw [hzero]
      exact dvd_zero _
  split_ifs with h1 h2 h2
  · ring
  · exact absurd (hdvd.mp h1) h2
  · exact absurd (hdvd.mpr h2) h1
  · ring

/-! ### Trigonometric Polynomial Evaluation and Spectral Collocation Calculus -/

/-- Evaluation of a $\mathbb{C}^m$-valued centered trigonometric polynomial
$x_M(t) = \sum_{p=0}^{2M} a_p e^{i\omega_p t}$ with period $T$. -/
noncomputable def trigPolyEval (T : ℝ) {M m : ℕ}
    (a : Fin (2 * M + 1) → Fin m → ℂ) (t : ℝ) : Fin m → ℂ :=
  fun α ↦ ∑ p : Fin (2 * M + 1),
    a p α * Complex.exp (Complex.I * (hbHarmonicFreq T M p : ℂ) * (t : ℂ))

theorem trigPolyEval_def (T : ℝ) {M m : ℕ}
    (a : Fin (2 * M + 1) → Fin m → ℂ) (t : ℝ) :
    trigPolyEval T a t = fun α ↦
      ∑ p : Fin (2 * M + 1),
        a p α * Complex.exp (Complex.I * (hbHarmonicFreq T M p : ℂ) * (t : ℂ)) := by rfl

@[simp, grind =]
theorem trigPolyEval_apply (T : ℝ) {M m : ℕ}
    (a : Fin (2 * M + 1) → Fin m → ℂ) (t : ℝ) (α : Fin m) :
    trigPolyEval T a t α =
      ∑ p : Fin (2 * M + 1),
        a p α * Complex.exp (Complex.I * (hbHarmonicFreq T M p : ℂ) * (t : ℂ)) := by rfl

private lemma star_trigPolyEval (T : ℝ) {M m : ℕ}
    (a : Fin (2 * M + 1) → Fin m → ℂ) (t : ℝ) (α : Fin m) :
    star (trigPolyEval T a t α) =
      trigPolyEval T (fun p β ↦ star (a (revCenteredMode M p) β)) t α := by
  simp only [trigPolyEval_apply, Complex.star_def, map_sum, map_mul]
  refine Fintype.sum_equiv (revCenteredModeEquiv M) _ _ fun p ↦ ?_
  simp only [revCenteredModeEquiv_apply, revCenteredMode_revCenteredMode]
  congr 1
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, hbHarmonicFreq_revCenteredMode,
    Complex.ofReal_neg]
  ring

private lemma centeredDFT_eq_exp_freq_mul_sampleTime {T : ℝ} (hT : T ≠ 0) (M : ℕ)
    (n p : Fin (2 * M + 1)) :
    centeredDFT M n p =
      Complex.exp (Complex.I * (hbHarmonicFreq T M p : ℂ) * (hbSampleTime T M n : ℂ)) := by
  rw [centeredDFT_apply]
  congr 1
  rw [mul_assoc Complex.I, ← Complex.ofReal_mul, hbHarmonicFreq_mul_hbSampleTime hT M n p]
  push_cast
  ring

/-- Hermitian mode symmetry $a_{\sigma_M(p)} = \overline{a_p}$ implies real values
$\mathrm{Im}\,x_M(t) = 0$ for all $t \in \mathbb{R}$. -/
theorem trigPolyEval_im_eq_zero (T : ℝ) {M m : ℕ}
    (a : Fin (2 * M + 1) → Fin m → ℂ)
    (ha : ∀ p α, a (revCenteredMode M p) α = star (a p α)) (t : ℝ) (α : Fin m) :
    (trigPolyEval T a t α).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  change star (trigPolyEval T a t α) = trigPolyEval T a t α
  rw [star_trigPolyEval]
  congr 1
  ext p β
  rw [ha p β, star_star]

/-- Synthesis identity on the centered collocation grid: for $T \neq 0$,
$((S_M \otimes I_m) A)_{(n, \alpha)} = x_M(t_n)_\alpha$. -/
theorem hbSample_eq_kronecker_mulVec {T : ℝ} (hT : T ≠ 0) {M m : ℕ}
    (a : Fin (2 * M + 1) → Fin m → ℂ) (n : Fin (2 * M + 1)) (α : Fin m) :
    ((centeredDFT M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ Function.uncurry a) (n, α) =
      trigPolyEval T a (hbSampleTime T M n) α := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Function.uncurry_apply_pair, trigPolyEval_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_eq_single α]
  · simp only [↓reduceIte, mul_one]
    rw [mul_comm (centeredDFT M n p), centeredDFT_eq_exp_freq_mul_sampleTime hT M n p]
  · intro β _ hβα
    simp [Ne.symm hβα]
  · intro hα
    exact absurd (Finset.mem_univ α) hα

/-- Analysis (coefficient recovery) identity on the centered collocation grid:
$((S_M^{-1} \otimes I_m) (S_M \otimes I_m) A)_{(p, \alpha)} = a_p(\alpha)$. -/
@[grind =]
theorem hbCoeffs_eq_kronecker_mulVec {M m : ℕ}
    (a : Fin (2 * M + 1) → Fin m → ℂ) (p : Fin (2 * M + 1)) (α : Fin m) :
    ((centeredDFTInv M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ
      ((centeredDFT M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ Function.uncurry a)) (p, α) =
      a p α := by
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, centeredDFTInv_mul_centeredDFT,
    mul_one, Matrix.one_kronecker_one, Matrix.one_mulVec, Function.uncurry_apply_pair]

/-- Coefficient recovery from grid sample values $X_{(n, \alpha)} = x_M(t_n)_\alpha$ for
$T \neq 0$. -/
theorem hbCoeffs_eq_kronecker_mulVec_of_sample {T : ℝ} (hT : T ≠ 0) {M m : ℕ}
    (a : Fin (2 * M + 1) → Fin m → ℂ) {X : Fin (2 * M + 1) × Fin m → ℂ}
    (hX : ∀ n α, X (n, α) = trigPolyEval T a (hbSampleTime T M n) α)
    (p : Fin (2 * M + 1)) (α : Fin m) :
    ((centeredDFTInv M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ X) (p, α) = a p α := by
  have hX_eq : X = (centeredDFT M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ Function.uncurry a := by
    ext ⟨n, β⟩
    rw [hX n β, hbSample_eq_kronecker_mulVec hT a n β]
  rw [hX_eq, hbCoeffs_eq_kronecker_mulVec]

/-- Bidirectional characterization of real-valued trigonometric polynomials ($T \neq 0$):
$a_{\sigma_M(p)} = \overline{a_p}$ for all $p$ if and only if
$\mathrm{Im}\,x_M(t) = 0$ for all $t \in \mathbb{R}$. -/
theorem trigPolyEval_real_iff {T : ℝ} (hT : T ≠ 0) {M m : ℕ}
    (a : Fin (2 * M + 1) → Fin m → ℂ) :
    (∀ p α, a (revCenteredMode M p) α = star (a p α)) ↔
      ∀ t α, (trigPolyEval T a t α).im = 0 := by
  refine ⟨fun ha t α ↦ trigPolyEval_im_eq_zero T a ha t α, fun him p α ↦ ?_⟩
  let b : Fin (2 * M + 1) → Fin m → ℂ := fun q β ↦ star (a (revCenteredMode M q) β)
  have hsample : ∀ n β,
      trigPolyEval T b (hbSampleTime T M n) β =
        trigPolyEval T a (hbSampleTime T M n) β := by
    intro n β
    rw [← star_trigPolyEval]
    exact Complex.conj_eq_iff_im.mpr (him (hbSampleTime T M n) β)
  have hX :
      (centeredDFT M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ Function.uncurry b =
        (centeredDFT M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ Function.uncurry a := by
    ext ⟨n, β⟩
    rw [hbSample_eq_kronecker_mulVec hT b n β, hbSample_eq_kronecker_mulVec hT a n β, hsample n β]
  have hba : b p α = a p α := by
    have hinv := congrArg
      (fun v ↦ ((centeredDFTInv M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ v) (p, α)) hX
    simpa [hbCoeffs_eq_kronecker_mulVec] using hinv
  have hstar := congrArg star hba
  simpa [b] using hstar

/-- Termwise time derivative of the centered trigonometric polynomial $x_M(t)_\alpha$. -/
theorem hasDerivAt_trigPolyEval (T : ℝ) {M m : ℕ}
    (a : Fin (2 * M + 1) → Fin m → ℂ) (α : Fin m) (t : ℝ) :
    HasDerivAt (fun t ↦ trigPolyEval T a t α)
      (∑ p : Fin (2 * M + 1),
        Complex.I * (hbHarmonicFreq T M p : ℂ) * a p α *
          Complex.exp (Complex.I * (hbHarmonicFreq T M p : ℂ) * (t : ℂ))) t := by
  simp_rw [trigPolyEval_apply]
  refine HasDerivAt.fun_sum fun p _ ↦ ?_
  have h1 : HasDerivAt (fun s : ℂ ↦ Complex.I * (hbHarmonicFreq T M p : ℂ) * s)
      (Complex.I * (hbHarmonicFreq T M p : ℂ) * 1) (t : ℂ) :=
    (hasDerivAt_id (t : ℂ)).const_mul (Complex.I * (hbHarmonicFreq T M p : ℂ))
  have h2 := h1.cexp.comp_ofReal.const_mul (a p α)
  convert h2 using 1
  ring

theorem deriv_trigPolyEval (T : ℝ) {M m : ℕ}
    (a : Fin (2 * M + 1) → Fin m → ℂ) (α : Fin m) (t : ℝ) :
    deriv (fun t ↦ trigPolyEval T a t α) t =
      ∑ p : Fin (2 * M + 1),
        Complex.I * (hbHarmonicFreq T M p : ℂ) * a p α *
          Complex.exp (Complex.I * (hbHarmonicFreq T M p : ℂ) * (t : ℂ)) :=
  (hasDerivAt_trigPolyEval T a α t).deriv

private lemma kronecker_dft_diag_dftInv_mulVec {M m : ℕ}
    (d : Fin (2 * M + 1) → ℂ) (a : Fin (2 * M + 1) → Fin m → ℂ)
    (n : Fin (2 * M + 1)) (α : Fin m) :
    (((centeredDFT M * Matrix.diagonal d * centeredDFTInv M) ⊗ₖ
      (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ
      ((centeredDFT M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ Function.uncurry a)) (n, α) =
      ∑ p : Fin (2 * M + 1), a p α * d p * centeredDFT M n p := by
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, mul_one]
  have hmat :
      centeredDFT M * Matrix.diagonal d * centeredDFTInv M * centeredDFT M =
        centeredDFT M * Matrix.diagonal d := by
    rw [Matrix.mul_assoc (centeredDFT M * Matrix.diagonal d), centeredDFTInv_mul_centeredDFT,
      mul_one]
  rw [hmat]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Function.uncurry_apply_pair]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_eq_single α]
  · simp only [↓reduceIte, mul_one, Matrix.mul_diagonal]
    ring
  · intro β _ hβα
    simp [Ne.symm hβα]
  · intro hα
    exact absurd (Finset.mem_univ α) hα

/-- Spectral differentiation identity on the centered collocation grid ($T \neq 0$):
$\bigl((S_M L_M(T, \mu) S_M^{-1}) \otimes I_m\bigr) X_{(n, \alpha)}
= \dot{x}_M(t_n)_\alpha + \mu\, x_M(t_n)_\alpha$. -/
theorem hbDiff_kronecker_mulVec {T : ℝ} (hT : T ≠ 0) (μ : ℝ) {M m : ℕ}
    (a : Fin (2 * M + 1) → Fin m → ℂ) (n : Fin (2 * M + 1)) (α : Fin m) :
    (((centeredDFT M * hbDiffDiag T μ M * centeredDFTInv M) ⊗ₖ
      (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ
      ((centeredDFT M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ Function.uncurry a)) (n, α) =
      deriv (fun t ↦ trigPolyEval T a t α) (hbSampleTime T M n) +
        (μ : ℂ) * trigPolyEval T a (hbSampleTime T M n) α := by
  rw [hbDiffDiag_def, kronecker_dft_diag_dftInv_mulVec, deriv_trigPolyEval T a α,
    trigPolyEval_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [centeredDFT_eq_exp_freq_mul_sampleTime hT M n p]
  ring

/-- Spectral delay-shift identity on the centered collocation grid ($T \neq 0$):
$\bigl((S_M \Gamma_M(T, \tau) S_M^{-1}) \otimes I_m\bigr) X_{(n, \alpha)}
= x_M(t_n - \tau)_\alpha$. -/
theorem hbDelay_kronecker_mulVec {T : ℝ} (hT : T ≠ 0) (τ : ℝ) {M m : ℕ}
    (a : Fin (2 * M + 1) → Fin m → ℂ) (n : Fin (2 * M + 1)) (α : Fin m) :
    (((centeredDFT M * hbDelayDiag T τ M * centeredDFTInv M) ⊗ₖ
      (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ
      ((centeredDFT M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ Function.uncurry a)) (n, α) =
      trigPolyEval T a (hbSampleTime T M n - τ) α := by
  rw [hbDelayDiag_def, kronecker_dft_diag_dftInv_mulVec, trigPolyEval_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [centeredDFT_eq_exp_freq_mul_sampleTime hT M n p, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Spectral advance-shift identity on the centered collocation grid ($T \neq 0$):
$\bigl((S_M \overline{\Gamma_M(T, \tau)} S_M^{-1}) \otimes I_m\bigr) X_{(n, \alpha)}
= x_M(t_n + \tau)_\alpha$. -/
theorem hbAdvance_kronecker_mulVec {T : ℝ} (hT : T ≠ 0) (τ : ℝ) {M m : ℕ}
    (a : Fin (2 * M + 1) → Fin m → ℂ) (n : Fin (2 * M + 1)) (α : Fin m) :
    (((centeredDFT M * (hbDelayDiag T τ M).map star * centeredDFTInv M) ⊗ₖ
      (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ
      ((centeredDFT M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ Function.uncurry a)) (n, α) =
      trigPolyEval T a (hbSampleTime T M n + τ) α := by
  rw [hbDelayDiag_map_star, hbDelay_kronecker_mulVec hT (-τ) a n α, sub_neg_eq_add]

/-! ### Row-Transpose Mode Reversal and Low-Order Witness -/

/-- Right-multiplying a synthesized row vector $Q^{\mathsf{T}}$ by
$(S_M^{-1} D S_M) \otimes I_m$ preserves the mode index $p$. -/
theorem hbRowTranspose_inv_diagonal_mul {M m : ℕ}
    (c : Fin (2 * M + 1) → Fin m → ℂ) (d : Fin (2 * M + 1) → ℂ)
    (k : Fin (2 * M + 1)) (α : Fin m) :
    (((centeredDFT M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ Function.uncurry c) ᵥ*
      ((centeredDFTInv M * Matrix.diagonal d * centeredDFT M) ⊗ₖ
        (1 : Matrix (Fin m) (Fin m) ℂ))) (k, α) =
      ∑ p : Fin (2 * M + 1), c p α * d p * centeredDFT M p k := by
  rw [← Matrix.mulVec_transpose, ← Matrix.kroneckerMap_transpose,
    Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
    centeredDFT_transpose, centeredDFTInv_transpose, Matrix.diagonal_transpose,
    ← Matrix.mul_assoc]
  rw [kronecker_dft_diag_dftInv_mulVec]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Matrix.transpose_apply (centeredDFT M) k p, centeredDFT_transpose]

/-- Right-multiplying a synthesized row vector $Q^{\mathsf{T}}$ by
$(S_M D S_M^{-1}) \otimes I_m$ reverses the diagonal mode to $\sigma_M(p)$. -/
theorem hbRowTranspose_fwd_diagonal_mul {M m : ℕ}
    (c : Fin (2 * M + 1) → Fin m → ℂ) (d : Fin (2 * M + 1) → ℂ)
    (k : Fin (2 * M + 1)) (α : Fin m) :
    (((centeredDFT M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ Function.uncurry c) ᵥ*
      ((centeredDFT M * Matrix.diagonal d * centeredDFTInv M) ⊗ₖ
        (1 : Matrix (Fin m) (Fin m) ℂ))) (k, α) =
      ∑ p : Fin (2 * M + 1), c p α * d (revCenteredMode M p) * centeredDFT M p k := by
  rw [← Matrix.mulVec_transpose, ← Matrix.kroneckerMap_transpose,
    Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
    centeredDFT_transpose, centeredDFTInv_transpose, Matrix.diagonal_transpose,
    ← Matrix.mul_assoc]
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, mul_one]
  have hmat :
      centeredDFTInv M * Matrix.diagonal d * centeredDFT M * centeredDFT M =
        Matrix.of fun r p ↦ d (revCenteredMode M p) * centeredDFT M p r := by
    ext r p
    rw [Matrix.mul_assoc (centeredDFTInv M * Matrix.diagonal d)]
    have hsq : (centeredDFT M * centeredDFT M) =
        ((2 * M + 1 : ℂ)) • Matrix.of fun s q ↦ if s = revCenteredMode M q then 1 else 0 := by
      simpa [centeredDFT_transpose] using centeredDFT_transpose_mul_centeredDFT M
    rw [hsq, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    simp only [Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Matrix.mul_diagonal, centeredDFTInv_apply]
    have hN_ne : (2 * M + 1 : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * M + 1 ≠ 0)
    have hexp :
        star (centeredDFT M r (revCenteredMode M p)) = centeredDFT M p r := by
      simp only [centeredDFT_apply, Complex.star_def]
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, map_add, map_neg, map_one, map_ofNat, map_intCast,
        map_natCast, Complex.conj_ofReal, Complex.conj_I, centeredModeIndex_revCenteredMode,
        Int.cast_neg]
      ring
    rw [← mul_assoc (2 * M + 1 : ℂ), ← mul_assoc (2 * M + 1 : ℂ), mul_inv_cancel₀ hN_ne,
      one_mul, hexp, mul_comm]
  rw [hmat]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Function.uncurry_apply_pair, Matrix.of_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_eq_single α]
  · simp only [↓reduceIte, mul_one]
    ring
  · intro β _ hβα
    simp [Ne.symm hβα]
  · intro hα
    exact absurd (Finset.mem_univ α) hα

/-- Right-multiplying a synthesized row vector $Q^{\mathsf{T}}$ by
$(S_M^{-1} D S_M) \otimes I_m$ preserves the mode index $p$, whereas right-multiplying by
$(S_M D S_M^{-1}) \otimes I_m$ reverses the diagonal mode to $\sigma_M(p)$. -/
theorem hbRowTranspose_diagonal_mul {M m : ℕ}
    (c : Fin (2 * M + 1) → Fin m → ℂ) (d : Fin (2 * M + 1) → ℂ)
    (k : Fin (2 * M + 1)) (α : Fin m) :
    (((centeredDFT M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ Function.uncurry c) ᵥ*
      ((centeredDFTInv M * Matrix.diagonal d * centeredDFT M) ⊗ₖ
        (1 : Matrix (Fin m) (Fin m) ℂ))) (k, α) =
      (∑ p : Fin (2 * M + 1), c p α * d p * centeredDFT M p k) ∧
    (((centeredDFT M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ Function.uncurry c) ᵥ*
      ((centeredDFT M * Matrix.diagonal d * centeredDFTInv M) ⊗ₖ
        (1 : Matrix (Fin m) (Fin m) ℂ))) (k, α) =
      ∑ p : Fin (2 * M + 1), c p α * d (revCenteredMode M p) * centeredDFT M p k :=
  ⟨hbRowTranspose_inv_diagonal_mul c d k α, hbRowTranspose_fwd_diagonal_mul c d k α⟩

/-- Concrete harmonic-balance row-transpose witness on $M = 1$, $m = 2$, $T = 2\pi$, $\mu = 0$
for $q_1(t) = (\cos t, \sin t)^{\mathsf{T}}$: at the $t_1 = 0$ sample index $(1, 1)$, the
unreversed operator yields $\dot{q}_1(0)_2 = 1$ whereas the forward-conjugated operator
yields $-1$ (while at the $t_0 = -2\pi/3$ index $(0, 1)$, they yield $-1/2$ and $1/2$). -/
private theorem hbRowTranspose_witness :
    ∃ c : Fin 3 → Fin 2 → ℂ,
      (∀ t, trigPolyEval (2 * Real.pi) (M := 1) c t 0 = Complex.cos t ∧
        trigPolyEval (2 * Real.pi) (M := 1) c t 1 = Complex.sin t) ∧
      (let Q := (centeredDFT 1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ Function.uncurry c
       (Q ᵥ* ((centeredDFTInv 1 * hbDiffDiag (2 * Real.pi) 0 1 * centeredDFT 1) ⊗ₖ
         (1 : Matrix (Fin 2) (Fin 2) ℂ))) (1, 1) = 1 ∧
       (Q ᵥ* ((centeredDFT 1 * hbDiffDiag (2 * Real.pi) 0 1 * centeredDFTInv 1) ⊗ₖ
         (1 : Matrix (Fin 2) (Fin 2) ℂ))) (1, 1) = -1 ∧
       (Q ᵥ* ((centeredDFTInv 1 * hbDiffDiag (2 * Real.pi) 0 1 * centeredDFT 1) ⊗ₖ
         (1 : Matrix (Fin 2) (Fin 2) ℂ))) (0, 1) = -1 / 2 ∧
       (Q ᵥ* ((centeredDFT 1 * hbDiffDiag (2 * Real.pi) 0 1 * centeredDFTInv 1) ⊗ₖ
         (1 : Matrix (Fin 2) (Fin 2) ℂ))) (0, 1) = 1 / 2) := by
  let c : Fin 3 → Fin 2 → ℂ := fun p α ↦
    match p, α with
    | ⟨0, _⟩, ⟨0, _⟩ => 1 / 2
    | ⟨1, _⟩, ⟨0, _⟩ => 0
    | ⟨2, _⟩, ⟨0, _⟩ => 1 / 2
    | ⟨0, _⟩, ⟨1, _⟩ => Complex.I / 2
    | ⟨1, _⟩, ⟨1, _⟩ => 0
    | ⟨2, _⟩, ⟨1, _⟩ => -Complex.I / 2
  have hfreq0 : hbHarmonicFreq (2 * Real.pi) 1 0 = -1 := by
    simp [hbHarmonicFreq, centeredModeIndex, Real.pi_ne_zero]
  have hfreq1 : hbHarmonicFreq (2 * Real.pi) 1 1 = 0 := by
    simp [hbHarmonicFreq, centeredModeIndex]
  have hfreq2 : hbHarmonicFreq (2 * Real.pi) 1 2 = 1 := by
    simp [hbHarmonicFreq, centeredModeIndex, Real.pi_ne_zero]
  have hdft_col1 : ∀ p : Fin 3, centeredDFT 1 p 1 = 1 := by
    intro p
    simp [centeredDFT_apply, centeredModeIndex]
  have hdft00 : centeredDFT 1 0 0 = Complex.exp (2 * Real.pi * Complex.I / 3) := by
    simp only [centeredDFT_apply, centeredModeIndex, Fin.val_zero]
    congr 1
    norm_num
  have hdft20 : centeredDFT 1 2 0 = Complex.exp (-(2 * Real.pi * Complex.I / 3)) := by
    simp only [centeredDFT_apply, centeredModeIndex, Fin.val_two]
    congr 1
    norm_num
    ring
  have hcos_sum :
      Complex.exp (2 * Real.pi * Complex.I / 3) +
        Complex.exp (-(2 * Real.pi * Complex.I / 3)) = -1 := by
    have hexp1 :
        Complex.exp (2 * Real.pi * Complex.I / 3) =
          Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
      congr 1
      push_cast
      ring
    have hexp2 :
        Complex.exp (-(2 * Real.pi * Complex.I / 3)) =
          Complex.exp (((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I) := by
      congr 1
      push_cast
      ring
    rw [hexp1, hexp2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg,
      Complex.cos_neg, Complex.sin_neg]
    have hre : Complex.cos (2 * Real.pi / 3 : ℝ) = -1 / 2 := by
      rw [← Complex.ofReal_cos,
        show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
      push_cast
      ring
    rw [hre]
    ring
  refine ⟨c, fun t ↦ ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · change (∑ p : Fin 3, c p 0 * Complex.exp (Complex.I * (hbHarmonicFreq (2 * Real.pi) 1 p : ℂ) *
      (t : ℂ))) = Complex.cos t
    simp only [Fin.sum_univ_three, hfreq0, hfreq1, hfreq2, Complex.cos]
    simp [c, mul_comm Complex.I]
    ring
  · change (∑ p : Fin 3, c p 1 * Complex.exp (Complex.I * (hbHarmonicFreq (2 * Real.pi) 1 p : ℂ) *
      (t : ℂ))) = Complex.sin t
    simp only [Fin.sum_univ_three, hfreq0, hfreq1, hfreq2, Complex.sin]
    simp [c, mul_comm Complex.I]
    ring
  · dsimp
    rw [hbDiffDiag_def, (hbRowTranspose_diagonal_mul (M := 1) c _ 1 1).1]
    change (∑ p : Fin 3, c p 1 * ((0 : ℂ) + Complex.I * (hbHarmonicFreq (2 * Real.pi) 1 p : ℂ)) *
      centeredDFT 1 p 1) = 1
    simp only [Fin.sum_univ_three, hfreq0, hfreq1, hfreq2, hdft_col1, c]
    push_cast
    calc
      Complex.I / 2 * (0 + Complex.I * -1) * 1 + 0 * (0 + Complex.I * 0) * 1 +
          -Complex.I / 2 * (0 + Complex.I * 1) * 1
          = -(Complex.I * Complex.I) := by ring
      _ = 1 := by rw [Complex.I_mul_I]; ring
  · dsimp
    rw [hbDiffDiag_def, (hbRowTranspose_diagonal_mul (M := 1) c _ 1 1).2]
    change (∑ p : Fin 3, c p 1 * ((0 : ℂ) + Complex.I *
      (hbHarmonicFreq (2 * Real.pi) 1 (revCenteredMode 1 p) : ℂ)) * centeredDFT 1 p 1) = -1
    simp_rw [hbHarmonicFreq_revCenteredMode]
    simp only [Fin.sum_univ_three, hfreq0, hfreq1, hfreq2, hdft_col1, c]
    push_cast
    calc
      Complex.I / 2 * (0 + Complex.I * - -1) * 1 + 0 * (0 + Complex.I * -0) * 1 +
          -Complex.I / 2 * (0 + Complex.I * -1) * 1
          = Complex.I * Complex.I := by ring
      _ = -1 := Complex.I_mul_I
  · dsimp
    rw [hbDiffDiag_def, (hbRowTranspose_diagonal_mul (M := 1) c _ 0 1).1]
    change (∑ p : Fin 3, c p 1 * ((0 : ℂ) + Complex.I * (hbHarmonicFreq (2 * Real.pi) 1 p : ℂ)) *
      centeredDFT 1 p 0) = -1 / 2
    simp only [Fin.sum_univ_three, hfreq0, hfreq1, hfreq2, hdft00, hdft20, c]
    push_cast
    calc
      Complex.I / 2 * (0 + Complex.I * -1) * Complex.exp (2 * Real.pi * Complex.I / 3) +
          0 * (0 + Complex.I * 0) * centeredDFT 1 1 0 +
          -Complex.I / 2 * (0 + Complex.I * 1) *
            Complex.exp (-(2 * Real.pi * Complex.I / 3))
          = -(Complex.I * Complex.I) / 2 *
              (Complex.exp (2 * Real.pi * Complex.I / 3) +
                Complex.exp (-(2 * Real.pi * Complex.I / 3))) := by ring
      _ = -(-1) / 2 * (-1) := by rw [Complex.I_mul_I, hcos_sum]
      _ = -1 / 2 := by ring
  · dsimp
    rw [hbDiffDiag_def, (hbRowTranspose_diagonal_mul (M := 1) c _ 0 1).2]
    change (∑ p : Fin 3, c p 1 * ((0 : ℂ) + Complex.I *
      (hbHarmonicFreq (2 * Real.pi) 1 (revCenteredMode 1 p) : ℂ)) * centeredDFT 1 p 0) = 1 / 2
    simp_rw [hbHarmonicFreq_revCenteredMode]
    simp only [Fin.sum_univ_three, hfreq0, hfreq1, hfreq2, hdft00, hdft20, c]
    push_cast
    calc
      Complex.I / 2 * (0 + Complex.I * - -1) * Complex.exp (2 * Real.pi * Complex.I / 3) +
          0 * (0 + Complex.I * -0) * centeredDFT 1 1 0 +
          -Complex.I / 2 * (0 + Complex.I * -1) *
            Complex.exp (-(2 * Real.pi * Complex.I / 3))
          = (Complex.I * Complex.I) / 2 *
              (Complex.exp (2 * Real.pi * Complex.I / 3) +
                Complex.exp (-(2 * Real.pi * Complex.I / 3))) := by ring
      _ = (-1) / 2 * (-1) := by rw [Complex.I_mul_I, hcos_sum]
      _ = 1 / 2 := by ring

end PaperLib.Dynamics
