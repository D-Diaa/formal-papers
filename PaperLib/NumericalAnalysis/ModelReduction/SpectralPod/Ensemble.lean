module

public import Mathlib.Analysis.Fourier.ZMod
public import PaperLib.NumericalAnalysis.ModelReduction.SpectralPod.WeightedGeometry

import PaperLib.Analysis.Fourier.CyclicPlancherel
import PaperLib.Analysis.Matrix.UnitarySVD

/-!
# Space-Time Weighted Norm, Empirical SPOD Covariance, SVD Optimality, and Mode Allocation

Reusable infrastructure for empirical Spectral Proper Orthogonal Decomposition (SPOD) on
discrete time-frequency grids `ZMod Nω` and weighted spatial spaces `Fin Nx → ℂ`, covering
space-time weighted norms and $W$-weighted DFT Parseval identities, empirical SPOD covariance
operators and Rayleigh quotients, rectangular unitary SVD bridges, Ky Fan and Eckart--Young
projection optimality over $W$-orthonormal frames, and globally optimal cross-frequency
energy-threshold mode allocation.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.SpectralPod.stInner`: discrete space-time $W$-weighted Hermitian pairing
  $\langle q_1, q_2 \rangle_{x,t} = \sum_j \langle q_1(j), q_2(j) \rangle_W$.
- `PaperLib.SpectralPod.stNormSq`: squared discrete space-time $W$-weighted norm
  $\|q\|_{x,t}^2 = \sum_j \|q(j)\|_W^2$.
- `PaperLib.SpectralPod.stNorm`: discrete space-time $W$-weighted norm
  $\|q\|_{x,t} = \sqrt{\|q\|_{x,t}^2}$.
- `PaperLib.SpectralPod.empEnergy`: empirical SPOD energy
  $N_d^{-1} \sum_d \|\langle \hat{q}_d, \psi \rangle_W\|^2$ of a spatial mode $\psi$.
- `PaperLib.SpectralPod.empRayleigh`: empirical SPOD Rayleigh quotient
  $\mathcal{E}_W(\hat{Q}, \psi) / \|\psi\|_W^2$.
- `PaperLib.SpectralPod.weightedDataMatrix`: weighted normalized snapshot data matrix
  $N_d^{-1/2} W^{1/2} \hat{Q}$.
- `PaperLib.SpectralPod.weightedCovOp`: weighted empirical SPOD covariance operator
  $\mathbf{S}_W = \hat{A}_W \hat{A}_W^*$.
- `PaperLib.SpectralPod.thresholdCount`: frequency-adaptive SPOD mode count
  $r_k(\tau) = |\{m : \lambda_{k,m} \ge \tau\}|$.

## Main results

- **Space-time inner product, norm, and $W$-weighted DFT Parseval identities**:
  `PaperLib.SpectralPod.stInner_conj_symm`, `PaperLib.SpectralPod.stNormSq_nonneg`,
  `PaperLib.SpectralPod.stNormSq_eq_re_stInner`, `PaperLib.SpectralPod.stNormSq_pos`,
  `PaperLib.SpectralPod.stNormSq_eq_zero_iff`, `PaperLib.SpectralPod.stNorm_sq`,
  `PaperLib.SpectralPod.sum_wInner_dft_eq`, `PaperLib.SpectralPod.sum_wInner_invDFT_eq`,
  `PaperLib.SpectralPod.stNormSq_eq_inv_mul_sum_wNormSq_dft`,
  `PaperLib.SpectralPod.stNormSq_invDFT_sub_eq`.
- **Empirical SPOD covariance, SVD bridge, and Ky Fan / Eckart--Young optimality**:
  `PaperLib.SpectralPod.isHermitian_weightedCovOp`,
  `PaperLib.SpectralPod.posSemidef_weightedCovOp`,
  `PaperLib.SpectralPod.empEnergy_eq_dotProduct_weightedCovOp`,
  `PaperLib.SpectralPod.wNormSq_one_cfcSqrt_pos`,
  `PaperLib.SpectralPod.empRayleigh_eq_rayleigh_weightedCovOp`,
  `PaperLib.SpectralPod.isWOrthonormal_inv_cfcSqrt_mul_unitary`,
  `PaperLib.SpectralPod.spodCoeff_energy_orthogonality`,
  `PaperLib.SpectralPod.empEnergy_spodMode_eq`,
  `PaperLib.SpectralPod.spod_truncation_error_eq`,
  `PaperLib.SpectralPod.spod_trace_energy_eq`,
  `PaperLib.SpectralPod.spod_ky_fan_optimality`,
  `PaperLib.SpectralPod.spod_eckart_young_optimality`,
  `PaperLib.SpectralPod.exists_svd_weightedDataMatrix`,
  `PaperLib.SpectralPod.weightedCovOp_eq_of_svd`,
  `PaperLib.SpectralPod.spodEigensystem_of_svd`,
  `PaperLib.SpectralPod.exists_spodEigensystem`.
- **Global cross-frequency SPOD energy-threshold mode allocation**:
  `PaperLib.SpectralPod.thresholdCount_le`, `PaperLib.SpectralPod.lt_thresholdCount_iff`,
  `PaperLib.SpectralPod.thresholdCount_le_iff`,
  `PaperLib.SpectralPod.global_mode_allocation_retained_le`,
  `PaperLib.SpectralPod.global_mode_allocation_optimal`.

## References

- J. L. Lumley, *Stochastic Tools in Turbulence*, Applied Mathematics and Mechanics,
  Academic Press, 1970, `doi:10.1016/b978-0-12-395772-6.x5001-2`.
- A. Towne, O. T. Schmidt, and T. Colonius, *Spectral proper orthogonal decomposition and its
  relationship to dynamic mode decomposition and resolvent analysis*, Journal of Fluid Mechanics
  847 (2018), 821--867, `doi:10.1017/jfm.2018.283`.
- G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University
  Press, 2013, `doi:10.56021/9781421407944`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  `doi:10.1017/cbo9781139020411`.
- R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997,
  `doi:10.1007/978-1-4612-0653-8`.

## Tags

SPOD, spectral proper orthogonal decomposition, space-time Parseval, SVD, Ky Fan optimality,
Eckart--Young optimality, mode allocation, model reduction
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix MatrixOrder ZMod

namespace PaperLib.SpectralPod

/-! ### 1. Space-Time Inner Product, Norm, and $W$-Weighted DFT Parseval Identities -/

section SpaceTimeInner

variable {Nω : ℕ} [NeZero Nω] {n : Type*} [Fintype n]

/-- Discrete space-time weighted Hermitian inner product $\langle q_1, q_2 \rangle_{x,t} =
\sum_{j \in \mathbb{Z}/N_\omega\mathbb{Z}} \langle q_1(j), q_2(j) \rangle_W$. -/
noncomputable def stInner (W : Matrix n n ℂ) (q₁ q₂ : ZMod Nω → (n → ℂ)) : ℂ :=
  ∑ j : ZMod Nω, Matrix.wInner W (q₁ j) (q₂ j)

/-- Definitional unfolding of `PaperLib.SpectralPod.stInner`. -/
theorem stInner_def (W : Matrix n n ℂ) (q₁ q₂ : ZMod Nω → (n → ℂ)) :
    stInner W q₁ q₂ = ∑ j : ZMod Nω, Matrix.wInner W (q₁ j) (q₂ j) := by rfl

@[simp, grind =] theorem stInner_zero_left (W : Matrix n n ℂ) (q₂ : ZMod Nω → (n → ℂ)) :
    stInner W 0 q₂ = 0 := by simp [stInner_def]

@[simp, grind =] theorem stInner_zero_right (W : Matrix n n ℂ) (q₁ : ZMod Nω → (n → ℂ)) :
    stInner W q₁ 0 = 0 := by simp [stInner_def]

@[simp, grind =] theorem stInner_zero_matrix (q₁ q₂ : ZMod Nω → (n → ℂ)) :
    stInner (0 : Matrix n n ℂ) q₁ q₂ = 0 := by simp [stInner_def]

@[simp, grind =] theorem stInner_neg_left (W : Matrix n n ℂ) (q₁ q₂ : ZMod Nω → (n → ℂ)) :
    stInner W (-q₁) q₂ = -stInner W q₁ q₂ := by simp [stInner_def, Finset.sum_neg_distrib]

@[simp, grind =] theorem stInner_neg_right (W : Matrix n n ℂ) (q₁ q₂ : ZMod Nω → (n → ℂ)) :
    stInner W q₁ (-q₂) = -stInner W q₁ q₂ := by simp [stInner_def, Finset.sum_neg_distrib]

/-- Additivity of `PaperLib.SpectralPod.stInner` in the first trajectory argument. -/
theorem stInner_add_left (W : Matrix n n ℂ) (q₁ q₂ q₃ : ZMod Nω → (n → ℂ)) :
    stInner W (q₁ + q₂) q₃ = stInner W q₁ q₃ + stInner W q₂ q₃ := by
  simp [stInner_def, Matrix.wInner_add_left, Finset.sum_add_distrib]

/-- Additivity of `PaperLib.SpectralPod.stInner` in the second trajectory argument. -/
theorem stInner_add_right (W : Matrix n n ℂ) (q₁ q₂ q₃ : ZMod Nω → (n → ℂ)) :
    stInner W q₁ (q₂ + q₃) = stInner W q₁ q₂ + stInner W q₁ q₃ := by
  simp [stInner_def, Matrix.wInner_add_right, Finset.sum_add_distrib]

/-- Subtraction in the first trajectory argument of `PaperLib.SpectralPod.stInner`. -/
theorem stInner_sub_left (W : Matrix n n ℂ) (q₁ q₂ q₃ : ZMod Nω → (n → ℂ)) :
    stInner W (q₁ - q₂) q₃ = stInner W q₁ q₃ - stInner W q₂ q₃ := by
  simp [stInner_def, Matrix.wInner_sub_left, Finset.sum_sub_distrib]

/-- Subtraction in the second trajectory argument of `PaperLib.SpectralPod.stInner`. -/
theorem stInner_sub_right (W : Matrix n n ℂ) (q₁ q₂ q₃ : ZMod Nω → (n → ℂ)) :
    stInner W q₁ (q₂ - q₃) = stInner W q₁ q₂ - stInner W q₁ q₃ := by
  simp [stInner_def, Matrix.wInner_sub_right, Finset.sum_sub_distrib]

/-- Left linearity of `PaperLib.SpectralPod.stInner` under complex scalar multiplication. -/
theorem stInner_smul_left (W : Matrix n n ℂ) (c : ℂ) (q₁ q₂ : ZMod Nω → (n → ℂ)) :
    stInner W (c • q₁) q₂ = c * stInner W q₁ q₂ := by
  simp [stInner_def, Matrix.wInner_smul_left, Finset.mul_sum]

/-- Right conjugate-linearity of `PaperLib.SpectralPod.stInner` under complex scalar
multiplication. -/
theorem stInner_smul_right (W : Matrix n n ℂ) (c : ℂ) (q₁ q₂ : ZMod Nω → (n → ℂ)) :
    stInner W q₁ (c • q₂) = star c * stInner W q₁ q₂ := by
  simp [stInner_def, Matrix.wInner_smul_right, Finset.mul_sum]

/-- Conjugate symmetry of `PaperLib.SpectralPod.stInner` when `W` is Hermitian (`Wᴴ = W`). -/
theorem stInner_conj_symm {W : Matrix n n ℂ} (hW : W.IsHermitian)
    (q₁ q₂ : ZMod Nω → (n → ℂ)) : stInner W q₂ q₁ = star (stInner W q₁ q₂) := by
  simp only [stInner_def, star_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Matrix.wInner_conj_symm hW (q₁ j) (q₂ j)

/-- Squared discrete space-time weighted norm
$\|q\|_{x,t}^2 = \sum_{j \in \mathbb{Z}/N_\omega\mathbb{Z}} \|q(j)\|_W^2$. -/
noncomputable def stNormSq (W : Matrix n n ℂ) (q : ZMod Nω → (n → ℂ)) : ℝ :=
  ∑ j : ZMod Nω, Matrix.wNormSq W (q j)

/-- Definitional unfolding of `PaperLib.SpectralPod.stNormSq`. -/
theorem stNormSq_def (W : Matrix n n ℂ) (q : ZMod Nω → (n → ℂ)) :
    stNormSq W q = ∑ j : ZMod Nω, Matrix.wNormSq W (q j) := by rfl

@[simp, grind =] theorem stNormSq_zero (W : Matrix n n ℂ) :
    stNormSq W (0 : ZMod Nω → (n → ℂ)) = 0 := by simp [stNormSq_def]

@[simp, grind =] theorem stNormSq_neg (W : Matrix n n ℂ) (q : ZMod Nω → (n → ℂ)) :
    stNormSq W (-q) = stNormSq W q := by simp [stNormSq_def]

@[simp, grind =] theorem stNormSq_smul (W : Matrix n n ℂ) (c : ℂ) (q : ZMod Nω → (n → ℂ)) :
    stNormSq W (c • q) = ‖c‖ ^ 2 * stNormSq W q := by simp [stNormSq_def, Finset.mul_sum]

/-- Nonnegativity of `PaperLib.SpectralPod.stNormSq` for every positive-semidefinite matrix `W`. -/
theorem stNormSq_nonneg {W : Matrix n n ℂ} (hW : W.PosSemidef) (q : ZMod Nω → (n → ℂ)) :
    0 ≤ stNormSq W q := Finset.sum_nonneg fun j _ ↦ Matrix.wNormSq_nonneg hW (q j)

/-- Identification of `PaperLib.SpectralPod.stNormSq` with the real part of
`PaperLib.SpectralPod.stInner W q q`. -/
theorem stNormSq_eq_re_stInner (W : Matrix n n ℂ) (q : ZMod Nω → (n → ℂ)) :
    stNormSq W q = Complex.re (stInner W q q) := by
  simp [stNormSq_def, stInner_def, Matrix.wNormSq_def]

/-- Strict positivity of `PaperLib.SpectralPod.stNormSq` for positive-definite `W` and nonzero
`q`. -/
theorem stNormSq_pos {W : Matrix n n ℂ} (hW : W.PosDef) {q : ZMod Nω → (n → ℂ)} (hq : q ≠ 0) :
    0 < stNormSq W q := by
  have hj : ∃ j : ZMod Nω, q j ≠ 0 := by
    by_contra hall; push Not at hall; exact hq (funext hall)
  obtain ⟨j₀, hj₀⟩ := hj
  exact Finset.sum_pos' (fun j _ ↦ Matrix.wNormSq_nonneg hW.posSemidef (q j))
    ⟨j₀, Finset.mem_univ j₀, Matrix.wNormSq_pos hW hj₀⟩

/-- Definiteness of `PaperLib.SpectralPod.stNormSq` for positive-definite `W`:
`stNormSq W q = 0 ↔ q = 0`. -/
theorem stNormSq_eq_zero_iff {W : Matrix n n ℂ} (hW : W.PosDef) {q : ZMod Nω → (n → ℂ)} :
    stNormSq W q = 0 ↔ q = 0 :=
  ⟨fun h ↦ by_contra fun hq ↦ (stNormSq_pos hW hq).ne' h, fun h ↦ h ▸ stNormSq_zero W⟩

/-- Discrete space-time weighted norm $\|q\|_{x,t} = \sqrt{\|q\|_{x,t}^2}$. -/
noncomputable def stNorm (W : Matrix n n ℂ) (q : ZMod Nω → (n → ℂ)) : ℝ :=
  Real.sqrt (stNormSq W q)

/-- Definitional unfolding of `PaperLib.SpectralPod.stNorm`. -/
theorem stNorm_def (W : Matrix n n ℂ) (q : ZMod Nω → (n → ℂ)) :
    stNorm W q = Real.sqrt (stNormSq W q) := by rfl

/-- Nonnegativity of `PaperLib.SpectralPod.stNorm`. -/
theorem stNorm_nonneg (W : Matrix n n ℂ) (q : ZMod Nω → (n → ℂ)) : 0 ≤ stNorm W q :=
  Real.sqrt_nonneg _

@[simp, grind =] theorem stNorm_zero (W : Matrix n n ℂ) :
    stNorm W (0 : ZMod Nω → (n → ℂ)) = 0 := by simp [stNorm_def]

@[simp, grind =] theorem stNorm_neg (W : Matrix n n ℂ) (q : ZMod Nω → (n → ℂ)) :
    stNorm W (-q) = stNorm W q := by simp [stNorm_def]

@[simp, grind =] theorem stNorm_smul (W : Matrix n n ℂ) (c : ℂ) (q : ZMod Nω → (n → ℂ)) :
    stNorm W (c • q) = ‖c‖ * stNorm W q := by
  rw [stNorm_def, stNormSq_smul, Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c),
    stNorm_def]

/-- Squared space-time norm identity `stNorm W q ^ 2 = stNormSq W q` for positive-semidefinite
`W`. -/
theorem stNorm_sq {W : Matrix n n ℂ} (hW : W.PosSemidef) (q : ZMod Nω → (n → ℂ)) :
    stNorm W q ^ 2 = stNormSq W q := Real.sq_sqrt (stNormSq_nonneg hW q)

private lemma wInner_eq_euclidean_inner (W : Matrix n n ℂ) (x y : n → ℂ) :
    Matrix.wInner W x y = ⟪WithLp.toLp 2 y, WithLp.toLp 2 (W *ᵥ x)⟫_ℂ := by
  rw [Matrix.wInner_def, PiLp.inner_apply]
  simp only [dotProduct, Function.comp_apply, RCLike.inner_apply, RCLike.star_def]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma dft_toLp_mulVec (W : Matrix n n ℂ) (q : ZMod Nω → (n → ℂ)) (k : ZMod Nω) :
    WithLp.toLp 2 (W *ᵥ 𝓕 q k) = 𝓕 (fun j ↦ WithLp.toLp 2 (W *ᵥ q j)) k := by
  ext i; simp [ZMod.dft_apply, Matrix.mulVec_sum, Matrix.mulVec_smul]

private lemma dft_toLp {n' : Type*} (q : ZMod Nω → (n' → ℂ)) (k : ZMod Nω) :
    WithLp.toLp 2 (𝓕 q k) = 𝓕 (fun j ↦ WithLp.toLp 2 (q j)) k := by
  ext i; simp [ZMod.dft_apply]

/-- **Weighted Space-Time Parseval Identity (inner product)**: for any weight matrix
`W : Matrix n n ℂ` and trajectories `q₁, q₂ : ZMod Nω → (n → ℂ)`,
$\sum_{k} \langle (\mathcal{F} q_1)(k), (\mathcal{F} q_2)(k) \rangle_W =
N_\omega \langle q_1, q_2 \rangle_{x,t}$. -/
theorem sum_wInner_dft_eq (W : Matrix n n ℂ) (q₁ q₂ : ZMod Nω → (n → ℂ)) :
    ∑ k : ZMod Nω, Matrix.wInner W (𝓕 q₁ k) (𝓕 q₂ k) = (Nω : ℂ) * stInner W q₁ q₂ := by
  have h1 : ∑ k : ZMod Nω, Matrix.wInner W (𝓕 q₁ k) (𝓕 q₂ k) =
      ∑ k : ZMod Nω, ⟪𝓕 (fun j ↦ WithLp.toLp 2 (q₂ j)) k,
        𝓕 (fun j ↦ WithLp.toLp 2 (W *ᵥ q₁ j)) k⟫_ℂ :=
    Finset.sum_congr rfl fun k _ ↦ by rw [wInner_eq_euclidean_inner, dft_toLp, dft_toLp_mulVec]
  rw [h1, ZMod.sum_inner_dft_eq, stInner_def]
  exact congrArg ((Nω : ℂ) * ·)
    (Finset.sum_congr rfl fun j _ ↦ (wInner_eq_euclidean_inner W (q₁ j) (q₂ j)).symm)

/-- **Weighted Space-Time Parseval Identity (inverse DFT inner product)**: for any weight matrix
`W : Matrix n n ℂ`,
$\sum_{j} \langle (\mathcal{F}^{-1} \hat{q}_1)(j), (\mathcal{F}^{-1} \hat{q}_2)(j) \rangle_W =
N_\omega^{-1} \sum_k \langle \hat{q}_1(k), \hat{q}_2(k) \rangle_W$. -/
theorem sum_wInner_invDFT_eq (W : Matrix n n ℂ) (qhat₁ qhat₂ : ZMod Nω → (n → ℂ)) :
    ∑ j : ZMod Nω, Matrix.wInner W (𝓕⁻ qhat₁ j) (𝓕⁻ qhat₂ j) =
      (Nω : ℂ)⁻¹ * ∑ k : ZMod Nω, Matrix.wInner W (qhat₁ k) (qhat₂ k) := by
  have hN : (Nω : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Nω)
  have h := sum_wInner_dft_eq W (𝓕⁻ qhat₁) (𝓕⁻ qhat₂)
  rw [ZMod.dft.apply_symm_apply, ZMod.dft.apply_symm_apply] at h
  change ∑ k : ZMod Nω, Matrix.wInner W (qhat₁ k) (qhat₂ k) =
      (Nω : ℂ) * ∑ j : ZMod Nω, Matrix.wInner W (𝓕⁻ qhat₁ j) (𝓕⁻ qhat₂ j) at h
  rw [h, inv_mul_cancel_left₀ hN]

/-- **Weighted Space-Time Parseval Identity (norm-squared)**: for any weight matrix
`W : Matrix n n ℂ` (in particular positive-semidefinite weights),
$\|q\|_{x,t}^2 = N_\omega^{-1} \sum_{k} \|(\mathcal{F} q)(k)\|_W^2$. -/
theorem stNormSq_eq_inv_mul_sum_wNormSq_dft (W : Matrix n n ℂ) (q : ZMod Nω → (n → ℂ)) :
    stNormSq W q = (Nω : ℝ)⁻¹ * ∑ k : ZMod Nω, Matrix.wNormSq W (𝓕 q k) := by
  have hN : (Nω : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Nω)
  have hinv : stInner W q q = (Nω : ℂ)⁻¹ * ∑ k : ZMod Nω, Matrix.wInner W (𝓕 q k) (𝓕 q k) := by
    rw [sum_wInner_dft_eq, inv_mul_cancel_left₀ hN]
  have hcast : ((Nω : ℂ)⁻¹) = (((Nω : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [stNormSq_eq_re_stInner, hinv, hcast, Complex.re_ofReal_mul]
  simp [Matrix.wNormSq_def]

/-- **Space-time Parseval residual identity**: for any weight matrix `W : Matrix n n ℂ`, frequency
representation `qhat`, and trajectory `q`,
$\|\mathcal{F}^{-1}\hat{q} - q\|_{x,t}^2 =
N_\omega^{-1} \sum_k \|\hat{q}_k - (\mathcal{F} q)(k)\|_W^2$. -/
theorem stNormSq_invDFT_sub_eq (W : Matrix n n ℂ) (qhat q : ZMod Nω → (n → ℂ)) :
    stNormSq W (𝓕⁻ qhat - q) =
      (Nω : ℝ)⁻¹ * ∑ k : ZMod Nω, Matrix.wNormSq W (qhat k - 𝓕 q k) := by
  rw [stNormSq_eq_inv_mul_sum_wNormSq_dft]
  refine congrArg ((Nω : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [map_sub, Pi.sub_apply, ZMod.dft.apply_symm_apply]

end SpaceTimeInner

/-! ### 2. Empirical SPOD Covariance, Rayleigh Quotient, and Spectral / SVD Optimality -/

section EmpiricalSpod

section EnergyAndCov

variable {Nx Nd : ℕ}

/-- Empirical SPOD energy of a spatial mode `ψ : Fin Nx → ℂ` on `Qhat : Matrix (Fin Nx) (Fin Nd) ℂ`
with respect to weight `W`:
$\frac{1}{N_d} \sum_{d=0}^{N_d - 1} \|\langle \hat{q}_d, \psi \rangle_W\|^2$. -/
noncomputable def empEnergy (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Qhat : Matrix (Fin Nx) (Fin Nd) ℂ) (ψ : Fin Nx → ℂ) : ℝ :=
  (Nd : ℝ)⁻¹ * ∑ d : Fin Nd, ‖Matrix.wInner W (Qhat.col d) ψ‖ ^ 2

/-- Definitional unfolding of `PaperLib.SpectralPod.empEnergy`. -/
theorem empEnergy_def (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Qhat : Matrix (Fin Nx) (Fin Nd) ℂ)
    (ψ : Fin Nx → ℂ) :
    empEnergy W Qhat ψ = (Nd : ℝ)⁻¹ * ∑ d : Fin Nd, ‖Matrix.wInner W (Qhat.col d) ψ‖ ^ 2 := by
  rfl

/-- Nonnegativity of `PaperLib.SpectralPod.empEnergy`. -/
theorem empEnergy_nonneg (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Qhat : Matrix (Fin Nx) (Fin Nd) ℂ)
    (ψ : Fin Nx → ℂ) : 0 ≤ empEnergy W Qhat ψ :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg Nd)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp, grind =] theorem empEnergy_zero (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Qhat : Matrix (Fin Nx) (Fin Nd) ℂ) : empEnergy W Qhat 0 = 0 := by simp [empEnergy_def]

@[simp, grind =] theorem empEnergy_neg (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Qhat : Matrix (Fin Nx) (Fin Nd) ℂ) (ψ : Fin Nx → ℂ) :
    empEnergy W Qhat (-ψ) = empEnergy W Qhat ψ := by simp [empEnergy_def]

@[simp, grind =] theorem empEnergy_smul (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Qhat : Matrix (Fin Nx) (Fin Nd) ℂ) (c : ℂ) (ψ : Fin Nx → ℂ) :
    empEnergy W Qhat (c • ψ) = ‖c‖ ^ 2 * empEnergy W Qhat ψ := by
  simp only [empEnergy_def, Matrix.wInner_smul_right, norm_mul, norm_star, mul_pow,
    ← Finset.mul_sum]; ring

@[simp, grind =] theorem empEnergy_zero_samples (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Qhat : Matrix (Fin Nx) (Fin 0) ℂ) (ψ : Fin Nx → ℂ) : empEnergy W Qhat ψ = 0 := by
  simp [empEnergy_def]

@[simp, grind =] theorem empEnergy_zero_data (W : Matrix (Fin Nx) (Fin Nx) ℂ) (ψ : Fin Nx → ℂ) :
    empEnergy W (0 : Matrix (Fin Nx) (Fin Nd) ℂ) ψ = 0 := by
  simp [empEnergy_def, show (0 : Matrix (Fin Nx) (Fin Nd) ℂ).col = 0 from rfl]

/-- Empirical SPOD Rayleigh quotient
$\lambda(\psi) = \mathrm{empEnergy}_W(\hat{Q}, \psi) / \|\psi\|_W^2$ (0 if $\|\psi\|_W^2 = 0$). -/
noncomputable def empRayleigh (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Qhat : Matrix (Fin Nx) (Fin Nd) ℂ) (ψ : Fin Nx → ℂ) : ℝ :=
  empEnergy W Qhat ψ / Matrix.wNormSq W ψ

/-- Definitional unfolding of `PaperLib.SpectralPod.empRayleigh`. -/
theorem empRayleigh_def (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Qhat : Matrix (Fin Nx) (Fin Nd) ℂ)
    (ψ : Fin Nx → ℂ) : empRayleigh W Qhat ψ = empEnergy W Qhat ψ / Matrix.wNormSq W ψ := by rfl

/-- Nonnegativity of `PaperLib.SpectralPod.empRayleigh` for positive-semidefinite `W`. -/
theorem empRayleigh_nonneg {W : Matrix (Fin Nx) (Fin Nx) ℂ} (hW : W.PosSemidef)
    (Qhat : Matrix (Fin Nx) (Fin Nd) ℂ) (ψ : Fin Nx → ℂ) : 0 ≤ empRayleigh W Qhat ψ :=
  div_nonneg (empEnergy_nonneg W Qhat ψ) (Matrix.wNormSq_nonneg hW ψ)

/-- Scale invariance of `PaperLib.SpectralPod.empRayleigh` under nonzero scalar multiples. -/
theorem empRayleigh_smul (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Qhat : Matrix (Fin Nx) (Fin Nd) ℂ)
    {c : ℂ} (hc : c ≠ 0) (ψ : Fin Nx → ℂ) :
    empRayleigh W Qhat (c • ψ) = empRayleigh W Qhat ψ := by
  have hnc : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  rw [empRayleigh_def, empEnergy_smul, Matrix.wNormSq_smul, mul_div_mul_left _ _ hnc,
    ← empRayleigh_def]

/-- Weighted normalized snapshot data matrix
$N_d^{-1/2} W^{1/2} \hat{Q} \in \mathbb{C}^{N_x \times N_d}$. -/
noncomputable def weightedDataMatrix (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Qhat : Matrix (Fin Nx) (Fin Nd) ℂ) : Matrix (Fin Nx) (Fin Nd) ℂ :=
  ((Real.sqrt Nd : ℂ)⁻¹) • (CFC.sqrt W * Qhat)

/-- Definitional unfolding of `PaperLib.SpectralPod.weightedDataMatrix`. -/
theorem weightedDataMatrix_def (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Qhat : Matrix (Fin Nx) (Fin Nd) ℂ) :
    weightedDataMatrix W Qhat = ((Real.sqrt Nd : ℂ)⁻¹) • (CFC.sqrt W * Qhat) := by rfl

@[simp, grind =] theorem weightedDataMatrix_zero_data (W : Matrix (Fin Nx) (Fin Nx) ℂ) :
    weightedDataMatrix W (0 : Matrix (Fin Nx) (Fin Nd) ℂ) = 0 := by simp [weightedDataMatrix_def]

/-- Weighted empirical SPOD covariance operator
$\mathbf{S}_W = (N_d^{-1/2} W^{1/2} \hat{Q})(N_d^{-1/2} W^{1/2} \hat{Q})^*$. -/
noncomputable def weightedCovOp (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Qhat : Matrix (Fin Nx) (Fin Nd) ℂ) : Matrix (Fin Nx) (Fin Nx) ℂ :=
  weightedDataMatrix W Qhat * (weightedDataMatrix W Qhat)ᴴ

/-- Definitional unfolding of `PaperLib.SpectralPod.weightedCovOp`. -/
theorem weightedCovOp_def (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Qhat : Matrix (Fin Nx) (Fin Nd) ℂ) :
    weightedCovOp W Qhat = weightedDataMatrix W Qhat * (weightedDataMatrix W Qhat)ᴴ := by rfl

/-- The weighted SPOD covariance operator is Hermitian. -/
theorem isHermitian_weightedCovOp (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Qhat : Matrix (Fin Nx) (Fin Nd) ℂ) : (weightedCovOp W Qhat).IsHermitian :=
  Matrix.isHermitian_mul_conjTranspose_self (weightedDataMatrix W Qhat)

/-- The weighted SPOD covariance operator is positive semidefinite. -/
theorem posSemidef_weightedCovOp (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Qhat : Matrix (Fin Nx) (Fin Nd) ℂ) : (weightedCovOp W Qhat).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose (weightedDataMatrix W Qhat)

private lemma cfcSqrt_isHermitian (W : Matrix (Fin Nx) (Fin Nx) ℂ) : (CFC.sqrt W).IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)).isHermitian

private lemma mulVec_col_eq_mul_col {p q r : ℕ} (M : Matrix (Fin p) (Fin q) ℂ)
    (N : Matrix (Fin q) (Fin r) ℂ) (d : Fin r) : M *ᵥ N.col d = (M * N).col d := by
  ext i; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col_apply]

private lemma conjTranspose_weightedDataMatrix_mulVec {W : Matrix (Fin Nx) (Fin Nx) ℂ}
    (hW : W.PosSemidef) (Qhat : Matrix (Fin Nx) (Fin Nd) ℂ) (ψ : Fin Nx → ℂ) (d : Fin Nd) :
    ((weightedDataMatrix W Qhat)ᴴ *ᵥ (CFC.sqrt W *ᵥ ψ)) d =
      (Real.sqrt Nd : ℂ)⁻¹ * Matrix.wInner W ψ (Qhat.col d) := by
  have hcol : CFC.sqrt W *ᵥ Qhat.col d = (CFC.sqrt W * Qhat).col d :=
    mulVec_col_eq_mul_col (CFC.sqrt W) Qhat d
  rw [weightedDataMatrix_def, Matrix.conjTranspose_smul, Matrix.smul_mulVec, Pi.smul_apply,
    smul_eq_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal]
  congr 1; rw [Matrix.wInner_eq_dotProduct_cfcSqrt hW, hcol]
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Function.comp_apply,
    Matrix.col_apply, RCLike.star_def]

/-- **Quadratic-form equivalence for `PaperLib.SpectralPod.empEnergy`**: when `W.PosSemidef`, the
empirical energy of `ψ` equals the Euclidean quadratic form of `weightedCovOp W Qhat` at
$u = W^{1/2} \psi$. -/
theorem empEnergy_eq_dotProduct_weightedCovOp {W : Matrix (Fin Nx) (Fin Nx) ℂ}
    (hW : W.PosSemidef) (Qhat : Matrix (Fin Nx) (Fin Nd) ℂ) (ψ : Fin Nx → ℂ) :
    empEnergy W Qhat ψ =
      RCLike.re (Matrix.wInner (1 : Matrix (Fin Nx) (Fin Nx) ℂ)
        (weightedCovOp W Qhat *ᵥ (CFC.sqrt W *ᵥ ψ)) (CFC.sqrt W *ᵥ ψ)) := by
  let A := weightedDataMatrix W Qhat
  let u := CFC.sqrt W *ᵥ ψ
  have hquad : Matrix.wInner (1 : Matrix (Fin Nx) (Fin Nx) ℂ) (weightedCovOp W Qhat *ᵥ u) u =
      dotProduct (star ∘ (Aᴴ *ᵥ u)) (Aᴴ *ᵥ u) := by
    rw [Matrix.wInner_one, weightedCovOp_def]
    calc star u ⬝ᵥ ((A * Aᴴ) *ᵥ u) = star u ⬝ᵥ (A *ᵥ (Aᴴ *ᵥ u)) := by
            simp only [← Matrix.mulVec_mulVec]
      _ = (star u ᵥ* A) ⬝ᵥ (Aᴴ *ᵥ u) := Matrix.dotProduct_mulVec (star u) A (Aᴴ *ᵥ u)
      _ = star (Aᴴ *ᵥ u) ⬝ᵥ (Aᴴ *ᵥ u) := by
            conv_rhs => rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      _ = dotProduct (star ∘ (Aᴴ *ᵥ u)) (Aᴴ *ᵥ u) := rfl
  have hre : RCLike.re (dotProduct (star ∘ (Aᴴ *ᵥ u)) (Aᴴ *ᵥ u)) =
      ∑ d : Fin Nd, ‖(Aᴴ *ᵥ u) d‖ ^ 2 := by
    simp only [dotProduct, Function.comp_apply, map_sum, RCLike.star_def, RCLike.conj_mul,
      ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [hquad, hre]
  have hterm (d : Fin Nd) :
      ‖(Aᴴ *ᵥ u) d‖ ^ 2 = (Nd : ℝ)⁻¹ * ‖Matrix.wInner W (Qhat.col d) ψ‖ ^ 2 := by
    rw [show (Aᴴ *ᵥ u) d = (Real.sqrt Nd : ℂ)⁻¹ * Matrix.wInner W ψ (Qhat.col d) from
        conjTranspose_weightedDataMatrix_mulVec hW Qhat ψ d,
      norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg Nd), inv_pow, Real.sq_sqrt (Nat.cast_nonneg Nd),
      Matrix.wInner_conj_symm hW.isHermitian (Qhat.col d) ψ, norm_star]
  simp_rw [hterm, ← Finset.mul_sum, empEnergy_def]

/-- Non-vanishing of $W^{1/2} \psi$ and positivity of its Euclidean squared norm when
`W.PosDef` and `ψ ≠ 0`. -/
theorem wNormSq_one_cfcSqrt_pos {W : Matrix (Fin Nx) (Fin Nx) ℂ} (hW : W.PosDef)
    {ψ : Fin Nx → ℂ} (hψ : ψ ≠ 0) :
    0 < Matrix.wNormSq (1 : Matrix (Fin Nx) (Fin Nx) ℂ) (CFC.sqrt W *ᵥ ψ) := by
  rw [Matrix.wNormSq_one, ← Matrix.wNormSq_eq_sum_cfcSqrt hW.posSemidef ψ]
  exact Matrix.wNormSq_pos hW hψ

/-- **Rayleigh quotient equivalence**: for positive-semidefinite `W` (and in particular
positive-definite `W`, where `CFC.sqrt W *ᵥ ψ` has strictly positive norm for `ψ ≠ 0`),
`empRayleigh W Qhat ψ` equals the standard Rayleigh quotient of `weightedCovOp W Qhat` at
$u = W^{1/2} \psi$. -/
theorem empRayleigh_eq_rayleigh_weightedCovOp {W : Matrix (Fin Nx) (Fin Nx) ℂ}
    (hW : W.PosSemidef) (Qhat : Matrix (Fin Nx) (Fin Nd) ℂ) (ψ : Fin Nx → ℂ) :
    empRayleigh W Qhat ψ =
      RCLike.re (Matrix.wInner (1 : Matrix (Fin Nx) (Fin Nx) ℂ)
          (weightedCovOp W Qhat *ᵥ (CFC.sqrt W *ᵥ ψ)) (CFC.sqrt W *ᵥ ψ)) /
        Matrix.wNormSq (1 : Matrix (Fin Nx) (Fin Nx) ℂ) (CFC.sqrt W *ᵥ ψ) := by
  rw [empRayleigh_def, empEnergy_eq_dotProduct_weightedCovOp hW,
    Matrix.wNormSq_one, ← Matrix.wNormSq_eq_sum_cfcSqrt hW ψ]

end EnergyAndCov

section SpectralAndSvd

variable {Nx Nd : ℕ}

private lemma inv_cfcSqrt_mul_of_posDef {W : Matrix (Fin Nx) (Fin Nx) ℂ} (hW : W.PosDef) :
    (CFC.sqrt W)⁻¹ * CFC.sqrt W = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (hW.isStrictlyPositive.isUnit_cfcSqrt W))

private lemma conjTranspose_spodModes_mul_weight {W : Matrix (Fin Nx) (Fin Nx) ℂ}
    (hW : W.PosDef) (U : Matrix (Fin Nx) (Fin Nx) ℂ) :
    ((CFC.sqrt W)⁻¹ * U)ᴴ * W = Uᴴ * CFC.sqrt W := by
  have hS : (CFC.sqrt W).IsHermitian := cfcSqrt_isHermitian W
  have hsq : CFC.sqrt W * CFC.sqrt W = W :=
    CFC.sqrt_mul_sqrt_self W (Matrix.PosSemidef.nonneg hW.posSemidef)
  calc ((CFC.sqrt W)⁻¹ * U)ᴴ * W
      = Uᴴ * (((CFC.sqrt W)⁻¹)ᴴ * (CFC.sqrt W * CFC.sqrt W)) := by
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]; conv_lhs => rhs; rhs; rw [← hsq]
    _ = Uᴴ * (((CFC.sqrt W)⁻¹ * CFC.sqrt W) * CFC.sqrt W) := by
          rw [Matrix.conjTranspose_nonsing_inv, hS.eq, Matrix.mul_assoc]
    _ = Uᴴ * CFC.sqrt W := by rw [inv_cfcSqrt_mul_of_posDef hW, Matrix.one_mul]

private lemma wInner_eq_conjTranspose_mul_mulVec {p q : ℕ} (W : Matrix (Fin p) (Fin p) ℂ)
    (M : Matrix (Fin p) (Fin q) ℂ) (x : Fin p → ℂ) (m : Fin q) :
    Matrix.wInner W x (M.col m) = ((Mᴴ * W) *ᵥ x) m := by
  simp only [Matrix.wInner_def, dotProduct, Matrix.mulVec, Matrix.col_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Function.comp_apply, RCLike.star_def, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

/-- If `W` is positive definite and `U` is unitary, then $\Psi = W^{-1/2} U$ has $W$-orthonormal
columns. -/
theorem isWOrthonormal_inv_cfcSqrt_mul_unitary {W : Matrix (Fin Nx) (Fin Nx) ℂ} (hW : W.PosDef)
    (U : Matrix.unitaryGroup (Fin Nx) ℂ) :
    Matrix.IsWOrthonormal W ((CFC.sqrt W)⁻¹ * (U : Matrix (Fin Nx) (Fin Nx) ℂ)) :=
  (Matrix.isWOrthonormal_inv_cfcSqrt_mul_iff hW).mpr
    (Matrix.IsUnitaryCols.of_mem_unitaryGroup U.property)

/-- **Mode-expansion energy orthogonality**: for $\Psi = W^{-1/2} U$ diagonalizing
`weightedCovOp W Qhat` with eigenvalues `lam`, the SPOD expansion coefficients
$a_d = \Psi^* W \hat{q}_d$ satisfy
$\frac{1}{N_d} \sum_d a_{d,m} \overline{a_{d,l}} = \delta_{ml} \lambda_m$
and $\frac{1}{N_d} \sum_d \|a_{d,m}\|^2 = \lambda_m$. -/
theorem spodCoeff_energy_orthogonality {W : Matrix (Fin Nx) (Fin Nx) ℂ} (hW : W.PosDef)
    (Qhat : Matrix (Fin Nx) (Fin Nd) ℂ) (U : Matrix.unitaryGroup (Fin Nx) ℂ) (lam : Fin Nx → ℝ)
    (hdiag : weightedCovOp W Qhat =
      (U : Matrix (Fin Nx) (Fin Nx) ℂ) * Matrix.diagonal (fun m ↦ (lam m : ℂ)) *
        (U : Matrix (Fin Nx) (Fin Nx) ℂ)ᴴ) :
    let Ψ : Matrix (Fin Nx) (Fin Nx) ℂ := (CFC.sqrt W)⁻¹ * (U : Matrix (Fin Nx) (Fin Nx) ℂ)
    let a : Fin Nd → Fin Nx → ℂ := fun d ↦ (Ψᴴ * W) *ᵥ Qhat.col d
    (∀ m : Fin Nx, (Nd : ℝ)⁻¹ * ∑ d : Fin Nd, ‖a d m‖ ^ 2 = lam m) ∧
    (∀ m l : Fin Nx, (Nd : ℂ)⁻¹ * ∑ d : Fin Nd, a d m * star (a d l) =
      if m = l then (lam m : ℂ) else 0) := by
  intro Ψ a
  let Umat : Matrix (Fin Nx) (Fin Nx) ℂ := U
  have hUunit : Umatᴴ * Umat = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  let B : Matrix (Fin Nx) (Fin Nd) ℂ := Umatᴴ * weightedDataMatrix W Qhat
  have hB_entry (m : Fin Nx) (d : Fin Nd) : B m d = (Real.sqrt Nd : ℂ)⁻¹ * a d m := by
    have ha : a d m = (Umatᴴ * (CFC.sqrt W * Qhat)) m d := by
      dsimp only [a]; rw [conjTranspose_spodModes_mul_weight hW Umat, mulVec_col_eq_mul_col,
        Matrix.mul_assoc]; rfl
    rw [ha]; simp [B, weightedDataMatrix_def, Matrix.mul_smul]
  have hBB : B * Bᴴ = Matrix.diagonal (fun m ↦ (lam m : ℂ)) := by
    calc B * Bᴴ = Umatᴴ * weightedCovOp W Qhat * Umat := by
            simp only [B, weightedCovOp_def, Matrix.conjTranspose_mul,
              Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (Umatᴴ * Umat) * Matrix.diagonal (fun m ↦ (lam m : ℂ)) * (Umatᴴ * Umat) := by
            rw [hdiag]; change Umatᴴ * (Umat * Matrix.diagonal _ * Umatᴴ) * Umat = _
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun m ↦ (lam m : ℂ)) := by rw [hUunit, Matrix.one_mul, Matrix.mul_one]
  have horth : ∀ m l : Fin Nx, (Nd : ℂ)⁻¹ * ∑ d : Fin Nd, a d m * star (a d l) =
      if m = l then (lam m : ℂ) else 0 := fun m l ↦ by
    have hml := congrFun (congrFun hBB m) l; rw [Matrix.diagonal_apply] at hml
    have hLHS : (B * Bᴴ) m l = (Nd : ℂ)⁻¹ * ∑ d : Fin Nd, a d m * star (a d l) := by
      rw [Matrix.mul_apply]
      have hterm (d : Fin Nd) : B m d * Bᴴ d l = (Nd : ℂ)⁻¹ * (a d m * star (a d l)) := by
        rw [Matrix.conjTranspose_apply, hB_entry m d, hB_entry l d, star_mul',
          Complex.star_def, map_inv₀, Complex.conj_ofReal]
        have hsqrt : (Real.sqrt Nd : ℂ)⁻¹ * (Real.sqrt Nd : ℂ)⁻¹ = (Nd : ℂ)⁻¹ := by
          rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg Nd)]
          push_cast; rfl
        calc (Real.sqrt Nd : ℂ)⁻¹ * a d m * ((Real.sqrt Nd : ℂ)⁻¹ * star (a d l))
            = ((Real.sqrt Nd : ℂ)⁻¹ * (Real.sqrt Nd : ℂ)⁻¹) * (a d m * star (a d l)) := by ring
          _ = (Nd : ℂ)⁻¹ * (a d m * star (a d l)) := by rw [hsqrt]
      simp_rw [hterm, ← Finset.mul_sum]
    rw [← hLHS, hml]
  refine ⟨fun m ↦ ?_, horth⟩
  have hmm := congrArg Complex.re (horth m m)
  simp only [↓reduceIte, Complex.ofReal_re] at hmm
  have hterm (d : Fin Nd) : a d m * star (a d m) = ((‖a d m‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hcast : (Nd : ℂ)⁻¹ = (((Nd : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  simp_rw [hterm, ← Complex.ofReal_sum] at hmm
  rw [hcast, ← Complex.ofReal_mul, Complex.ofReal_re] at hmm; exact hmm

/-- **Mode energy equals eigenvalue**: if `weightedCovOp W Qhat = U * diagonal lam * Uᴴ` with
unitary `U` and $\Psi = W^{-1/2} U$, then `empEnergy W Qhat (Ψ.col m) = lam m` for every `m`. -/
theorem empEnergy_spodMode_eq {W : Matrix (Fin Nx) (Fin Nx) ℂ} (hW : W.PosDef)
    (Qhat : Matrix (Fin Nx) (Fin Nd) ℂ) (U : Matrix.unitaryGroup (Fin Nx) ℂ) (lam : Fin Nx → ℝ)
    (hdiag : weightedCovOp W Qhat =
      (U : Matrix (Fin Nx) (Fin Nx) ℂ) * Matrix.diagonal (fun m ↦ (lam m : ℂ)) *
        (U : Matrix (Fin Nx) (Fin Nx) ℂ)ᴴ) (m : Fin Nx) :
    empEnergy W Qhat (((CFC.sqrt W)⁻¹ * (U : Matrix (Fin Nx) (Fin Nx) ℂ)).col m) = lam m := by
  rw [empEnergy_def]
  simp_rw [wInner_eq_conjTranspose_mul_mulVec]
  exact (spodCoeff_energy_orthogonality hW Qhat U lam hdiag).1 m

private lemma isWOrthonormal_firstCols {W : Matrix (Fin Nx) (Fin Nx) ℂ}
    {Ψ : Matrix (Fin Nx) (Fin Nx) ℂ} (hΨ : Matrix.IsWOrthonormal W Ψ) {r : ℕ} (hr : r ≤ Nx) :
    Matrix.IsWOrthonormal W (Matrix.of fun i (m : Fin r) ↦ Ψ i (Fin.castLE hr m)) := by
  rw [Matrix.isWOrthonormal_iff]; ext m l
  have hml := congrFun (congrFun (Matrix.isWOrthonormal_iff.mp hΨ)
    (Fin.castLE hr m)) (Fin.castLE hr l)
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply, (Fin.castLE_injective hr).eq_iff] using hml

private lemma sum_castLE_eq_sum_filter_lt {α : Type*} [AddCommMonoid α] {N r : ℕ} (hr : r ≤ N)
    (f : Fin N → α) :
    ∑ m : Fin r, f (Fin.castLE hr m) =
      ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ m.val < r), f m :=
  Finset.sum_nbij (fun m : Fin r ↦ Fin.castLE hr m)
    (fun m _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.castLE_injective hr h)
    (fun m hm ↦ ⟨⟨m.val, (Finset.mem_filter.mp hm).2⟩, Finset.mem_univ _, by ext; rfl⟩)
    (fun _ _ ↦ rfl)

private lemma wNormSq_sub_wOrthProj_firstCols {W : Matrix (Fin Nx) (Fin Nx) ℂ}
    (hW : W.IsHermitian) {Ψ : Matrix (Fin Nx) (Fin Nx) ℂ} (hΨ : Matrix.IsWOrthonormal W Ψ)
    {r : ℕ} (hr : r ≤ Nx) (x : Fin Nx → ℂ) :
    Matrix.wNormSq W
        (x - Matrix.wOrthProj W (Matrix.of fun i (m : Fin r) ↦ Ψ i (Fin.castLE hr m)) *ᵥ x) =
      ∑ m ∈ Finset.univ.filter (fun m : Fin Nx ↦ r ≤ m.val), ‖((Ψᴴ * W) *ᵥ x) m‖ ^ 2 := by
  let Ψ_r : Matrix (Fin Nx) (Fin r) ℂ := Matrix.of fun i (m : Fin r) ↦ Ψ i (Fin.castLE hr m)
  have hΨr := isWOrthonormal_firstCols hΨ hr
  have hpyth := hΨr.wNormSq_pythagorean hW x 0
  rw [Matrix.mulVec_zero, sub_zero, sub_zero] at hpyth
  have hfull : Matrix.wNormSq W x = ∑ m : Fin Nx, ‖((Ψᴴ * W) *ᵥ x) m‖ ^ 2 := by
    have h1 := hΨ.wNormSq_wOrthProj x
    rw [hΨ.wOrthProj_eq_one_of_card_eq rfl, Matrix.one_mulVec] at h1
    rw [h1]; exact Finset.sum_congr rfl fun m _ ↦ by rw [wInner_eq_conjTranspose_mul_mulVec]
  have hproj : Matrix.wNormSq W (Matrix.wOrthProj W Ψ_r *ᵥ x) =
      ∑ m ∈ Finset.univ.filter (fun m : Fin Nx ↦ m.val < r), ‖((Ψᴴ * W) *ᵥ x) m‖ ^ 2 := by
    rw [hΨr.wNormSq_wOrthProj x, ← sum_castLE_eq_sum_filter_lt hr]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [wInner_eq_conjTranspose_mul_mulVec]
    have hcol : Ψ_r.col m = Ψ.col (Fin.castLE hr m) := rfl
    have heq : ((Ψ_rᴴ * W) *ᵥ x) m = ((Ψᴴ * W) *ᵥ x) (Fin.castLE hr m) := by
      rw [← wInner_eq_conjTranspose_mul_mulVec, ← wInner_eq_conjTranspose_mul_mulVec, hcol]
    rw [heq]
  have hpart : ∑ m : Fin Nx, ‖((Ψᴴ * W) *ᵥ x) m‖ ^ 2 =
      (∑ m ∈ Finset.univ.filter (fun m : Fin Nx ↦ m.val < r), ‖((Ψᴴ * W) *ᵥ x) m‖ ^ 2) +
      (∑ m ∈ Finset.univ.filter (fun m : Fin Nx ↦ r ≤ m.val), ‖((Ψᴴ * W) *ᵥ x) m‖ ^ 2) := by
    simpa [not_lt] using (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun m : Fin Nx ↦ m.val < r) (fun m ↦ ‖((Ψᴴ * W) *ᵥ x) m‖ ^ 2)).symm
  linarith

/-- **Exact truncated SPOD residual formula**: for any $r \le N_x$, projecting every realization
$\hat{q}_d$ onto the first $r$ SPOD modes $\Psi_r$ yields exact empirical residual energy equal to
the tail eigenvalue sum $\sum_{m \ge r} \lambda_m$. -/
theorem spod_truncation_error_eq {W : Matrix (Fin Nx) (Fin Nx) ℂ} (hW : W.PosDef)
    (Qhat : Matrix (Fin Nx) (Fin Nd) ℂ) (U : Matrix.unitaryGroup (Fin Nx) ℂ) (lam : Fin Nx → ℝ)
    (hdiag : weightedCovOp W Qhat =
      (U : Matrix (Fin Nx) (Fin Nx) ℂ) * Matrix.diagonal (fun m ↦ (lam m : ℂ)) *
        (U : Matrix (Fin Nx) (Fin Nx) ℂ)ᴴ) {r : ℕ} (hr : r ≤ Nx) :
    let Ψ : Matrix (Fin Nx) (Fin Nx) ℂ := (CFC.sqrt W)⁻¹ * (U : Matrix (Fin Nx) (Fin Nx) ℂ)
    let Ψ_r : Matrix (Fin Nx) (Fin r) ℂ := Matrix.of fun i (m : Fin r) ↦ Ψ i (Fin.castLE hr m)
    (Nd : ℝ)⁻¹ * ∑ d : Fin Nd,
        Matrix.wNormSq W (Qhat.col d - Matrix.wOrthProj W Ψ_r *ᵥ Qhat.col d) =
      ∑ m ∈ Finset.univ.filter (fun m : Fin Nx ↦ r ≤ m.val), lam m := by
  intro Ψ Ψ_r
  have hΨ := isWOrthonormal_inv_cfcSqrt_mul_unitary hW U
  have hcoeff := (spodCoeff_energy_orthogonality hW Qhat U lam hdiag).1
  have hres (d : Fin Nd) :
      Matrix.wNormSq W (Qhat.col d - Matrix.wOrthProj W Ψ_r *ᵥ Qhat.col d) =
        ∑ m ∈ Finset.univ.filter (fun m : Fin Nx ↦ r ≤ m.val),
          ‖((Ψᴴ * W) *ᵥ Qhat.col d) m‖ ^ 2 :=
    wNormSq_sub_wOrthProj_firstCols hW.isHermitian hΨ hr (Qhat.col d)
  simp_rw [hres]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ hcoeff m

/-- **Total trace-energy identity**: the empirical mean squared $W$-norm of the ensemble equals
the sum of all SPOD eigenvalues $\sum_{m=0}^{N_x - 1} \lambda_m$. -/
theorem spod_trace_energy_eq {W : Matrix (Fin Nx) (Fin Nx) ℂ} (hW : W.PosDef)
    (Qhat : Matrix (Fin Nx) (Fin Nd) ℂ) (U : Matrix.unitaryGroup (Fin Nx) ℂ) (lam : Fin Nx → ℝ)
    (hdiag : weightedCovOp W Qhat =
      (U : Matrix (Fin Nx) (Fin Nx) ℂ) * Matrix.diagonal (fun m ↦ (lam m : ℂ)) *
        (U : Matrix (Fin Nx) (Fin Nx) ℂ)ᴴ) :
    (Nd : ℝ)⁻¹ * ∑ d : Fin Nd, Matrix.wNormSq W (Qhat.col d) = ∑ m : Fin Nx, lam m := by
  simpa [Matrix.wOrthProj_def] using spod_truncation_error_eq hW Qhat U lam hdiag (Nat.zero_le Nx)

private lemma sum_weighted_antitone_le_head {N r : ℕ} {lam w : Fin N → ℝ} (hanti : Antitone lam)
    (hlam_nn : ∀ m, 0 ≤ lam m) (hw_nn : ∀ m, 0 ≤ w m) (hw_le : ∀ m, w m ≤ 1)
    (hw_sum : ∑ m : Fin N, w m ≤ (r : ℝ)) (hr : r ≤ N) :
    ∑ m : Fin N, w m * lam m ≤ ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ m.val < r), lam m := by
  let S₁ := Finset.univ.filter (fun m : Fin N ↦ m.val < r)
  let S₂ := Finset.univ.filter (fun m : Fin N ↦ r ≤ m.val)
  let pivot : ℝ := if hlt : r < N then lam ⟨r, hlt⟩ else 0
  have hpivot_nn : 0 ≤ pivot := by dsimp only [pivot]; split_ifs with hlt <;> [exact hlam_nn _; rfl]
  have hsplit (f : Fin N → ℝ) : ∑ m : Fin N, f m = (∑ m ∈ S₁, f m) + ∑ m ∈ S₂, f m := by
    simpa [S₁, S₂, not_lt] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin N ↦ m.val < r) f).symm
  have hcard : (S₁.card : ℝ) = (r : ℝ) := by
    simpa [S₁] using (sum_castLE_eq_sum_filter_lt hr (fun _ ↦ (1 : ℝ))).symm
  have hhead : ∑ m ∈ S₁, (1 - w m) * pivot ≤ ∑ m ∈ S₁, (1 - w m) * lam m :=
    Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left
      (by dsimp only [pivot]; split_ifs with hlt
          · exact hanti (show m ≤ ⟨r, hlt⟩ from le_of_lt (Finset.mem_filter.mp hm).2)
          · exact hlam_nn m) (sub_nonneg.mpr (hw_le m))
  have htail : ∑ m ∈ S₂, w m * lam m ≤ ∑ m ∈ S₂, w m * pivot :=
    Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left
      (by dsimp only [pivot]; split_ifs with hlt
          · exact hanti (show (⟨r, hlt⟩ : Fin N) ≤ m from (Finset.mem_filter.mp hm).2)
          · exact absurd (lt_of_le_of_lt (Finset.mem_filter.mp hm).2 m.isLt) hlt) (hw_nn m)
  have hlhs : ∑ m ∈ S₁, (1 - w m) * pivot = ((r : ℝ) - ∑ m ∈ S₁, w m) * pivot := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  have hrhs : ∑ m ∈ S₁, (1 - w m) * lam m = (∑ m ∈ S₁, lam m) - ∑ m ∈ S₁, w m * lam m := by
    simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]
  have hbudget : (∑ m ∈ S₂, w m) * pivot ≤ ((r : ℝ) - ∑ m ∈ S₁, w m) * pivot :=
    mul_le_mul_of_nonneg_right (by linarith [hsplit w]) hpivot_nn
  rw [hsplit (fun m ↦ w m * lam m)]; rw [← Finset.sum_mul] at htail; linarith

/-- **Ky Fan trace optimality for SPOD**: for any $W$-orthonormal frame
$\Phi \in \mathbb{C}^{N_x \times r}$, the total empirical energy captured by the columns of $\Phi$
is bounded above by the sum of the leading $r$ SPOD eigenvalues. -/
theorem spod_ky_fan_optimality {W : Matrix (Fin Nx) (Fin Nx) ℂ} (hW : W.PosDef)
    (Qhat : Matrix (Fin Nx) (Fin Nd) ℂ) (U : Matrix.unitaryGroup (Fin Nx) ℂ) (lam : Fin Nx → ℝ)
    (hanti : Antitone lam) (hlam : ∀ m, 0 ≤ lam m)
    (hdiag : weightedCovOp W Qhat =
      (U : Matrix (Fin Nx) (Fin Nx) ℂ) * Matrix.diagonal (fun m ↦ (lam m : ℂ)) *
        (U : Matrix (Fin Nx) (Fin Nx) ℂ)ᴴ)
    {r : ℕ} (Φ : Matrix (Fin Nx) (Fin r) ℂ) (hΦ : Matrix.IsWOrthonormal W Φ) :
    ∑ j : Fin r, empEnergy W Qhat (Φ.col j) ≤
      ∑ m ∈ Finset.univ.filter (fun m : Fin Nx ↦ m.val < r), lam m := by
  let Umat : Matrix (Fin Nx) (Fin Nx) ℂ := U
  let Ψ : Matrix (Fin Nx) (Fin Nx) ℂ := (CFC.sqrt W)⁻¹ * Umat
  have hΨ := isWOrthonormal_inv_cfcSqrt_mul_unitary hW U
  have hr : r ≤ Nx := by
    simpa using ((Matrix.isWOrthonormal_iff_isUnitaryCols_cfcSqrt hW.posSemidef).mp hΦ).card_le
  let w : Fin Nx → ℝ := fun m ↦ ∑ j : Fin r, ‖Matrix.wInner W (Φ.col j) (Ψ.col m)‖ ^ 2
  have henergy (j : Fin r) : empEnergy W Qhat (Φ.col j) =
      ∑ m : Fin Nx, ‖Matrix.wInner W (Φ.col j) (Ψ.col m)‖ ^ 2 * lam m := by
    let v : Fin Nx → ℂ := CFC.sqrt W *ᵥ Φ.col j
    have hcoeff (m : Fin Nx) : (Umatᴴ *ᵥ v) m = Matrix.wInner W (Φ.col j) (Ψ.col m) := by
      rw [show (Umatᴴ *ᵥ v) m = ((Ψᴴ * W) *ᵥ Φ.col j) m by
          dsimp only [v, Ψ]; rw [conjTranspose_spodModes_mul_weight hW Umat, Matrix.mulVec_mulVec],
        ← wInner_eq_conjTranspose_mul_mulVec]
    rw [empEnergy_eq_dotProduct_weightedCovOp hW.posSemidef, hdiag]
    have hquad : Matrix.wInner (1 : Matrix (Fin Nx) (Fin Nx) ℂ)
        ((Umat * Matrix.diagonal (fun m ↦ (lam m : ℂ)) * Umatᴴ) *ᵥ v) v =
        ∑ m : Fin Nx, (lam m : ℂ) * ((‖(Umatᴴ *ᵥ v) m‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.wInner_one]
      calc star v ⬝ᵥ ((Umat * Matrix.diagonal (fun m ↦ (lam m : ℂ)) * Umatᴴ) *ᵥ v)
          = star v ⬝ᵥ (Umat *ᵥ (Matrix.diagonal (fun m ↦ (lam m : ℂ)) *ᵥ (Umatᴴ *ᵥ v))) := by
              simp only [← Matrix.mulVec_mulVec]
        _ = (star v ᵥ* Umat) ⬝ᵥ (Matrix.diagonal (fun m ↦ (lam m : ℂ)) *ᵥ (Umatᴴ *ᵥ v)) :=
              Matrix.dotProduct_mulVec (star v) Umat _
        _ = star (Umatᴴ *ᵥ v) ⬝ᵥ (Matrix.diagonal (fun m ↦ (lam m : ℂ)) *ᵥ (Umatᴴ *ᵥ v)) := by
              conv_rhs => rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
        _ = ∑ m : Fin Nx, (lam m : ℂ) * ((‖(Umatᴴ *ᵥ v) m‖ ^ 2 : ℝ) : ℂ) := by
              simp only [dotProduct, Matrix.mulVec_diagonal]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [mul_left_comm, Pi.star_apply, RCLike.star_def, RCLike.conj_mul,
                ← RCLike.ofReal_pow]; rfl
    rw [hquad, map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re, mul_comm, hcoeff m]
  have hsum_energy : ∑ j : Fin r, empEnergy W Qhat (Φ.col j) = ∑ m : Fin Nx, w m * lam m := by
    simp_rw [henergy]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ (Finset.sum_mul _ _ _).symm
  have hw_le (m : Fin Nx) : w m ≤ 1 := by
    have hbes := hΦ.sum_norm_wInner_sq_le hW.posSemidef (Ψ.col m)
    have hsym (j : Fin r) : ‖Matrix.wInner W (Φ.col j) (Ψ.col m)‖ ^ 2 =
        ‖Matrix.wInner W (Ψ.col m) (Φ.col j)‖ ^ 2 := by
      rw [Matrix.wInner_conj_symm hW.isHermitian, norm_star]
    simp_rw [w, hsym]; refine hbes.trans_eq ?_
    rw [show Ψ.col m = Ψ *ᵥ Pi.single m 1 from (Matrix.mulVec_single_one Ψ m).symm,
      hΨ.wNormSq_mulVec, Finset.sum_eq_single m (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp
  have hw_sum : ∑ m : Fin Nx, w m ≤ (r : ℝ) := by
    dsimp only [w]; rw [Finset.sum_comm]
    have hcol (j : Fin r) : ∑ m : Fin Nx, ‖Matrix.wInner W (Φ.col j) (Ψ.col m)‖ ^ 2 = 1 := by
      rw [← hΨ.wNormSq_wOrthProj (Φ.col j), hΨ.wOrthProj_eq_one_of_card_eq rfl, Matrix.one_mulVec,
        show Φ.col j = Φ *ᵥ Pi.single j 1 from (Matrix.mulVec_single_one Φ j).symm,
        hΦ.wNormSq_mulVec, Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb]) (by simp)]
      simp
    simp [hcol]
  rw [hsum_energy]
  exact sum_weighted_antitone_le_head hanti hlam (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    hw_le hw_sum hr

/-- **Eckart–Young / Ky Fan SPOD projection optimality**: among all $W$-orthonormal frames
$\Phi \in \mathbb{C}^{N_x \times r}$ ($r \le N_x$), the leading $r$ SPOD modes $\Psi_r$ minimize
the mean squared $W$-projection residual across the ensemble. -/
theorem spod_eckart_young_optimality {W : Matrix (Fin Nx) (Fin Nx) ℂ} (hW : W.PosDef)
    (Qhat : Matrix (Fin Nx) (Fin Nd) ℂ) (U : Matrix.unitaryGroup (Fin Nx) ℂ) (lam : Fin Nx → ℝ)
    (hanti : Antitone lam) (hlam : ∀ m, 0 ≤ lam m)
    (hdiag : weightedCovOp W Qhat =
      (U : Matrix (Fin Nx) (Fin Nx) ℂ) * Matrix.diagonal (fun m ↦ (lam m : ℂ)) *
        (U : Matrix (Fin Nx) (Fin Nx) ℂ)ᴴ)
    {r : ℕ} (hr : r ≤ Nx) (Φ : Matrix (Fin Nx) (Fin r) ℂ) (hΦ : Matrix.IsWOrthonormal W Φ) :
    let Ψ : Matrix (Fin Nx) (Fin Nx) ℂ := (CFC.sqrt W)⁻¹ * (U : Matrix (Fin Nx) (Fin Nx) ℂ)
    let Ψ_r : Matrix (Fin Nx) (Fin r) ℂ := Matrix.of fun i (m : Fin r) ↦ Ψ i (Fin.castLE hr m)
    (Nd : ℝ)⁻¹ * ∑ d : Fin Nd,
        Matrix.wNormSq W (Qhat.col d - Matrix.wOrthProj W Ψ_r *ᵥ Qhat.col d) ≤
      (Nd : ℝ)⁻¹ * ∑ d : Fin Nd,
        Matrix.wNormSq W (Qhat.col d - Matrix.wOrthProj W Φ *ᵥ Qhat.col d) := by
  intro Ψ Ψ_r
  have hRHS_eq :
      (Nd : ℝ)⁻¹ * ∑ d : Fin Nd,
          Matrix.wNormSq W (Qhat.col d - Matrix.wOrthProj W Φ *ᵥ Qhat.col d) =
        (∑ m : Fin Nx, lam m) - ∑ j : Fin r, empEnergy W Qhat (Φ.col j) := by
    have hpyth (d : Fin Nd) :
        Matrix.wNormSq W (Qhat.col d - Matrix.wOrthProj W Φ *ᵥ Qhat.col d) =
          Matrix.wNormSq W (Qhat.col d) -
            ∑ j : Fin r, ‖Matrix.wInner W (Qhat.col d) (Φ.col j)‖ ^ 2 := by
      have hp := hΦ.wNormSq_pythagorean hW.isHermitian (Qhat.col d) 0
      rw [Matrix.mulVec_zero, sub_zero, sub_zero, hΦ.wNormSq_wOrthProj] at hp; linarith
    simp_rw [hpyth, Finset.sum_sub_distrib, mul_sub]
    rw [spod_trace_energy_eq hW Qhat U lam hdiag]; congr 1
    rw [Finset.sum_comm, Finset.mul_sum]; rfl
  have hpart : ∑ m : Fin Nx, lam m =
      (∑ m ∈ Finset.univ.filter (fun m : Fin Nx ↦ m.val < r), lam m) +
      (∑ m ∈ Finset.univ.filter (fun m : Fin Nx ↦ r ≤ m.val), lam m) := by
    simpa [not_lt] using (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun m : Fin Nx ↦ m.val < r) lam).symm
  linarith [spod_truncation_error_eq hW Qhat U lam hdiag hr,
    spod_ky_fan_optimality hW Qhat U lam hanti hlam hdiag Φ hΦ, hRHS_eq, hpart]

/-- **Rectangular unitary SVD of the weighted data matrix**: `weightedDataMatrix W Qhat` factors
as $U S V^*$ with unitary $U, V$, nonincreasing nonnegative singular values $\sigma$, and
$\sigma_m = 0$ for $m \ge N_d$. -/
theorem exists_svd_weightedDataMatrix (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Qhat : Matrix (Fin Nx) (Fin Nd) ℂ) :
    ∃ (U : Matrix.unitaryGroup (Fin Nx) ℂ) (V : Matrix.unitaryGroup (Fin Nd) ℂ)
      (σ : Fin Nx → ℝ), (∀ m, 0 ≤ σ m) ∧ Antitone σ ∧ (∀ m : Fin Nx, Nd ≤ m.val → σ m = 0) ∧
      weightedDataMatrix W Qhat =
        (U : Matrix (Fin Nx) (Fin Nx) ℂ) *
          (Matrix.of fun i j ↦ if i.val = j.val then (σ i : ℂ) else 0) *
          (V : Matrix (Fin Nd) (Fin Nd) ℂ)ᴴ := by
  let A := weightedDataMatrix W Qhat
  let e := EuclideanSpace.basisFun (Fin Nd) ℂ
  let f := EuclideanSpace.basisFun (Fin Nx) ℂ
  obtain ⟨U_op, V_op, hA⟩ :=
    (Matrix.toEuclideanLin A).exists_linearIsometryEquiv_eq_comp_toLin_comp e f
  let σ : Fin Nx → ℝ := fun m ↦ (Matrix.toEuclideanLin A).singularValues m.val
  let U : Matrix.unitaryGroup (Fin Nx) ℂ :=
    ⟨U_op.toMatrix f.toBasis f.toBasis, U_op.toMatrix_mem_unitaryGroup f f⟩
  let V₁ : Matrix.unitaryGroup (Fin Nd) ℂ :=
    ⟨V_op.toMatrix e.toBasis e.toBasis, V_op.toMatrix_mem_unitaryGroup e e⟩
  refine ⟨U, star V₁, σ, fun m ↦ (Matrix.toEuclideanLin A).singularValues_nonneg m.val,
    fun _ _ h ↦ (Matrix.toEuclideanLin A).singularValues_antitone h,
    fun m hm ↦ (Matrix.toEuclideanLin A).singularValues_of_finrank_le (by simpa using hm), ?_⟩
  have hcU : (U_op : EuclideanSpace ℂ (Fin Nx) →ₗ[ℂ] EuclideanSpace ℂ (Fin Nx)) =
      U_op.toLinearEquiv.toLinearMap := by ext x; rfl
  have hcV : (V_op : EuclideanSpace ℂ (Fin Nd) →ₗ[ℂ] EuclideanSpace ℂ (Fin Nd)) =
      V_op.toLinearEquiv.toLinearMap := by ext x; rfl
  rw [show ((star V₁ : Matrix.unitaryGroup (Fin Nd) ℂ) : Matrix (Fin Nd) (Fin Nd) ℂ)ᴴ =
    (V₁ : Matrix (Fin Nd) (Fin Nd) ℂ) from Matrix.conjTranspose_conjTranspose _]
  rw [hcU, hcV] at hA
  have hL : LinearMap.toMatrix e.toBasis f.toBasis (Matrix.toEuclideanLin A) = A := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  have hmat := congrArg (LinearMap.toMatrix e.toBasis f.toBasis) hA
  rw [hL, LinearMap.toMatrix_comp e.toBasis f.toBasis f.toBasis,
    LinearMap.toMatrix_comp e.toBasis e.toBasis f.toBasis, LinearMap.toMatrix_toLin] at hmat
  refine hmat.trans ?_; simp only [U, V₁, Matrix.mul_assoc]; congr 2; ext j i
  simp only [Matrix.of_apply]; split_ifs with h <;> simp [σ, h]

/-- **SVD-to-covariance diagonalization**: any unitary SVD
`weightedDataMatrix W Qhat = U * Smat * Vᴴ` with diagonal singular values `σ` yields the unitary
spectral factorization of `weightedCovOp W Qhat` with diagonal `if m.val < Nd then σ m ^ 2 else 0`.
-/
theorem weightedCovOp_eq_of_svd {W : Matrix (Fin Nx) (Fin Nx) ℂ}
    {Qhat : Matrix (Fin Nx) (Fin Nd) ℂ} {U : Matrix.unitaryGroup (Fin Nx) ℂ}
    {V : Matrix.unitaryGroup (Fin Nd) ℂ} {Smat : Matrix (Fin Nx) (Fin Nd) ℂ} {σ : Fin Nx → ℝ}
    (hS : ∀ i j, Smat i j = if i.val = j.val then (σ i : ℂ) else 0)
    (hSVD : weightedDataMatrix W Qhat =
      (U : Matrix (Fin Nx) (Fin Nx) ℂ) * Smat * (V : Matrix (Fin Nd) (Fin Nd) ℂ)ᴴ) :
    weightedCovOp W Qhat =
      (U : Matrix (Fin Nx) (Fin Nx) ℂ) *
        Matrix.diagonal (fun m : Fin Nx ↦ if m.val < Nd then ((σ m ^ 2 : ℝ) : ℂ) else 0) *
        (U : Matrix (Fin Nx) (Fin Nx) ℂ)ᴴ := by
  let Umat : Matrix (Fin Nx) (Fin Nx) ℂ := U
  let Vmat : Matrix (Fin Nd) (Fin Nd) ℂ := V
  have hVV : Vmatᴴ * Vmat = 1 := Matrix.mem_unitaryGroup_iff'.mp V.property
  have hSS : Smat * Smatᴴ =
      Matrix.diagonal (fun m : Fin Nx ↦ if m.val < Nd then ((σ m ^ 2 : ℝ) : ℂ) else 0) := by
    ext i k; rw [Matrix.mul_apply, Matrix.diagonal_apply]; simp_rw [Matrix.conjTranspose_apply, hS]
    by_cases hik : i = k
    · subst hik; simp only [↓reduceIte]
      by_cases hi : i.val < Nd
      · simp only [hi, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨i.val, hi⟩]
        · simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal, sq, Complex.ofReal_mul]
        · intro j _ hj; simp [show i.val ≠ j.val from fun h ↦ hj (Fin.ext h.symm)]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · simp only [hi, ↓reduceIte]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [show i.val ≠ j.val from fun h ↦ hi (h ▸ j.isLt)]
    · simp only [hik, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hij : i.val = j.val
      · simp [hij, show k.val ≠ j.val from fun h ↦ hik (Fin.ext (hij.trans h.symm))]
      · simp [hij]
  calc weightedCovOp W Qhat = (Umat * Smat * Vmatᴴ) * (Umat * Smat * Vmatᴴ)ᴴ := by
          rw [weightedCovOp_def, hSVD]
    _ = Umat * (Smat * (Vmatᴴ * Vmat) * Smatᴴ) * Umatᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = Umat * Matrix.diagonal _ * Umatᴴ := by rw [hVV, Matrix.mul_one, hSS]

/-- **SVD-to-SPOD spectral bridge**: given `W.PosDef` and any unitary SVD
`weightedDataMatrix W Qhat = U * Smat * Vᴴ` with `Antitone σ`, `σ ≥ 0`, and `σ m = 0` for
`Nd ≤ m`, setting $\Psi = W^{-1/2} U$ and $\lambda_m = \sigma_m^2$ yields a complete SPOD
eigensystem satisfying $W$-orthonormality, covariance diagonalization, mode energy identity,
mode-coefficient orthogonality, exact truncation error, Ky Fan optimality, and Eckart–Young
optimality. -/
theorem spodEigensystem_of_svd {W : Matrix (Fin Nx) (Fin Nx) ℂ} (hW : W.PosDef)
    {Qhat : Matrix (Fin Nx) (Fin Nd) ℂ} {U : Matrix.unitaryGroup (Fin Nx) ℂ}
    {V : Matrix.unitaryGroup (Fin Nd) ℂ} {Smat : Matrix (Fin Nx) (Fin Nd) ℂ} {σ : Fin Nx → ℝ}
    (hS : ∀ i j, Smat i j = if i.val = j.val then (σ i : ℂ) else 0)
    (hσ_nn : ∀ m, 0 ≤ σ m) (hσ_anti : Antitone σ)
    (hσ_tail : ∀ m : Fin Nx, Nd ≤ m.val → σ m = 0)
    (hSVD : weightedDataMatrix W Qhat =
      (U : Matrix (Fin Nx) (Fin Nx) ℂ) * Smat * (V : Matrix (Fin Nd) (Fin Nd) ℂ)ᴴ) :
    let Ψ : Matrix (Fin Nx) (Fin Nx) ℂ := (CFC.sqrt W)⁻¹ * (U : Matrix (Fin Nx) (Fin Nx) ℂ)
    let lam : Fin Nx → ℝ := fun m ↦ σ m ^ 2
    Antitone lam ∧ (∀ m, 0 ≤ lam m) ∧ Matrix.IsWOrthonormal W Ψ ∧
    weightedCovOp W Qhat =
      (U : Matrix (Fin Nx) (Fin Nx) ℂ) * Matrix.diagonal (fun m ↦ (lam m : ℂ)) *
        (U : Matrix (Fin Nx) (Fin Nx) ℂ)ᴴ ∧
    (∀ m, empEnergy W Qhat (Ψ.col m) = lam m) ∧
    (let a : Fin Nd → Fin Nx → ℂ := fun d ↦ (Ψᴴ * W) *ᵥ Qhat.col d
     (∀ m, (Nd : ℝ)⁻¹ * ∑ d : Fin Nd, ‖a d m‖ ^ 2 = lam m) ∧
     (∀ m l, (Nd : ℂ)⁻¹ * ∑ d : Fin Nd, a d m * star (a d l) =
       if m = l then (lam m : ℂ) else 0)) ∧
    (∀ (r : ℕ) (hr : r ≤ Nx),
      let Ψ_r : Matrix (Fin Nx) (Fin r) ℂ := Matrix.of fun i (m : Fin r) ↦ Ψ i (Fin.castLE hr m)
      (Nd : ℝ)⁻¹ * ∑ d : Fin Nd,
        Matrix.wNormSq W (Qhat.col d - Matrix.wOrthProj W Ψ_r *ᵥ Qhat.col d) =
        ∑ m ∈ Finset.univ.filter (fun m : Fin Nx ↦ r ≤ m.val), lam m) ∧
    (∀ (r : ℕ) (Φ : Matrix (Fin Nx) (Fin r) ℂ), Matrix.IsWOrthonormal W Φ →
      ∑ m : Fin r, empEnergy W Qhat (Φ.col m) ≤
        ∑ m ∈ Finset.univ.filter (fun m : Fin Nx ↦ m.val < r), lam m) ∧
    (∀ (r : ℕ) (hr : r ≤ Nx) (Φ : Matrix (Fin Nx) (Fin r) ℂ), Matrix.IsWOrthonormal W Φ →
      let Ψ_r : Matrix (Fin Nx) (Fin r) ℂ := Matrix.of fun i (m : Fin r) ↦ Ψ i (Fin.castLE hr m)
      (Nd : ℝ)⁻¹ * ∑ d : Fin Nd,
        Matrix.wNormSq W (Qhat.col d - Matrix.wOrthProj W Ψ_r *ᵥ Qhat.col d) ≤
        (Nd : ℝ)⁻¹ * ∑ d : Fin Nd,
          Matrix.wNormSq W (Qhat.col d - Matrix.wOrthProj W Φ *ᵥ Qhat.col d)) := by
  have hanti : Antitone (fun m ↦ σ m ^ 2) :=
    fun _ j hij ↦ pow_le_pow_left₀ (hσ_nn j) (hσ_anti hij) 2
  have hdiag : weightedCovOp W Qhat =
      (U : Matrix (Fin Nx) (Fin Nx) ℂ) * Matrix.diagonal (fun m ↦ ((σ m ^ 2 : ℝ) : ℂ)) *
        (U : Matrix (Fin Nx) (Fin Nx) ℂ)ᴴ := by
    rw [weightedCovOp_eq_of_svd hS hSVD]
    have hd : Matrix.diagonal (fun m : Fin Nx ↦ if m.val < Nd then ((σ m ^ 2 : ℝ) : ℂ) else 0) =
        Matrix.diagonal (fun m : Fin Nx ↦ ((σ m ^ 2 : ℝ) : ℂ)) := by
      congr 1; funext m; split_ifs with hm <;> [rfl; simp [hσ_tail m (not_lt.mp hm)]]
    rw [hd]
  exact ⟨hanti, fun m ↦ sq_nonneg _, isWOrthonormal_inv_cfcSqrt_mul_unitary hW U, hdiag,
    fun m ↦ empEnergy_spodMode_eq hW Qhat U _ hdiag m,
    spodCoeff_energy_orthogonality hW Qhat U _ hdiag,
    fun _ hr ↦ spod_truncation_error_eq hW Qhat U _ hdiag hr,
    fun _ Φ hΦ ↦ spod_ky_fan_optimality hW Qhat U _ hanti (fun m ↦ sq_nonneg _) hdiag Φ hΦ,
    fun _ hr Φ hΦ ↦
      spod_eckart_young_optimality hW Qhat U _ hanti (fun m ↦ sq_nonneg _) hdiag hr Φ hΦ⟩

/-- **Unconditional SPOD Spectral / Eigensystem Existence**: for every positive-definite weight
`W` and snapshot ensemble `Qhat`, there exist $W$-orthonormal SPOD modes $\Psi = W^{-1/2} U$ and
nonincreasing nonnegative energies $\lambda$ satisfying covariance diagonalization, mode energy,
mode-coefficient orthogonality, exact truncation error, and Ky Fan / Eckart–Young optimality. -/
theorem exists_spodEigensystem {W : Matrix (Fin Nx) (Fin Nx) ℂ} (hW : W.PosDef)
    (Qhat : Matrix (Fin Nx) (Fin Nd) ℂ) :
    ∃ (Ψ : Matrix (Fin Nx) (Fin Nx) ℂ) (U : Matrix.unitaryGroup (Fin Nx) ℂ) (lam : Fin Nx → ℝ),
      Ψ = (CFC.sqrt W)⁻¹ * (U : Matrix (Fin Nx) (Fin Nx) ℂ) ∧
      Antitone lam ∧ (∀ m, 0 ≤ lam m) ∧ Matrix.IsWOrthonormal W Ψ ∧
      weightedCovOp W Qhat =
        (U : Matrix (Fin Nx) (Fin Nx) ℂ) * Matrix.diagonal (fun m ↦ (lam m : ℂ)) *
          (U : Matrix (Fin Nx) (Fin Nx) ℂ)ᴴ ∧
      (∀ m, empEnergy W Qhat (Ψ.col m) = lam m) ∧
      (let a : Fin Nd → Fin Nx → ℂ := fun d ↦ (Ψᴴ * W) *ᵥ Qhat.col d
       (∀ m, (Nd : ℝ)⁻¹ * ∑ d : Fin Nd, ‖a d m‖ ^ 2 = lam m) ∧
       (∀ m l, (Nd : ℂ)⁻¹ * ∑ d : Fin Nd, a d m * star (a d l) =
         if m = l then (lam m : ℂ) else 0)) ∧
      (∀ (r : ℕ) (hr : r ≤ Nx),
        let Ψ_r : Matrix (Fin Nx) (Fin r) ℂ := Matrix.of fun i (m : Fin r) ↦ Ψ i (Fin.castLE hr m)
        (Nd : ℝ)⁻¹ * ∑ d : Fin Nd,
          Matrix.wNormSq W (Qhat.col d - Matrix.wOrthProj W Ψ_r *ᵥ Qhat.col d) =
          ∑ m ∈ Finset.univ.filter (fun m : Fin Nx ↦ r ≤ m.val), lam m) ∧
      (∀ (r : ℕ) (Φ : Matrix (Fin Nx) (Fin r) ℂ), Matrix.IsWOrthonormal W Φ →
        ∑ m : Fin r, empEnergy W Qhat (Φ.col m) ≤
          ∑ m ∈ Finset.univ.filter (fun m : Fin Nx ↦ m.val < r), lam m) ∧
      (∀ (r : ℕ) (hr : r ≤ Nx) (Φ : Matrix (Fin Nx) (Fin r) ℂ), Matrix.IsWOrthonormal W Φ →
        let Ψ_r : Matrix (Fin Nx) (Fin r) ℂ := Matrix.of fun i (m : Fin r) ↦ Ψ i (Fin.castLE hr m)
        (Nd : ℝ)⁻¹ * ∑ d : Fin Nd,
          Matrix.wNormSq W (Qhat.col d - Matrix.wOrthProj W Ψ_r *ᵥ Qhat.col d) ≤
          (Nd : ℝ)⁻¹ * ∑ d : Fin Nd,
            Matrix.wNormSq W (Qhat.col d - Matrix.wOrthProj W Φ *ᵥ Qhat.col d)) := by
  obtain ⟨U₀, d₀, hd₀, hcov⟩ :=
    (posSemidef_weightedCovOp W Qhat).exists_unitary_mul_diagonal_mul_conjTranspose
  let π : Equiv.Perm (Fin Nx) := Tuple.sortDesc d₀
  let lam : Fin Nx → ℝ := d₀ ∘ π
  have hanti : Antitone lam := Tuple.antitone_sortDesc d₀
  have hlam : ∀ m, 0 ≤ lam m := fun m ↦ hd₀ (π m)
  let Umat : Matrix (Fin Nx) (Fin Nx) ℂ :=
    Matrix.of fun i j ↦ (U₀ : Matrix (Fin Nx) (Fin Nx) ℂ) i (π j)
  have hU_right : Umat * Umatᴴ = 1 := by
    ext i j
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp U₀.property) i) j
    rw [← h]
    simp only [Umat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.star_apply] at h ⊢
    exact Equiv.sum_comp π fun m ↦ (U₀ : Matrix (Fin Nx) (Fin Nx) ℂ) i m *
      star ((U₀ : Matrix (Fin Nx) (Fin Nx) ℂ) j m)
  let U : Matrix.unitaryGroup (Fin Nx) ℂ := ⟨Umat, Matrix.mem_unitaryGroup_iff.mpr hU_right⟩
  have hdiag : weightedCovOp W Qhat =
      (U : Matrix (Fin Nx) (Fin Nx) ℂ) * Matrix.diagonal (fun m ↦ (lam m : ℂ)) *
        (U : Matrix (Fin Nx) (Fin Nx) ℂ)ᴴ := by
    rw [hcov]; ext i j
    simp only [U, Umat, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, lam, Function.comp_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    exact (Equiv.sum_comp π fun m ↦ (U₀ : Matrix (Fin Nx) (Fin Nx) ℂ) i m * (d₀ m : ℂ) *
      star ((U₀ : Matrix (Fin Nx) (Fin Nx) ℂ) j m)).symm
  exact ⟨(CFC.sqrt W)⁻¹ * (U : Matrix (Fin Nx) (Fin Nx) ℂ), U, lam, rfl, hanti, hlam,
    isWOrthonormal_inv_cfcSqrt_mul_unitary hW U, hdiag,
    fun m ↦ empEnergy_spodMode_eq hW Qhat U lam hdiag m,
    spodCoeff_energy_orthogonality hW Qhat U lam hdiag,
    fun _ hr ↦ spod_truncation_error_eq hW Qhat U lam hdiag hr,
    fun _ Φ hΦ ↦ spod_ky_fan_optimality hW Qhat U lam hanti hlam hdiag Φ hΦ,
    fun _ hr Φ hΦ ↦ spod_eckart_young_optimality hW Qhat U lam hanti hlam hdiag hr Φ hΦ⟩

end SpectralAndSvd

end EmpiricalSpod

/-! ### 3. Global Cross-Frequency SPOD Energy-Threshold Mode Allocation -/

section ModeAllocation

/-- Number of SPOD modes at frequency `k` whose energy meets or exceeds the threshold `τ`:
$r_k(\tau) = |\{m : \lambda_{k,m} \ge \tau\}|$. -/
noncomputable def thresholdCount {Nω Nx : ℕ} (lam : ZMod Nω → Fin Nx → ℝ) (τ : ℝ)
    (k : ZMod Nω) : ℕ :=
  (Finset.univ.filter (fun m : Fin Nx ↦ τ ≤ lam k m)).card

/-- Definitional unfolding of `PaperLib.SpectralPod.thresholdCount`. -/
theorem thresholdCount_def {Nω Nx : ℕ} (lam : ZMod Nω → Fin Nx → ℝ) (τ : ℝ) (k : ZMod Nω) :
    thresholdCount lam τ k = (Finset.univ.filter (fun m : Fin Nx ↦ τ ≤ lam k m)).card := by rfl

/-- Upper bound `thresholdCount lam τ k ≤ Nx`. -/
theorem thresholdCount_le {Nω Nx : ℕ} (lam : ZMod Nω → Fin Nx → ℝ) (τ : ℝ) (k : ZMod Nω) :
    thresholdCount lam τ k ≤ Nx := by
  rw [thresholdCount_def]; exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin Nx)

private lemma card_filter_lt_eq {N r : ℕ} (hr : r ≤ N) :
    (Finset.univ.filter (fun j : Fin N ↦ j.val < r)).card = r := by
  simpa using (sum_castLE_eq_sum_filter_lt hr (fun _ ↦ (1 : ℕ))).symm

/-- Initial-segment characterization of `PaperLib.SpectralPod.thresholdCount`: when `lam k` is
antitone, a mode index `m` satisfies `m.val < thresholdCount lam τ k` if and only if
`τ ≤ lam k m`. -/
theorem lt_thresholdCount_iff {Nω Nx : ℕ} {lam : ZMod Nω → Fin Nx → ℝ} {τ : ℝ} {k : ZMod Nω}
    (hanti : Antitone (lam k)) (m : Fin Nx) :
    m.val < thresholdCount lam τ k ↔ τ ≤ lam k m := by
  let S := Finset.univ.filter (fun j : Fin Nx ↦ τ ≤ lam k j)
  change m.val < S.card ↔ τ ≤ lam k m
  constructor
  · intro hm; by_contra hlt; push Not at hlt
    have hsub : S ⊆ Finset.univ.filter (fun j : Fin Nx ↦ j.val < m.val) := fun j hj ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      by_contra hmj; push Not at hmj
      exact hlt.not_ge ((Finset.mem_filter.mp hj).2.trans (hanti hmj))
    have hcard := (Finset.card_le_card hsub).trans_eq (card_filter_lt_eq m.isLt.le)
    omega
  · intro hm
    have hsub : Finset.univ.filter (fun j : Fin Nx ↦ j.val ≤ m.val) ⊆ S := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hm.trans (hanti (Finset.mem_filter.mp hj).2)⟩
    have hfilt : Finset.univ.filter (fun j : Fin Nx ↦ j.val < m.val + 1) =
        Finset.univ.filter (fun j : Fin Nx ↦ j.val ≤ m.val) := by ext j; simp
    have hcard : m.val + 1 ≤ S.card := by
      calc m.val + 1 = (Finset.univ.filter (fun j : Fin Nx ↦ j.val < m.val + 1)).card :=
            (card_filter_lt_eq m.isLt).symm
        _ = (Finset.univ.filter (fun j : Fin Nx ↦ j.val ≤ m.val)).card := by rw [hfilt]
        _ ≤ S.card := Finset.card_le_card hsub
    omega

/-- Complementary tail characterization of `PaperLib.SpectralPod.thresholdCount`: when `lam k` is
antitone, `thresholdCount lam τ k ≤ m.val` if and only if `lam k m < τ`. -/
theorem thresholdCount_le_iff {Nω Nx : ℕ} {lam : ZMod Nω → Fin Nx → ℝ} {τ : ℝ} {k : ZMod Nω}
    (hanti : Antitone (lam k)) (m : Fin Nx) :
    thresholdCount lam τ k ≤ m.val ↔ lam k m < τ := by
  rw [← not_lt, lt_thresholdCount_iff hanti, not_le]

/-- **Global Space-Time Mode Allocation Optimality (retained energy)**: given antitone energies
`lam k` across frequencies `ZMod Nω`, any frequency-wise allocation `r' k ≤ Nx` with total budget
$\sum_k r'_k \le \sum_k r_k(\tau)$ captures at most as much total energy as
`thresholdCount lam τ`. -/
theorem global_mode_allocation_retained_le {Nω Nx : ℕ} [NeZero Nω]
    {lam : ZMod Nω → Fin Nx → ℝ} (hanti : ∀ k, Antitone (lam k))
    (hnn : ∀ k m, 0 ≤ lam k m) (τ : ℝ) {r' : ZMod Nω → ℕ} (hr' : ∀ k, r' k ≤ Nx)
    (hbudget : ∑ k : ZMod Nω, r' k ≤ ∑ k : ZMod Nω, thresholdCount lam τ k) :
    ∑ k : ZMod Nω, ∑ m ∈ Finset.univ.filter (fun m : Fin Nx ↦ m.val < r' k), lam k m ≤
      ∑ k : ZMod Nω,
        ∑ m ∈ Finset.univ.filter (fun m : Fin Nx ↦ m.val < thresholdCount lam τ k), lam k m := by
  rcases le_or_gt τ 0 with hτ | hτ
  · refine Finset.sum_le_sum fun k _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ ↦ hnn k m)
    exact fun m _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ m, (lt_thresholdCount_iff (hanti k) m).mpr (hτ.trans (hnn k m))⟩
  · let S : ZMod Nω → Finset (Fin Nx) := fun k ↦
      Finset.univ.filter (fun m : Fin Nx ↦ m.val < thresholdCount lam τ k)
    let S' : ZMod Nω → Finset (Fin Nx) := fun k ↦
      Finset.univ.filter (fun m : Fin Nx ↦ m.val < r' k)
    have hpt (k : ZMod Nω) : ∑ m ∈ S' k, (lam k m - τ) ≤ ∑ m ∈ S k, (lam k m - τ) := by
      have hsplit (A B : Finset (Fin Nx)) : ∑ m ∈ A, (lam k m - τ) =
          (∑ m ∈ A ∩ B, (lam k m - τ)) + ∑ m ∈ A \ B, (lam k m - τ) := by
        simpa [Finset.filter_mem_eq_inter, ← Finset.sdiff_eq_filter] using
          (Finset.sum_filter_add_sum_filter_not A (fun m ↦ m ∈ B) (fun m ↦ lam k m - τ)).symm
      have h1 : 0 ≤ ∑ m ∈ S k \ S' k, (lam k m - τ) := Finset.sum_nonneg fun m hm ↦
        sub_nonneg.mpr <| (lt_thresholdCount_iff (hanti k) m).mp
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).2
      have h2 : ∑ m ∈ S' k \ S k, (lam k m - τ) ≤ 0 := Finset.sum_nonpos fun m hm ↦
        sub_nonpos.mpr <| ((thresholdCount_le_iff (hanti k) m).mp <| not_lt.mp fun hlt ↦
          (Finset.mem_sdiff.mp hm).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hlt⟩)).le
      rw [hsplit (S k) (S' k), hsplit (S' k) (S k), Finset.inter_comm (S' k) (S k)]; linarith
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hpt k
    have hrew (T : ZMod Nω → Finset (Fin Nx)) :
        ∑ k : ZMod Nω, ∑ m ∈ T k, (lam k m - τ) =
          (∑ k : ZMod Nω, ∑ m ∈ T k, lam k m) - (∑ k : ZMod Nω, ((T k).card : ℝ)) * τ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
    have hcardS (k : ZMod Nω) : (S k).card = thresholdCount lam τ k :=
      card_filter_lt_eq (thresholdCount_le lam τ k)
    have hcardS' (k : ZMod Nω) : (S' k).card = r' k := card_filter_lt_eq (hr' k)
    rw [hrew S', hrew S] at hsum; simp_rw [hcardS', hcardS] at hsum
    have hbudR : (∑ k : ZMod Nω, (r' k : ℝ)) * τ ≤
        (∑ k : ZMod Nω, (thresholdCount lam τ k : ℝ)) * τ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hbudget) hτ.le
    linarith

/-- **Global Space-Time Mode Allocation Optimality (excluded energy)**: among all frequency-wise
mode-count allocations `r'` satisfying `∀ k, r' k ≤ Nx` and total budget
$\sum_k r'_k \le \sum_k r_k(\tau)$, the energy-threshold allocation `thresholdCount lam τ`
minimizes the mean excluded space-time energy
$N_\omega^{-1} \sum_k \sum_{m \ge r_k} \lambda_{k,m}$. -/
theorem global_mode_allocation_optimal {Nω Nx : ℕ} [NeZero Nω]
    {lam : ZMod Nω → Fin Nx → ℝ} (hanti : ∀ k, Antitone (lam k))
    (hnn : ∀ k m, 0 ≤ lam k m) (τ : ℝ) {r' : ZMod Nω → ℕ} (hr' : ∀ k, r' k ≤ Nx)
    (hbudget : ∑ k : ZMod Nω, r' k ≤ ∑ k : ZMod Nω, thresholdCount lam τ k) :
    (Nω : ℝ)⁻¹ * ∑ k : ZMod Nω,
        ∑ m ∈ Finset.univ.filter (fun m : Fin Nx ↦ thresholdCount lam τ k ≤ m.val), lam k m ≤
      (Nω : ℝ)⁻¹ * ∑ k : ZMod Nω,
        ∑ m ∈ Finset.univ.filter (fun m : Fin Nx ↦ r' k ≤ m.val), lam k m := by
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg Nω))
  have hpart (c : ZMod Nω → ℕ) : ∑ k : ZMod Nω, ∑ m : Fin Nx, lam k m =
      (∑ k : ZMod Nω, ∑ m ∈ Finset.univ.filter (fun m : Fin Nx ↦ m.val < c k), lam k m) +
      (∑ k : ZMod Nω, ∑ m ∈ Finset.univ.filter (fun m : Fin Nx ↦ c k ≤ m.val), lam k m) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simpa [not_lt] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin Nx ↦ m.val < c k) (lam k)).symm
  linarith [global_mode_allocation_retained_le hanti hnn τ hr' hbudget,
    hpart (thresholdCount lam τ), hpart r']

end ModeAllocation

/-! ### 4. Nontrivial `Fin 2` Witnesses over `ℂ` -/

section Witnesses

private lemma complex_diag_one_four_posDef : (Matrix.diagonal ![(1 : ℂ), 4]).PosDef := by
  rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num

private lemma complex_diag_one_four_ne_one : (Matrix.diagonal ![(1 : ℂ), 4]) ≠ 1 := fun h ↦ by
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) h
  simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.one_apply_eq] at h11
  norm_num at h11

private lemma cfcSqrt_diag_one_four :
    CFC.sqrt (Matrix.diagonal ![(1 : ℂ), 4]) = Matrix.diagonal ![(1 : ℂ), 2] := by
  let S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 2]
  have hS : S.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hsq : S ^ 2 = Matrix.diagonal ![(1 : ℂ), 4] := by
    rw [sq, Matrix.diagonal_mul_diagonal]; congr 1; ext i; fin_cases i <;> norm_num
  rw [← hsq]; exact CFC.sqrt_sq S (Matrix.PosSemidef.nonneg hS)

/- Non-vacuity witness for space-time weighted Parseval (`Nω = 2`) with `W = diag(1, 4)`. -/
example :
    let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 4]
    let q : ZMod 2 → (Fin 2 → ℂ) := fun j ↦ if j = 0 then ![1, Complex.I] else ![2, 0]
    W ≠ 1 ∧ W.PosDef ∧ stNormSq W q = 9 ∧
      (2 : ℝ)⁻¹ * ∑ k : ZMod 2, Matrix.wNormSq W (𝓕 q k) = 9 ∧
      stNormSq W q = (2 : ℝ)⁻¹ * ∑ k : ZMod 2, Matrix.wNormSq W (𝓕 q k) := by
  extract_lets W q
  have hw (v : Fin 2 → ℂ) : Matrix.wNormSq W v =
      (v 0).re ^ 2 + (v 0).im ^ 2 + 4 * ((v 1).re ^ 2 + (v 1).im ^ 2) := by
    simp only [W, Matrix.wNormSq_def, Matrix.wInner_def, dotProduct, Matrix.mulVec_diagonal,
      Fin.sum_univ_two, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul, RCLike.re_to_complex, Complex.add_re, Complex.mul_re]
    norm_num; ring
  have hst : stNormSq W q = 9 := by
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    rw [stNormSq_def, huniv, Finset.sum_insert (by simp [h01]), Finset.sum_singleton]
    simp only [q, ↓reduceIte, h01.symm, hw]; norm_num
  have hparseval := stNormSq_eq_inv_mul_sum_wNormSq_dft W q
  exact ⟨complex_diag_one_four_ne_one, complex_diag_one_four_posDef, hst,
    by linarith [hparseval, hst], hparseval⟩

/- Non-vacuity witness for empirical SPOD SVD and truncation (`Nx = 2, Nd = 2`). -/
example :
    let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 4]
    let Qhat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(12 / 5 : ℂ), -8 / 5], ![8 / 5, 3 / 5]]
    let Umat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(3 / 5 : ℂ), -4 / 5], ![4 / 5, 3 / 5]]
    let σ : Fin 2 → ℝ := ![4 / Real.sqrt 2, 2 / Real.sqrt 2]
    let Smat : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i.val = j.val then (σ i : ℂ) else 0
    ∃ U : Matrix.unitaryGroup (Fin 2) ℂ, (U : Matrix (Fin 2) (Fin 2) ℂ) = Umat ∧
      W ≠ 1 ∧ W.PosDef ∧
      weightedDataMatrix W Qhat =
        (U : Matrix (Fin 2) (Fin 2) ℂ) * Smat * (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ ∧
      (∀ m, (σ m) ^ 2 = (![8, 2] : Fin 2 → ℝ) m) ∧
      let Ψ : Matrix (Fin 2) (Fin 2) ℂ := (CFC.sqrt W)⁻¹ * (U : Matrix (Fin 2) (Fin 2) ℂ)
      let Ψ_1 : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i m ↦ Ψ i (Fin.castLE (by omega) m)
      Matrix.IsWOrthonormal W Ψ ∧ empEnergy W Qhat (Ψ.col 0) = 8 ∧
      empEnergy W Qhat (Ψ.col 1) = 2 ∧
      (2 : ℝ)⁻¹ * ∑ d : Fin 2,
        Matrix.wNormSq W (Qhat.col d - Matrix.wOrthProj W Ψ_1 *ᵥ Qhat.col d) = 2 := by
  extract_lets W Qhat Umat σ Smat
  have hUmem : Umat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [Umat, Matrix.mul_apply, Fin.sum_univ_two, map_div₀, map_ofNat] <;> norm_num
  let U : Matrix.unitaryGroup (Fin 2) ℂ := ⟨Umat, hUmem⟩
  have hσ_nn : ∀ m, 0 ≤ σ m := fun m ↦ by fin_cases m <;> (dsimp [σ]; positivity)
  have hσ_anti : Antitone σ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · exact le_rfl
    · dsimp [σ]; gcongr; norm_num
    · exact le_rfl
  have hσ_tail : ∀ m : Fin 2, 2 ≤ m.val → σ m = 0 := fun m hm ↦ absurd m.isLt (not_lt.mpr hm)
  have hσ_sq : ∀ m : Fin 2, (σ m) ^ 2 = (![8, 2] : Fin 2 → ℝ) m := fun m ↦ by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    fin_cases m <;> dsimp [σ] <;> rw [div_pow, h2] <;> norm_num
  have hSVD : weightedDataMatrix W Qhat =
      (U : Matrix (Fin 2) (Fin 2) ℂ) * Smat * (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
    have hsqrt_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [weightedDataMatrix_def, cfcSqrt_diag_one_four, Matrix.conjTranspose_one, Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [U, Umat, Qhat, Smat, σ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
       field_simp [hsqrt_ne]
       first | (norm_num; done) | (rw [hsqrt_sq]; first | done | norm_num))
  have hspod := spodEigensystem_of_svd complex_diag_one_four_posDef
    (V := (1 : Matrix.unitaryGroup (Fin 2) ℂ)) (fun i j ↦ rfl) hσ_nn hσ_anti hσ_tail hSVD
  refine ⟨U, rfl, complex_diag_one_four_ne_one, complex_diag_one_four_posDef, hSVD, hσ_sq,
    hspod.2.2.1, by simpa [hσ_sq 0] using hspod.2.2.2.2.1 0,
    by simpa [hσ_sq 1] using hspod.2.2.2.2.1 1, ?_⟩
  have herr := hspod.2.2.2.2.2.2.1 1 (by omega)
  have hsum : (∑ m ∈ Finset.univ.filter (fun m : Fin 2 ↦ 1 ≤ m.val), σ m ^ 2) = 2 := by
    have hf : Finset.univ.filter (fun m : Fin 2 ↦ 1 ≤ m.val) = {1} := by decide
    rw [hf, Finset.sum_singleton, hσ_sq 1]; rfl
  simpa [hsum] using herr

/- Non-vacuity and strict superiority witness for `PaperLib.SpectralPod.thresholdCount`. -/
example :
    let lam : ZMod 2 → (Fin 2 → ℝ) := fun k ↦ if k = 0 then ![8, 2] else ![5, 1]
    let r' : ZMod 2 → ℕ := fun k ↦ if k = 0 then 2 else 0
    thresholdCount lam 4 0 = 1 ∧ thresholdCount lam 4 1 = 1 ∧
      ∑ k : ZMod 2, r' k ≤ ∑ k : ZMod 2, thresholdCount lam 4 k ∧
      (2 : ℝ)⁻¹ * ∑ k : ZMod 2,
          ∑ m ∈ Finset.univ.filter (fun m : Fin 2 ↦ thresholdCount lam 4 k ≤ m.val), lam k m =
        3 / 2 ∧
      (2 : ℝ)⁻¹ * ∑ k : ZMod 2,
          ∑ m ∈ Finset.univ.filter (fun m : Fin 2 ↦ r' k ≤ m.val), lam k m = 3 ∧
      (2 : ℝ)⁻¹ * ∑ k : ZMod 2,
          ∑ m ∈ Finset.univ.filter (fun m : Fin 2 ↦ thresholdCount lam 4 k ≤ m.val), lam k m <
        (2 : ℝ)⁻¹ * ∑ k : ZMod 2,
          ∑ m ∈ Finset.univ.filter (fun m : Fin 2 ↦ r' k ≤ m.val), lam k m := by
  extract_lets lam r'
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have huniv2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hcmp : (4 : ℝ) ≤ 8 ∧ ¬ (4 : ℝ) ≤ 2 ∧ (4 : ℝ) ≤ 5 ∧ ¬ (4 : ℝ) ≤ 1 := by norm_num
  have hr0 : thresholdCount lam 4 0 = 1 := by
    rw [thresholdCount_def]
    have hf : Finset.univ.filter (fun m : Fin 2 ↦ 4 ≤ lam 0 m) = {0} := by
      ext m; fin_cases m <;> simp [lam, hcmp]
    rw [hf, Finset.card_singleton]
  have hr1 : thresholdCount lam 4 1 = 1 := by
    rw [thresholdCount_def]
    have hf : Finset.univ.filter (fun m : Fin 2 ↦ 4 ≤ lam 1 m) = {0} := by
      ext m; fin_cases m <;> simp [lam, h01.symm, hcmp]
    rw [hf, Finset.card_singleton]
  have hbud : ∑ k : ZMod 2, r' k ≤ ∑ k : ZMod 2, thresholdCount lam 4 k := by
    rw [huniv2, Finset.sum_insert (by simp [h01]), Finset.sum_singleton,
      Finset.sum_insert (by simp [h01]), Finset.sum_singleton, hr0, hr1]
    simp [r', h01.symm]
  have hopt : (2 : ℝ)⁻¹ * ∑ k : ZMod 2,
      ∑ m ∈ Finset.univ.filter (fun m : Fin 2 ↦ thresholdCount lam 4 k ≤ m.val), lam k m =
        3 / 2 := by
    rw [huniv2, Finset.sum_insert (by simp [h01]), Finset.sum_singleton, hr0, hr1]
    have hf : Finset.univ.filter (fun m : Fin 2 ↦ 1 ≤ m.val) = {1} := by decide
    rw [hf, Finset.sum_singleton, Finset.sum_singleton]; simp [lam, h01.symm]; norm_num
  have hsub : (2 : ℝ)⁻¹ * ∑ k : ZMod 2,
      ∑ m ∈ Finset.univ.filter (fun m : Fin 2 ↦ r' k ≤ m.val), lam k m = 3 := by
    rw [huniv2, Finset.sum_insert (by simp [h01]), Finset.sum_singleton]
    have hf0 : Finset.univ.filter (fun m : Fin 2 ↦ r' 0 ≤ m.val) = ∅ := by simp [r']
    have hf1 : Finset.univ.filter (fun m : Fin 2 ↦ r' 1 ≤ m.val) = Finset.univ := by
      simp [r', h01.symm]
    rw [hf0, hf1, Finset.sum_empty, zero_add, Fin.sum_univ_two]; simp [lam, h01.symm]; norm_num
  exact ⟨hr0, hr1, hbud, hopt, hsub, by linarith⟩

end Witnesses

end PaperLib.SpectralPod
