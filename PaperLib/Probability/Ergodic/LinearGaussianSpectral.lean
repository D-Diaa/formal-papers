module

public import PaperLib.Probability.Ergodic.GaussianSpectralEquivalence
public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.HasLawExists

/-!
# Power Spectral Densities and Spectral Ergodicity of Linear-Gaussian Systems

This module develops frequency-domain resolvents, transfer matrices, power spectral densities,
Lyapunov–Fourier covariance identities, and spectral ergodicity for Schur-stable discrete-time
linear state-space systems:
\[
  \xi_{t+1} = F \xi_t + G \varepsilon_t, \qquad y_t = H \xi_t + J \varepsilon_t,
\]
including the uncorrelated-noise specialization $\xi_{t+1} = F \xi_t + G w_t$,
$y_t = H \xi_t + J r_t$.

## Main declarations

- `ProbabilityTheory.schurCircleResolvent`, `ProbabilityTheory.linearTransferMatrix`,
  `ProbabilityTheory.linearInnovationSpectralDensity`,
  `ProbabilityTheory.linearStateSpaceSpectralDensity`: frequency-domain resolvents, transfer
  matrices, and Hermitian positive-semidefinite power spectral densities on
  `AddCircle (2 * Real.pi)`.
- `ProbabilityTheory.integral_fourier_linearInnovationSpectralDensity`: Lyapunov–Fourier covariance
  identity linking Fourier modes of the spectral density to `Matrix.steinSeries`.
- `ProbabilityTheory.linearInnovationState`, `ProbabilityTheory.linearInnovationOutput`,
  `ProbabilityTheory.isStationaryGaussianProcess_linearInnovationOutput`,
  `ProbabilityTheory.hasSpectralMeasureFamily_linearInnovationOutput`,
  `ProbabilityTheory.isWeaklyMixing_shift_linearInnovationOutput`,
  `ProbabilityTheory.isErgodicProcess_linearInnovationOutput`,
  `ProbabilityTheory.exists_stationaryLinearInnovationRealization`: stationary Gaussianity,
  spectral density representation, weak mixing, ergodicity, and realizability of Schur-stable
  linear-Gaussian outputs.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology ComplexOrder Matrix InnerProductSpace

namespace ProbabilityTheory

local instance instLinearGaussianTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Frequency-Domain Resolvent, Power Spectral Density, and Lyapunov Fourier Identity -/

section ResolventAndSpectralDensity

private lemma isSchurStable_exists_entry_pow_le {n : Type*} [Fintype n] [DecidableEq n]
    {F : Matrix n n ℝ} (hF : F.IsSchurStable) :
    ∃ M > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ (k : ℕ) (i j : n), ‖(F ^ k) i j‖ ≤ M * γ ^ k := by
  obtain ⟨M0, hM0, γ, hγ, hbound⟩ := Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mp hF
  refine ⟨M0, hM0, γ, hγ, fun k i j ↦ ?_⟩
  let ej : n → ℝ := Pi.single j 1
  have hej_norm : ‖WithLp.toLp 2 ej‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]; simp [ej, Pi.single_apply]
  have hcol : (F ^ k) *ᵥ ej = fun a ↦ (F ^ k) a j := by ext a; simp [ej]
  have hij_le : ‖(F ^ k) i j‖ ≤ ‖WithLp.toLp 2 ((F ^ k) *ᵥ ej)‖ := by
    simpa [hcol] using PiLp.norm_apply_le (WithLp.toLp 2 ((F ^ k) *ᵥ ej)) i
  exact hij_le.trans ((hbound k ej).trans_eq (by rw [hej_norm, mul_one]))

private noncomputable def schurUnitSeries {n : Type*} [Fintype n] [DecidableEq n]
    (F : Matrix n n ℝ) (z : ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j ↦ ∑' k : ℕ, z ^ k * (((F ^ k) i j : ℝ) : ℂ)

private lemma summable_schurUnitSeries_entry {n : Type*} [Fintype n] [DecidableEq n]
    {F : Matrix n n ℝ} (hF : F.IsSchurStable) {z : ℂ} (hz : ‖z‖ ≤ 1) (i j : n) :
    Summable (fun k : ℕ ↦ z ^ k * (((F ^ k) i j : ℝ) : ℂ)) := by
  obtain ⟨M, _, γ, hγ, hb⟩ := isSchurStable_exists_entry_pow_le hF
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ.1.le hγ.2).mul_left M)
    fun k ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_real]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)).trans (hb k i j)

private lemma one_sub_mul_schurUnitSeries {n : Type*} [Fintype n] [DecidableEq n]
    {F : Matrix n n ℝ} (hF : F.IsSchurStable) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ((1 : Matrix n n ℂ) - z • F.map Complex.ofRealHom) * schurUnitSeries F z = 1 ∧
      schurUnitSeries F z * ((1 : Matrix n n ℂ) - z • F.map Complex.ofRealHom) = 1 := by
  have hsum := summable_schurUnitSeries_entry hF hz
  have hF0 : ∀ i j : n, (((F ^ 0) i j : ℝ) : ℂ) = if i = j then 1 else 0 := fun i j ↦ by
    rw [pow_zero, Matrix.one_apply]; split_ifs <;> simp
  constructor
  · refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
    simp only [Matrix.map_apply, Complex.ofRealHom_eq_coe, ← mul_assoc]
    have hstep : ∑ a : n, z * (F i a : ℂ) * schurUnitSeries F z a j =
        ∑' k : ℕ, z ^ (k + 1) * (((F ^ (k + 1)) i j : ℝ) : ℂ) := by
      have hterm : ∀ a : n, z * (F i a : ℂ) * schurUnitSeries F z a j =
          ∑' k : ℕ, z ^ (k + 1) * ((F i a * (F ^ k) a j : ℝ) : ℂ) := fun a ↦ by
        change z * (F i a : ℂ) * (∑' k : ℕ, z ^ k * (((F ^ k) a j : ℝ) : ℂ)) = _
        rw [← tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        rw [pow_succ' z k]; push_cast; ring
      simp_rw [hterm]
      rw [← Summable.tsum_finsetSum fun a _ ↦ ?_]
      · refine tsum_congr fun k ↦ ?_
        rw [← Finset.mul_sum, pow_succ' F k, Matrix.mul_apply]; push_cast; rfl
      · have h1 := (hsum a j).mul_left (z * (F i a : ℂ))
        refine h1.congr fun k ↦ ?_
        rw [pow_succ' z k]; push_cast; ring
    rw [hstep, Matrix.one_apply]
    change (∑' k : ℕ, z ^ k * (((F ^ k) i j : ℝ) : ℂ)) - _ = if i = j then 1 else 0
    rw [(hsum i j).tsum_eq_zero_add, pow_zero, one_mul, hF0 i j, add_sub_cancel_right]
  · refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
    simp only [Matrix.map_apply, Complex.ofRealHom_eq_coe]
    have hstep : ∑ a : n, z * (schurUnitSeries F z i a * (F a j : ℂ)) =
        ∑' k : ℕ, z ^ (k + 1) * (((F ^ (k + 1)) i j : ℝ) : ℂ) := by
      have hterm : ∀ a : n, z * (schurUnitSeries F z i a * (F a j : ℂ)) =
          ∑' k : ℕ, z ^ (k + 1) * (((F ^ k) i a * F a j : ℝ) : ℂ) := fun a ↦ by
        change z * ((∑' k : ℕ, z ^ k * (((F ^ k) i a : ℝ) : ℂ)) * (F a j : ℂ)) = _
        rw [← tsum_mul_right, ← tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        rw [pow_succ' z k]; push_cast; ring
      simp_rw [hterm]
      rw [← Summable.tsum_finsetSum fun a _ ↦ ?_]
      · refine tsum_congr fun k ↦ ?_
        rw [← Finset.mul_sum, pow_succ F k, Matrix.mul_apply]; push_cast; rfl
      · have h1 := ((hsum i a).mul_right (F a j : ℂ)).mul_left z
        refine h1.congr fun k ↦ ?_
        rw [pow_succ' z k]; push_cast; ring
    rw [hstep, Matrix.one_apply]
    change (∑' k : ℕ, z ^ k * (((F ^ k) i j : ℝ) : ℂ)) - _ = if i = j then 1 else 0
    rw [(hsum i j).tsum_eq_zero_add, pow_zero, one_mul, hF0 i j, add_sub_cancel_right]

/-- Frequency-domain resolvent series `(e^{i\theta} I - F)^{-1}` given by
`\sum_{k=0}^\infty e^{-i(k+1)\theta} F^k` on `AddCircle (2 * Real.pi)` for real `F`. -/
def schurCircleResolvent {n : Type*} [Fintype n] [DecidableEq n]
    (F : Matrix n n ℝ) (θ : AddCircle (2 * Real.pi)) : Matrix n n ℂ :=
  (fourier (-1) θ : ℂ) • schurUnitSeries F (fourier (-1) θ)

lemma schurCircleResolvent_def {n : Type*} [Fintype n] [DecidableEq n]
    (F : Matrix n n ℝ) (θ : AddCircle (2 * Real.pi)) :
    schurCircleResolvent F θ =
      Matrix.of fun i j ↦ (fourier (-1) θ : ℂ) *
        ∑' k : ℕ, (fourier (-1) θ : ℂ) ^ k * (((F ^ k) i j : ℝ) : ℂ) := by
  refine Matrix.ext fun i j ↦ ?_
  unfold schurCircleResolvent schurUnitSeries
  simp

@[simp] lemma schurCircleResolvent_apply {n : Type*} [Fintype n] [DecidableEq n]
    (F : Matrix n n ℝ) (θ : AddCircle (2 * Real.pi)) (i j : n) :
    schurCircleResolvent F θ i j =
      (fourier (-1) θ : ℂ) *
        ∑' k : ℕ, (fourier (-1) θ : ℂ) ^ k * (((F ^ k) i j : ℝ) : ℂ) := by
  rw [schurCircleResolvent_def, Matrix.of_apply]

private lemma fourier_one_mul_neg_one (θ : AddCircle (2 * Real.pi)) :
    (fourier 1 θ : ℂ) * (fourier (-1) θ : ℂ) = 1 := by
  rw [← fourier_add, add_neg_cancel, fourier_zero]

private lemma norm_fourier_le_one (m : ℤ) (θ : AddCircle (2 * Real.pi)) :
    ‖(fourier m θ : ℂ)‖ ≤ 1 := by
  rw [fourier_apply, Circle.norm_coe]

/-- Right-inverse identity `(e^{i\theta} I - F) \cdot \mathrm{schurCircleResolvent}(F, \theta) = I`
whenever `F` is Schur stable. -/
theorem mul_schurCircleResolvent {n : Type*} [Fintype n] [DecidableEq n]
    {F : Matrix n n ℝ} (hF : F.IsSchurStable) (θ : AddCircle (2 * Real.pi)) :
    ((fourier 1 θ : ℂ) • (1 : Matrix n n ℂ) - F.map Complex.ofRealHom) *
      schurCircleResolvent F θ = 1 := by
  have hfac : (fourier 1 θ : ℂ) • (1 : Matrix n n ℂ) - F.map Complex.ofRealHom =
      (fourier 1 θ : ℂ) •
        ((1 : Matrix n n ℂ) - (fourier (-1) θ : ℂ) • F.map Complex.ofRealHom) := by
    rw [smul_sub, smul_smul, fourier_one_mul_neg_one θ, one_smul]
  rw [hfac, schurCircleResolvent, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    fourier_one_mul_neg_one θ, one_smul]
  exact (one_sub_mul_schurUnitSeries hF (norm_fourier_le_one (-1) θ)).1

/-- Left-inverse identity `\mathrm{schurCircleResolvent}(F, \theta) \cdot (e^{i\theta} I - F) = I`
whenever `F` is Schur stable. -/
theorem schurCircleResolvent_mul {n : Type*} [Fintype n] [DecidableEq n]
    {F : Matrix n n ℝ} (hF : F.IsSchurStable) (θ : AddCircle (2 * Real.pi)) :
    schurCircleResolvent F θ *
      ((fourier 1 θ : ℂ) • (1 : Matrix n n ℂ) - F.map Complex.ofRealHom) = 1 := by
  have hfac : (fourier 1 θ : ℂ) • (1 : Matrix n n ℂ) - F.map Complex.ofRealHom =
      (fourier 1 θ : ℂ) •
        ((1 : Matrix n n ℂ) - (fourier (-1) θ : ℂ) • F.map Complex.ofRealHom) := by
    rw [smul_sub, smul_smul, fourier_one_mul_neg_one θ, one_smul]
  rw [hfac, schurCircleResolvent, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_comm (fourier (-1) θ : ℂ) _, fourier_one_mul_neg_one θ, one_smul]
  exact (one_sub_mul_schurUnitSeries hF (norm_fourier_le_one (-1) θ)).2

/-- For Schur-stable `F`, `schurCircleResolvent F θ` equals the matrix inverse
`((fourier 1 θ : ℂ) • 1 - F.map Complex.ofRealHom)⁻¹`. -/
theorem schurCircleResolvent_eq_inv {n : Type*} [Fintype n] [DecidableEq n]
    {F : Matrix n n ℝ} (hF : F.IsSchurStable) (θ : AddCircle (2 * Real.pi)) :
    schurCircleResolvent F θ =
      ((fourier 1 θ : ℂ) • (1 : Matrix n n ℂ) - F.map Complex.ofRealHom)⁻¹ :=
  (Matrix.inv_eq_right_inv (mul_schurCircleResolvent hF θ)).symm

/-- Conjugate-transpose identity `(schurCircleResolvent F θ)ᴴ =
((fourier (-1) θ : ℂ) • 1 - (Fᵀ).map Complex.ofRealHom)⁻¹` for Schur-stable `F`. -/
theorem conjTranspose_schurCircleResolvent_eq_inv {n : Type*} [Fintype n] [DecidableEq n]
    {F : Matrix n n ℝ} (hF : F.IsSchurStable) (θ : AddCircle (2 * Real.pi)) :
    (schurCircleResolvent F θ)ᴴ =
      ((fourier (-1) θ : ℂ) • (1 : Matrix n n ℂ) - (Fᵀ).map Complex.ofRealHom)⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  have hconj : (((fourier 1 θ : ℂ) • (1 : Matrix n n ℂ) - F.map Complex.ofRealHom))ᴴ =
      (fourier (-1) θ : ℂ) • (1 : Matrix n n ℂ) - (Fᵀ).map Complex.ofRealHom := by
    refine Matrix.ext fun i j ↦ ?_
    have hf : starRingEnd ℂ (fourier 1 θ : ℂ) = (fourier (-1) θ : ℂ) := by rw [← fourier_neg]
    simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.map_apply, Matrix.transpose_apply, Complex.ofRealHom_eq_coe, Complex.star_def,
      smul_eq_mul, mul_ite, mul_one, mul_zero, map_sub, Complex.conj_ofReal]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; exact congrArg (· - _) hf
    · simp [hij, Ne.symm hij]
  rw [← hconj, ← Matrix.conjTranspose_mul, mul_schurCircleResolvent hF θ,
    Matrix.conjTranspose_one]

/-- Continuity of `θ ↦ schurCircleResolvent F θ` on `AddCircle (2 * Real.pi)` when `F` is Schur
stable. -/
theorem continuous_schurCircleResolvent {n : Type*} [Fintype n] [DecidableEq n]
    {F : Matrix n n ℝ} (hF : F.IsSchurStable) :
    Continuous (schurCircleResolvent F) := by
  obtain ⟨M, _, γ, hγ, hb⟩ := isSchurStable_exists_entry_pow_le hF
  refine continuous_matrix fun i j ↦ ?_
  simp_rw [schurCircleResolvent_def, Matrix.of_apply]
  refine (fourier (-1)).continuous.mul ?_
  refine continuous_tsum (fun k ↦ ((fourier (-1)).continuous.pow k).mul continuous_const)
    ((summable_geometric_of_lt_one hγ.1.le hγ.2).mul_left M) fun k θ ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_real]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (norm_fourier_le_one (-1) θ))).trans (hb k i j)

/-- Frequency-domain transfer matrix `J + H (e^{i\theta} I - F)^{-1} G` on
`AddCircle (2 * Real.pi)`. -/
def linearTransferMatrix {n m p : Type*} [Fintype n] [DecidableEq n]
    (F : Matrix n n ℝ) (G : Matrix n p ℝ) (H : Matrix m n ℝ) (J : Matrix m p ℝ)
    (θ : AddCircle (2 * Real.pi)) : Matrix m p ℂ :=
  J.map Complex.ofRealHom +
    H.map Complex.ofRealHom *
      ((fourier 1 θ : ℂ) • (1 : Matrix n n ℂ) - F.map Complex.ofRealHom)⁻¹ *
      G.map Complex.ofRealHom

lemma linearTransferMatrix_def {n m p : Type*} [Fintype n] [DecidableEq n]
    (F : Matrix n n ℝ) (G : Matrix n p ℝ) (H : Matrix m n ℝ) (J : Matrix m p ℝ)
    (θ : AddCircle (2 * Real.pi)) :
    linearTransferMatrix F G H J θ =
      J.map Complex.ofRealHom +
        H.map Complex.ofRealHom *
          ((fourier 1 θ : ℂ) • (1 : Matrix n n ℂ) - F.map Complex.ofRealHom)⁻¹ *
          G.map Complex.ofRealHom := by
  unfold linearTransferMatrix; rfl

/-- General innovation power spectral density
`\Phi_{yy}(\theta) = T(\theta) \Sigma_\varepsilon T(\theta)^{\mathrm{H}}` where
`T = linearTransferMatrix F G H J` for $\xi_{t+1} = F \xi_t + G \varepsilon_t$,
$y_t = H \xi_t + J \varepsilon_t$. -/
def linearInnovationSpectralDensity {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (F : Matrix n n ℝ) (G : Matrix n p ℝ) (H : Matrix m n ℝ) (J : Matrix m p ℝ)
    (Sε : Matrix p p ℝ) (θ : AddCircle (2 * Real.pi)) : Matrix m m ℂ :=
  let T := linearTransferMatrix F G H J θ
  T * Sε.map Complex.ofRealHom * Tᴴ

lemma linearInnovationSpectralDensity_def {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (F : Matrix n n ℝ) (G : Matrix n p ℝ) (H : Matrix m n ℝ) (J : Matrix m p ℝ)
    (Sε : Matrix p p ℝ) (θ : AddCircle (2 * Real.pi)) :
    linearInnovationSpectralDensity F G H J Sε θ =
      linearTransferMatrix F G H J θ * Sε.map Complex.ofRealHom *
        (linearTransferMatrix F G H J θ)ᴴ := by
  unfold linearInnovationSpectralDensity; rfl

/-- Power spectral density `J R J^\top + H (e^{i\theta} I - F)^{-1} G Q G^\top
(e^{-i\theta} I - F^\top)^{-1} H^\top` for $\xi_{t+1} = F \xi_t + G w_t$, $y_t = H \xi_t + J r_t$
with independent noises $w_t, r_t$. -/
def linearStateSpaceSpectralDensity {n m p q : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [Fintype q]
    (F : Matrix n n ℝ) (G : Matrix n p ℝ) (H : Matrix m n ℝ) (J : Matrix m q ℝ)
    (Q : Matrix p p ℝ) (R : Matrix q q ℝ) (θ : AddCircle (2 * Real.pi)) : Matrix m m ℂ :=
  (J * R * Jᵀ).map Complex.ofRealHom +
    H.map Complex.ofRealHom *
      ((fourier 1 θ : ℂ) • (1 : Matrix n n ℂ) - F.map Complex.ofRealHom)⁻¹ *
      (G * Q * Gᵀ).map Complex.ofRealHom *
      ((fourier (-1) θ : ℂ) • (1 : Matrix n n ℂ) - (Fᵀ).map Complex.ofRealHom)⁻¹ *
      (Hᵀ).map Complex.ofRealHom

lemma linearStateSpaceSpectralDensity_def {n m p q : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [Fintype q]
    (F : Matrix n n ℝ) (G : Matrix n p ℝ) (H : Matrix m n ℝ) (J : Matrix m q ℝ)
    (Q : Matrix p p ℝ) (R : Matrix q q ℝ) (θ : AddCircle (2 * Real.pi)) :
    linearStateSpaceSpectralDensity F G H J Q R θ =
      (J * R * Jᵀ).map Complex.ofRealHom +
        H.map Complex.ofRealHom *
          ((fourier 1 θ : ℂ) • (1 : Matrix n n ℂ) - F.map Complex.ofRealHom)⁻¹ *
          (G * Q * Gᵀ).map Complex.ofRealHom *
          ((fourier (-1) θ : ℂ) • (1 : Matrix n n ℂ) - (Fᵀ).map Complex.ofRealHom)⁻¹ *
          (Hᵀ).map Complex.ofRealHom := by
  unfold linearStateSpaceSpectralDensity; rfl

/-- When the shock covariance is block-diagonal `Matrix.fromBlocks Q 0 0 R` on `p ⊕ q` with
`G_blk = [G, 0]` and `J_blk = [0, J]`, `linearInnovationSpectralDensity` coincides with
`linearStateSpaceSpectralDensity` for Schur-stable `F`. -/
theorem linearStateSpaceSpectralDensity_eq_innovation {n m p q : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [Fintype q]
    {F : Matrix n n ℝ} (hF : F.IsSchurStable) (G : Matrix n p ℝ) (H : Matrix m n ℝ)
    (J : Matrix m q ℝ) (Q : Matrix p p ℝ) (R : Matrix q q ℝ) (θ : AddCircle (2 * Real.pi)) :
    linearInnovationSpectralDensity F (Matrix.fromCols G 0) H (Matrix.fromCols 0 J)
        (Matrix.fromBlocks Q 0 0 R) θ =
      linearStateSpaceSpectralDensity F G H J Q R θ := by
  have hres := schurCircleResolvent_eq_inv hF θ
  have hconj := conjTranspose_schurCircleResolvent_eq_inv hF θ
  have hcmJ : (J.map ⇑Complex.ofRealHom)ᴴ = (Jᵀ).map ⇑Complex.ofRealHom :=
    Matrix.ext fun _ _ ↦ by simp [Matrix.conjTranspose_apply]
  have hcmG : (G.map ⇑Complex.ofRealHom)ᴴ = (Gᵀ).map ⇑Complex.ofRealHom :=
    Matrix.ext fun _ _ ↦ by simp [Matrix.conjTranspose_apply]
  have hcmH : (H.map ⇑Complex.ofRealHom)ᴴ = (Hᵀ).map ⇑Complex.ofRealHom :=
    Matrix.ext fun _ _ ↦ by simp [Matrix.conjTranspose_apply]
  rw [linearInnovationSpectralDensity_def, linearStateSpaceSpectralDensity_def,
    linearTransferMatrix_def, ← hres, ← hconj, Matrix.fromCols_map, Matrix.fromCols_map,
    show (0 : Matrix m p ℝ).map ⇑Complex.ofRealHom = 0 from Matrix.ext fun _ _ ↦ rfl,
    show (0 : Matrix n q ℝ).map ⇑Complex.ofRealHom = 0 from Matrix.ext fun _ _ ↦ rfl,
    Matrix.mul_fromCols, Matrix.mul_zero,
    show Matrix.fromCols (0 : Matrix m p ℂ) (J.map ⇑Complex.ofRealHom) +
        Matrix.fromCols (H.map ⇑Complex.ofRealHom * schurCircleResolvent F θ *
          G.map ⇑Complex.ofRealHom) 0 =
      Matrix.fromCols (H.map ⇑Complex.ofRealHom * schurCircleResolvent F θ *
        G.map ⇑Complex.ofRealHom) (J.map ⇑Complex.ofRealHom) by
      refine Matrix.ext fun i k ↦ ?_; rcases k with k | k <;> simp,
    show (Matrix.fromBlocks Q 0 0 R).map ⇑Complex.ofRealHom =
        Matrix.fromBlocks (Q.map ⇑Complex.ofRealHom) 0 0 (R.map ⇑Complex.ofRealHom) by
      refine Matrix.ext fun r c ↦ ?_; rcases r with r | r <;> rcases c with c | c <;> simp,
    Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
    Matrix.fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.mul_zero, add_zero, zero_add,
    Matrix.fromCols_mul_fromRows, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hcmJ, hcmG, hcmH, add_comm]
  simp only [Matrix.map_mul, Matrix.mul_assoc]

private lemma star_dotProduct_map_ofRealHom_mulVec {p : Type*} [Fintype p] {S : Matrix p p ℝ}
    (hS : S.IsSymm) (v : p → ℂ) :
    star v ⬝ᵥ ((S.map Complex.ofRealHom) *ᵥ v) =
      (((fun i ↦ (v i).re) ⬝ᵥ (S *ᵥ fun i ↦ (v i).re) +
        (fun i ↦ (v i).im) ⬝ᵥ (S *ᵥ fun i ↦ (v i).im) : ℝ) : ℂ) := by
  have hcross : (∑ i : p, ∑ j : p, (v i).re * (S i j * (v j).im)) =
      ∑ i : p, ∑ j : p, (v i).im * (S i j * (v j).re) := by
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [hS.apply j i]; ring
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.ofRealHom_eq_coe, Pi.star_apply,
    Complex.star_def, Finset.mul_sum, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul]
  refine Complex.ext ?_ ?_
  · simp only [Complex.re_sum, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, add_zero,
      sub_zero, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · simp only [Complex.im_sum, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, add_zero,
      sub_zero]
    have hsp : (∑ i : p, ∑ j : p, ((v i).re * (S i j * (v j).im) +
        -(v i).im * (S i j * (v j).re))) =
        (∑ i : p, ∑ j : p, (v i).re * (S i j * (v j).im)) +
          -(∑ i : p, ∑ j : p, (v i).im * (S i j * (v j).re)) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.sum_neg_distrib, neg_mul]
    rw [hsp, hcross, add_neg_cancel]
    simp

private lemma posSemidef_map_ofRealHom {p : Type*} [Finite p] {S : Matrix p p ℝ}
    (hS : S.PosSemidef) : (S.map Complex.ofRealHom).PosSemidef := by
  cases nonempty_fintype p
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext fun i j ↦ by simp [hS.isHermitian.isSymm.apply j i])
    fun v ↦ ?_
  rw [star_dotProduct_map_ofRealHom_mulVec hS.isHermitian.isSymm v]
  exact Complex.zero_le_real.mpr (add_nonneg (by simpa using hS.dotProduct_mulVec_nonneg _)
    (by simpa using hS.dotProduct_mulVec_nonneg _))

private lemma posSemidef_fromBlocks_zero {p q : Type*} [Finite p] [Finite q]
    {Q : Matrix p p ℝ} {R : Matrix q q ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef) :
    (Matrix.fromBlocks Q 0 0 R).PosSemidef := by
  cases nonempty_fintype p
  cases nonempty_fintype q
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext fun i j ↦ by
      rcases i with i | i <;> rcases j with j | j <;>
        simp [hQ.isHermitian.isSymm.apply _ _, hR.isHermitian.isSymm.apply _ _])
    fun x ↦ ?_
  have hx : Matrix.fromBlocks Q 0 0 R *ᵥ x =
      Sum.elim (Q *ᵥ (x ∘ Sum.inl)) (R *ᵥ (x ∘ Sum.inr)) := by
    ext (i | i) <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rw [hx]
  simp only [star_trivial, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  exact add_nonneg (by simpa [dotProduct] using hQ.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
    (by simpa [dotProduct] using hR.dotProduct_mulVec_nonneg (x ∘ Sum.inr))

/-- Pointwise Hermitian positive semidefiniteness of `linearInnovationSpectralDensity` whenever
`Sε.PosSemidef`. -/
theorem posSemidef_linearInnovationSpectralDensity {n m p : Type*} [Fintype n] [DecidableEq n]
    [Finite m] [Fintype p]
    (F : Matrix n n ℝ) (G : Matrix n p ℝ) (H : Matrix m n ℝ) (J : Matrix m p ℝ)
    {Sε : Matrix p p ℝ} (hSε : Sε.PosSemidef) (θ : AddCircle (2 * Real.pi)) :
    (linearInnovationSpectralDensity F G H J Sε θ).PosSemidef := by
  cases nonempty_fintype m
  rw [linearInnovationSpectralDensity_def]
  exact (posSemidef_map_ofRealHom hSε).mul_mul_conjTranspose_same _

/-- Pointwise Hermitian positive semidefiniteness of `linearStateSpaceSpectralDensity` whenever
`F` is Schur stable, `Q.PosSemidef`, and `R.PosSemidef`. -/
theorem posSemidef_linearStateSpaceSpectralDensity {n m p q : Type*} [Fintype n] [DecidableEq n]
    [Finite m] [Fintype p] [Fintype q]
    {F : Matrix n n ℝ} (hF : F.IsSchurStable) (G : Matrix n p ℝ) (H : Matrix m n ℝ)
    (J : Matrix m q ℝ) {Q : Matrix p p ℝ} {R : Matrix q q ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (θ : AddCircle (2 * Real.pi)) :
    (linearStateSpaceSpectralDensity F G H J Q R θ).PosSemidef := by
  rw [← linearStateSpaceSpectralDensity_eq_innovation hF]
  exact posSemidef_linearInnovationSpectralDensity F _ H _ (posSemidef_fromBlocks_zero hQ hR) θ

/-- Strict positive definiteness of `linearStateSpaceSpectralDensity` when `F` is Schur stable,
`Q.PosSemidef`, and `(J * R * Jᵀ).PosDef`. -/
theorem posDef_linearStateSpaceSpectralDensity {n m p q : Type*} [Fintype n] [DecidableEq n]
    [Finite m] [Fintype p] [Fintype q]
    {F : Matrix n n ℝ} (hF : F.IsSchurStable) (G : Matrix n p ℝ) (H : Matrix m n ℝ)
    (J : Matrix m q ℝ) {Q : Matrix p p ℝ} {R : Matrix q q ℝ}
    (hQ : Q.PosSemidef) (hJR : (J * R * Jᵀ).PosDef) (θ : AddCircle (2 * Real.pi)) :
    (linearStateSpaceSpectralDensity F G H J Q R θ).PosDef := by
  cases nonempty_fintype m
  have hJR_c : ((J * R * Jᵀ).map Complex.ofRealHom).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.IsHermitian.ext fun i j ↦ by
        simp only [Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.star_def,
          Complex.conj_ofReal, hJR.isHermitian.isSymm.apply j i])
      fun v hv ↦ ?_
    rw [star_dotProduct_map_ofRealHom_mulVec hJR.isHermitian.isSymm v]
    have hne : (fun i ↦ (v i).re) ≠ 0 ∨ (fun i ↦ (v i).im) ≠ 0 := by
      by_contra hnot; push Not at hnot
      exact hv (funext fun i ↦ Complex.ext (congrFun hnot.1 i) (congrFun hnot.2 i))
    rcases hne with hr | hi
    · exact Complex.zero_lt_real.mpr (add_pos_of_pos_of_nonneg
        (by simpa using hJR.dotProduct_mulVec_pos hr)
        (by simpa using hJR.posSemidef.dotProduct_mulVec_nonneg _))
    · exact Complex.zero_lt_real.mpr (add_pos_of_nonneg_of_pos
        (by simpa using hJR.posSemidef.dotProduct_mulVec_nonneg _)
        (by simpa using hJR.dotProduct_mulVec_pos hi))
  have hrem : (H.map Complex.ofRealHom *
      ((fourier 1 θ : ℂ) • (1 : Matrix n n ℂ) - F.map Complex.ofRealHom)⁻¹ *
      (G * Q * Gᵀ).map Complex.ofRealHom *
      ((fourier (-1) θ : ℂ) • (1 : Matrix n n ℂ) - (Fᵀ).map Complex.ofRealHom)⁻¹ *
      (Hᵀ).map Complex.ofRealHom).PosSemidef := by
    simpa [linearStateSpaceSpectralDensity_def] using
      posSemidef_linearStateSpaceSpectralDensity hF G H (0 : Matrix m q ℝ) hQ
        (Matrix.PosSemidef.zero (n := q) (R := ℝ)) θ
  rw [linearStateSpaceSpectralDensity_def]
  exact hJR_c.add_posSemidef hrem

/-- Continuity of `θ ↦ linearInnovationSpectralDensity F G H J Sε θ` when `F` is Schur stable. -/
theorem continuous_linearInnovationSpectralDensity {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] {F : Matrix n n ℝ} (hF : F.IsSchurStable) (G : Matrix n p ℝ)
    (H : Matrix m n ℝ) (J : Matrix m p ℝ) (Sε : Matrix p p ℝ) :
    Continuous (linearInnovationSpectralDensity F G H J Sε) := by
  have hT_cont : Continuous (linearTransferMatrix F G H J) := by
    have heq : linearTransferMatrix F G H J = fun θ ↦
        J.map Complex.ofRealHom +
          H.map Complex.ofRealHom * schurCircleResolvent F θ * G.map Complex.ofRealHom :=
      funext fun θ ↦ by rw [linearTransferMatrix_def, ← schurCircleResolvent_eq_inv hF θ]
    rw [heq]
    have hc := continuous_schurCircleResolvent hF
    fun_prop
  have heq : linearInnovationSpectralDensity F G H J Sε = fun θ ↦
      linearTransferMatrix F G H J θ * Sε.map Complex.ofRealHom *
        (linearTransferMatrix F G H J θ)ᴴ :=
    funext fun θ ↦ linearInnovationSpectralDensity_def F G H J Sε θ
  rw [heq]; fun_prop

/-- Continuity of `θ ↦ linearStateSpaceSpectralDensity F G H J Q R θ` when `F` is Schur stable. -/
theorem continuous_linearStateSpaceSpectralDensity {n m p q : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [Fintype q]
    {F : Matrix n n ℝ} (hF : F.IsSchurStable) (G : Matrix n p ℝ) (H : Matrix m n ℝ)
    (J : Matrix m q ℝ) (Q : Matrix p p ℝ) (R : Matrix q q ℝ) :
    Continuous (linearStateSpaceSpectralDensity F G H J Q R) := by
  have heq : linearStateSpaceSpectralDensity F G H J Q R =
      linearInnovationSpectralDensity F (Matrix.fromCols G 0) H (Matrix.fromCols 0 J)
        (Matrix.fromBlocks Q 0 0 R) :=
    funext fun θ ↦ (linearStateSpaceSpectralDensity_eq_innovation hF G H J Q R θ).symm
  rw [heq]
  exact continuous_linearInnovationSpectralDensity hF _ _ _ _

private lemma integral_fourier_haar_twoPi (m : ℤ) :
    (∫ θ : AddCircle (2 * Real.pi), fourier m θ ∂AddCircle.haarAddCircle) =
      if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm; simp
  · have hshift := integral_add_right_eq_self
      (μ := (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))))
      (fun θ : AddCircle (2 * Real.pi) ↦ fourier m θ) ((2 * Real.pi / 2 / m : ℝ) :
        AddCircle (2 * Real.pi))
    simp_rw [fourier_add_half_inv_index hm Fact.out, integral_neg] at hshift
    exact CharZero.eq_neg_self_iff.mp hshift.symm

private lemma integral_fourier_schurUnitSeries {n : Type*} [Fintype n] [DecidableEq n]
    {F : Matrix n n ℝ} (hF : F.IsSchurStable) (m : ℤ) (s : ℤ) (i j : n) :
    (∫ θ : AddCircle (2 * Real.pi),
        (fourier m θ : ℂ) * schurUnitSeries F (fourier s θ) i j ∂AddCircle.haarAddCircle) =
      ∑' r : ℕ, (if m + s * (r : ℤ) = 0 then (((F ^ r) i j : ℝ) : ℂ) else 0) := by
  obtain ⟨M, _, γ, hγ, hb⟩ := isSchurStable_exists_entry_pow_le hF
  have hf_pow : ∀ (r : ℕ) (θ : AddCircle (2 * Real.pi)),
      (fourier m θ : ℂ) * ((fourier s θ : ℂ) ^ r * (((F ^ r) i j : ℝ) : ℂ)) =
        (fourier (m + s * (r : ℤ)) θ : ℂ) * (((F ^ r) i j : ℝ) : ℂ) := fun r θ ↦ by
    have hp : (fourier s θ : ℂ) ^ r = fourier (s * (r : ℤ)) θ := by
      induction r with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, fourier_add]
    rw [hp, ← mul_assoc, ← fourier_add]
  change (∫ θ : AddCircle (2 * Real.pi),
      (fourier m θ : ℂ) * (∑' r : ℕ, (fourier s θ : ℂ) ^ r * (((F ^ r) i j : ℝ) : ℂ))
      ∂AddCircle.haarAddCircle) = _
  simp_rw [show ∀ θ : AddCircle (2 * Real.pi),
      (fourier m θ : ℂ) * (∑' r : ℕ, (fourier s θ : ℂ) ^ r * (((F ^ r) i j : ℝ) : ℂ)) =
        ∑' r : ℕ, (fourier (m + s * (r : ℤ)) θ : ℂ) * (((F ^ r) i j : ℝ) : ℂ) from
    fun θ ↦ by rw [← tsum_mul_left]; exact tsum_congr fun r ↦ hf_pow r θ]
  have hint_r : ∀ r : ℕ, Integrable (fun θ : AddCircle (2 * Real.pi) ↦
      (fourier (m + s * (r : ℤ)) θ : ℂ) * (((F ^ r) i j : ℝ) : ℂ)) AddCircle.haarAddCircle :=
    fun r ↦ (Continuous.mul (fourier (m + s * (r : ℤ))).continuous
      continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_tsum_of_summable_integral_norm hint_r ?_]
  · refine tsum_congr fun r ↦ ?_
    rw [integral_mul_const, integral_fourier_haar_twoPi]; split_ifs <;> simp
  · refine Summable.of_nonneg_of_le (fun r ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun r ↦ ?_) ((summable_geometric_of_lt_one hγ.1.le hγ.2).mul_left M)
    calc (∫ θ : AddCircle (2 * Real.pi),
            ‖(fourier (m + s * (r : ℤ)) θ : ℂ) * (((F ^ r) i j : ℝ) : ℂ)‖
            ∂AddCircle.haarAddCircle)
        ≤ ∫ _θ : AddCircle (2 * Real.pi), M * γ ^ r ∂AddCircle.haarAddCircle :=
          integral_mono (hint_r r).norm (integrable_const _) fun θ ↦ by
            rw [norm_mul, Complex.norm_real]
            exact (mul_le_of_le_one_left (norm_nonneg _)
              (norm_fourier_le_one _ θ)).trans (hb r i j)
      _ = M * γ ^ r := by simp

/-- **Lyapunov–Fourier covariance identity for `linearInnovationSpectralDensity`.** If `F` is
Schur stable and `Pξ = Matrix.steinSeries Fᵀ (G * Sε * Gᵀ)` solves `Pξ - F * Pξ * Fᵀ = G * Sε * Gᵀ`,
then for every lag `k : ℕ`, the `k`-th Fourier coefficient of `linearInnovationSpectralDensity`
equals `(H * Pξ * Hᵀ + J * Sε * Jᵀ)` at `k = 0` and `H * F ^ (k - 1) * (F * Pξ * Hᵀ + G * Sε * Jᵀ)`
at `k ≥ 1`. -/
theorem integral_fourier_linearInnovationSpectralDensity {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] {F : Matrix n n ℝ} (hF : F.IsSchurStable) (G : Matrix n p ℝ)
    (H : Matrix m n ℝ) (J : Matrix m p ℝ) (Sε : Matrix p p ℝ) (k : ℕ) (i j : m) :
    let Pξ := Matrix.steinSeries Fᵀ (G * Sε * Gᵀ)
    (∫ θ : AddCircle (2 * Real.pi),
        (fourier (k : ℤ) θ : ℂ) * linearInnovationSpectralDensity F G H J Sε θ i j
        ∂AddCircle.haarAddCircle) =
      if k = 0 then (((H * Pξ * Hᵀ + J * Sε * Jᵀ) i j : ℝ) : ℂ)
      else (((H * F ^ (k - 1) * (F * Pξ * Hᵀ + G * Sε * Jᵀ)) i j : ℝ) : ℂ) := by
  intro Pξ
  have hstein : Pξ - F * Pξ * Fᵀ = G * Sε * Gᵀ := by
    simpa [Matrix.steinLinearMap_apply] using
      hF.transpose.steinLinearMap_steinSeries (G * Sε * Gᵀ)
  set M₁ := F * Pξ * Hᵀ + G * Sε * Jᵀ
  set M₂ := J * Sε * Gᵀ + H * Pξ * Fᵀ
  have hpf : ∀ θ : AddCircle (2 * Real.pi),
      linearInnovationSpectralDensity F G H J Sε θ =
        (J * Sε * Jᵀ + H * Pξ * Hᵀ).map Complex.ofRealHom +
          H.map Complex.ofRealHom * ((fourier (-1) θ : ℂ) •
            schurUnitSeries F (fourier (-1) θ)) * M₁.map Complex.ofRealHom +
          M₂.map Complex.ofRealHom *
            ((fourier 1 θ : ℂ) • schurUnitSeries Fᵀ (fourier 1 θ)) *
            (Hᵀ).map Complex.ofRealHom := fun θ ↦ by
    set u : ℂ := fourier 1 θ; set ub : ℂ := fourier (-1) θ
    have hubu : ub * u = 1 := mul_comm u ub ▸ fourier_one_mul_neg_one θ
    set Uneg := schurUnitSeries F ub; set Upos := schurUnitSeries Fᵀ u
    have hUn := one_sub_mul_schurUnitSeries hF (norm_fourier_le_one (-1) θ)
    have hUp := one_sub_mul_schurUnitSeries hF.transpose (norm_fourier_le_one 1 θ)
    have hR_conj : (schurCircleResolvent F θ)ᴴ = u • Upos := by
      rw [conjTranspose_schurCircleResolvent_eq_inv hF θ]
      refine Matrix.inv_eq_right_inv ?_
      rw [show ub • (1 : Matrix n n ℂ) - (Fᵀ).map Complex.ofRealHom =
          ub • ((1 : Matrix n n ℂ) - u • (Fᵀ).map Complex.ofRealHom) by
        rw [smul_sub, smul_smul, hubu, one_smul], Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hubu, one_smul]
      exact hUp.1
    have hcore : (ub • Uneg) * (Pξ - F * Pξ * Fᵀ).map Complex.ofRealHom * (u • Upos) =
        Pξ.map Complex.ofRealHom + (ub • Uneg) * (F * Pξ).map Complex.ofRealHom +
          (Pξ * Fᵀ).map Complex.ofRealHom * (u • Upos) := by
      set Fc := F.map Complex.ofRealHom; set FTc := (Fᵀ).map Complex.ofRealHom
      set Pc := Pξ.map Complex.ofRealHom
      have hmid : (Pξ - F * Pξ * Fᵀ).map Complex.ofRealHom =
          ((1 : Matrix n n ℂ) - ub • Fc) * Pc * ((1 : Matrix n n ℂ) - u • FTc) +
            ub • Fc * Pc * ((1 : Matrix n n ℂ) - u • FTc) +
            ((1 : Matrix n n ℂ) - ub • Fc) * Pc * (u • FTc) := by
        have hsub : (Pξ - F * Pξ * Fᵀ).map Complex.ofRealHom = Pc - Fc * Pc * FTc :=
          Matrix.ext fun _ _ ↦ by simp [Pc, Fc, FTc, Matrix.mul_apply]
        rw [hsub]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm u ub, hubu, one_smul,
          Matrix.mul_assoc]
        abel
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul, mul_comm u ub, hubu,
        one_smul, hmid]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.map_mul]
      have ht1 : Uneg * (((1 : Matrix n n ℂ) - ub • Fc) * Pc *
          ((1 : Matrix n n ℂ) - u • FTc)) * Upos = Pc := by
        rw [show Uneg * (((1 : Matrix n n ℂ) - ub • Fc) * Pc * ((1 : Matrix n n ℂ) - u • FTc)) *
          Upos = (Uneg * ((1 : Matrix n n ℂ) - ub • Fc)) * Pc *
            (((1 : Matrix n n ℂ) - u • FTc) * Upos) by simp only [Matrix.mul_assoc],
          hUn.2, hUp.1, Matrix.one_mul, Matrix.mul_one]
      have ht2 : Uneg * (ub • Fc * Pc * ((1 : Matrix n n ℂ) - u • FTc)) * Upos =
          (ub • Uneg) * (Fc * Pc) := by
        rw [show Uneg * (ub • Fc * Pc * ((1 : Matrix n n ℂ) - u • FTc)) * Upos =
          ub • (Uneg * (Fc * Pc) * (((1 : Matrix n n ℂ) - u • FTc) * Upos)) by
            simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc],
          hUp.1, Matrix.mul_one, Matrix.smul_mul]
      have ht3 : Uneg * (((1 : Matrix n n ℂ) - ub • Fc) * Pc * (u • FTc)) * Upos =
          (Pc * FTc) * (u • Upos) := by
        rw [show Uneg * (((1 : Matrix n n ℂ) - ub • Fc) * Pc * (u • FTc)) * Upos =
          u • ((Uneg * ((1 : Matrix n n ℂ) - ub • Fc)) * (Pc * FTc) * Upos) by
            simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc],
          hUn.2, Matrix.one_mul, Matrix.mul_smul]
      rw [ht1, ht2, ht3]
    rw [linearInnovationSpectralDensity_def, linearTransferMatrix_def,
      ← schurCircleResolvent_eq_inv hF θ, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, hR_conj]
    have hcmJ : (J.map ⇑Complex.ofRealHom)ᴴ = (Jᵀ).map ⇑Complex.ofRealHom :=
      Matrix.ext fun _ _ ↦ by simp [Matrix.conjTranspose_apply]
    have hcmH : (H.map ⇑Complex.ofRealHom)ᴴ = (Hᵀ).map ⇑Complex.ofRealHom :=
      Matrix.ext fun _ _ ↦ by simp [Matrix.conjTranspose_apply]
    have hcmG : (G.map ⇑Complex.ofRealHom)ᴴ = (Gᵀ).map ⇑Complex.ofRealHom :=
      Matrix.ext fun _ _ ↦ by simp [Matrix.conjTranspose_apply]
    rw [hcmJ, hcmH, hcmG]
    change (J.map Complex.ofRealHom + H.map Complex.ofRealHom * (ub • Uneg) *
          G.map Complex.ofRealHom) * Sε.map Complex.ofRealHom *
        ((Jᵀ).map Complex.ofRealHom + (Gᵀ).map Complex.ofRealHom * ((u • Upos) *
          (Hᵀ).map Complex.ofRealHom)) = _
    dsimp only [M₁, M₂]
    simp only [Matrix.add_mul, Matrix.mul_add]
    have hmid_core : H.map Complex.ofRealHom * (ub • Uneg) * G.map Complex.ofRealHom *
          Sε.map Complex.ofRealHom * ((Gᵀ).map Complex.ofRealHom *
            (u • Upos * (Hᵀ).map Complex.ofRealHom)) =
        H.map Complex.ofRealHom *
          ((ub • Uneg) * (Pξ - F * Pξ * Fᵀ).map Complex.ofRealHom * (u • Upos)) *
          (Hᵀ).map Complex.ofRealHom := by
      rw [hstein, Matrix.map_mul, Matrix.map_mul]; simp only [Matrix.mul_assoc]
    have hm1 : (J * Sε * Jᵀ + H * Pξ * Hᵀ).map Complex.ofRealHom =
        (J * Sε * Jᵀ).map Complex.ofRealHom + (H * Pξ * Hᵀ).map Complex.ofRealHom :=
      Matrix.ext fun _ _ ↦ by simp only [Matrix.map_apply, Matrix.add_apply, map_add]
    have hm2 : (F * Pξ * Hᵀ + G * Sε * Jᵀ).map Complex.ofRealHom =
        (F * Pξ * Hᵀ).map Complex.ofRealHom + (G * Sε * Jᵀ).map Complex.ofRealHom :=
      Matrix.ext fun _ _ ↦ by simp only [Matrix.map_apply, Matrix.add_apply, map_add]
    have hm3 : (J * Sε * Gᵀ + H * Pξ * Fᵀ).map Complex.ofRealHom =
        (J * Sε * Gᵀ).map Complex.ofRealHom + (H * Pξ * Fᵀ).map Complex.ofRealHom :=
      Matrix.ext fun _ _ ↦ by simp only [Matrix.map_apply, Matrix.add_apply, map_add]
    rw [hmid_core, hcore, hm1, hm2, hm3]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.map_mul, Matrix.mul_assoc]
    abel
  have hint_const : Integrable (fun θ : AddCircle (2 * Real.pi) ↦
      (fourier (k : ℤ) θ : ℂ) * ((J * Sε * Jᵀ + H * Pξ * Hᵀ).map Complex.ofRealHom i j))
      AddCircle.haarAddCircle :=
    (Continuous.mul (fourier (k : ℤ)).continuous continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcont_Uneg : Continuous (fun θ : AddCircle (2 * Real.pi) ↦
      (H.map Complex.ofRealHom * ((fourier (-1) θ : ℂ) • schurUnitSeries F (fourier (-1) θ)) *
        M₁.map Complex.ofRealHom) i j) := by
    change Continuous fun θ ↦ (H.map Complex.ofRealHom * schurCircleResolvent F θ *
      M₁.map Complex.ofRealHom) i j
    have hc := continuous_schurCircleResolvent hF; fun_prop
  have hcont_Upos : Continuous (fun θ : AddCircle (2 * Real.pi) ↦
      (M₂.map Complex.ofRealHom * ((fourier 1 θ : ℂ) • schurUnitSeries Fᵀ (fourier 1 θ)) *
        (Hᵀ).map Complex.ofRealHom) i j) := by
    have hneg_c : Continuous fun θ : AddCircle (2 * Real.pi) ↦ schurCircleResolvent Fᵀ (-θ) :=
      (continuous_schurCircleResolvent hF.transpose).comp continuous_neg
    have hu_eq : ∀ θ : AddCircle (2 * Real.pi),
        (fourier 1 θ : ℂ) • schurUnitSeries Fᵀ (fourier 1 θ) = schurCircleResolvent Fᵀ (-θ) :=
      fun θ ↦ Matrix.ext fun a b ↦ by
        unfold schurCircleResolvent schurUnitSeries
        simp [show fourier (-1) (-θ) = fourier 1 θ by simp [fourier_apply]]
    have heq_f : (fun θ : AddCircle (2 * Real.pi) ↦
        (M₂.map Complex.ofRealHom * ((fourier 1 θ : ℂ) • schurUnitSeries Fᵀ (fourier 1 θ)) *
          (Hᵀ).map Complex.ofRealHom) i j) =
        fun θ ↦ (M₂.map Complex.ofRealHom * schurCircleResolvent Fᵀ (-θ) *
          (Hᵀ).map Complex.ofRealHom) i j := funext fun θ ↦ by rw [hu_eq θ]
    rw [heq_f]; fun_prop
  have hint_neg : Integrable (fun θ : AddCircle (2 * Real.pi) ↦
      (fourier (k : ℤ) θ : ℂ) * (H.map Complex.ofRealHom *
        ((fourier (-1) θ : ℂ) • schurUnitSeries F (fourier (-1) θ)) *
        M₁.map Complex.ofRealHom) i j) AddCircle.haarAddCircle :=
    (Continuous.mul (fourier (k : ℤ)).continuous hcont_Uneg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_pos : Integrable (fun θ : AddCircle (2 * Real.pi) ↦
      (fourier (k : ℤ) θ : ℂ) * (M₂.map Complex.ofRealHom *
        ((fourier 1 θ : ℂ) • schurUnitSeries Fᵀ (fourier 1 θ)) *
        (Hᵀ).map Complex.ofRealHom) i j) AddCircle.haarAddCircle :=
    (Continuous.mul (fourier (k : ℤ)).continuous hcont_Upos).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt : (fun θ : AddCircle (2 * Real.pi) ↦
      (fourier (k : ℤ) θ : ℂ) * linearInnovationSpectralDensity F G H J Sε θ i j) =
    fun θ ↦
      ((fourier (k : ℤ) θ : ℂ) * ((J * Sε * Jᵀ + H * Pξ * Hᵀ).map Complex.ofRealHom i j) +
        (fourier (k : ℤ) θ : ℂ) * ((H.map Complex.ofRealHom *
          ((fourier (-1) θ : ℂ) • schurUnitSeries F (fourier (-1) θ)) *
          M₁.map Complex.ofRealHom) i j)) +
      (fourier (k : ℤ) θ : ℂ) * ((M₂.map Complex.ofRealHom *
        ((fourier 1 θ : ℂ) • schurUnitSeries Fᵀ (fourier 1 θ)) *
        (Hᵀ).map Complex.ofRealHom) i j) := funext fun θ ↦ by
    rw [hpf θ, Matrix.add_apply, Matrix.add_apply, mul_add, mul_add]
  have hi1 := integral_add (hint_const.add hint_neg) hint_pos
  have hi2 := integral_add hint_const hint_neg
  dsimp only [Pi.add_apply] at hi1 hi2
  rw [hpt, hi1, hi2]
  have hI_const : (∫ θ : AddCircle (2 * Real.pi),
      (fourier (k : ℤ) θ : ℂ) * ((J * Sε * Jᵀ + H * Pξ * Hᵀ).map Complex.ofRealHom i j)
      ∂AddCircle.haarAddCircle) =
      if k = 0 then (((H * Pξ * Hᵀ + J * Sε * Jᵀ) i j : ℝ) : ℂ) else 0 := by
    rw [integral_mul_const, integral_fourier_haar_twoPi]
    by_cases hk : k = 0 <;> simp [hk, add_comm]
  have hU_cont : ∀ {A : Matrix n n ℝ}, A.IsSchurStable → ∀ (s : ℤ) (a b : n),
      Continuous (fun θ : AddCircle (2 * Real.pi) ↦ schurUnitSeries A (fourier s θ) a b) := by
    intro A hA s a b
    obtain ⟨M, _, γ, hγ, hb⟩ := isSchurStable_exists_entry_pow_le hA
    exact continuous_tsum (fun r ↦ ((fourier s).continuous.pow r).mul continuous_const)
      ((summable_geometric_of_lt_one hγ.1.le hγ.2).mul_left M) fun r θ ↦ by
        rw [norm_mul, norm_pow, Complex.norm_real]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg _) (norm_fourier_le_one s θ))).trans (hb r a b)
  have hI_neg : (∫ θ : AddCircle (2 * Real.pi),
      (fourier (k : ℤ) θ : ℂ) * (H.map Complex.ofRealHom *
        ((fourier (-1) θ : ℂ) • schurUnitSeries F (fourier (-1) θ)) * M₁.map Complex.ofRealHom) i j
      ∂AddCircle.haarAddCircle) =
      if k = 0 then 0 else (((H * F ^ (k - 1) * M₁) i j : ℝ) : ℂ) := by
    have hexp : ∀ θ : AddCircle (2 * Real.pi),
        (fourier (k : ℤ) θ : ℂ) * (H.map Complex.ofRealHom *
          ((fourier (-1) θ : ℂ) • schurUnitSeries F (fourier (-1) θ)) *
          M₁.map Complex.ofRealHom) i j =
        ∑ a : n, ∑ b : n, ((H i a * M₁ b j : ℝ) : ℂ) *
          ((fourier ((k : ℤ) - 1) θ : ℂ) * schurUnitSeries F (fourier (-1) θ) a b) := fun θ ↦ by
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
        smul_eq_mul, Finset.sum_mul, Finset.mul_sum, Complex.ofReal_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      have hf : (fourier (k : ℤ) θ : ℂ) * (fourier (-1) θ : ℂ) = fourier ((k : ℤ) - 1) θ := by
        rw [sub_eq_add_neg, fourier_add]
      calc (fourier (k : ℤ) θ : ℂ) * ((H i a : ℂ) * ((fourier (-1) θ : ℂ) *
            schurUnitSeries F (fourier (-1) θ) a b) * (M₁ b j : ℂ))
          = (H i a : ℂ) * (M₁ b j : ℂ) * (((fourier (k : ℤ) θ : ℂ) * (fourier (-1) θ : ℂ)) *
              schurUnitSeries F (fourier (-1) θ) a b) := by ring
        _ = _ := by rw [hf]
    simp_rw [hexp]
    have hint_ab : ∀ a b : n, Integrable (fun θ : AddCircle (2 * Real.pi) ↦
        ((H i a * M₁ b j : ℝ) : ℂ) *
          ((fourier ((k : ℤ) - 1) θ : ℂ) * schurUnitSeries F (fourier (-1) θ) a b))
        AddCircle.haarAddCircle := fun a b ↦
      (continuous_const.mul ((fourier ((k : ℤ) - 1)).continuous.mul
        (hU_cont hF (-1) a b))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint_ab a b]
    simp_rw [integral_finsetSum _ fun b _ ↦ hint_ab _ b, integral_const_mul,
      integral_fourier_schurUnitSeries hF ((k : ℤ) - 1) (-1)]
    split_ifs with hk
    · subst hk
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      have hne : ∀ r : ℕ, ((0 : ℕ) : ℤ) - 1 + -1 * (r : ℤ) ≠ 0 := fun r ↦ by omega
      have hfn : (fun r : ℕ ↦ if ((0 : ℕ) : ℤ) - 1 + -1 * (r : ℤ) = 0
          then (((F ^ r) a b : ℝ) : ℂ) else 0) = fun _ ↦ 0 :=
        funext fun r ↦ by split_ifs with h <;> [exact absurd h (hne r); rfl]
      rw [hfn, tsum_zero, mul_zero]
    · have hval : ∀ a b : n, (∑' r : ℕ, if (k : ℤ) - 1 + -1 * (r : ℤ) = 0
          then (((F ^ r) a b : ℝ) : ℂ) else 0) = (((F ^ (k - 1)) a b : ℝ) : ℂ) := fun a b ↦ by
        have hiff : ∀ r : ℕ, ((k : ℤ) - 1 + -1 * (r : ℤ) = 0) ↔ r = k - 1 := fun r ↦ by omega
        simp_rw [hiff]; simp
      simp_rw [hval]
      have hrhs : (((H * F ^ (k - 1) * M₁) i j : ℝ) : ℂ) =
          ∑ a : n, ∑ b : n, ((H i a * M₁ b j : ℝ) : ℂ) * (((F ^ (k - 1)) a b : ℝ) : ℂ) := by
        simp only [Matrix.mul_apply, Finset.sum_mul, Complex.ofReal_sum, Complex.ofReal_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hrhs]
  have hI_pos : (∫ θ : AddCircle (2 * Real.pi),
      (fourier (k : ℤ) θ : ℂ) * (M₂.map Complex.ofRealHom *
        ((fourier 1 θ : ℂ) • schurUnitSeries Fᵀ (fourier 1 θ)) * (Hᵀ).map Complex.ofRealHom) i j
      ∂AddCircle.haarAddCircle) = 0 := by
    have hexp : ∀ θ : AddCircle (2 * Real.pi),
        (fourier (k : ℤ) θ : ℂ) * (M₂.map Complex.ofRealHom *
          ((fourier 1 θ : ℂ) • schurUnitSeries Fᵀ (fourier 1 θ)) *
          (Hᵀ).map Complex.ofRealHom) i j =
        ∑ a : n, ∑ b : n, ((M₂ i a * H j b : ℝ) : ℂ) *
          ((fourier ((k : ℤ) + 1) θ : ℂ) * schurUnitSeries Fᵀ (fourier 1 θ) a b) := fun θ ↦ by
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.transpose_apply,
        Complex.ofRealHom_eq_coe, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, Complex.ofReal_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      have hf : (fourier (k : ℤ) θ : ℂ) * (fourier 1 θ : ℂ) = fourier ((k : ℤ) + 1) θ := by
        rw [fourier_add]
      calc (fourier (k : ℤ) θ : ℂ) * ((M₂ i a : ℂ) * ((fourier 1 θ : ℂ) *
            schurUnitSeries Fᵀ (fourier 1 θ) a b) * (H j b : ℂ))
          = (M₂ i a : ℂ) * (H j b : ℂ) * (((fourier (k : ℤ) θ : ℂ) * (fourier 1 θ : ℂ)) *
              schurUnitSeries Fᵀ (fourier 1 θ) a b) := by ring
        _ = _ := by rw [hf]
    simp_rw [hexp]
    have hint_ab : ∀ a b : n, Integrable (fun θ : AddCircle (2 * Real.pi) ↦
        ((M₂ i a * H j b : ℝ) : ℂ) *
          ((fourier ((k : ℤ) + 1) θ : ℂ) * schurUnitSeries Fᵀ (fourier 1 θ) a b))
        AddCircle.haarAddCircle := fun a b ↦
      (continuous_const.mul ((fourier ((k : ℤ) + 1)).continuous.mul
        (hU_cont hF.transpose 1 a b))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint_ab a b]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [integral_finsetSum _ fun b _ ↦ hint_ab a b]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [integral_const_mul, integral_fourier_schurUnitSeries hF.transpose ((k : ℤ) + 1) 1]
    have hne : ∀ r : ℕ, (k : ℤ) + 1 + 1 * (r : ℤ) ≠ 0 := fun r ↦ by omega
    have hfn : (fun r : ℕ ↦ if (k : ℤ) + 1 + 1 * (r : ℤ) = 0
        then (((Fᵀ ^ r) a b : ℝ) : ℂ) else 0) = fun _ ↦ 0 :=
      funext fun r ↦ by split_ifs with h <;> [exact absurd h (hne r); rfl]
    rw [hfn, tsum_zero, mul_zero]
  rw [hI_const, hI_neg, hI_pos, add_zero]
  split_ifs <;> simp [M₁]

end ResolventAndSpectralDensity

/-! ### 2. Stationary Linear-Gaussian Innovation Outputs and Spectral Ergodicity -/

section LinearInnovationErgodicity

/-- State trajectory $\xi_{t+1} = F \xi_t + G \varepsilon_t$ initialized at $\xi_0$. -/
def linearInnovationState {n p Ω : Type*} [Fintype n] [Fintype p]
    (F : Matrix n n ℝ) (G : Matrix n p ℝ) (ξ₀ : Ω → n → ℝ) (ε : ℕ → Ω → p → ℝ) :
    ℕ → Ω → n → ℝ
  | 0 => ξ₀
  | t + 1 => fun ω ↦ F *ᵥ linearInnovationState F G ξ₀ ε t ω + G *ᵥ ε t ω

lemma linearInnovationState_zero {n p Ω : Type*} [Fintype n] [Fintype p]
    (F : Matrix n n ℝ) (G : Matrix n p ℝ) (ξ₀ : Ω → n → ℝ) (ε : ℕ → Ω → p → ℝ) :
    linearInnovationState F G ξ₀ ε 0 = ξ₀ := by
  conv_lhs => unfold linearInnovationState

lemma linearInnovationState_succ {n p Ω : Type*} [Fintype n] [Fintype p]
    (F : Matrix n n ℝ) (G : Matrix n p ℝ) (ξ₀ : Ω → n → ℝ) (ε : ℕ → Ω → p → ℝ) (t : ℕ) (ω : Ω) :
    linearInnovationState F G ξ₀ ε (t + 1) ω =
      F *ᵥ linearInnovationState F G ξ₀ ε t ω + G *ᵥ ε t ω := by
  conv_lhs => unfold linearInnovationState

/-- Output process $y_t = H \xi_t + J \varepsilon_t$ of `linearInnovationState`. -/
def linearInnovationOutput {n m p Ω : Type*} [Fintype n] [Fintype p]
    (F : Matrix n n ℝ) (G : Matrix n p ℝ) (H : Matrix m n ℝ) (J : Matrix m p ℝ)
    (ξ₀ : Ω → n → ℝ) (ε : ℕ → Ω → p → ℝ) (t : ℕ) (ω : Ω) : m → ℝ :=
  H *ᵥ linearInnovationState F G ξ₀ ε t ω + J *ᵥ ε t ω

lemma linearInnovationOutput_apply {n m p Ω : Type*} [Fintype n] [Fintype p]
    (F : Matrix n n ℝ) (G : Matrix n p ℝ) (H : Matrix m n ℝ) (J : Matrix m p ℝ)
    (ξ₀ : Ω → n → ℝ) (ε : ℕ → Ω → p → ℝ) (t : ℕ) (ω : Ω) :
    linearInnovationOutput F G H J ξ₀ ε t ω =
      H *ᵥ linearInnovationState F G ξ₀ ε t ω + J *ᵥ ε t ω := by
  unfold linearInnovationOutput; rfl

private lemma measurable_linearInnovationState {n p Ω : Type*} [MeasurableSpace Ω]
    [Fintype n] [Fintype p] (F : Matrix n n ℝ) (G : Matrix n p ℝ)
    {ξ₀ : Ω → n → ℝ} {ε : ℕ → Ω → p → ℝ} (hξ₀ : Measurable ξ₀) (hε : ∀ t, Measurable (ε t)) :
    ∀ t : ℕ, Measurable (linearInnovationState F G ξ₀ ε t)
  | 0 => hξ₀
  | t + 1 =>
    (((Matrix.mulVecLin F).toContinuousLinearMap.continuous.measurable.comp
      (measurable_linearInnovationState F G hξ₀ hε t)).add
      ((Matrix.mulVecLin G).toContinuousLinearMap.continuous.measurable.comp (hε t)))

private lemma measurable_linearInnovationOutput {n m p Ω : Type*} [MeasurableSpace Ω]
    [Fintype n] [Finite m] [Fintype p] (F : Matrix n n ℝ) (G : Matrix n p ℝ)
    (H : Matrix m n ℝ) (J : Matrix m p ℝ) {ξ₀ : Ω → n → ℝ} {ε : ℕ → Ω → p → ℝ}
    (hξ₀ : Measurable ξ₀) (hε : ∀ t, Measurable (ε t)) (t : ℕ) :
    Measurable (linearInnovationOutput F G H J ξ₀ ε t) := by
  cases nonempty_fintype m
  exact ((Matrix.mulVecLin H).toContinuousLinearMap.continuous.measurable.comp
    (measurable_linearInnovationState F G hξ₀ hε t)).add
    ((Matrix.mulVecLin J).toContinuousLinearMap.continuous.measurable.comp (hε t))

private noncomputable def statePrefixCLM {n p : Type*} [Fintype n] [Fintype p]
    (F : Matrix n n ℝ) (G : Matrix n p ℝ) (M : ℕ) :
    (t : ℕ) → t ≤ M → ((n → ℝ) × (Fin M → p → ℝ)) →L[ℝ] (n → ℝ)
  | 0, _ => ContinuousLinearMap.fst ℝ (n → ℝ) (Fin M → p → ℝ)
  | t + 1, ht =>
    (Matrix.mulVecLin F).toContinuousLinearMap.comp
        (statePrefixCLM F G M t (Nat.le_of_succ_le ht)) +
      (Matrix.mulVecLin G).toContinuousLinearMap.comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ p → ℝ) ⟨t, ht⟩).comp
          (ContinuousLinearMap.snd ℝ (n → ℝ) (Fin M → p → ℝ)))

private lemma statePrefixCLM_apply {n p Ω : Type*} [Fintype n] [Fintype p]
    (F : Matrix n n ℝ) (G : Matrix n p ℝ) (ξ₀ : Ω → n → ℝ) (ε : ℕ → Ω → p → ℝ) (M : ℕ)
    (t : ℕ) (ht : t ≤ M) (ω : Ω) :
    statePrefixCLM F G M t ht (ξ₀ ω, fun r : Fin M ↦ ε r.val ω) =
      linearInnovationState F G ξ₀ ε t ω := by
  induction t with
  | zero => rw [linearInnovationState_zero]; rfl
  | succ k ih =>
    rw [linearInnovationState_succ]
    simp [statePrefixCLM, ih (Nat.le_of_succ_le ht)]

private lemma isGaussianProcess_linearInnovationOutput {n m p Ω : Type*} [MeasurableSpace Ω]
    [Fintype n] [Finite m] [Fintype p] (F : Matrix n n ℝ) (G : Matrix n p ℝ)
    (H : Matrix m n ℝ) (J : Matrix m p ℝ) {ξ₀ : Ω → n → ℝ} {ε : ℕ → Ω → p → ℝ} {P : Measure Ω}
    (hξ₀_g : HasGaussianLaw ξ₀ P) (hε_g : ∀ t, HasGaussianLaw (ε t) P)
    (hξ_ind : ξ₀ ⟂ᵢ[P] fun ω t ↦ ε t ω) (hε_ind : iIndepFun ε P) :
    IsGaussianProcess (linearInnovationOutput F G H J ξ₀ ε) P := by
  cases nonempty_fintype m
  refine ⟨fun I ↦ ?_⟩
  let M : ℕ := I.sup id + 1
  have hEM_g : HasGaussianLaw (fun ω (r : Fin M) ↦ ε r.val ω) P :=
    iIndepFun.hasGaussianLaw (fun r ↦ hε_g r.val) (hε_ind.precomp Fin.val_injective)
  have hξ_EM_ind : ξ₀ ⟂ᵢ[P] (fun ω (r : Fin M) ↦ ε r.val ω) :=
    hξ_ind.comp measurable_id (Measurable.of_eval fun r : Fin M ↦ measurable_pi_apply r.val)
  have hpair_g : HasGaussianLaw (fun ω ↦ (ξ₀ ω, fun r : Fin M ↦ ε r.val ω)) P :=
    IndepFun.hasGaussianLaw hξ₀_g hEM_g hξ_EM_ind
  let L : ((n → ℝ) × (Fin M → p → ℝ)) →L[ℝ] (I → m → ℝ) :=
    ContinuousLinearMap.pi fun t : I ↦
      have ht : t.val < M := Nat.lt_succ_of_le (Finset.le_sup (f := id) t.prop)
      (Matrix.mulVecLin H).toContinuousLinearMap.comp (statePrefixCLM F G M t.val ht.le) +
        (Matrix.mulVecLin J).toContinuousLinearMap.comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ p → ℝ) ⟨t.val, ht⟩).comp
            (ContinuousLinearMap.snd ℝ (n → ℝ) (Fin M → p → ℝ)))
  convert hpair_g.map_fun L using 1
  ext ω t i; simp [L, statePrefixCLM_apply, linearInnovationOutput_apply]

private noncomputable def crossCovMat {Ω α β : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : Ω → α → ℝ) (B : Ω → β → ℝ) : Matrix α β ℝ :=
  Matrix.of fun i j ↦ cov[fun ω ↦ A ω i, fun ω ↦ B ω j; P]

private lemma crossCovMat_addL {Ω α β : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A₁ A₂ : Ω → α → ℝ} {B : Ω → β → ℝ}
    (h1 : ∀ i, MemLp (fun ω ↦ A₁ ω i) 2 P) (h2 : ∀ i, MemLp (fun ω ↦ A₂ ω i) 2 P)
    (hB : ∀ j, MemLp (fun ω ↦ B ω j) 2 P) :
    crossCovMat P (fun ω ↦ A₁ ω + A₂ ω) B = crossCovMat P A₁ B + crossCovMat P A₂ B :=
  Matrix.ext fun a b ↦ by
    rw [crossCovMat, Matrix.of_apply, Matrix.add_apply, crossCovMat, Matrix.of_apply, crossCovMat,
      Matrix.of_apply]
    exact covariance_add_left (h1 a) (h2 a) (hB b)

private lemma crossCovMat_addR {Ω α β : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A : Ω → α → ℝ} {B₁ B₂ : Ω → β → ℝ}
    (hA : ∀ i, MemLp (fun ω ↦ A ω i) 2 P) (h1 : ∀ j, MemLp (fun ω ↦ B₁ ω j) 2 P)
    (h2 : ∀ j, MemLp (fun ω ↦ B₂ ω j) 2 P) :
    crossCovMat P A (fun ω ↦ B₁ ω + B₂ ω) = crossCovMat P A B₁ + crossCovMat P A B₂ :=
  Matrix.ext fun a b ↦ by
    rw [crossCovMat, Matrix.of_apply, Matrix.add_apply, crossCovMat, Matrix.of_apply, crossCovMat,
      Matrix.of_apply]
    exact covariance_add_right (hA a) (h1 b) (h2 b)

private lemma crossCovMat_mulL {Ω α α' β : Type*} [MeasurableSpace Ω] [Fintype α] {P : Measure Ω}
    [IsFiniteMeasure P] (M : Matrix α' α ℝ) {A : Ω → α → ℝ} {B : Ω → β → ℝ}
    (hA : ∀ i, MemLp (fun ω ↦ A ω i) 2 P) (hB : ∀ j, MemLp (fun ω ↦ B ω j) 2 P) :
    crossCovMat P (fun ω ↦ M *ᵥ A ω) B = M * crossCovMat P A B :=
  Matrix.ext fun a b ↦ by
    simp only [crossCovMat, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    rw [covariance_fun_sum_left (fun r ↦ (hA r).const_mul (M a r)) (hB b)]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [covariance_const_mul_left]

private lemma crossCovMat_mulR {Ω α β β' : Type*} [MeasurableSpace Ω] [Fintype β] {P : Measure Ω}
    [IsFiniteMeasure P] (M : Matrix β' β ℝ) {A : Ω → α → ℝ} {B : Ω → β → ℝ}
    (hA : ∀ i, MemLp (fun ω ↦ A ω i) 2 P) (hB : ∀ j, MemLp (fun ω ↦ B ω j) 2 P) :
    crossCovMat P A (fun ω ↦ M *ᵥ B ω) = crossCovMat P A B * Mᵀ :=
  Matrix.ext fun a b ↦ by
    simp only [crossCovMat, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.transpose_apply]
    rw [covariance_fun_sum_right (fun r ↦ (hB r).const_mul (M b r)) (hA a)]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [covariance_const_mul_right]; ring

private lemma crossCovMat_zero {Ω α β : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : Ω → α → ℝ} {B : Ω → β → ℝ} (h : IsVecUncorrelated P A B) : crossCovMat P A B = 0 :=
  Matrix.ext fun a b ↦ h a b

private lemma moments_linearInnovationOutput {n m p Ω : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] [Finite m] [Fintype p]
    {F : Matrix n n ℝ} (hF : F.IsSchurStable) (G : Matrix n p ℝ) (H : Matrix m n ℝ)
    (J : Matrix m p ℝ) {Sε : Matrix p p ℝ} {ξ₀ : Ω → n → ℝ} {ε : ℕ → Ω → p → ℝ} {P : Measure Ω}
    (hξ₀_g : HasGaussianLaw ξ₀ P) (hε_g : ∀ t, HasGaussianLaw (ε t) P)
    (hξ_ind : ξ₀ ⟂ᵢ[P] fun ω t ↦ ε t ω) (hε_ind : iIndepFun ε P)
    (hξ₀_mean : vecMean P ξ₀ = 0)
    (hξ₀_cov : vecCov P ξ₀ = Matrix.steinSeries Fᵀ (G * Sε * Gᵀ))
    (hε_mean : ∀ t, vecMean P (ε t) = 0) (hε_cov : ∀ t, vecCov P (ε t) = Sε) :
    let y := linearInnovationOutput F G H J ξ₀ ε
    let Pξ := Matrix.steinSeries Fᵀ (G * Sε * Gᵀ)
    (∀ (t : ℕ) (i : m), MemLp (fun ω ↦ y t ω i) 2 P) ∧
      (∀ (t : ℕ) (i : m), ∫ ω, y t ω i ∂P = 0) ∧
      (∀ (s k : ℕ) (i j : m), cov[fun ω ↦ y (s + k) ω i, fun ω ↦ y s ω j; P] =
        if k = 0 then (H * Pξ * Hᵀ + J * Sε * Jᵀ) i j
        else (H * F ^ (k - 1) * (F * Pξ * Hᵀ + G * Sε * Jᵀ)) i j) := by
  intro y Pξ
  cases nonempty_fintype m
  have _ : IsProbabilityMeasure P := hξ₀_g.isProbabilityMeasure
  let ξ := linearInnovationState F G ξ₀ ε
  have hξ₀_lp : ∀ i : n, MemLp (fun ω ↦ ξ₀ ω i) 2 P := fun i ↦ (hξ₀_g.eval i).memLp_two
  have hε_lp : ∀ (t : ℕ) (i : p), MemLp (fun ω ↦ ε t ω i) 2 P :=
    fun t i ↦ ((hε_g t).eval i).memLp_two
  have hξ_lp : ∀ (t : ℕ) (i : n), MemLp (fun ω ↦ ξ t ω i) 2 P := fun t ↦ by
    induction t with
    | zero => exact hξ₀_lp
    | succ k ih => exact fun i ↦ (memLp_mulVec F ih i).add (memLp_mulVec G (hε_lp k) i)
  have hy_lp : ∀ (t : ℕ) (i : m), MemLp (fun ω ↦ y t ω i) 2 P := fun t i ↦
    (memLp_mulVec H (hξ_lp t) i).add (memLp_mulVec J (hε_lp t) i)
  have hξ_mean : ∀ t : ℕ, vecMean P (ξ t) = 0 := fun t ↦ by
    induction t with
    | zero => exact hξ₀_mean
    | succ k ih =>
      rw [show ξ (k + 1) = fun ω ↦ F *ᵥ ξ k ω + G *ᵥ ε k ω from rfl,
        vecMean_add (fun i ↦ (memLp_mulVec F (hξ_lp k) i).integrable one_le_two)
          (fun i ↦ (memLp_mulVec G (hε_lp k) i).integrable one_le_two),
        vecMean_mulVec F fun i ↦ (hξ_lp k i).integrable one_le_two,
        vecMean_mulVec G fun i ↦ (hε_lp k i).integrable one_le_two,
        ih, hε_mean k, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
  have hy_mean : ∀ (t : ℕ) (i : m), ∫ ω, y t ω i ∂P = 0 := fun t i ↦ by
    have hm : vecMean P (y t) = 0 := by
      rw [show y t = fun ω ↦ H *ᵥ ξ t ω + J *ᵥ ε t ω from rfl,
        vecMean_add (fun a ↦ (memLp_mulVec H (hξ_lp t) a).integrable one_le_two)
          (fun a ↦ (memLp_mulVec J (hε_lp t) a).integrable one_le_two),
        vecMean_mulVec H fun a ↦ (hξ_lp t a).integrable one_le_two,
        vecMean_mulVec J fun a ↦ (hε_lp t a).integrable one_le_two,
        hξ_mean t, hε_mean t, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
    exact congrFun hm i
  have hξε_uncorr : ∀ {t r : ℕ}, t ≤ r → IsVecUncorrelated P (ξ t) (ε r) := by
    intro t
    induction t with
    | zero =>
      intro r _
      exact (hξ_ind.comp measurable_id (measurable_pi_apply r)).isVecUncorrelated hξ₀_lp (hε_lp r)
    | succ k ih =>
      intro r hkr
      exact isVecUncorrelated_add_left (memLp_mulVec F (hξ_lp k)) (memLp_mulVec G (hε_lp k))
        (hε_lp r) (isVecUncorrelated_mulVec_left (hξ_lp k) (hε_lp r) (ih (Nat.le_of_succ_le hkr)) F)
        (isVecUncorrelated_mulVec_left (hε_lp k) (hε_lp r)
          ((hε_ind.indepFun (Nat.ne_of_lt hkr)).isVecUncorrelated (hε_lp k) (hε_lp r)) G)
  have hyε_uncorr : ∀ {s r : ℕ}, s < r → IsVecUncorrelated P (y s) (ε r) := fun {s r} hsr ↦
    isVecUncorrelated_add_left (memLp_mulVec H (hξ_lp s)) (memLp_mulVec J (hε_lp s)) (hε_lp r)
      (isVecUncorrelated_mulVec_left (hξ_lp s) (hε_lp r) (hξε_uncorr hsr.le) H)
      (isVecUncorrelated_mulVec_left (hε_lp s) (hε_lp r)
        ((hε_ind.indepFun hsr.ne).isVecUncorrelated (hε_lp s) (hε_lp r)) J)
  have hstein : Pξ - F * Pξ * Fᵀ = G * Sε * Gᵀ := by
    simpa [Matrix.steinLinearMap_apply] using hF.transpose.steinLinearMap_steinSeries (G * Sε * Gᵀ)
  have hξ_cov : ∀ t : ℕ, vecCov P (ξ t) = Pξ := fun t ↦ by
    induction t with
    | zero => exact hξ₀_cov
    | succ k ih =>
      rw [show ξ (k + 1) = fun ω ↦ F *ᵥ ξ k ω + G *ᵥ ε k ω from rfl,
        vecCov_add_of_isVecUncorrelated (memLp_mulVec F (hξ_lp k)) (memLp_mulVec G (hε_lp k))
          (isVecUncorrelated_mulVec_right (memLp_mulVec F (hξ_lp k)) (hε_lp k)
            (isVecUncorrelated_mulVec_left (hξ_lp k) (hε_lp k) (hξε_uncorr le_rfl) F) G),
        vecCov_mulVec F (hξ_lp k), vecCov_mulVec G (hε_lp k), ih, hε_cov k, ← hstein]
      abel
  have hξy : ∀ s : ℕ, crossCovMat P (ξ s) (y s) = Pξ * Hᵀ := fun s ↦ by
    rw [show y s = fun ω ↦ H *ᵥ ξ s ω + J *ᵥ ε s ω from rfl,
      crossCovMat_addR (hξ_lp s) (memLp_mulVec H (hξ_lp s)) (memLp_mulVec J (hε_lp s)),
      crossCovMat_mulR H (hξ_lp s) (hξ_lp s), crossCovMat_mulR J (hξ_lp s) (hε_lp s),
      crossCovMat_zero (hξε_uncorr le_rfl), Matrix.zero_mul, add_zero]
    exact congrArg (· * Hᵀ) (hξ_cov s)
  have hεy : ∀ s : ℕ, crossCovMat P (ε s) (y s) = Sε * Jᵀ := fun s ↦ by
    rw [show y s = fun ω ↦ H *ᵥ ξ s ω + J *ᵥ ε s ω from rfl,
      crossCovMat_addR (hε_lp s) (memLp_mulVec H (hξ_lp s)) (memLp_mulVec J (hε_lp s)),
      crossCovMat_mulR H (hε_lp s) (hξ_lp s), crossCovMat_mulR J (hε_lp s) (hε_lp s),
      crossCovMat_zero (hξε_uncorr le_rfl).symm, Matrix.zero_mul, zero_add]
    exact congrArg (· * Jᵀ) (hε_cov s)
  have hlag_state : ∀ (s d : ℕ),
      crossCovMat P (ξ (s + 1 + d)) (y s) = F ^ d * (F * Pξ * Hᵀ + G * Sε * Jᵀ) := fun s d ↦ by
    induction d with
    | zero =>
      rw [Nat.add_zero, pow_zero, Matrix.one_mul,
        show ξ (s + 1) = fun ω ↦ F *ᵥ ξ s ω + G *ᵥ ε s ω from rfl,
        crossCovMat_addL (memLp_mulVec F (hξ_lp s)) (memLp_mulVec G (hε_lp s)) (hy_lp s),
        crossCovMat_mulL F (hξ_lp s) (hy_lp s), crossCovMat_mulL G (hε_lp s) (hy_lp s),
        hξy s, hεy s]
      simp only [Matrix.mul_assoc]
    | succ d ih =>
      rw [show s + 1 + (d + 1) = (s + 1 + d) + 1 by omega,
        show ξ ((s + 1 + d) + 1) = fun ω ↦ F *ᵥ ξ (s + 1 + d) ω + G *ᵥ ε (s + 1 + d) ω from rfl,
        crossCovMat_addL (memLp_mulVec F (hξ_lp _)) (memLp_mulVec G (hε_lp _)) (hy_lp s),
        crossCovMat_mulL F (hξ_lp _) (hy_lp s), crossCovMat_mulL G (hε_lp _) (hy_lp s),
        crossCovMat_zero (hyε_uncorr (by omega)).symm, Matrix.mul_zero, add_zero, ih, pow_succ',
        ← Matrix.mul_assoc F (F ^ d)]
  refine ⟨hy_lp, hy_mean, fun s k i j ↦ ?_⟩
  rcases k with _ | d
  · simp only [Nat.add_zero, ↓reduceIte]
    have hyy : crossCovMat P (y s) (y s) = H * Pξ * Hᵀ + J * Sε * Jᵀ := by
      conv_lhs => arg 2; rw [show y s = fun ω ↦ H *ᵥ ξ s ω + J *ᵥ ε s ω from rfl]
      rw [crossCovMat_addL (memLp_mulVec H (hξ_lp s)) (memLp_mulVec J (hε_lp s)) (hy_lp s),
        crossCovMat_mulL H (hξ_lp s) (hy_lp s), crossCovMat_mulL J (hε_lp s) (hy_lp s),
        hξy s, hεy s]
      simp only [Matrix.mul_assoc]
    exact congrFun (congrFun hyy i) j
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hyy : crossCovMat P (y (s + (d + 1))) (y s) =
        H * F ^ d * (F * Pξ * Hᵀ + G * Sε * Jᵀ) := by
      rw [show s + (d + 1) = s + 1 + d by omega,
        show y (s + 1 + d) = fun ω ↦ H *ᵥ ξ (s + 1 + d) ω + J *ᵥ ε (s + 1 + d) ω from rfl,
        crossCovMat_addL (memLp_mulVec H (hξ_lp _)) (memLp_mulVec J (hε_lp _)) (hy_lp s),
        crossCovMat_mulL H (hξ_lp _) (hy_lp s), crossCovMat_mulL J (hε_lp _) (hy_lp s),
        hlag_state s d, crossCovMat_zero (hyε_uncorr (by omega)).symm, Matrix.mul_zero, add_zero,
        ← Matrix.mul_assoc H (F ^ d)]
    exact congrFun (congrFun hyy i) j

/-- **Stationary Gaussianity of `linearInnovationOutput`.** When `F` is Schur stable, `ξ₀` is
initialized at zero mean and Stein stationary covariance `Matrix.steinSeries Fᵀ (G * Sε * Gᵀ)`,
and `ε` is i.i.d. zero-mean Gaussian with covariance `Sε` independent of `ξ₀`, the output process
`linearInnovationOutput F G H J ξ₀ ε` is a strictly stationary Gaussian process. -/
theorem isStationaryGaussianProcess_linearInnovationOutput {n m p Ω : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] [Finite m] [Fintype p]
    {F : Matrix n n ℝ} (hF : F.IsSchurStable) (G : Matrix n p ℝ) (H : Matrix m n ℝ)
    (J : Matrix m p ℝ) {Sε : Matrix p p ℝ} {ξ₀ : Ω → n → ℝ} {ε : ℕ → Ω → p → ℝ} {P : Measure Ω}
    (hξ₀_meas : Measurable ξ₀) (hε_meas : ∀ t, Measurable (ε t))
    (hξ₀_g : HasGaussianLaw ξ₀ P) (hε_g : ∀ t, HasGaussianLaw (ε t) P)
    (hξ_ind : ξ₀ ⟂ᵢ[P] fun ω t ↦ ε t ω) (hε_ind : iIndepFun ε P)
    (hξ₀_mean : vecMean P ξ₀ = 0)
    (hξ₀_cov : vecCov P ξ₀ = Matrix.steinSeries Fᵀ (G * Sε * Gᵀ))
    (hε_mean : ∀ t, vecMean P (ε t) = 0) (hε_cov : ∀ t, vecCov P (ε t) = Sε) :
    IsStationaryGaussianProcess (linearInnovationOutput F G H J ξ₀ ε) P := by
  obtain ⟨_, hy_mean, hy_cov⟩ :=
    moments_linearInnovationOutput hF G H J hξ₀_g hε_g hξ_ind hε_ind hξ₀_mean hξ₀_cov hε_mean hε_cov
  exact isStationaryGaussianProcess_of_cov_shift_invariant
    (isGaussianProcess_linearInnovationOutput F G H J hξ₀_g hε_g hξ_ind hε_ind)
    (measurable_linearInnovationOutput F G H J hξ₀_meas hε_meas)
    (fun t i ↦ by rw [hy_mean t i, hy_mean 0 i])
    (fun s k i j ↦ by rw [hy_cov s k i j, ← zero_add k, hy_cov 0 k i j]; simp)

/-- **Spectral measure representation of `linearInnovationOutput`.** Under `F.IsSchurStable` and
`Sε.PosSemidef`, `spectralMeasureOfDensity (linearInnovationSpectralDensity F G H J Sε)` is a valid
`HasSpectralMeasureFamily` for `linearInnovationOutput F G H J ξ₀ ε`. -/
theorem hasSpectralMeasureFamily_linearInnovationOutput {n m p Ω : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    {F : Matrix n n ℝ} (hF : F.IsSchurStable) (G : Matrix n p ℝ) (H : Matrix m n ℝ)
    (J : Matrix m p ℝ) {Sε : Matrix p p ℝ} (hSε : Sε.PosSemidef)
    {ξ₀ : Ω → n → ℝ} {ε : ℕ → Ω → p → ℝ} {P : Measure Ω}
    (hξ₀_g : HasGaussianLaw ξ₀ P) (hε_g : ∀ t, HasGaussianLaw (ε t) P)
    (hξ_ind : ξ₀ ⟂ᵢ[P] fun ω t ↦ ε t ω) (hε_ind : iIndepFun ε P)
    (hξ₀_mean : vecMean P ξ₀ = 0)
    (hξ₀_cov : vecCov P ξ₀ = Matrix.steinSeries Fᵀ (G * Sε * Gᵀ))
    (hε_mean : ∀ t, vecMean P (ε t) = 0) (hε_cov : ∀ t, vecCov P (ε t) = Sε) :
    HasSpectralMeasureFamily (linearInnovationOutput F G H J ξ₀ ε) P
      (spectralMeasureOfDensity (linearInnovationSpectralDensity F G H J Sε)) := by
  have _ : IsProbabilityMeasure P := hξ₀_g.isProbabilityMeasure
  obtain ⟨hy_lp, _, hy_cov⟩ :=
    moments_linearInnovationOutput hF G H J hξ₀_g hε_g hξ_ind hε_ind hξ₀_mean hξ₀_cov hε_mean hε_cov
  have hcont := continuous_linearInnovationSpectralDensity hF G H J Sε
  have hΦ_int : ∀ i j : m, Integrable (fun θ ↦ linearInnovationSpectralDensity F G H J Sε θ i j)
      AddCircle.haarAddCircle := fun i j ↦
    ((hcont.matrix_elem i j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine hasSpectralMeasureFamily_spectralMeasureOfDensity hy_lp hΦ_int
    (posSemidef_linearInnovationSpectralDensity F G H J hSε) fun k i j ↦ ?_
  have hint_k : Integrable (fun θ : AddCircle (2 * Real.pi) ↦
      (fourier (k : ℤ) θ : ℂ) * linearInnovationSpectralDensity F G H J Sε θ i j)
      AddCircle.haarAddCircle :=
    (hΦ_int i j).bdd_mul (fourier (k : ℤ)).continuous.aestronglyMeasurable
      (Eventually.of_forall fun θ ↦ norm_fourier_le_one (k : ℤ) θ)
  have hre := (Complex.reCLM.integral_comp_comm hint_k).symm
  rw [integral_fourier_linearInnovationSpectralDensity hF G H J Sε k i j] at hre
  have hcov0 := hy_cov 0 k i j
  rw [zero_add] at hcov0
  rw [hcov0]
  refine ( ?_ : (if k = 0 then _ else _) = ((if k = 0 then _ else _ : ℂ)).re).trans hre
  split_ifs <;> simp

/-- **Weak mixing of `linearInnovationOutput`.** Under the hypotheses of
`isStationaryGaussianProcess_linearInnovationOutput` and `Sε.PosSemidef`, the one-sided shift on
`pathLaw P (linearInnovationOutput F G H J ξ₀ ε)` is weakly mixing. -/
theorem isWeaklyMixing_shift_linearInnovationOutput {n m p Ω : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] [Finite m] [Fintype p]
    {F : Matrix n n ℝ} (hF : F.IsSchurStable) (G : Matrix n p ℝ) (H : Matrix m n ℝ)
    (J : Matrix m p ℝ) {Sε : Matrix p p ℝ} (hSε : Sε.PosSemidef)
    {ξ₀ : Ω → n → ℝ} {ε : ℕ → Ω → p → ℝ} {P : Measure Ω}
    (hξ₀_meas : Measurable ξ₀) (hε_meas : ∀ t, Measurable (ε t))
    (hξ₀_g : HasGaussianLaw ξ₀ P) (hε_g : ∀ t, HasGaussianLaw (ε t) P)
    (hξ_ind : ξ₀ ⟂ᵢ[P] fun ω t ↦ ε t ω) (hε_ind : iIndepFun ε P)
    (hξ₀_mean : vecMean P ξ₀ = 0)
    (hξ₀_cov : vecCov P ξ₀ = Matrix.steinSeries Fᵀ (G * Sε * Gᵀ))
    (hε_mean : ∀ t, vecMean P (ε t) = 0) (hε_cov : ∀ t, vecCov P (ε t) = Sε) :
    MeasureTheory.IsWeaklyMixing (TauCeti.Probability.shift (m → ℝ))
      (TauCeti.Probability.pathLaw P (linearInnovationOutput F G H J ξ₀ ε)) := by
  cases nonempty_fintype m
  exact (isStationaryGaussianProcess_linearInnovationOutput hF G H J hξ₀_meas hε_meas hξ₀_g hε_g
    hξ_ind hε_ind hξ₀_mean hξ₀_cov hε_mean hε_cov).isWeaklyMixing_shift_of_forall_nullSingletonClass
    (hasSpectralMeasureFamily_linearInnovationOutput hF G H J hSε hξ₀_g hε_g hξ_ind hε_ind
      hξ₀_mean hξ₀_cov hε_mean hε_cov)
    (nullSingletonClass_spectralMeasureOfDensity (linearInnovationSpectralDensity F G H J Sε))

/-- **Spectral ergodicity of `linearInnovationOutput`.** Under the hypotheses of
`isStationaryGaussianProcess_linearInnovationOutput` and `Sε.PosSemidef`,
`linearInnovationOutput F G H J ξ₀ ε` is strictly stationary and ergodic. -/
theorem isErgodicProcess_linearInnovationOutput {n m p Ω : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] [Finite m] [Fintype p]
    {F : Matrix n n ℝ} (hF : F.IsSchurStable) (G : Matrix n p ℝ) (H : Matrix m n ℝ)
    (J : Matrix m p ℝ) {Sε : Matrix p p ℝ} (hSε : Sε.PosSemidef)
    {ξ₀ : Ω → n → ℝ} {ε : ℕ → Ω → p → ℝ} {P : Measure Ω}
    (hξ₀_meas : Measurable ξ₀) (hε_meas : ∀ t, Measurable (ε t))
    (hξ₀_g : HasGaussianLaw ξ₀ P) (hε_g : ∀ t, HasGaussianLaw (ε t) P)
    (hξ_ind : ξ₀ ⟂ᵢ[P] fun ω t ↦ ε t ω) (hε_ind : iIndepFun ε P)
    (hξ₀_mean : vecMean P ξ₀ = 0)
    (hξ₀_cov : vecCov P ξ₀ = Matrix.steinSeries Fᵀ (G * Sε * Gᵀ))
    (hε_mean : ∀ t, vecMean P (ε t) = 0) (hε_cov : ∀ t, vecCov P (ε t) = Sε) :
    IsErgodicProcess (linearInnovationOutput F G H J ξ₀ ε) P := by
  cases nonempty_fintype m
  exact (isStationaryGaussianProcess_linearInnovationOutput hF G H J hξ₀_meas hε_meas hξ₀_g hε_g
    hξ_ind hε_ind hξ₀_mean hξ₀_cov hε_mean hε_cov).isErgodicProcess_of_forall_nullSingletonClass
    (hasSpectralMeasureFamily_linearInnovationOutput hF G H J hSε hξ₀_g hε_g hξ_ind hε_ind
      hξ₀_mean hξ₀_cov hε_mean hε_cov)
    (nullSingletonClass_spectralMeasureOfDensity (linearInnovationSpectralDensity F G H J Sε))

/-- **Concrete realizability of stationary linear-Gaussian innovations.** For any Schur-stable
`F : Matrix n n ℝ`, `G : Matrix n p ℝ`, and positive-semidefinite `Sε : Matrix p p ℝ`, there exists
a probability space `(Ω, P)` supporting measurable Gaussian `ξ₀` and `ε` satisfying all hypotheses
of `isStationaryGaussianProcess_linearInnovationOutput`. -/
theorem exists_stationaryLinearInnovationRealization.{u} {n p : Type u} [Fintype n] [DecidableEq n]
    [Fintype p] {F : Matrix n n ℝ} (hF : F.IsSchurStable) (G : Matrix n p ℝ)
    {Sε : Matrix p p ℝ} (hSε : Sε.PosSemidef) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ₀ : Ω → n → ℝ) (ε : ℕ → Ω → p → ℝ),
      Measurable ξ₀ ∧ (∀ t, Measurable (ε t)) ∧
      HasGaussianLaw ξ₀ P ∧ (∀ t, HasGaussianLaw (ε t) P) ∧
      (ξ₀ ⟂ᵢ[P] fun ω t ↦ ε t ω) ∧ iIndepFun ε P ∧
      vecMean P ξ₀ = 0 ∧ vecCov P ξ₀ = Matrix.steinSeries Fᵀ (G * Sε * Gᵀ) ∧
      (∀ t, vecMean P (ε t) = 0) ∧ (∀ t, vecCov P (ε t) = Sε) := by
  classical
  let Pξ := Matrix.steinSeries Fᵀ (G * Sε * Gᵀ)
  have hPξ : Pξ.PosSemidef :=
    hF.transpose.posSemidef_steinSeries (hSε.mul_mul_conjTranspose_same G)
  let XSpace : Unit ⊕ ℕ → Type u
    | Sum.inl _ => EuclideanSpace ℝ n
    | Sum.inr _ => EuclideanSpace ℝ p
  let _ : ∀ idx : Unit ⊕ ℕ, MeasurableSpace (XSpace idx)
    | Sum.inl _ => inferInstance
    | Sum.inr _ => inferInstance
  let μFam : (idx : Unit ⊕ ℕ) → Measure (XSpace idx)
    | Sum.inl () => multivariateGaussian 0 Pξ
    | Sum.inr _ => multivariateGaussian 0 Sε
  have _ : ∀ idx, IsProbabilityMeasure (μFam idx) := by
    rintro (⟨⟨⟩⟩ | _) <;> dsimp [μFam] <;> infer_instance
  obtain ⟨Ω, mΩ, P, X, hX_meas, hX_law, hX_ind, hP⟩ := exists_hasLaw_indepFun XSpace μFam
  let ξ₀ : Ω → n → ℝ := fun ω ↦ (X (Sum.inl ()) ω).ofLp
  let ε : ℕ → Ω → p → ℝ := fun t ω ↦ (X (Sum.inr t) ω).ofLp
  have hξ₀_meas : Measurable ξ₀ :=
    (PiLp.continuous_ofLp 2 (fun _ : n ↦ ℝ)).measurable.comp (hX_meas (Sum.inl ()))
  have hε_meas : ∀ t, Measurable (ε t) := fun t ↦
    (PiLp.continuous_ofLp 2 (fun _ : p ↦ ℝ)).measurable.comp (hX_meas (Sum.inr t))
  have hξ₀_g : HasGaussianLaw ξ₀ P :=
    (hX_law (Sum.inl ())).hasGaussianLaw.map_fun
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : n ↦ ℝ)).toContinuousLinearMap
  have hε_g : ∀ t, HasGaussianLaw (ε t) P := fun t ↦
    (hX_law (Sum.inr t)).hasGaussianLaw.map_fun
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : p ↦ ℝ)).toContinuousLinearMap
  have hε_ind : iIndepFun ε P :=
    (hX_ind.precomp Sum.inr_injective).comp (fun _ ↦ WithLp.ofLp)
      (fun _ ↦ (PiLp.continuous_ofLp 2 _).measurable)
  have hξ_ind : ξ₀ ⟂ᵢ[P] (fun ω t ↦ ε t ω) := by
    let S₁ : Set (Unit ⊕ ℕ) := {Sum.inl ()}
    let S₂ : Set (Unit ⊕ ℕ) := Set.range Sum.inr
    have hdisj : Disjoint S₁ S₂ := by simp [S₁, S₂]
    have hset := hX_ind.indepFun_set S₁ S₂ hdisj hX_meas
    exact hset.comp
      ((PiLp.continuous_ofLp 2 (fun _ : n ↦ ℝ)).measurable.comp
        (measurable_pi_apply (⟨Sum.inl (), rfl⟩ : S₁)))
      (measurable_pi_iff.mpr fun t ↦ (PiLp.continuous_ofLp 2 (fun _ : p ↦ ℝ)).measurable.comp
        (measurable_pi_apply (⟨Sum.inr t, Set.mem_range_self t⟩ : S₂)))
  have hmom : ∀ {d : Type u} [Fintype d] [DecidableEq d] {Z : Ω → d → ℝ} {S : Matrix d d ℝ}
      (hS : S.PosSemidef)
      (hL : HasLaw (fun ω ↦ WithLp.toLp 2 (Z ω)) (multivariateGaussian 0 S) P),
      vecMean P Z = 0 ∧ vecCov P Z = S := fun {d _ _ Z S} hS hL ↦ by
    have hZi : ∀ i : d, HasLaw (fun ω ↦ Z ω i) (gaussianReal 0 (S i i).toNNReal) P := fun i ↦
      (measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ d)) hS
        (i := i)).hasLaw.comp hL
    refine ⟨funext fun i ↦ by
      rw [vecMean_apply, (hZi i).integral_eq, integral_id_gaussianReal, Pi.zero_apply], ?_⟩
    refine Matrix.ext fun i j ↦ ?_
    rw [vecCov_apply]
    simpa [Function.comp_def, hL.map_eq, covariance_eval_multivariateGaussian hS] using
      (covariance_map (μ := P) (X := fun z : EuclideanSpace ℝ d ↦ z i)
        (Y := fun z : EuclideanSpace ℝ d ↦ z j) (Z := fun ω ↦ WithLp.toLp 2 (Z ω))
        (by fun_prop) (by fun_prop) hL.aemeasurable).symm
  have hm0 := hmom hPξ (by simpa [ξ₀, μFam] using hX_law (Sum.inl ()))
  have hmε := fun t ↦ hmom hSε (by simpa [ε, μFam] using hX_law (Sum.inr t))
  exact ⟨Ω, mΩ, P, hP, ξ₀, ε, hξ₀_meas, hε_meas, hξ₀_g, hε_g, hξ_ind, hε_ind,
    hm0.1, hm0.2, fun t ↦ (hmε t).1, fun t ↦ (hmε t).2⟩

end LinearInnovationErgodicity

end ProbabilityTheory
