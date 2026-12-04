module

public import PaperLib.Analysis.Fourier.EndpointCorrection.BernoulliBasis
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Eckhoff Asymptotic Jump Estimation and Vandermonde Nonsingularity

Develops Eckhoff's high-frequency Fourier jump-estimation and endpoint-correction method on
`[0, T]` (`T > 0`): the combined Bernoulli Fourier kernel `μ_{k,n} = α_{k,n} + β_{k,n}` and its
nonvanishing factored structure, the combined asymptotic expansion of `a_n(f) + b_n(f)`, the
`q × q` Eckhoff recovery matrix `B^{(N)}` and its diagonal–Vandermonde–diagonal factorization,
closed-form determinant and exact nonsingularity for distinct positive harmonic indices,
coefficient-level jump estimation and trajectory reconstruction, term-by-term differentiation,
linearity in the `(2N + 1)` Fourier coefficients without extra optimization variables, exact
recovery of Bernoulli polynomial combinations, perturbation bounds, and a concrete `2 × 2`
witness.

## Main declarations

* `FourierSeries.eckhoffSign`, `FourierSeries.eckhoffMu`, `FourierSeries.eckhoffMu_eq_factor`,
  `FourierSeries.eckhoffMu_ne_zero`, `FourierSeries.abs_realFourierCosCoeff_add_sinCoeff_sub_le`,
  `FourierSeries.isBigO_realFourierCosCoeff_add_sinCoeff_sub`: combined Bernoulli Fourier kernel
  and combined asymptotic expansion.
* `FourierSeries.eckhoffColScale`, `FourierSeries.eckhoffMatrix`,
  `FourierSeries.eckhoffMatrix_eq_diagonal_mul_vandermonde_mul_diagonal`,
  `FourierSeries.det_eckhoffMatrix`, `FourierSeries.det_eckhoffMatrix_ne_zero`,
  `FourierSeries.isUnit_det_eckhoffMatrix`, `FourierSeries.eckhoffMatrix_mul_inv`,
  `FourierSeries.inv_mul_eckhoffMatrix`: Eckhoff recovery matrix, Vandermonde factorization,
  determinant formula, and nonsingularity.
* `FourierSeries.eckhoffTailVec`, `FourierSeries.eckhoffJumpEstimate`,
  `FourierSeries.eckhoffMatrix_mulVec_jumpEstimate`, `FourierSeries.eckhoffJumpEstimate_unique`,
  `FourierSeries.bernoulliBasisVec`, `FourierSeries.eckhoffCorrectionPoly`,
  `FourierSeries.eckhoffCorrectionPoly_eq_dotProduct`, `FourierSeries.eckhoffCorrectedCos`,
  `FourierSeries.eckhoffCorrectedSin`, `FourierSeries.eckhoffCorrectedPartialSum`,
  `FourierSeries.eckhoffReconstruction`, `FourierSeries.eckhoffJumpEstimateOfFun`,
  `FourierSeries.eckhoffReconstructionOfFun`, `FourierSeries.hasDerivAt_eckhoffReconstruction`,
  `FourierSeries.deriv_eckhoffReconstruction`: Eckhoff jump estimation, corrected Fourier
  coefficients, trajectory reconstruction, and analytical differentiation.
* `FourierSeries.eckhoffJumpEstimateLinearMap`, `FourierSeries.eckhoffReconstructionLinearMap`,
  `FourierSeries.eckhoffJumpEstimate_exact_of_bernoulliSum`,
  `FourierSeries.eckhoffReconstruction_exact_of_bernoulliSum`,
  `FourierSeries.eckhoffJumpEstimate_sub_eq`, `FourierSeries.norm_eckhoffJumpEstimate_sub_le`,
  `FourierSeries.norm_eckhoffJumpEstimateOfFun_sub_endpointJump_le`,
  `FourierSeries.det_eckhoffMatrix_two_pi_one_two`, `FourierSeries.eckhoff_witness_two_pi_one_two`:
  linearity on the `(2N + 1)`-dimensional coefficient space, exact Bernoulli recovery,
  perturbation error bounds, and concrete `2 × 2` witness.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Asymptotics Real Topology

namespace FourierSeries

/-! ### 1. Combined Bernoulli Fourier Kernel and Asymptotic Expansion -/

/-- Parity-alternating sign factor `σ_k ∈ {-1, 1}` in the combined Bernoulli Fourier kernel
`μ_{k,n} = α_{k,n} + β_{k,n}`: `(-1)^{k/2 + 1}` for even `k` and `(-1)^{(k-1)/2}` for odd `k`. -/
def eckhoffSign (k : ℕ) : ℝ :=
  if Even k then (-1 : ℝ) ^ (k / 2 + 1) else (-1 : ℝ) ^ ((k - 1) / 2)

lemma eckhoffSign_def (k : ℕ) :
    eckhoffSign k = if Even k then (-1 : ℝ) ^ (k / 2 + 1) else (-1 : ℝ) ^ ((k - 1) / 2) := rfl

lemma eckhoffSign_of_even {k : ℕ} (hk : Even k) :
    eckhoffSign k = (-1 : ℝ) ^ (k / 2 + 1) := by simp [eckhoffSign, hk]

lemma eckhoffSign_of_odd {k : ℕ} (hk : Odd k) :
    eckhoffSign k = (-1 : ℝ) ^ ((k - 1) / 2) := by
  simp [eckhoffSign, Nat.not_even_iff_odd.mpr hk]

@[simp] lemma eckhoffSign_zero : eckhoffSign 0 = -1 := by norm_num [eckhoffSign]

@[simp] lemma eckhoffSign_one : eckhoffSign 1 = 1 := by
  rw [eckhoffSign_of_odd (by decide : Odd 1)]; norm_num

@[simp] theorem eckhoffSign_sq (k : ℕ) : eckhoffSign k ^ 2 = 1 := by
  rw [eckhoffSign_def]
  split_ifs <;> [rw [← pow_mul, mul_comm _ 2, pow_mul]; rw [← pow_mul, mul_comm _ 2, pow_mul]] <;>
    simp

@[simp] theorem abs_eckhoffSign (k : ℕ) : |eckhoffSign k| = 1 := by
  rw [eckhoffSign_def]; split_ifs <;> simp

/-- The parity sign `eckhoffSign k` is nonzero for every `k : ℕ`. -/
theorem eckhoffSign_ne_zero (k : ℕ) : eckhoffSign k ≠ 0 := by
  intro h; have := eckhoffSign_sq k; simp [h] at this

/-- Combined Bernoulli Fourier kernel `μ_{k,n} = α_{k,n} + β_{k,n}` on `[0, T]`. -/
def eckhoffMu (T : ℝ) (k n : ℕ) : ℝ :=
  bernoulliCosCoeff T k n + bernoulliSinCoeff T k n

lemma eckhoffMu_def (T : ℝ) (k n : ℕ) :
    eckhoffMu T k n = bernoulliCosCoeff T k n + bernoulliSinCoeff T k n := rfl

lemma eckhoffMu_of_even (T : ℝ) {k : ℕ} (hk : Even k) (n : ℕ) :
    eckhoffMu T k n = bernoulliSinCoeff T k n := by
  rw [eckhoffMu_def, bernoulliCosCoeff_of_even T hk, zero_add]

lemma eckhoffMu_of_odd (T : ℝ) {k : ℕ} (hk : Odd k) (n : ℕ) :
    eckhoffMu T k n = bernoulliCosCoeff T k n := by
  rw [eckhoffMu_def, bernoulliSinCoeff_of_odd T hk, add_zero]

@[simp] lemma eckhoffMu_zero_right (T : ℝ) (k : ℕ) : eckhoffMu T k 0 = 0 := by
  rcases Nat.even_or_odd k with hk | hk
  · rw [eckhoffMu_of_even T hk, bernoulliSinCoeff_of_even T hk]; simp
  · rw [eckhoffMu_of_odd T hk, bernoulliCosCoeff_of_odd T hk]; simp

/-- Exact factored form of `μ_{k,n}` separating the sign `σ_k`, scale `T^k / (2^k π^{k+1})`, and
reciprocal harmonic power `(1 / n)^{k+1}`. -/
theorem eckhoffMu_eq_factor (T : ℝ) (k n : ℕ) :
    eckhoffMu T k n =
      eckhoffSign k * (T ^ k / (2 ^ k * Real.pi ^ (k + 1))) * (1 / (n : ℝ)) ^ (k + 1) := by
  rcases Nat.even_or_odd k with hk | hk
  · rw [eckhoffMu_of_even T hk, bernoulliSinCoeff_of_even T hk, eckhoffSign_of_even hk, one_div,
      inv_pow]
    ring
  · rw [eckhoffMu_of_odd T hk, bernoulliCosCoeff_of_odd T hk, eckhoffSign_of_odd hk, one_div,
      inv_pow]
    ring

/-- The combined Bernoulli Fourier kernel `μ_{k,n}` is nonzero for every `k : ℕ` whenever `T ≠ 0`
and `n ≠ 0`. -/
theorem eckhoffMu_ne_zero {T : ℝ} (hT : T ≠ 0) (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    eckhoffMu T k n ≠ 0 := by
  rw [eckhoffMu_eq_factor]
  refine mul_ne_zero (mul_ne_zero (eckhoffSign_ne_zero k) ?_) ?_
  · exact div_ne_zero (pow_ne_zero k hT)
      (mul_ne_zero (pow_ne_zero k two_ne_zero) (pow_ne_zero (k + 1) Real.pi_ne_zero))
  · exact pow_ne_zero (k + 1) (one_div_ne_zero (Nat.cast_ne_zero.mpr hn))

/-- For `0 < T` and `1 ≤ n`, `μ_{k,n}` equals the sum of the `n`-th cosine and sine Fourier
coefficients of `bernoulliCorr T k`. -/
theorem realFourierCosCoeff_add_sinCoeff_bernoulliCorr {T : ℝ} (hT : 0 < T) (k : ℕ) {n : ℕ}
    (hn : 1 ≤ n) :
    realFourierCosCoeff T (bernoulliCorr T k) n + realFourierSinCoeff T (bernoulliCorr T k) n =
      eckhoffMu T k n := by
  rw [realFourierCosCoeff_bernoulliCorr hT k hn, realFourierSinCoeff_bernoulliCorr hT k hn,
    eckhoffMu_def]

/-- **Quantitative combined Eckhoff asymptotic expansion**:
`|(a_n(f) + b_n(f)) - ∑_{k=0}^{q-1} A_k(f) μ_{k,n}| ≤ C / n^{q+1}` for all `n ≥ 1`. -/
theorem abs_realFourierCosCoeff_add_sinCoeff_sub_le {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ}
    (hderiv : ∀ k ≤ q, ∀ t ∈ Icc 0 T, HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t)
    (hcont : ContinuousOn (iteratedDeriv (q + 1) f) (Icc 0 T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |(realFourierCosCoeff T f n + realFourierSinCoeff T f n) -
          ∑ k ∈ Finset.range q, endpointJump T f k * eckhoffMu T k n| ≤
        C / (n : ℝ) ^ (q + 1) := by
  obtain ⟨Ca, hCa0, hCa⟩ := abs_realFourierCosCoeff_sub_bernoulli_le hT hderiv hcont
  obtain ⟨Cb, hCb0, hCb⟩ := abs_realFourierSinCoeff_sub_bernoulli_le hT hderiv hcont
  refine ⟨Ca + Cb, add_nonneg hCa0 hCb0, fun n hn ↦ ?_⟩
  have hsplit :
      (realFourierCosCoeff T f n + realFourierSinCoeff T f n) -
          ∑ k ∈ Finset.range q, endpointJump T f k * eckhoffMu T k n =
        (realFourierCosCoeff T f n -
            ∑ k ∈ Finset.range q, endpointJump T f k * bernoulliCosCoeff T k n) +
          (realFourierSinCoeff T f n -
            ∑ k ∈ Finset.range q, endpointJump T f k * bernoulliSinCoeff T k n) := by
    simp_rw [eckhoffMu_def, mul_add, Finset.sum_add_distrib]; ring
  rw [hsplit, add_div]
  exact (abs_add_le _ _).trans (add_le_add (hCa n hn) (hCb n hn))

/-- **Big-O combined Eckhoff asymptotic expansion**:
`(a_n(f) + b_n(f)) - ∑_{k=0}^{q-1} A_k(f) μ_{k,n} = O(1 / n^{q+1})` as `n → ∞`. -/
theorem isBigO_realFourierCosCoeff_add_sinCoeff_sub {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ}
    (hderiv : ∀ k ≤ q, ∀ t ∈ Icc 0 T, HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t)
    (hcont : ContinuousOn (iteratedDeriv (q + 1) f) (Icc 0 T)) :
    (fun n : ℕ ↦ (realFourierCosCoeff T f n + realFourierSinCoeff T f n) -
        ∑ k ∈ Finset.range q, endpointJump T f k * eckhoffMu T k n)
      =O[atTop] fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (q + 1) := by
  obtain ⟨C, _, hC⟩ := abs_realFourierCosCoeff_add_sinCoeff_sub_le hT hderiv hcont
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) ≤ (1 : ℝ) / (n : ℝ) ^ (q + 1) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hn0, mul_one_div]
  exact hC n hn

/-- Big-O combined Eckhoff asymptotic expansion specialized to `ContDiff ℝ (q + 1) f`. -/
theorem isBigO_realFourierCosCoeff_add_sinCoeff_sub_of_contDiff {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    {q : ℕ} (hf : ContDiff ℝ (q + 1) f) :
    (fun n : ℕ ↦ (realFourierCosCoeff T f n + realFourierSinCoeff T f n) -
        ∑ k ∈ Finset.range q, endpointJump T f k * eckhoffMu T k n)
      =O[atTop] fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (q + 1) := by
  have h := (isBigO_realFourierCosCoeff_sub_bernoulli_of_contDiff hT hf).add
    (isBigO_realFourierSinCoeff_sub_bernoulli_of_contDiff hT hf)
  refine h.congr_left fun n ↦ ?_
  simp_rw [eckhoffMu_def, mul_add, Finset.sum_add_distrib]; ring

/-! ### 2. Eckhoff Recovery Matrix, Vandermonde Factorization, and Nonsingularity -/

/-- Column scaling factor `c_k(T) = σ_k T^k / (2^k π^{k+1})` in the Vandermonde factorization of
the Eckhoff recovery matrix. -/
def eckhoffColScale (T : ℝ) (k : ℕ) : ℝ :=
  eckhoffSign k * T ^ k / (2 ^ k * Real.pi ^ (k + 1))

lemma eckhoffColScale_def (T : ℝ) (k : ℕ) :
    eckhoffColScale T k = eckhoffSign k * T ^ k / (2 ^ k * Real.pi ^ (k + 1)) := rfl

@[simp] lemma eckhoffColScale_zero (T : ℝ) : eckhoffColScale T 0 = -(1 / Real.pi) := by
  simp [eckhoffColScale]; ring

lemma eckhoffColScale_one (T : ℝ) : eckhoffColScale T 1 = T / (2 * Real.pi ^ 2) := by
  simp [eckhoffColScale]

/-- Each column scaling factor `eckhoffColScale T k` is nonzero whenever `T ≠ 0`. -/
theorem eckhoffColScale_ne_zero {T : ℝ} (hT : T ≠ 0) (k : ℕ) : eckhoffColScale T k ≠ 0 :=
  div_ne_zero (mul_ne_zero (eckhoffSign_ne_zero k) (pow_ne_zero k hT))
    (mul_ne_zero (pow_ne_zero k two_ne_zero) (pow_ne_zero (k + 1) Real.pi_ne_zero))

lemma eckhoffMu_eq_colScale_mul_inv_pow (T : ℝ) (k n : ℕ) :
    eckhoffMu T k n = eckhoffColScale T k * ((n : ℝ)⁻¹ ^ k * (n : ℝ)⁻¹) := by
  rw [eckhoffMu_eq_factor, eckhoffColScale_def, one_div, pow_succ]; ring

/-- The `q × q` Eckhoff recovery matrix `B^{(N)}_{i,k} = μ_{k, idx i}` associated with a family
`idx : Fin q → ℕ` of harmonic indices. -/
def eckhoffMatrix (T : ℝ) {q : ℕ} (idx : Fin q → ℕ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun i k ↦ eckhoffMu T k.1 (idx i)

lemma eckhoffMatrix_def (T : ℝ) {q : ℕ} (idx : Fin q → ℕ) :
    eckhoffMatrix T idx = Matrix.of fun i k ↦ eckhoffMu T k.1 (idx i) := rfl

@[simp, grind =] lemma eckhoffMatrix_apply (T : ℝ) {q : ℕ} (idx : Fin q → ℕ) (i k : Fin q) :
    eckhoffMatrix T idx i k = eckhoffMu T k.1 (idx i) := rfl

/-- **Diagonal–Vandermonde–diagonal factorization** of the Eckhoff recovery matrix:
`B^{(N)} = diag(n_i⁻¹) · Vandermonde(n_i⁻¹) · diag(c_k(T))`. -/
theorem eckhoffMatrix_eq_diagonal_mul_vandermonde_mul_diagonal (T : ℝ) {q : ℕ}
    (idx : Fin q → ℕ) :
    eckhoffMatrix T idx =
      Matrix.diagonal (fun i : Fin q ↦ (idx i : ℝ)⁻¹) *
        Matrix.vandermonde (fun i : Fin q ↦ (idx i : ℝ)⁻¹) *
        Matrix.diagonal (fun k : Fin q ↦ eckhoffColScale T k.1) := by
  ext i k
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.vandermonde_apply, eckhoffMatrix_apply,
    eckhoffMu_eq_colScale_mul_inv_pow]
  ring

/-- **Exact closed-form determinant** of the Eckhoff recovery matrix via the Vandermonde
determinant formula. -/
theorem det_eckhoffMatrix (T : ℝ) {q : ℕ} (idx : Fin q → ℕ) :
    (eckhoffMatrix T idx).det =
      (∏ i : Fin q, (idx i : ℝ)⁻¹) *
        (∏ i : Fin q, ∏ j ∈ Finset.Ioi i, ((idx j : ℝ)⁻¹ - (idx i : ℝ)⁻¹)) *
        (∏ k : Fin q, eckhoffColScale T k.1) := by
  rw [eckhoffMatrix_eq_diagonal_mul_vandermonde_mul_diagonal, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal, Matrix.det_vandermonde, Matrix.det_diagonal]

/-- **Exact nonsingularity of the Eckhoff recovery matrix**: if `T ≠ 0` and `idx : Fin q → ℕ`
consists of pairwise distinct positive harmonic indices, then `det (eckhoffMatrix T idx) ≠ 0`. -/
theorem det_eckhoffMatrix_ne_zero {T : ℝ} (hT : T ≠ 0) {q : ℕ} {idx : Fin q → ℕ}
    (hinj : Function.Injective idx) (hpos : ∀ i : Fin q, 0 < idx i) :
    (eckhoffMatrix T idx).det ≠ 0 := by
  rw [eckhoffMatrix_eq_diagonal_mul_vandermonde_mul_diagonal, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal, Matrix.det_diagonal]
  have hinj_inv : Function.Injective (fun i : Fin q ↦ (idx i : ℝ)⁻¹) := fun i j hij ↦
    hinj (Nat.cast_injective (inv_injective hij))
  refine mul_ne_zero (mul_ne_zero ?_ (Matrix.det_vandermonde_ne_zero_iff.mpr hinj_inv)) ?_
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
      inv_ne_zero (Nat.cast_ne_zero.mpr (hpos i).ne')
  · exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ eckhoffColScale_ne_zero hT k.1

/-- For `T ≠ 0` and pairwise distinct positive harmonic indices, `det (eckhoffMatrix T idx)` is a
unit in `ℝ`. -/
theorem isUnit_det_eckhoffMatrix {T : ℝ} (hT : T ≠ 0) {q : ℕ} {idx : Fin q → ℕ}
    (hinj : Function.Injective idx) (hpos : ∀ i : Fin q, 0 < idx i) :
    IsUnit (eckhoffMatrix T idx).det :=
  (det_eckhoffMatrix_ne_zero hT hinj hpos).isUnit

/-- Right inverse identity `B^{(N)} (B^{(N)})⁻¹ = I` for distinct positive harmonic indices. -/
theorem eckhoffMatrix_mul_inv {T : ℝ} (hT : T ≠ 0) {q : ℕ} {idx : Fin q → ℕ}
    (hinj : Function.Injective idx) (hpos : ∀ i : Fin q, 0 < idx i) :
    eckhoffMatrix T idx * (eckhoffMatrix T idx)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_det_eckhoffMatrix hT hinj hpos)

/-- Left inverse identity `(B^{(N)})⁻¹ B^{(N)} = I` for distinct positive harmonic indices. -/
theorem inv_mul_eckhoffMatrix {T : ℝ} (hT : T ≠ 0) {q : ℕ} {idx : Fin q → ℕ}
    (hinj : Function.Injective idx) (hpos : ∀ i : Fin q, 0 < idx i) :
    (eckhoffMatrix T idx)⁻¹ * eckhoffMatrix T idx = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_eckhoffMatrix hT hinj hpos)

/-! ### 3. Eckhoff Jump Estimation, Corrected Coefficients, and Reconstruction -/

/-- High-frequency tail vector `Λ^{(N)}_i = a_{idx i} + b_{idx i}` formed from cosine and sine
Fourier coefficient sequences `a, b : ℕ → ℝ`. -/
def eckhoffTailVec (a b : ℕ → ℝ) {q : ℕ} (idx : Fin q → ℕ) : Fin q → ℝ :=
  fun i ↦ a (idx i) + b (idx i)

lemma eckhoffTailVec_def (a b : ℕ → ℝ) {q : ℕ} (idx : Fin q → ℕ) :
    eckhoffTailVec a b idx = fun i ↦ a (idx i) + b (idx i) := rfl

@[simp, grind =] lemma eckhoffTailVec_apply (a b : ℕ → ℝ) {q : ℕ} (idx : Fin q → ℕ) (i : Fin q) :
    eckhoffTailVec a b idx i = a (idx i) + b (idx i) := rfl

@[simp] lemma eckhoffTailVec_zero {q : ℕ} (idx : Fin q → ℕ) :
    eckhoffTailVec 0 0 idx = 0 := by ext; simp [eckhoffTailVec]

lemma eckhoffTailVec_add (a₁ b₁ a₂ b₂ : ℕ → ℝ) {q : ℕ} (idx : Fin q → ℕ) :
    eckhoffTailVec (a₁ + a₂) (b₁ + b₂) idx =
      eckhoffTailVec a₁ b₁ idx + eckhoffTailVec a₂ b₂ idx := by
  ext; simp [eckhoffTailVec]; ring

lemma eckhoffTailVec_smul (c : ℝ) (a b : ℕ → ℝ) {q : ℕ} (idx : Fin q → ℕ) :
    eckhoffTailVec (c • a) (c • b) idx = c • eckhoffTailVec a b idx := by
  ext; simp [eckhoffTailVec]; ring

/-- Eckhoff jump-estimate vector `Â = (B^{(N)})⁻¹ Λ^{(N)}` recovered from Fourier coefficient
sequences `a, b : ℕ → ℝ`. -/
def eckhoffJumpEstimate (T : ℝ) {q : ℕ} (idx : Fin q → ℕ) (a b : ℕ → ℝ) : Fin q → ℝ :=
  (eckhoffMatrix T idx)⁻¹ *ᵥ eckhoffTailVec a b idx

lemma eckhoffJumpEstimate_def (T : ℝ) {q : ℕ} (idx : Fin q → ℕ) (a b : ℕ → ℝ) :
    eckhoffJumpEstimate T idx a b = (eckhoffMatrix T idx)⁻¹ *ᵥ eckhoffTailVec a b idx := rfl

@[simp] lemma eckhoffJumpEstimate_zero (T : ℝ) {q : ℕ} (idx : Fin q → ℕ) :
    eckhoffJumpEstimate T idx 0 0 = 0 := by simp [eckhoffJumpEstimate]

lemma eckhoffJumpEstimate_add (T : ℝ) {q : ℕ} (idx : Fin q → ℕ) (a₁ b₁ a₂ b₂ : ℕ → ℝ) :
    eckhoffJumpEstimate T idx (a₁ + a₂) (b₁ + b₂) =
      eckhoffJumpEstimate T idx a₁ b₁ + eckhoffJumpEstimate T idx a₂ b₂ := by
  rw [eckhoffJumpEstimate_def, eckhoffTailVec_add, Matrix.mulVec_add, ← eckhoffJumpEstimate_def,
    ← eckhoffJumpEstimate_def]

lemma eckhoffJumpEstimate_smul (T : ℝ) {q : ℕ} (idx : Fin q → ℕ) (c : ℝ) (a b : ℕ → ℝ) :
    eckhoffJumpEstimate T idx (c • a) (c • b) = c • eckhoffJumpEstimate T idx a b := by
  rw [eckhoffJumpEstimate_def, eckhoffTailVec_smul, Matrix.mulVec_smul, ← eckhoffJumpEstimate_def]

/-- `eckhoffJumpEstimate T idx a b` solves the Eckhoff linear system `B^{(N)} Â = Λ^{(N)}` whenever
`T ≠ 0` and `idx` consists of distinct positive indices. -/
theorem eckhoffMatrix_mulVec_jumpEstimate {T : ℝ} (hT : T ≠ 0) {q : ℕ} {idx : Fin q → ℕ}
    (hinj : Function.Injective idx) (hpos : ∀ i : Fin q, 0 < idx i) (a b : ℕ → ℝ) :
    eckhoffMatrix T idx *ᵥ eckhoffJumpEstimate T idx a b = eckhoffTailVec a b idx := by
  rw [eckhoffJumpEstimate_def, Matrix.mulVec_mulVec, eckhoffMatrix_mul_inv hT hinj hpos,
    Matrix.one_mulVec]

/-- **Unique solvability of the Eckhoff linear system**: for `T ≠ 0` and distinct positive harmonic
indices `idx`, `B^{(N)} A = Λ^{(N)}` if and only if `A = eckhoffJumpEstimate T idx a b`. -/
theorem eckhoffJumpEstimate_unique {T : ℝ} (hT : T ≠ 0) {q : ℕ} {idx : Fin q → ℕ}
    (hinj : Function.Injective idx) (hpos : ∀ i : Fin q, 0 < idx i)
    (a b : ℕ → ℝ) (A : Fin q → ℝ) :
    eckhoffMatrix T idx *ᵥ A = eckhoffTailVec a b idx ↔ A = eckhoffJumpEstimate T idx a b := by
  constructor
  · intro h
    calc A = ((eckhoffMatrix T idx)⁻¹ * eckhoffMatrix T idx) *ᵥ A := by
          rw [inv_mul_eckhoffMatrix hT hinj hpos, Matrix.one_mulVec]
      _ = (eckhoffMatrix T idx)⁻¹ *ᵥ (eckhoffMatrix T idx *ᵥ A) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = eckhoffJumpEstimate T idx a b := by rw [h, eckhoffJumpEstimate_def]
  · rintro rfl
    exact eckhoffMatrix_mulVec_jumpEstimate hT hinj hpos a b

/-- Vector `B(t) = (B_0(t), …, B_{q-1}(t))` of scaled Bernoulli basis polynomials evaluated at
`t : ℝ`. -/
def bernoulliBasisVec (T : ℝ) (q : ℕ) (t : ℝ) : Fin q → ℝ :=
  fun k ↦ bernoulliCorr T k.1 t

lemma bernoulliBasisVec_def (T : ℝ) (q : ℕ) (t : ℝ) :
    bernoulliBasisVec T q t = fun k ↦ bernoulliCorr T k.1 t := rfl

@[simp, grind =] lemma bernoulliBasisVec_apply (T : ℝ) (q : ℕ) (t : ℝ) (k : Fin q) :
    bernoulliBasisVec T q t k = bernoulliCorr T k.1 t := rfl

/-- Estimated endpoint-correction polynomial `P̂_q(t) = ∑_{k=0}^{q-1} Â_k B_k(t)`. -/
def eckhoffCorrectionPoly (T : ℝ) {q : ℕ} (idx : Fin q → ℕ) (a b : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k : Fin q, eckhoffJumpEstimate T idx a b k * bernoulliCorr T k.1 t

lemma eckhoffCorrectionPoly_def (T : ℝ) {q : ℕ} (idx : Fin q → ℕ) (a b : ℕ → ℝ) (t : ℝ) :
    eckhoffCorrectionPoly T idx a b t =
      ∑ k : Fin q, eckhoffJumpEstimate T idx a b k * bernoulliCorr T k.1 t := rfl

/-- Matrix/dot-product representation `P̂_q(t) = B(t)ᵀ (B^{(N)})⁻¹ Λ^{(N)}`. -/
theorem eckhoffCorrectionPoly_eq_dotProduct (T : ℝ) {q : ℕ} (idx : Fin q → ℕ) (a b : ℕ → ℝ)
    (t : ℝ) :
    eckhoffCorrectionPoly T idx a b t =
      dotProduct (bernoulliBasisVec T q t)
        ((eckhoffMatrix T idx)⁻¹ *ᵥ eckhoffTailVec a b idx) := by
  simp only [eckhoffCorrectionPoly_def, dotProduct, bernoulliBasisVec_apply,
    eckhoffJumpEstimate_def, mul_comm]

/-- Eckhoff-corrected cosine Fourier coefficient `ĉ_n = a_n - ∑_{k=0}^{q-1} Â_k α_{k,n}`. -/
def eckhoffCorrectedCos (T : ℝ) {q : ℕ} (idx : Fin q → ℕ) (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  a n - ∑ k : Fin q, eckhoffJumpEstimate T idx a b k * bernoulliCosCoeff T k.1 n

lemma eckhoffCorrectedCos_def (T : ℝ) {q : ℕ} (idx : Fin q → ℕ) (a b : ℕ → ℝ) (n : ℕ) :
    eckhoffCorrectedCos T idx a b n =
      a n - ∑ k : Fin q, eckhoffJumpEstimate T idx a b k * bernoulliCosCoeff T k.1 n := rfl

/-- Eckhoff-corrected sine Fourier coefficient `d̂_n = b_n - ∑_{k=0}^{q-1} Â_k β_{k,n}`. -/
def eckhoffCorrectedSin (T : ℝ) {q : ℕ} (idx : Fin q → ℕ) (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  b n - ∑ k : Fin q, eckhoffJumpEstimate T idx a b k * bernoulliSinCoeff T k.1 n

lemma eckhoffCorrectedSin_def (T : ℝ) {q : ℕ} (idx : Fin q → ℕ) (a b : ℕ → ℝ) (n : ℕ) :
    eckhoffCorrectedSin T idx a b n =
      b n - ∑ k : Fin q, eckhoffJumpEstimate T idx a b k * bernoulliSinCoeff T k.1 n := rfl

/-- At every collocation index `idx i` (`i : Fin q`), the sum of the corrected cosine and sine
coefficients vanishes identically when `B^{(N)}` is nonsingular. -/
theorem eckhoffCorrectedCos_add_sin_at_idx {T : ℝ} (hT : T ≠ 0) {q : ℕ} {idx : Fin q → ℕ}
    (hinj : Function.Injective idx) (hpos : ∀ i : Fin q, 0 < idx i) (a b : ℕ → ℝ) (i : Fin q) :
    eckhoffCorrectedCos T idx a b (idx i) + eckhoffCorrectedSin T idx a b (idx i) = 0 := by
  have hsys := congr_fun (eckhoffMatrix_mulVec_jumpEstimate hT hinj hpos a b) i
  simp only [Matrix.mulVec, dotProduct, eckhoffMatrix_apply, eckhoffTailVec_apply] at hsys
  rw [eckhoffCorrectedCos_def, eckhoffCorrectedSin_def]
  have hsum :
      (∑ k : Fin q, eckhoffJumpEstimate T idx a b k * bernoulliCosCoeff T k.1 (idx i)) +
        (∑ k : Fin q, eckhoffJumpEstimate T idx a b k * bernoulliSinCoeff T k.1 (idx i)) =
      ∑ k : Fin q, eckhoffMu T k.1 (idx i) * eckhoffJumpEstimate T idx a b k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [eckhoffMu_def]; ring
  linarith

/-- Truncated Fourier partial sum `F̂_N(t)` of the Eckhoff-corrected remainder. -/
def eckhoffCorrectedPartialSum (T : ℝ) (N : ℕ) {q : ℕ} (idx : Fin q → ℕ)
    (a₀ : ℝ) (a b : ℕ → ℝ) (t : ℝ) : ℝ :=
  a₀ / 2 +
    ∑ n ∈ Finset.Icc 1 N,
      (eckhoffCorrectedCos T idx a b n * Real.cos (fourierFreq T n * t) +
        eckhoffCorrectedSin T idx a b n * Real.sin (fourierFreq T n * t))

lemma eckhoffCorrectedPartialSum_def (T : ℝ) (N : ℕ) {q : ℕ} (idx : Fin q → ℕ)
    (a₀ : ℝ) (a b : ℕ → ℝ) (t : ℝ) :
    eckhoffCorrectedPartialSum T N idx a₀ a b t =
      a₀ / 2 +
        ∑ n ∈ Finset.Icc 1 N,
          (eckhoffCorrectedCos T idx a b n * Real.cos (fourierFreq T n * t) +
            eckhoffCorrectedSin T idx a b n * Real.sin (fourierFreq T n * t)) := rfl

/-- Full Eckhoff-corrected reconstruction `f̃_{N,q}(t) = F̂_N(t) + P̂_q(t)`. -/
def eckhoffReconstruction (T : ℝ) (N : ℕ) {q : ℕ} (idx : Fin q → ℕ)
    (a₀ : ℝ) (a b : ℕ → ℝ) (t : ℝ) : ℝ :=
  eckhoffCorrectedPartialSum T N idx a₀ a b t + eckhoffCorrectionPoly T idx a b t

lemma eckhoffReconstruction_def (T : ℝ) (N : ℕ) {q : ℕ} (idx : Fin q → ℕ)
    (a₀ : ℝ) (a b : ℕ → ℝ) (t : ℝ) :
    eckhoffReconstruction T N idx a₀ a b t =
      eckhoffCorrectedPartialSum T N idx a₀ a b t + eckhoffCorrectionPoly T idx a b t := rfl

/-- Eckhoff jump estimate `Â(f)` applied directly to the Euler–Fourier coefficients of `f`. -/
def eckhoffJumpEstimateOfFun (T : ℝ) {q : ℕ} (idx : Fin q → ℕ) (f : ℝ → ℝ) : Fin q → ℝ :=
  eckhoffJumpEstimate T idx (realFourierCosCoeff T f) (realFourierSinCoeff T f)

@[simp, grind =] lemma eckhoffJumpEstimateOfFun_def (T : ℝ) {q : ℕ} (idx : Fin q → ℕ)
    (f : ℝ → ℝ) :
    eckhoffJumpEstimateOfFun T idx f =
      eckhoffJumpEstimate T idx (realFourierCosCoeff T f) (realFourierSinCoeff T f) := rfl

/-- Eckhoff-corrected reconstruction `f̃_{N,q}[f](t)` applied directly to the Euler–Fourier
coefficients of `f`. -/
def eckhoffReconstructionOfFun (T : ℝ) (N : ℕ) {q : ℕ} (idx : Fin q → ℕ)
    (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  eckhoffReconstruction T N idx (realFourierCosCoeff T f 0)
    (realFourierCosCoeff T f) (realFourierSinCoeff T f) t

@[simp, grind =] lemma eckhoffReconstructionOfFun_def (T : ℝ) (N : ℕ) {q : ℕ} (idx : Fin q → ℕ)
    (f : ℝ → ℝ) (t : ℝ) :
    eckhoffReconstructionOfFun T N idx f t =
      eckhoffReconstruction T N idx (realFourierCosCoeff T f 0)
        (realFourierCosCoeff T f) (realFourierSinCoeff T f) t := rfl

/-- Decomposition of `eckhoffReconstructionOfFun` as a Krylov–Lanczos reconstruction with the
estimated jump vector `eckhoffJumpEstimateOfFun`:
`f̃_{N,q}[f](t) = S_N[f](t) + ∑_{k=0}^{q-1} Â_k(f) (B_k(t) - S_N[B_k](t))`. -/
theorem eckhoffReconstructionOfFun_eq_partialSum_add {T : ℝ} (hT : 0 < T) (N : ℕ) {q : ℕ}
    (idx : Fin q → ℕ) (f : ℝ → ℝ) (t : ℝ) :
    eckhoffReconstructionOfFun T N idx f t =
      realFourierPartialSum T f N t +
        ∑ k : Fin q, eckhoffJumpEstimateOfFun T idx f k *
          (bernoulliCorr T k.1 t - realFourierPartialSum T (bernoulliCorr T k.1) N t) := by
  simp_rw [realFourierPartialSum_bernoulliCorr hT]
  simp only [eckhoffReconstructionOfFun_def, eckhoffReconstruction_def,
    eckhoffCorrectedPartialSum_def, eckhoffCorrectedCos_def, eckhoffCorrectedSin_def,
    eckhoffCorrectionPoly_def, eckhoffJumpEstimateOfFun_def, realFourierPartialSum_def]
  simp_rw [sub_mul, Finset.sum_mul]
  have hcomm :
      ∑ n ∈ Finset.Icc 1 N,
        ((realFourierCosCoeff T f n * Real.cos (fourierFreq T n * t) -
            ∑ k : Fin q, eckhoffJumpEstimate T idx (realFourierCosCoeff T f)
              (realFourierSinCoeff T f) k * bernoulliCosCoeff T k.1 n *
              Real.cos (fourierFreq T n * t)) +
          (realFourierSinCoeff T f n * Real.sin (fourierFreq T n * t) -
            ∑ k : Fin q, eckhoffJumpEstimate T idx (realFourierCosCoeff T f)
              (realFourierSinCoeff T f) k * bernoulliSinCoeff T k.1 n *
              Real.sin (fourierFreq T n * t))) =
      (∑ n ∈ Finset.Icc 1 N,
        (realFourierCosCoeff T f n * Real.cos (fourierFreq T n * t) +
          realFourierSinCoeff T f n * Real.sin (fourierFreq T n * t))) -
        ∑ k : Fin q, eckhoffJumpEstimate T idx (realFourierCosCoeff T f)
          (realFourierSinCoeff T f) k *
          ∑ n ∈ Finset.Icc 1 N,
            (bernoulliCosCoeff T k.1 n * Real.cos (fourierFreq T n * t) +
              bernoulliSinCoeff T k.1 n * Real.sin (fourierFreq T n * t)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.Icc 1 N), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hinner :
        (∑ x : Fin q,
            eckhoffJumpEstimate T idx (realFourierCosCoeff T f) (realFourierSinCoeff T f) x *
              bernoulliCosCoeff T x.1 n * Real.cos (fourierFreq T n * t)) +
          (∑ x : Fin q,
            eckhoffJumpEstimate T idx (realFourierCosCoeff T f) (realFourierSinCoeff T f) x *
              bernoulliSinCoeff T x.1 n * Real.sin (fourierFreq T n * t)) =
        ∑ x : Fin q,
          eckhoffJumpEstimate T idx (realFourierCosCoeff T f) (realFourierSinCoeff T f) x *
            (bernoulliCosCoeff T x.1 n * Real.cos (fourierFreq T n * t) +
              bernoulliSinCoeff T x.1 n * Real.sin (fourierFreq T n * t)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    linarith [hinner]
  rw [hcomm]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  ring

/-- Derivative of each scaled Bernoulli basis polynomial `bernoulliCorr T k`:
`1 / T` for `k = 0` and `bernoulliCorr T (k - 1) t` for `k ≥ 1`. -/
def bernoulliCorrDeriv (T : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  if k = 0 then 1 / T else bernoulliCorr T (k - 1) t

lemma bernoulliCorrDeriv_def (T : ℝ) (k : ℕ) (t : ℝ) :
    bernoulliCorrDeriv T k t = if k = 0 then 1 / T else bernoulliCorr T (k - 1) t := rfl

@[simp] lemma bernoulliCorrDeriv_zero (T : ℝ) (t : ℝ) : bernoulliCorrDeriv T 0 t = 1 / T := rfl

@[simp] lemma bernoulliCorrDeriv_succ (T : ℝ) (k : ℕ) (t : ℝ) :
    bernoulliCorrDeriv T (k + 1) t = bernoulliCorr T k t := rfl

/-- Unified derivative formula for `bernoulliCorr T k` at all orders `k : ℕ` (`T ≠ 0`). -/
theorem hasDerivAt_bernoulliCorr {T : ℝ} (hT : T ≠ 0) (k : ℕ) (t : ℝ) :
    HasDerivAt (bernoulliCorr T k) (bernoulliCorrDeriv T k t) t := by
  cases k with
  | zero => exact hasDerivAt_bernoulliCorr_zero T t
  | succ k => exact hasDerivAt_bernoulliCorr_succ hT k t

/-- Exact term-by-term derivative of the Eckhoff-corrected polynomial `P̂_q(t)` for `T ≠ 0`. -/
theorem hasDerivAt_eckhoffCorrectionPoly {T : ℝ} (hT : T ≠ 0) {q : ℕ} (idx : Fin q → ℕ)
    (a b : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (eckhoffCorrectionPoly T idx a b)
      (∑ k : Fin q, eckhoffJumpEstimate T idx a b k * bernoulliCorrDeriv T k.1 t) t :=
  HasDerivAt.fun_sum fun k _ ↦
    (hasDerivAt_bernoulliCorr hT k.1 t).const_mul (eckhoffJumpEstimate T idx a b k)

/-- Exact term-by-term derivative of `eckhoffCorrectedPartialSum`. -/
theorem hasDerivAt_eckhoffCorrectedPartialSum (T : ℝ) (N : ℕ) {q : ℕ} (idx : Fin q → ℕ)
    (a₀ : ℝ) (a b : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (eckhoffCorrectedPartialSum T N idx a₀ a b)
      (∑ n ∈ Finset.Icc 1 N,
        fourierFreq T n *
          (-eckhoffCorrectedCos T idx a b n * Real.sin (fourierFreq T n * t) +
            eckhoffCorrectedSin T idx a b n * Real.cos (fourierFreq T n * t))) t := by
  refine (HasDerivAt.fun_sum fun n _ ↦ ?_).const_add (a₀ / 2)
  have hlin : HasDerivAt (fun u ↦ fourierFreq T n * u) (fourierFreq T n) t := by
    simpa using (hasDerivAt_id t).const_mul (fourierFreq T n)
  exact ((((Real.hasDerivAt_cos _).comp t hlin).const_mul
    (eckhoffCorrectedCos T idx a b n)).add
    (((Real.hasDerivAt_sin _).comp t hlin).const_mul
      (eckhoffCorrectedSin T idx a b n))).congr_deriv (by ring)

/-- **Analytical differentiation of `eckhoffReconstruction`**: closed-form derivative combining
the differentiated corrected trigonometric sum and the Bernoulli derivative recursion. -/
theorem hasDerivAt_eckhoffReconstruction {T : ℝ} (hT : T ≠ 0) (N : ℕ) {q : ℕ} (idx : Fin q → ℕ)
    (a₀ : ℝ) (a b : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (eckhoffReconstruction T N idx a₀ a b)
      ((∑ n ∈ Finset.Icc 1 N,
          fourierFreq T n *
            (-eckhoffCorrectedCos T idx a b n * Real.sin (fourierFreq T n * t) +
              eckhoffCorrectedSin T idx a b n * Real.cos (fourierFreq T n * t))) +
        ∑ k : Fin q, eckhoffJumpEstimate T idx a b k * bernoulliCorrDeriv T k.1 t) t :=
  (hasDerivAt_eckhoffCorrectedPartialSum T N idx a₀ a b t).add
    (hasDerivAt_eckhoffCorrectionPoly hT idx a b t)

/-- Closed-form formula for `deriv (eckhoffReconstruction T N idx a₀ a b) t` when `T ≠ 0`. -/
theorem deriv_eckhoffReconstruction {T : ℝ} (hT : T ≠ 0) (N : ℕ) {q : ℕ} (idx : Fin q → ℕ)
    (a₀ : ℝ) (a b : ℕ → ℝ) (t : ℝ) :
    deriv (eckhoffReconstruction T N idx a₀ a b) t =
      (∑ n ∈ Finset.Icc 1 N,
          fourierFreq T n *
            (-eckhoffCorrectedCos T idx a b n * Real.sin (fourierFreq T n * t) +
              eckhoffCorrectedSin T idx a b n * Real.cos (fourierFreq T n * t))) +
        ∑ k : Fin q, eckhoffJumpEstimate T idx a b k * bernoulliCorrDeriv T k.1 t :=
  (hasDerivAt_eckhoffReconstruction hT N idx a₀ a b t).deriv

/-! ### 4. Linearity on `(2N + 1)` Optimization Variables, Exact Recovery, and Perturbation -/

/-- Zero-extended harmonic sequence `ℕ → ℝ` built from a finite vector `c : Fin N → ℝ` on modes
`1, …, N` (`c ⟨n - 1, _⟩` for `1 ≤ n ≤ N`, `0` otherwise). -/
def extendModes {N : ℕ} (c : Fin N → ℝ) (n : ℕ) : ℝ :=
  if h : 1 ≤ n ∧ n ≤ N then c ⟨n - 1, by omega⟩ else 0

lemma extendModes_def {N : ℕ} (c : Fin N → ℝ) (n : ℕ) :
    extendModes c n = if h : 1 ≤ n ∧ n ≤ N then c ⟨n - 1, by omega⟩ else 0 := rfl

@[simp] lemma extendModes_zero_right {N : ℕ} (c : Fin N → ℝ) : extendModes c 0 = 0 := by
  simp [extendModes]

@[simp] lemma extendModes_succ {N : ℕ} (c : Fin N → ℝ) (j : Fin N) :
    extendModes c (j.1 + 1) = c j := by
  have hj : 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ N := ⟨by omega, by omega⟩
  simp [extendModes, hj]

@[simp] lemma extendModes_zero_vec {N : ℕ} : extendModes (0 : Fin N → ℝ) = 0 := by
  ext n; simp [extendModes]

lemma extendModes_add {N : ℕ} (c₁ c₂ : Fin N → ℝ) :
    extendModes (c₁ + c₂) = extendModes c₁ + extendModes c₂ := by
  ext n; simp only [extendModes, Pi.add_apply]; split_ifs <;> simp

lemma extendModes_smul {N : ℕ} (r : ℝ) (c : Fin N → ℝ) :
    extendModes (r • c) = r • extendModes c := by
  ext n; simp only [extendModes, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

/-- **Linear map of Eckhoff jump estimation** on the `(2N + 1)`-dimensional Fourier coefficient
space `ℝ × (Fin N → ℝ) × (Fin N → ℝ)`, demonstrating that Eckhoff's method introduces zero
additional optimization variables beyond `(a₀, a_1, …, a_N, b_1, …, b_N)`. -/
def eckhoffJumpEstimateLinearMap (T : ℝ) (N : ℕ) {q : ℕ} (idx : Fin q → ℕ) :
    (ℝ × (Fin N → ℝ) × (Fin N → ℝ)) →ₗ[ℝ] (Fin q → ℝ) where
  toFun p := eckhoffJumpEstimate T idx (extendModes p.2.1) (extendModes p.2.2)
  map_add' p₁ p₂ := by
    simp only [Prod.snd_add, Prod.fst_add, extendModes_add, eckhoffJumpEstimate_add]
  map_smul' r p := by
    simp only [Prod.smul_snd, Prod.smul_fst, extendModes_smul, eckhoffJumpEstimate_smul,
      RingHom.id_apply]

@[simp] lemma eckhoffJumpEstimateLinearMap_apply (T : ℝ) (N : ℕ) {q : ℕ} (idx : Fin q → ℕ)
    (p : ℝ × (Fin N → ℝ) × (Fin N → ℝ)) :
    eckhoffJumpEstimateLinearMap T N idx p =
      eckhoffJumpEstimate T idx (extendModes p.2.1) (extendModes p.2.2) := rfl

/-- When all collocation indices satisfy `1 ≤ idx i ≤ N`, `eckhoffJumpEstimateLinearMap` agrees
with `eckhoffJumpEstimate` on any full sequences `a, b : ℕ → ℝ`. -/
theorem eckhoffJumpEstimateLinearMap_eq_of_mem_Icc (T : ℝ) {N q : ℕ} {idx : Fin q → ℕ}
    (hidx : ∀ i : Fin q, 1 ≤ idx i ∧ idx i ≤ N) (a₀ : ℝ) (a b : ℕ → ℝ) :
    eckhoffJumpEstimateLinearMap T N idx
        (a₀, (fun j : Fin N ↦ a (j.1 + 1)), (fun j : Fin N ↦ b (j.1 + 1))) =
      eckhoffJumpEstimate T idx a b := by
  simp only [eckhoffJumpEstimateLinearMap_apply, eckhoffJumpEstimate_def]
  congr 1; ext i
  have hi := hidx i
  simp [eckhoffTailVec_apply, extendModes, hi, Nat.sub_add_cancel hi.1]

/-- **Linear map of Eckhoff trajectory evaluation** at time `t : ℝ` on the `(2N + 1)`-dimensional
Fourier coefficient space `ℝ × (Fin N → ℝ) × (Fin N → ℝ)`. -/
def eckhoffReconstructionLinearMap (T : ℝ) (N : ℕ) {q : ℕ} (idx : Fin q → ℕ) (t : ℝ) :
    (ℝ × (Fin N → ℝ) × (Fin N → ℝ)) →ₗ[ℝ] ℝ where
  toFun p := eckhoffReconstruction T N idx p.1 (extendModes p.2.1) (extendModes p.2.2) t
  map_add' p₁ p₂ := by
    simp only [Prod.fst_add, Prod.snd_add, extendModes_add, eckhoffReconstruction_def,
      eckhoffCorrectedPartialSum_def, eckhoffCorrectedCos_def, eckhoffCorrectedSin_def,
      eckhoffCorrectionPoly_def, eckhoffJumpEstimate_add, Pi.add_apply, add_mul, sub_eq_add_neg,
      Finset.sum_add_distrib, neg_add_rev, add_div]
    ring
  map_smul' r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, extendModes_smul, eckhoffReconstruction_def,
      eckhoffCorrectedPartialSum_def, eckhoffCorrectedCos_def, eckhoffCorrectedSin_def,
      eckhoffCorrectionPoly_def, eckhoffJumpEstimate_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    simp_rw [mul_assoc, ← Finset.mul_sum, ← mul_sub]
    have htrig (x : ℕ) :
        r * (extendModes p.2.1 x -
              ∑ k : Fin q, eckhoffJumpEstimate T idx (extendModes p.2.1) (extendModes p.2.2) k *
                bernoulliCosCoeff T k.1 x) * Real.cos (fourierFreq T x * t) +
          r * (extendModes p.2.2 x -
              ∑ k : Fin q, eckhoffJumpEstimate T idx (extendModes p.2.1) (extendModes p.2.2) k *
                bernoulliSinCoeff T k.1 x) * Real.sin (fourierFreq T x * t) =
        r * ((extendModes p.2.1 x -
              ∑ k : Fin q, eckhoffJumpEstimate T idx (extendModes p.2.1) (extendModes p.2.2) k *
                bernoulliCosCoeff T k.1 x) * Real.cos (fourierFreq T x * t) +
          (extendModes p.2.2 x -
              ∑ k : Fin q, eckhoffJumpEstimate T idx (extendModes p.2.1) (extendModes p.2.2) k *
                bernoulliSinCoeff T k.1 x) * Real.sin (fourierFreq T x * t)) := by ring
    simp_rw [htrig, ← Finset.mul_sum]
    ring

@[simp] lemma eckhoffReconstructionLinearMap_apply (T : ℝ) (N : ℕ) {q : ℕ} (idx : Fin q → ℕ)
    (t : ℝ) (p : ℝ × (Fin N → ℝ) × (Fin N → ℝ)) :
    eckhoffReconstructionLinearMap T N idx t p =
      eckhoffReconstruction T N idx p.1 (extendModes p.2.1) (extendModes p.2.2) t := rfl

/-- When all collocation indices satisfy `1 ≤ idx i ≤ N`, `eckhoffReconstructionLinearMap` agrees
with `eckhoffReconstruction` on any full sequences `a, b : ℕ → ℝ`. -/
theorem eckhoffReconstructionLinearMap_eq_of_mem_Icc (T : ℝ) {N q : ℕ} {idx : Fin q → ℕ}
    (hidx : ∀ i : Fin q, 1 ≤ idx i ∧ idx i ≤ N) (a₀ : ℝ) (a b : ℕ → ℝ) (t : ℝ) :
    eckhoffReconstructionLinearMap T N idx t
        (a₀, (fun j : Fin N ↦ a (j.1 + 1)), (fun j : Fin N ↦ b (j.1 + 1))) =
      eckhoffReconstruction T N idx a₀ a b t := by
  have hjump := eckhoffJumpEstimateLinearMap_eq_of_mem_Icc T hidx a₀ a b
  simp only [eckhoffJumpEstimateLinearMap_apply] at hjump
  simp only [eckhoffReconstructionLinearMap_apply, eckhoffReconstruction_def,
    eckhoffCorrectedPartialSum_def, eckhoffCorrectedCos_def, eckhoffCorrectedSin_def,
    eckhoffCorrectionPoly_def, hjump]
  congr 2
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn' : 1 ≤ n ∧ n ≤ N := Finset.mem_Icc.mp hn
  simp [extendModes, hn', Nat.sub_add_cancel hn'.1]

private lemma realFourierCoeffs_bernoulliSum {T : ℝ} (hT : 0 < T) {q : ℕ} (c₀ : ℝ)
    (A : Fin q → ℝ) :
    let f := fun t : ℝ ↦ c₀ / 2 + ∑ k : Fin q, A k * bernoulliCorr T k.1 t
    realFourierCosCoeff T f 0 = c₀ ∧
      (∀ n : ℕ, 1 ≤ n →
        realFourierCosCoeff T f n = ∑ k : Fin q, A k * bernoulliCosCoeff T k.1 n ∧
        realFourierSinCoeff T f n = ∑ k : Fin q, A k * bernoulliSinCoeff T k.1 n) := by
  intro f
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ c₀ / 2) volume 0 T := intervalIntegrable_const
  have hint_term : ∀ k ∈ (Finset.univ : Finset (Fin q)),
      IntervalIntegrable (fun t : ℝ ↦ A k * bernoulliCorr T k.1 t) volume 0 T := fun k _ ↦
    ((continuous_bernoulliCorr T k.1).intervalIntegrable 0 T).const_mul (A k)
  have hint_sum : IntervalIntegrable
      (fun t : ℝ ↦ ∑ k : Fin q, A k * bernoulliCorr T k.1 t) volume 0 T :=
    (IntervalIntegrable.sum Finset.univ hint_term).congr fun _ _ ↦ by simp
  refine ⟨?_, fun n hn ↦ ⟨?_, ?_⟩⟩
  · change realFourierCosCoeff T (fun t ↦ (c₀ / 2) + ∑ k : Fin q, A k * bernoulliCorr T k.1 t) 0 =
      c₀
    rw [realFourierCosCoeff_add hint_const hint_sum, realFourierCosCoeff_sum Finset.univ hint_term,
      Finset.sum_eq_zero fun k _ ↦ by
        rw [realFourierCosCoeff_smul, realFourierCosCoeff_bernoulliCorr_zero, mul_zero],
      add_zero, realFourierCosCoeff_zero_index, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
    field_simp [hT.ne']
  · have hcos_const : realFourierCosCoeff T (fun _ : ℝ ↦ c₀ / 2) n = 0 := by
      have hω : fourierFreq T n ≠ 0 := fourierFreq_ne_zero hT.ne' (by omega)
      have hd : ∀ t ∈ uIcc (0 : ℝ) T,
          HasDerivAt (fun u : ℝ ↦ (c₀ / 2) * Real.sin (fourierFreq T n * u) / fourierFreq T n)
            ((c₀ / 2) * Real.cos (fourierFreq T n * t)) t := fun t _ ↦
        ((((Real.hasDerivAt_sin _).comp t (by
          simpa using (hasDerivAt_id t).const_mul (fourierFreq T n))).const_mul (c₀ / 2)).div_const
          (fourierFreq T n)).congr_deriv (by field_simp [hω])
      rw [realFourierCosCoeff_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) 0 T),
        show fourierFreq T n * T = 0 + (n : ℕ) * (2 * Real.pi) by
          rw [fourierFreq_def]; field_simp [hT.ne']; ring,
        Real.sin_add_nat_mul_two_pi, mul_zero, sub_self, mul_zero]
    change realFourierCosCoeff T (fun t ↦ (c₀ / 2) + ∑ k : Fin q, A k * bernoulliCorr T k.1 t) n = _
    rw [realFourierCosCoeff_add hint_const hint_sum, hcos_const, zero_add,
      realFourierCosCoeff_sum Finset.univ hint_term]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [realFourierCosCoeff_smul, realFourierCosCoeff_bernoulliCorr hT k.1 hn]
  · have hsin_const : realFourierSinCoeff T (fun _ : ℝ ↦ c₀ / 2) n = 0 := by
      have hω : fourierFreq T n ≠ 0 := fourierFreq_ne_zero hT.ne' (by omega)
      have hd : ∀ t ∈ uIcc (0 : ℝ) T,
          HasDerivAt (fun u : ℝ ↦ -(c₀ / 2) * Real.cos (fourierFreq T n * u) / fourierFreq T n)
            ((c₀ / 2) * Real.sin (fourierFreq T n * t)) t := fun t _ ↦
        ((((Real.hasDerivAt_cos _).comp t (by
          simpa using (hasDerivAt_id t).const_mul (fourierFreq T n))).const_mul
            (-(c₀ / 2))).div_const (fourierFreq T n)).congr_deriv (by field_simp [hω])
      rw [realFourierSinCoeff_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) 0 T),
        show fourierFreq T n * T = 0 + (n : ℕ) * (2 * Real.pi) by
          rw [fourierFreq_def]; field_simp [hT.ne']; ring,
        Real.cos_add_nat_mul_two_pi, mul_zero, sub_self, mul_zero]
    change realFourierSinCoeff T (fun t ↦ (c₀ / 2) + ∑ k : Fin q, A k * bernoulliCorr T k.1 t) n = _
    rw [realFourierSinCoeff_add hint_const hint_sum, hsin_const, zero_add,
      realFourierSinCoeff_sum Finset.univ hint_term]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [realFourierSinCoeff_smul, realFourierSinCoeff_bernoulliCorr hT k.1 hn]

/-- **Exact jump recovery on Bernoulli polynomial combinations**: if
`f(t) = c₀ / 2 + ∑_{k=0}^{q-1} A_k B_k(t)` and `idx` consists of distinct positive harmonic
indices, then `eckhoffJumpEstimateOfFun T idx f = A` with zero truncation error. -/
theorem eckhoffJumpEstimate_exact_of_bernoulliSum {T : ℝ} (hT : 0 < T) {q : ℕ} {idx : Fin q → ℕ}
    (hinj : Function.Injective idx) (hpos : ∀ i : Fin q, 0 < idx i) (c₀ : ℝ) (A : Fin q → ℝ) :
    eckhoffJumpEstimateOfFun T idx
        (fun t ↦ c₀ / 2 + ∑ k : Fin q, A k * bernoulliCorr T k.1 t) = A := by
  set f := fun t : ℝ ↦ c₀ / 2 + ∑ k : Fin q, A k * bernoulliCorr T k.1 t
  obtain ⟨_, hcoeffs⟩ := realFourierCoeffs_bernoulliSum hT c₀ A
  symm
  rw [eckhoffJumpEstimateOfFun_def, ← eckhoffJumpEstimate_unique hT.ne' hinj hpos]
  ext i
  obtain ⟨hcos, hsin⟩ := hcoeffs (idx i) (hpos i)
  simp only [Matrix.mulVec, dotProduct, eckhoffMatrix_apply, eckhoffTailVec_apply, eckhoffMu_def]
  rw [hcos, hsin, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Exact trajectory reconstruction on Bernoulli polynomial combinations**: if
`f(t) = c₀ / 2 + ∑_{k=0}^{q-1} A_k B_k(t)` and `idx` consists of distinct positive harmonic
indices, then `eckhoffReconstructionOfFun T N idx f t = f t` identically for all `N : ℕ` and
`t : ℝ`. -/
theorem eckhoffReconstruction_exact_of_bernoulliSum {T : ℝ} (hT : 0 < T) (N : ℕ) {q : ℕ}
    {idx : Fin q → ℕ} (hinj : Function.Injective idx) (hpos : ∀ i : Fin q, 0 < idx i)
    (c₀ : ℝ) (A : Fin q → ℝ) (t : ℝ) :
    eckhoffReconstructionOfFun T N idx
        (fun s ↦ c₀ / 2 + ∑ k : Fin q, A k * bernoulliCorr T k.1 s) t =
      c₀ / 2 + ∑ k : Fin q, A k * bernoulliCorr T k.1 t := by
  set f := fun s : ℝ ↦ c₀ / 2 + ∑ k : Fin q, A k * bernoulliCorr T k.1 s
  have hjump : eckhoffJumpEstimateOfFun T idx f = A :=
    eckhoffJumpEstimate_exact_of_bernoulliSum hT hinj hpos c₀ A
  obtain ⟨hc₀, hcoeffs⟩ := realFourierCoeffs_bernoulliSum hT c₀ A
  rw [eckhoffReconstructionOfFun_def, eckhoffReconstruction_def, eckhoffCorrectedPartialSum_def,
    eckhoffCorrectionPoly_def, ← eckhoffJumpEstimateOfFun_def, hjump, hc₀,
    Finset.sum_eq_zero fun n hn ↦ by
      obtain ⟨hcos, hsin⟩ := hcoeffs n (Finset.mem_Icc.mp hn).1
      rw [eckhoffCorrectedCos_def, eckhoffCorrectedSin_def, ← eckhoffJumpEstimateOfFun_def, hjump,
        hcos, hsin, sub_self, sub_self, zero_mul, zero_mul, add_zero],
    add_zero]

/-- **Exact perturbation identity** for the Eckhoff jump estimate relative to any reference jump
vector `A : Fin q → ℝ` when `T ≠ 0` and `idx` consists of distinct positive indices. -/
theorem eckhoffJumpEstimate_sub_eq {T : ℝ} (hT : T ≠ 0) {q : ℕ} {idx : Fin q → ℕ}
    (hinj : Function.Injective idx) (hpos : ∀ i : Fin q, 0 < idx i)
    (a b : ℕ → ℝ) (A : Fin q → ℝ) :
    eckhoffJumpEstimate T idx a b - A =
      (eckhoffMatrix T idx)⁻¹ *ᵥ
        fun i : Fin q ↦ (a (idx i) + b (idx i)) - ∑ k : Fin q, A k * eckhoffMu T k.1 (idx i) := by
  have hA : (eckhoffMatrix T idx)⁻¹ *ᵥ (eckhoffMatrix T idx *ᵥ A) = A := by
    rw [Matrix.mulVec_mulVec, inv_mul_eckhoffMatrix hT hinj hpos, Matrix.one_mulVec]
  conv_lhs => rw [← hA, eckhoffJumpEstimate_def, ← Matrix.mulVec_sub]
  congr 1; ext i
  simp only [Pi.sub_apply, eckhoffTailVec_apply, Matrix.mulVec, dotProduct, eckhoffMatrix_apply,
    mul_comm]

/-- **Sup-norm perturbation bound** for the Eckhoff jump-estimate error:
`‖Â - A‖_∞ ≤ (∑_j max_i |(B^{(N)})⁻¹_{i,j}|) · ‖r‖_∞` (and entrywise via maximum row `ℓ^1` norm
of `(B^{(N)})⁻¹`). -/
theorem norm_eckhoffJumpEstimate_sub_le {T : ℝ} (hT : T ≠ 0) {q : ℕ} {idx : Fin q → ℕ}
    (hinj : Function.Injective idx) (hpos : ∀ i : Fin q, 0 < idx i)
    (a b : ℕ → ℝ) (A : Fin q → ℝ) :
    ‖eckhoffJumpEstimate T idx a b - A‖ ≤
      (∑ j : Fin q, ‖fun i : Fin q ↦ (eckhoffMatrix T idx)⁻¹ i j‖) *
        ‖fun i : Fin q ↦
          (a (idx i) + b (idx i)) - ∑ k : Fin q, A k * eckhoffMu T k.1 (idx i)‖ := by
  set r : Fin q → ℝ :=
    fun i ↦ (a (idx i) + b (idx i)) - ∑ k : Fin q, A k * eckhoffMu T k.1 (idx i)
  rw [eckhoffJumpEstimate_sub_eq hT hinj hpos a b A]
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg r))).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul
    (by simpa [Real.norm_eq_abs] using
      norm_le_pi_norm (fun m : Fin q ↦ (eckhoffMatrix T idx)⁻¹ m j) i)
    (by simpa [Real.norm_eq_abs] using norm_le_pi_norm r j)
    (abs_nonneg _) (norm_nonneg _)

/-- **Asymptotic jump-estimation error bound** for `C^{q+1}` functions on `[0, T]`: if `f` has
continuous `(q + 1)`-th derivative on `[0, T]`, then for all families of distinct positive indices
`idx : Fin q → ℕ`, the sup-norm error of `eckhoffJumpEstimateOfFun T idx f` against the true
endpoint jumps `A_k(f)` is bounded by the `(B^{(N)})⁻¹` factor times
`C · max_i (1 / (idx i)^{q+1})`. -/
theorem norm_eckhoffJumpEstimateOfFun_sub_endpointJump_le {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ}
    (hderiv : ∀ k ≤ q, ∀ t ∈ Icc 0 T, HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t)
    (hcont : ContinuousOn (iteratedDeriv (q + 1) f) (Icc 0 T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (idx : Fin q → ℕ),
      Function.Injective idx → (∀ i : Fin q, 0 < idx i) →
        ‖eckhoffJumpEstimateOfFun T idx f - fun k : Fin q ↦ endpointJump T f k.1‖ ≤
          (∑ j : Fin q, ‖fun i : Fin q ↦ (eckhoffMatrix T idx)⁻¹ i j‖) *
            ‖fun i : Fin q ↦ C / (idx i : ℝ) ^ (q + 1)‖ := by
  obtain ⟨C, hC0, hC⟩ := abs_realFourierCosCoeff_add_sinCoeff_sub_le hT hderiv hcont
  refine ⟨C, hC0, fun idx hinj hpos ↦ ?_⟩
  refine (norm_eckhoffJumpEstimate_sub_le hT.ne' hinj hpos
    (realFourierCosCoeff T f) (realFourierSinCoeff T f)
    (fun k : Fin q ↦ endpointJump T f k.1)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
  have hsum_eq :
      (∑ k : Fin q, endpointJump T f k.1 * eckhoffMu T k.1 (idx i)) =
        ∑ k ∈ Finset.range q, endpointJump T f k * eckhoffMu T k (idx i) :=
    Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ endpointJump T f k * eckhoffMu T k (idx i)) q
  rw [Real.norm_eq_abs, hsum_eq]
  exact (hC (idx i) (hpos i)).trans (by
    simpa [abs_of_nonneg hC0] using
      norm_le_pi_norm (fun m : Fin q ↦ C / (idx m : ℝ) ^ (q + 1)) i)

/-! ### 5. Concrete `2 × 2` Nontrivial Witness (`q = 2`, `idx = ![1, 2]`, `T = 2π`) -/

/-- Explicit closed-form `2 × 2` Eckhoff determinant for `T = 2π` and collocation indices
`idx = ![1, 2]`: `det B = 1 / (4 π^2) ≠ 0`. -/
theorem det_eckhoffMatrix_two_pi_one_two :
    (eckhoffMatrix (2 * Real.pi) ![1, 2]).det = 1 / (4 * Real.pi ^ 2) ∧
      (eckhoffMatrix (2 * Real.pi) ![1, 2]).det ≠ 0 := by
  have hdet : (eckhoffMatrix (2 * Real.pi) ![1, 2]).det = 1 / (4 * Real.pi ^ 2) := by
    rw [Matrix.det_fin_two]
    simp only [eckhoffMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.val_zero, Fin.val_one, eckhoffMu_eq_factor, eckhoffSign_zero,
      eckhoffSign_one]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]; ring
  exact ⟨hdet, by rw [hdet]; positivity⟩

/-- Concrete nontrivial witness on `[0, 2π]` (`q = 2`, `idx = ![1, 2]`): Eckhoff jump estimation
recovers the exact jump vector `![2, -3]` of `f(t) = 2 B_0(t) - 3 B_1(t)` and reconstructs `f`
identically at every truncation order `N`. -/
theorem eckhoff_witness_two_pi_one_two (N : ℕ) (t : ℝ) :
    let T := 2 * Real.pi
    let f := fun s : ℝ ↦ 2 * bernoulliCorr T 0 s - 3 * bernoulliCorr T 1 s
    eckhoffJumpEstimateOfFun T ![1, 2] f = ![2, -3] ∧
      eckhoffReconstructionOfFun T N ![1, 2] f t = f t ∧
      f T - f 0 = 2 ∧
      deriv f T - deriv f 0 = -3 := by
  intro T f
  have hT : 0 < T := by positivity
  have hinj : Function.Injective (![1, 2] : Fin 2 → ℕ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have hpos : ∀ i : Fin 2, 0 < (![1, 2] : Fin 2 → ℕ) i := by
    intro i; fin_cases i <;> decide
  have hf_eq : f = fun s : ℝ ↦ (0 : ℝ) / 2 + ∑ k : Fin 2, (![2, -3] : Fin 2 → ℝ) k *
      bernoulliCorr T k.1 s := by
    ext s; simp [f, Fin.sum_univ_two]; ring
  have hd (s : ℝ) : HasDerivAt f (2 * (1 / T) - 3 * bernoulliCorr T 0 s) s :=
    ((hasDerivAt_bernoulliCorr_zero T s).const_mul 2).sub
      ((hasDerivAt_bernoulliCorr_succ hT.ne' 0 s).const_mul 3)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hf_eq]; exact eckhoffJumpEstimate_exact_of_bernoulliSum hT hinj hpos 0 ![2, -3]
  · rw [hf_eq]; exact eckhoffReconstruction_exact_of_bernoulliSum hT N hinj hpos 0 ![2, -3] t
  · simp only [f, bernoulliCorr_zero, bernoulliCorr_one hT.ne']
    field_simp [hT.ne']; ring
  · rw [(hd T).deriv, (hd 0).deriv, bernoulliCorr_zero, bernoulliCorr_zero]
    field_simp [hT.ne']; ring

end FourierSeries

end
end
