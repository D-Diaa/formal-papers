module

public import PaperLib.Optimization.FirstOrder.PhaseRetrievalConcentration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Spectral Initialization for Non-Convex Phase Retrieval

Spectral initialization matrix, variational characterization of leading Rayleigh-quotient
initializations, `ℓ²` operator-norm concentration at `O(n log n)` Gaussian sample complexity, and
the `‖x_s‖ / 8` phase-invariant accuracy guarantee:

1. **Spectral initialization matrix (`spectralInitMatrix`)**: positive semidefiniteness,
   Hermitian symmetry, and exact Gaussian fourth-moment expectation
   `𝔼[M] = ‖x_s‖² • I_n + x_s x_sᴴ`.
2. **Leading Rayleigh-quotient spectral initializers (`IsSpectralInitializer`)**: universal
   existence in every dimension `n`, nonnegative/positive scaling equivariance, and `‖x_s‖ / 8`
   phase-distance concentration bound at `m ≥ C n log n` samples.
3. **Sun--Qu--Wright region `Z₁` (`sqwRegionZ1`) & `n = 1` global benign landscape**:
   uniform negative second-order directional curvature along `x_s` on `Z₁` at `O(n (log n)³)`
   sample complexity, and almost-sure global second-order benign landscape in dimension `n = 1`.

## Main declarations

* `Optimization.spectralInitMatrix`, `Optimization.spectralInitMatrix_def`,
  `Optimization.posSemidef_spectralInitMatrix`, `Optimization.isHermitian_spectralInitMatrix`,
  `Optimization.integral_spectralInitMatrix_pi_properComplexGaussianMeasure`.
* `Optimization.IsSpectralInitializer`, `Optimization.isSpectralInitializer_def`,
  `Optimization.isSpectralInitializer_iff`, `Optimization.exists_isSpectralInitializer`,
  `Optimization.isSpectralInitializer_smul_nonneg`,
  `Optimization.isSpectralInitializer_smul_iff_of_pos`,
  `Optimization.spectralInitMatrix_opNorm_concentration`,
  `Optimization.spectralInit_phaseDist_le_div_eight`.
* `Optimization.sqwRegionZ1`, `Optimization.sqwRegionZ1_def`, `Optimization.mem_sqwRegionZ1_iff`,
  `Optimization.secondDeriv_phaseQuarticLoss_neg_on_sqwRegionZ1`,
  `Optimization.phaseQuarticLoss_benign_landscape_fin_one`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal Topology

namespace Optimization

private lemma real_smul_euclidean {ι : Type*} (r : ℝ) (x : EuclideanSpace ℂ ι) :
    r • x = (r : ℂ) • x := by ext i; simp [Complex.real_smul]

private lemma single_inner_apply {n : ℕ} (i : Fin n) (y : EuclideanSpace ℂ (Fin n)) :
    ⟪EuclideanSpace.single i (1 : ℂ), y⟫_ℂ = y i := by simp [PiLp.inner_apply, PiLp.single_apply]

private lemma re_ofReal_mul_complex (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by simp

private lemma integrable_re_four_inner {n : ℕ} (u₀ u₁ u₂ u₃ : EuclideanSpace ℂ (Fin n)) :
    Integrable (fun z : Fin n → ℂ ↦ (⟪u₀, WithLp.toLp 2 z⟫_ℂ * star ⟪u₁, WithLp.toLp 2 z⟫_ℂ *
        ⟪u₂, WithLp.toLp 2 z⟫_ℂ * star ⟪u₃, WithLp.toLp 2 z⟫_ℂ).re)
      (properComplexGaussianMeasure (0 : Fin n → ℂ) 1) := by
  simpa only [RCLike.re_eq_complex_re] using
    (four_inner_properComplexGaussianMeasure u₀ u₁ u₂ u₃).1.re

private lemma integral_re_four_inner {n : ℕ} (u₀ u₁ u₂ u₃ : EuclideanSpace ℂ (Fin n)) :
    ∫ z : Fin n → ℂ, (⟪u₀, WithLp.toLp 2 z⟫_ℂ * star ⟪u₁, WithLp.toLp 2 z⟫_ℂ *
        ⟪u₂, WithLp.toLp 2 z⟫_ℂ * star ⟪u₃, WithLp.toLp 2 z⟫_ℂ).re
      ∂properComplexGaussianMeasure (0 : Fin n → ℂ) 1 =
      (⟪u₀, u₁⟫_ℂ * ⟪u₂, u₃⟫_ℂ + ⟪u₀, u₃⟫_ℂ * ⟪u₂, u₁⟫_ℂ).re := by
  simpa only [RCLike.re_eq_complex_re, (four_inner_properComplexGaussianMeasure u₀ u₁ u₂ u₃).2]
    using integral_re (four_inner_properComplexGaussianMeasure u₀ u₁ u₂ u₃).1

private lemma exp_one_lt_three : Real.exp 1 < 3 :=
  Real.exp_one_lt_d9.trans_le (by norm_num)

private lemma half_lt_log_of_two_le {n : ℕ} (hn : 2 ≤ n) : (1 / 2 : ℝ) < Real.log n := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt zero_lt_two]
    have : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
    nlinarith [exp_one_lt_three, Real.exp_pos (1 / 2)]
  exact hlog2.trans_le (Real.log_le_log zero_lt_two (by exact_mod_cast hn))

private lemma five_lt_log_of_243_le {m : ℕ} (hm : (243 : ℝ) ≤ m) : (5 : ℝ) < Real.log m := by
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have hexp5 : Real.exp 5 = (Real.exp 1) ^ 5 := by simp [← Real.exp_nat_mul]
  have h3 := pow_lt_pow_left₀ exp_one_lt_three (Real.exp_pos 1).le (by norm_num : 5 ≠ 0)
  have h243 : (3 : ℝ) ^ 5 = 243 := by norm_num
  linarith

private lemma measureReal_univ_sub_le_of_union {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {A B : Set α} {p : ℝ} (hcov : ∀ x, x ∈ A ∨ x ∈ B)
    (hB : P.real B ≤ p) : 1 - p ≤ P.real A := by
  have h1 : (1 : ℝ) ≤ P.real A + P.real B := (probReal_univ (μ := P)).symm.trans_le
    ((measureReal_mono (μ := P) fun x _ ↦ hcov x).trans (measureReal_union_le A B))
  linarith

private lemma prod_sq_le_pow4_add {a b : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) :
    (a * b) ^ 2 ≤ a ^ 4 + b ^ 4 ∧ a ^ 3 * b ≤ a ^ 4 + b ^ 4 :=
  ⟨by nlinarith [sq_nonneg (a - b), sq_nonneg (a ^ 2 - b ^ 2)],
   by nlinarith [sq_nonneg (a ^ 2 - b ^ 2), mul_nonneg (sq_nonneg a) (sq_nonneg (a - b)),
        sq_nonneg a, sq_nonneg b]⟩

private lemma abs_re_star_mul_le {n : ℕ} (w y u : EuclideanSpace ℂ (Fin n)) :
    |(star ⟪w, y⟫_ℂ * ⟪w, u⟫_ℂ).re| ≤ ‖⟪y, w⟫_ℂ‖ * ‖⟪u, w⟫_ℂ‖ :=
  (Complex.abs_re_le_norm _).trans_eq (by
    rw [norm_mul, norm_star, norm_inner_symm w y, norm_inner_symm w u])

section SpectralInit

open scoped Matrix.Norms.L2Operator

variable {m n : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin n)) (b : Fin m → ℝ)

/-- Spectral initialization matrix `M = (1 / m) • ∑ r, b_r² • (v_r v_rᴴ)`. -/
def spectralInitMatrix : Matrix (Fin n) (Fin n) ℂ :=
  (1 / (m : ℝ)) • ∑ r : Fin m, ((b r) ^ 2 : ℂ) • Matrix.vecMulVec (v r).ofLp (star (v r).ofLp)

/-- Definitional unfolding of `Optimization.spectralInitMatrix`. -/
theorem spectralInitMatrix_def :
    spectralInitMatrix v b =
      (1 / (m : ℝ)) •
        ∑ r : Fin m, ((b r) ^ 2 : ℂ) • Matrix.vecMulVec (v r).ofLp (star (v r).ofLp) := by rfl

/-- Positive semidefiniteness of `spectralInitMatrix v b`. -/
theorem posSemidef_spectralInitMatrix : (spectralInitMatrix v b).PosSemidef := by
  rw [spectralInitMatrix_def]
  have hsum : ∀ s : Finset (Fin m),
      (∑ r ∈ s, ((b r) ^ 2 : ℂ) • Matrix.vecMulVec (v r).ofLp (star (v r).ofLp)).PosSemidef := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa using Matrix.PosSemidef.zero
    | insert r s hr ih =>
      rw [Finset.sum_insert hr]
      have hs : (((b r) ^ 2 : ℂ) • Matrix.vecMulVec (v r).ofLp (star (v r).ofLp)) =
          ((b r) ^ 2) • Matrix.vecMulVec (v r).ofLp (star (v r).ofLp) := by
        ext i j; simp [Complex.real_smul]
      rw [hs]
      exact ((Matrix.posSemidef_vecMulVec_self_star (v r).ofLp).smul (sq_nonneg (b r))).add ih
  exact (hsum Finset.univ).smul (by positivity)

/-- Hermitianness of `spectralInitMatrix v b`. -/
theorem isHermitian_spectralInitMatrix : (spectralInitMatrix v b).IsHermitian :=
  (posSemidef_spectralInitMatrix v b).isHermitian

private lemma re_star_dotProduct_spectralInitMatrix_mulVec (w : EuclideanSpace ℂ (Fin n)) :
    (star w.ofLp ⬝ᵥ (spectralInitMatrix v b *ᵥ w.ofLp)).re =
      (1 / (m : ℝ)) * ∑ r : Fin m, (b r) ^ 2 * ‖⟪v r, w⟫_ℂ‖ ^ 2 := by
  rw [spectralInitMatrix_def, Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul,
    re_ofReal_mul_complex, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine congrArg ((1 / (m : ℝ)) * ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Complex.ofReal_pow, re_ofReal_mul_complex]
  have hvec : star w.ofLp ⬝ᵥ (Matrix.vecMulVec (v r).ofLp (star (v r).ofLp) *ᵥ w.ofLp) =
      star ⟪v r, w⟫_ℂ * ⟪v r, w⟫_ℂ := by
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply, PiLp.inner_apply,
      RCLike.inner_apply, Complex.star_def, map_sum, map_mul, Complex.conj_conj, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hvec, Complex.star_def, Complex.conj_mul']; simp [sq]

/-- Exact Gaussian expectation `𝔼[M] = ‖x_s‖² • 1 + x_s x_sᴴ` for `1 ≤ m`. -/
theorem integral_spectralInitMatrix_pi_properComplexGaussianMeasure (hm : 1 ≤ m)
    (x_s : EuclideanSpace ℂ (Fin n)) :
    ∫ w : Fin m → Fin n → ℂ,
      spectralInitMatrix (fun r ↦ WithLp.toLp 2 (w r))
        (fun r ↦ ‖⟪WithLp.toLp 2 (w r), x_s⟫_ℂ‖)
      ∂Measure.pi (fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin n → ℂ) 1) =
      ((‖x_s‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
        Matrix.vecMulVec x_s.ofLp (star x_s.ofLp) := by
  let : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℂ) := Matrix.l2OpNormedAlgebraReal
  let F : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := fun z ↦
    ((‖⟪WithLp.toLp 2 z, x_s⟫_ℂ‖ ^ 2 : ℝ) : ℂ) • Matrix.vecMulVec z (star z)
  have hF_entry (i j : Fin n) (z : Fin n → ℂ) :
      F z i j = ⟪x_s, WithLp.toLp 2 z⟫_ℂ * star ⟪x_s, WithLp.toLp 2 z⟫_ℂ *
        ⟪EuclideanSpace.single i 1, WithLp.toLp 2 z⟫_ℂ *
        star ⟪EuclideanSpace.single j 1, WithLp.toLp 2 z⟫_ℂ := by
    rw [single_inner_apply, single_inner_apply]; dsimp only [F]
    rw [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
      norm_inner_symm (WithLp.toLp 2 z) x_s, Complex.ofReal_pow, ← Complex.conj_mul',
      ← Complex.star_def]; ring
  have hF_int : Integrable F (properComplexGaussianMeasure (0 : Fin n → ℂ) 1) := by
    have hF_eq : F = fun z ↦ ∑ i : Fin n, ∑ j : Fin n, (F z i j) • Matrix.single i j (1 : ℂ) := by
      ext z a c; conv_lhs => rw [Matrix.matrix_eq_sum_single (F z)]
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
    rw [hF_eq]; refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
    simpa only [← hF_entry i j] using (four_inner_properComplexGaussianMeasure x_s x_s
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).1.smul_const (Matrix.single i j 1)
  have hF_mean : ∫ z, F z ∂properComplexGaussianMeasure (0 : Fin n → ℂ) 1 =
      ((‖x_s‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
        Matrix.vecMulVec x_s.ofLp (star x_s.ofLp) := by
    ext i j
    have hlhs : (∫ z, F z ∂properComplexGaussianMeasure (0 : Fin n → ℂ) 1) i j =
        ∫ z, F z i j ∂properComplexGaussianMeasure (0 : Fin n → ℂ) 1 := by
      let ev : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
        ((LinearMap.proj j : (Fin n → ℂ) →ₗ[ℝ] ℂ).comp
          (LinearMap.proj i : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] (Fin n → ℂ))).toContinuousLinearMap
      exact (ev.integral_comp_comm hF_int).symm
    rw [hlhs]; simp_rw [hF_entry i j]
    have heij : ⟪EuclideanSpace.single i (1 : ℂ), EuclideanSpace.single j 1⟫_ℂ =
        (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
      by_cases hij : i = j <;> simp [PiLp.inner_apply, PiLp.single_apply, Matrix.one_apply, hij]
    rw [(four_inner_properComplexGaussianMeasure x_s x_s
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).2, heij,
      inner_self_eq_norm_sq_to_K, ← inner_conj_symm x_s, single_inner_apply, single_inner_apply]
    simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow, Matrix.add_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, smul_eq_mul]
    ring
  have hfun : (fun w : Fin m → Fin n → ℂ ↦ spectralInitMatrix (fun r ↦ WithLp.toLp 2 (w r))
      (fun r ↦ ‖⟪WithLp.toLp 2 (w r), x_s⟫_ℂ‖)) =
      fun w ↦ (1 / (m : ℝ)) • ∑ r : Fin m, F (w r) := by ext w i j; simp [spectralInitMatrix_def, F]
  rw [hfun, integral_smul,
    integral_sum_pi_const (properComplexGaussianMeasure (0 : Fin n → ℂ) 1) hF_int, hF_mean,
    smul_smul, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)), one_smul]

/-- Scaled leading Rayleigh-quotient spectral initializer `x₀` of `spectralInitMatrix v b`. -/
def IsSpectralInitializer (x₀ : EuclideanSpace ℂ (Fin n)) : Prop :=
  ∃ u₀ : EuclideanSpace ℂ (Fin n), (‖u₀‖ = 1 ∨ n = 0) ∧
    (∀ w : EuclideanSpace ℂ (Fin n), ‖w‖ = 1 →
      (star w.ofLp ⬝ᵥ (spectralInitMatrix v b *ᵥ w.ofLp)).re ≤
        (star u₀.ofLp ⬝ᵥ (spectralInitMatrix v b *ᵥ u₀.ofLp)).re) ∧
    x₀ = Real.sqrt ((1 / (m : ℝ)) * ∑ r : Fin m, (b r) ^ 2) • u₀

/-- Definitional unfolding of `Optimization.IsSpectralInitializer`. -/
theorem isSpectralInitializer_def (x₀ : EuclideanSpace ℂ (Fin n)) :
    IsSpectralInitializer v b x₀ =
      (∃ u₀ : EuclideanSpace ℂ (Fin n), (‖u₀‖ = 1 ∨ n = 0) ∧
        (∀ w : EuclideanSpace ℂ (Fin n), ‖w‖ = 1 →
          (star w.ofLp ⬝ᵥ (spectralInitMatrix v b *ᵥ w.ofLp)).re ≤
            (star u₀.ofLp ⬝ᵥ (spectralInitMatrix v b *ᵥ u₀.ofLp)).re) ∧
        x₀ = Real.sqrt ((1 / (m : ℝ)) * ∑ r : Fin m, (b r) ^ 2) • u₀) := by rfl

@[simp, grind =]
theorem isSpectralInitializer_iff {v : Fin m → EuclideanSpace ℂ (Fin n)} {b : Fin m → ℝ}
    {x₀ : EuclideanSpace ℂ (Fin n)} :
    IsSpectralInitializer v b x₀ ↔
      ∃ u₀ : EuclideanSpace ℂ (Fin n), (‖u₀‖ = 1 ∨ n = 0) ∧
        (∀ w : EuclideanSpace ℂ (Fin n), ‖w‖ = 1 →
          (star w.ofLp ⬝ᵥ (spectralInitMatrix v b *ᵥ w.ofLp)).re ≤
            (star u₀.ofLp ⬝ᵥ (spectralInitMatrix v b *ᵥ u₀.ofLp)).re) ∧
        x₀ = Real.sqrt ((1 / (m : ℝ)) * ∑ r : Fin m, (b r) ^ 2) • u₀ := Iff.rfl

/-- Existence of a spectral initializer `x₀` for arbitrary `v` and `b` in every dimension `n`. -/
theorem exists_isSpectralInitializer :
    ∃ x₀ : EuclideanSpace ℂ (Fin n), IsSpectralInitializer v b x₀ := by
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨0, 0, Or.inr rfl, fun w hw ↦ ?_, by simp⟩; simp [Subsingleton.elim w 0] at hw
  · let q : EuclideanSpace ℂ (Fin n) → ℝ :=
      fun w ↦ (star w.ofLp ⬝ᵥ (spectralInitMatrix v b *ᵥ w.ofLp)).re
    have hq_cont : Continuous q := by
      simp_rw [q, re_star_dotProduct_spectralInitMatrix_mulVec]; fun_prop
    obtain ⟨u₀, hu₀S, hu₀_max⟩ := (isCompact_sphere (0 : EuclideanSpace ℂ (Fin n)) 1).exists_isMaxOn
      ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hn⟩ 1, by simp [PiLp.norm_single]⟩
      hq_cont.continuousOn
    exact ⟨Real.sqrt ((1 / (m : ℝ)) * ∑ r : Fin m, (b r) ^ 2) • u₀,
      u₀, Or.inl (by simpa using hu₀S), fun w hw ↦ hu₀_max (by simpa using hw), rfl⟩

/-- Nonnegative scaling equivariance of `IsSpectralInitializer`. -/
theorem isSpectralInitializer_smul_nonneg {m n : ℕ} {v : Fin m → EuclideanSpace ℂ (Fin n)}
    {b : Fin m → ℝ} {x₀ : EuclideanSpace ℂ (Fin n)} {R : ℝ} (hR : 0 ≤ R)
    (hx₀ : IsSpectralInitializer v b x₀) :
    IsSpectralInitializer v (fun r ↦ R * b r) (R • x₀) := by
  obtain ⟨u₀, hu₀, hmax, rfl⟩ := hx₀
  refine ⟨u₀, hu₀, fun w hw ↦ ?_, ?_⟩
  · simp_rw [re_star_dotProduct_spectralInitMatrix_mulVec, mul_pow]
    have hfac (y : EuclideanSpace ℂ (Fin n)) :
        (1 / (m : ℝ)) * ∑ r : Fin m, R ^ 2 * (b r) ^ 2 * ‖⟪v r, y⟫_ℂ‖ ^ 2 =
          R ^ 2 * ((1 / (m : ℝ)) * ∑ r : Fin m, (b r) ^ 2 * ‖⟪v r, y⟫_ℂ‖ ^ 2) := by
      simp_rw [mul_assoc, ← Finset.mul_sum]; ring
    rw [hfac w, hfac u₀]
    have hmax' := hmax w hw
    rw [re_star_dotProduct_spectralInitMatrix_mulVec,
      re_star_dotProduct_spectralInitMatrix_mulVec] at hmax'
    exact mul_le_mul_of_nonneg_left hmax' (sq_nonneg R)
  · have hsum : (1 / (m : ℝ)) * ∑ r : Fin m, (R * b r) ^ 2 =
        R ^ 2 * ((1 / (m : ℝ)) * ∑ r : Fin m, (b r) ^ 2) := by
      simp_rw [mul_pow, ← Finset.mul_sum]; ring
    rw [hsum, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR, smul_smul]

/-- Positive scaling equivalence of `IsSpectralInitializer`. -/
theorem isSpectralInitializer_smul_iff_of_pos {m n : ℕ} {v : Fin m → EuclideanSpace ℂ (Fin n)}
    {b : Fin m → ℝ} {x₀ : EuclideanSpace ℂ (Fin n)} {R : ℝ} (hR : 0 < R) :
    IsSpectralInitializer v (fun r ↦ R * b r) (R • x₀) ↔ IsSpectralInitializer v b x₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦ isSpectralInitializer_smul_nonneg hR.le h⟩
  have h' := isSpectralInitializer_smul_nonneg (inv_nonneg.mpr hR.le) h
  have hb : (fun r ↦ R⁻¹ * (R * b r)) = b := funext fun r ↦ inv_mul_cancel_left₀ hR.ne' (b r)
  rwa [hb, smul_smul, inv_mul_cancel₀ hR.ne', one_smul] at h'

private lemma herm_bilin_symm {D : Matrix (Fin n) (Fin n) ℂ} (hD : D.IsHermitian)
    (a c : EuclideanSpace ℂ (Fin n)) :
    (star a.ofLp ⬝ᵥ (D *ᵥ c.ofLp)).re = (star c.ofLp ⬝ᵥ (D *ᵥ a.ofLp)).re := by
  have hc : star a.ofLp ⬝ᵥ (D *ᵥ c.ofLp) = star (star c.ofLp ⬝ᵥ (D *ᵥ a.ofLp)) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, map_sum, map_mul,
      Complex.conj_conj, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : D j i = star (D i j) := (hD.apply j i).symm
    simp only [Complex.star_def] at hij; rw [hij]; ring
  rw [hc, Complex.star_def, Complex.conj_re]

private lemma re_star_dotProduct_one_add_vecMulVec (u y : EuclideanSpace ℂ (Fin n)) :
    (star y.ofLp ⬝ᵥ (((1 : Matrix (Fin n) (Fin n) ℂ) +
      Matrix.vecMulVec u.ofLp (star u.ofLp)) *ᵥ y.ofLp)).re = ‖y‖ ^ 2 + ‖⟪u, y⟫_ℂ‖ ^ 2 := by
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, Matrix.one_mulVec]
  have h1 : (star y.ofLp ⬝ᵥ y.ofLp).re = ‖y‖ ^ 2 := by
    have : star y.ofLp ⬝ᵥ y.ofLp = ⟪y, y⟫_ℂ := by
      simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [this, inner_self_eq_norm_sq_to_K]; simp [sq]
  have h2 : (star y.ofLp ⬝ᵥ (Matrix.vecMulVec u.ofLp (star u.ofLp) *ᵥ y.ofLp)).re =
      ‖⟪u, y⟫_ℂ‖ ^ 2 := by
    have hvec : star y.ofLp ⬝ᵥ (Matrix.vecMulVec u.ofLp (star u.ofLp) *ᵥ y.ofLp) =
        star ⟪u, y⟫_ℂ * ⟪u, y⟫_ℂ := by
      simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply, PiLp.inner_apply,
        RCLike.inner_apply, Complex.star_def, map_sum, map_mul, Complex.conj_conj, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hvec, Complex.star_def, Complex.conj_mul']; simp [sq]
  rw [h1, h2]

private lemma spectralInitMatrix_opNorm_failure_unit {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ {n m : ℕ}, 2 ≤ n → 1 ≤ m → C * (n : ℝ) * Real.log n ≤ (m : ℝ) →
      ∀ {u₀ : EuclideanSpace ℂ (Fin n)}, ‖u₀‖ = 1 →
        (Measure.pi fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin n → ℂ) 1).real
          {w : Fin m → Fin n → ℂ | ¬ ‖spectralInitMatrix (fun r ↦ WithLp.toLp 2 (w r))
              (fun r ↦ ‖⟪WithLp.toLp 2 (w r), u₀⟫_ℂ‖) -
              ((1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.vecMulVec u₀.ofLp (star u₀.ofLp))‖ ≤ δ} ≤
          3 / (n : ℝ) ^ 2 := by
  let δ' : ℝ := min δ 1; let ε : ℝ := δ' / 2
  have hδ' : 0 < δ' := lt_min hδ zero_lt_one; have hε : 0 < ε := by positivity
  have hε2 : ε ≤ 2 := by have := min_le_right δ 1; dsimp [ε]; linarith
  obtain ⟨C₀, hC₀, hconc⟩ := pow4_net_concentration_pi (k_log := 1) (k_net := 2)
    le_rfl (by norm_num) (by norm_num) le_rfl (ha₀ := zero_le_one) hε hε2
  refine ⟨max C₀ 486, by positivity, fun {n m} hn hm hC {u₀} hu₀ ↦ ?_⟩
  let μ := properComplexGaussianMeasure (0 : Fin n → ℂ) 1
  let P := Measure.pi (fun _ : Fin m ↦ μ)
  have hlogn := half_lt_log_of_two_le hn
  have hC₀m : C₀ * (n : ℝ) * Real.log n ^ (2 * 1 - 1) ≤ (m : ℝ) := by
    simpa using (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C₀ 486)
      (Nat.cast_nonneg _)) (by linarith)).trans hC
  have h486m : 486 * (n : ℝ) * Real.log n ≤ (m : ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right C₀ 486)
      (Nat.cast_nonneg _)) (by linarith)).trans hC
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_le_m : (n : ℝ) ≤ m := by nlinarith
  have hm243 : (243 : ℝ) ≤ m := by nlinarith
  have hlogm5 := five_lt_log_of_243_le hm243
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let τ : ℝ := max ((3 : ℝ) * Real.log m) 10
  have hτ_eq : τ = 3 * Real.log m := max_eq_left (by linarith)
  obtain ⟨N, hN_mem, hN_cov, hN_card⟩ :=
    exists_quarter_net_complex_submodule (⊤ : Submodule ℝ (EuclideanSpace ℂ (Fin n)))
  let F : EuclideanSpace ℂ (Fin n) → (Fin n → ℂ) → ℝ :=
    fun y z ↦ ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 * ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2
  let mean : EuclideanSpace ℂ (Fin n) → ℝ := fun y ↦ ‖y‖ ^ 2 + ‖⟪u₀, y⟫_ℂ‖ ^ 2
  have hF_four (y : EuclideanSpace ℂ (Fin n)) : F y = fun z ↦
      (⟪u₀, WithLp.toLp 2 z⟫_ℂ * star ⟪u₀, WithLp.toLp 2 z⟫_ℂ *
        ⟪y, WithLp.toLp 2 z⟫_ℂ * star ⟪y, WithLp.toLp 2 z⟫_ℂ).re := funext fun z ↦ by
    dsimp only [F]; simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have hF_int (y : EuclideanSpace ℂ (Fin n)) (_ : y ∈ N) : Integrable (F y) μ := by
    rw [hF_four]; exact integrable_re_four_inner u₀ u₀ y y
  have hF_mean (y : EuclideanSpace ℂ (Fin n)) (_ : y ∈ N) : ∫ z, F y z ∂μ = mean y := by
    rw [hF_four, integral_re_four_inner]
    have h1 : ⟪u₀, u₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu₀]; simp
    have h2 : ⟪y, y⟫_ℂ = ((‖y‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; simp
    have h3 : ⟪u₀, y⟫_ℂ * ⟪y, u₀⟫_ℂ = ((‖⟪u₀, y⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      conv_lhs => rw [← inner_conj_symm y u₀]
      rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]
    rw [h1, one_mul, h2, h3]
    simp only [mean, Complex.add_re, Complex.ofReal_re]
  have hmean_bd (y : EuclideanSpace ℂ (Fin n)) (hy : y ∈ N) : |mean y| ≤ 4 := by
    have hyn := (hN_mem y hy).2
    have hcs : ‖⟪u₀, y⟫_ℂ‖ ≤ 1 :=
      (norm_inner_le_norm (𝕜 := ℂ) u₀ y).trans (by rw [hu₀, one_mul]; exact hyn)
    rw [abs_of_nonneg (by positivity)]; dsimp [mean]
    have hy1 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
    have hcs1 : ‖⟪u₀, y⟫_ℂ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ⟪u₀, y⟫_ℂ]
    linarith
  have hF_sq (y : EuclideanSpace ℂ (Fin n)) (_ : y ∈ N) (z : Fin n → ℂ) :
      (F y z) ^ 2 ≤ 1 * ((‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4 +
        (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4) := by
    dsimp only [F]; nlinarith [sq_nonneg ((‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 2 -
      (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 2)]
  have hF_trunc (τ' : ℝ) (_ : 10 ≤ τ') (y : EuclideanSpace ℂ (Fin n)) (_ : y ∈ N)
      (z : Fin n → ℂ) (hz : ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 ≤ τ') :
      |F y z| ≤ τ' ^ 1 * (1 / 2 + ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) := by
    dsimp only [F]; rw [abs_of_nonneg (by positivity), pow_one]
    nlinarith [sq_nonneg ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖]
  let E_trunc : Set (Fin m → Fin n → ℂ) :=
    {w : Fin m → Fin n → ℂ | ∀ r : Fin m, ‖⟪u₀, WithLp.toLp 2 (w r)⟫_ℂ‖ ^ 2 ≤ τ}
  have hnet_fail := hconc hn hm hC₀m hu₀ (fun y hy ↦ (hN_mem y hy).2) hN_card F mean
    hF_int hF_mean hmean_bd hF_sq hF_trunc
  rw [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num] at hnet_fail
  have htrunc_fail : P.real E_truncᶜ ≤ 1 / (m : ℝ) ^ 2 := by
    refine (measureReal_exists_norm_inner_sq_gt_le hu₀ (by linarith)).trans_eq ?_
    rw [hτ_eq, show -(3 * Real.log m) = ((3 : ℕ) : ℝ) * (-Real.log m) by norm_num,
      Real.exp_nat_mul, Real.exp_neg, Real.exp_log hm_pos]; field_simp [hm_pos.ne']
  let B : Set (Fin m → Fin n → ℂ) :=
    E_truncᶜ ∪ {w : Fin m → Fin n → ℂ | w ∈ E_trunc ∧
      ∃ y ∈ N, ε ≤ |(1 / (m : ℝ)) * ∑ r : Fin m, F y (w r) - mean y|}
  have hB_fail : P.real B ≤ 3 / (n : ℝ) ^ 2 := by
    have hn_pos : (0 : ℝ) < n := by positivity
    have hm_sq := one_div_le_one_div_of_le (sq_pos_of_pos hn_pos)
      (pow_le_pow_left₀ hn_pos.le hn_le_m 2)
    calc P.real B ≤ P.real E_truncᶜ + P.real
          {w : Fin m → Fin n → ℂ | w ∈ E_trunc ∧
            ∃ y ∈ N, ε ≤ |(1 / (m : ℝ)) * ∑ r : Fin m, F y (w r) - mean y|} :=
          measureReal_union_le _ _
      _ ≤ 1 / (m : ℝ) ^ 2 + 2 / (m : ℝ) ^ 2 := add_le_add htrunc_fail hnet_fail
      _ = 3 * (1 / (m : ℝ) ^ 2) := by ring
      _ ≤ 3 * (1 / (n : ℝ) ^ 2) := by gcongr
      _ = 3 / (n : ℝ) ^ 2 := by ring
  refine (measureReal_mono fun w hw ↦ ?_).trans hB_fail
  by_contra hwB
  have hw_net : ∀ y ∈ N, |(1 / (m : ℝ)) * ∑ r : Fin m, F y (w r) - mean y| ≤ ε := by
    intro y hy; by_contra hgt; push Not at hgt
    by_cases hEt : w ∈ E_trunc
    · exact hwB (Or.inr ⟨hEt, y, hy, hgt.le⟩)
    · exact hwB (Or.inl hEt)
  let M := spectralInitMatrix (fun r ↦ WithLp.toLp 2 (w r))
    (fun r ↦ ‖⟪WithLp.toLp 2 (w r), u₀⟫_ℂ‖)
  let D := M - ((1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.vecMulVec u₀.ofLp (star u₀.ofLp))
  have hD_herm : D.IsHermitian := by
    refine (isHermitian_spectralInitMatrix _ _).sub (Matrix.isHermitian_one.add ?_)
    ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  let Q (a c : EuclideanSpace ℂ (Fin n)) : ℝ := (star a.ofLp ⬝ᵥ (D *ᵥ c.ofLp)).re
  have hQ_eval (x : EuclideanSpace ℂ (Fin n)) :
      Q x x = (1 / (m : ℝ)) * ∑ r : Fin m, F x (w r) - mean x := by
    dsimp only [Q, D]
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re,
      re_star_dotProduct_spectralInitMatrix_mulVec, re_star_dotProduct_one_add_vecMulVec]
    congr 1; refine congrArg ((1 / (m : ℝ)) * ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
    rw [norm_inner_symm (WithLp.toLp 2 (w r)) u₀, norm_inner_symm (WithLp.toLp 2 (w r)) x]
  have hQ_bd : ∀ x ∈ (⊤ : Submodule ℝ (EuclideanSpace ℂ (Fin n))), ‖x‖ ≤ 1 → |Q x x| ≤ 2 * ε :=
    abs_symmBilin_le_two_mul_of_quarter_net hN_mem (fun x hx hxn ↦ hN_cov x hx hxn)
      (by fun_prop) (by simp [Q])
      (fun u d ↦ by
        simp only [Q, WithLp.ofLp_sub, star_sub, sub_dotProduct, Matrix.mulVec_sub,
          dotProduct_sub, Complex.sub_re]; ring)
      (fun a c ↦ by
        have hsym := herm_bilin_symm hD_herm a c
        have hadd : Q (a + c) (a + c) = Q a a + Q a c + Q c a + Q c c := by
          simp only [Q, WithLp.ofLp_add, star_add, add_dotProduct, Matrix.mulVec_add,
            dotProduct_add, Complex.add_re]; ring
        have hsub' : Q (a - c) (a - c) = Q a a - Q a c - Q c a + Q c c := by
          simp only [Q, WithLp.ofLp_sub, star_sub, sub_dotProduct, Matrix.mulVec_sub,
            dotProduct_sub, Complex.sub_re]; ring
        change Q a c = (Q (a + c) (a + c) - Q (a - c) (a - c)) / 4
        rw [hadd, hsub', show Q c a = Q a c from hsym.symm]; ring)
      (fun r u z ↦ ⟨by
        simp only [Q, real_smul_euclidean, WithLp.ofLp_smul, star_smul, Complex.star_def,
          Complex.conj_ofReal, smul_dotProduct, smul_eq_mul, re_ofReal_mul_complex],
        by
        simp only [Q, real_smul_euclidean, WithLp.ofLp_smul, Matrix.mulVec_smul,
          dotProduct_smul, smul_eq_mul, re_ofReal_mul_complex]⟩)
      (fun y hy ↦ by rw [hQ_eval y]; exact hw_net y hy)
  exact hw ((l2_opNorm_le_of_isHermitian hD_herm (by positivity)
    (fun x hx ↦ hQ_bd x Submodule.mem_top hx)).trans (by dsimp [ε, δ']; linarith [min_le_left δ 1]))

/-- Spectral initialization matrix concentration (`O(n log n)` sample complexity). -/
theorem spectralInitMatrix_opNorm_concentration {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∃ C_prob > 0,
      ∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → C * (n : ℝ) * Real.log n ≤ (m : ℝ) →
        ∀ x_s : EuclideanSpace ℂ (Fin n),
          1 - C_prob / (n : ℝ) ^ 2 ≤
            (Measure.pi fun _ : Fin m ↦
              properComplexGaussianMeasure (0 : Fin n → ℂ) 1).real
              {w : Fin m → Fin n → ℂ | ‖spectralInitMatrix (fun r ↦ WithLp.toLp 2 (w r))
                  (fun r ↦ ‖⟪WithLp.toLp 2 (w r), x_s⟫_ℂ‖) -
                  (((‖x_s‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
                    Matrix.vecMulVec x_s.ofLp (star x_s.ofLp))‖ ≤ δ * ‖x_s‖ ^ 2} := by
  obtain ⟨C, hC, hfail⟩ := spectralInitMatrix_opNorm_failure_unit hδ
  refine ⟨C, hC, 4, by norm_num, fun {n m} hn hm hCm x_s ↦ ?_⟩
  by_cases hn2 : n ≤ 2
  · have hn4 : (n : ℝ) ^ 2 ≤ 4 := by norm_cast; nlinarith
    have hdiv : (1 : ℝ) ≤ 4 / (n : ℝ) ^ 2 := (one_le_div (by positivity)).mpr hn4
    exact (by linarith : 1 - 4 / (n : ℝ) ^ 2 ≤ 0).trans measureReal_nonneg
  · push Not at hn2
    by_cases hxs : x_s = 0
    · subst hxs
      have huniv : {w : Fin m → Fin n → ℂ | ‖spectralInitMatrix (fun r ↦ WithLp.toLp 2 (w r))
          (fun r ↦ ‖⟪WithLp.toLp 2 (w r), (0 : EuclideanSpace ℂ (Fin n))⟫_ℂ‖) -
          (((‖(0 : EuclideanSpace ℂ (Fin n))‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
            Matrix.vecMulVec (0 : EuclideanSpace ℂ (Fin n)).ofLp
              (star (0 : EuclideanSpace ℂ (Fin n)).ofLp))‖ ≤
          δ * ‖(0 : EuclideanSpace ℂ (Fin n))‖ ^ 2} = Set.univ := by
        ext w; simp [spectralInitMatrix_def]
      rw [huniv, probReal_univ]
      linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg (n : ℝ))]
    · let R := ‖x_s‖; have hR : 0 < R := norm_pos_iff.mpr hxs
      let u₀ := (R⁻¹ : ℝ) • x_s
      have hu₀ : ‖u₀‖ = 1 := by
        dsimp [u₀]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_cancel₀ hR.ne']
      have hxs_eq : x_s = R • u₀ := by simp [u₀, smul_smul, mul_inv_cancel₀ hR.ne']
      let : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℂ) := Matrix.l2OpNormedAlgebraReal
      have hev : {w : Fin m → Fin n → ℂ | ‖spectralInitMatrix (fun r ↦ WithLp.toLp 2 (w r))
          (fun r ↦ ‖⟪WithLp.toLp 2 (w r), x_s⟫_ℂ‖) -
          (((‖x_s‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
            Matrix.vecMulVec x_s.ofLp (star x_s.ofLp))‖ ≤ δ * ‖x_s‖ ^ 2} =
          {w : Fin m → Fin n → ℂ | ‖spectralInitMatrix (fun r ↦ WithLp.toLp 2 (w r))
              (fun r ↦ ‖⟪WithLp.toLp 2 (w r), u₀⟫_ℂ‖) -
              ((1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.vecMulVec u₀.ofLp (star u₀.ofLp))‖ ≤ δ} := by
        ext w; simp only [Set.mem_ofPred_eq]
        have hM : spectralInitMatrix (fun r ↦ WithLp.toLp 2 (w r))
            (fun r ↦ ‖⟪WithLp.toLp 2 (w r), x_s⟫_ℂ‖) =
            (R ^ 2 : ℝ) • spectralInitMatrix (fun r ↦ WithLp.toLp 2 (w r))
              (fun r ↦ ‖⟪WithLp.toLp 2 (w r), u₀⟫_ℂ‖) := by
          ext i j
          simp only [spectralInitMatrix_def, hxs_eq, real_smul_euclidean R u₀, inner_smul_right,
            norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, mul_pow, Matrix.smul_apply,
            Matrix.sum_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul,
            Complex.ofReal_pow]
          simp_rw [mul_assoc, ← Finset.mul_sum]; ring
        have hT : (((‖x_s‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
            Matrix.vecMulVec x_s.ofLp (star x_s.ofLp)) =
            (R ^ 2 : ℝ) • ((1 : Matrix (Fin n) (Fin n) ℂ) +
              Matrix.vecMulVec u₀.ofLp (star u₀.ofLp)) := by
          ext i j
          simp only [hxs_eq, norm_smul, Real.norm_of_nonneg hR.le, hu₀, mul_one, Matrix.add_apply,
            Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
            Complex.real_smul, Complex.ofReal_pow, PiLp.smul_apply, star_mul, Complex.star_def,
            Complex.conj_ofReal]
          ring
        rw [hM, hT, ← smul_sub, norm_smul, Real.norm_of_nonneg (sq_nonneg R),
          show ‖x_s‖ = R from rfl, mul_comm δ (R ^ 2), mul_le_mul_iff_right₀ (sq_pos_of_pos hR)]
      rw [hev]
      refine (by gcongr; norm_num : 1 - 4 / (n : ℝ) ^ 2 ≤ 1 - 3 / (n : ℝ) ^ 2).trans ?_
      exact measureReal_univ_sub_le_of_union _ (fun w ↦ em _) (hfail hn2.le hm hCm hu₀)

private lemma phaseDist_smul_real_nonneg {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (x y : EuclideanSpace ℂ (Fin n)) : phaseDist (r • x) (r • y) = r * phaseDist x y := by
  rw [phaseDist_eq_sqrt, phaseDist_eq_sqrt]
  have h1 : ‖r • x‖ ^ 2 + ‖r • y‖ ^ 2 - 2 * ‖⟪r • x, r • y⟫_ℂ‖ =
      r ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ‖⟪x, y⟫_ℂ‖) := by
    rw [norm_smul, norm_smul, real_smul_euclidean, real_smul_euclidean, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr]
    ring
  rw [h1, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

/-- `‖x_s‖ / 8` phase-distance guarantee for any spectral initializer at `O(n log n)` samples. -/
theorem spectralInit_phaseDist_le_div_eight :
    ∃ C > 0, ∃ C_prob > 0,
      ∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → C * (n : ℝ) * Real.log n ≤ (m : ℝ) →
        ∀ x_s : EuclideanSpace ℂ (Fin n),
          1 - C_prob / (n : ℝ) ^ 2 ≤
            (Measure.pi fun _ : Fin m ↦
              properComplexGaussianMeasure (0 : Fin n → ℂ) 1).real
              {w : Fin m → Fin n → ℂ | ∀ x₀ : EuclideanSpace ℂ (Fin n),
                IsSpectralInitializer (fun r ↦ WithLp.toLp 2 (w r))
                  (fun r ↦ ‖⟪WithLp.toLp 2 (w r), x_s⟫_ℂ‖) x₀ →
                phaseDist x₀ x_s ≤ ‖x_s‖ / 8} := by
  obtain ⟨C₁, hC₁, hfail₁⟩ :=
    spectralInitMatrix_opNorm_failure_unit (by norm_num : (0 : ℝ) < 1 / 400)
  refine ⟨max C₁ 2560000, by positivity, 5, by norm_num, fun {n m} hn hm hCm x_s ↦ ?_⟩
  by_cases hn2 : n ≤ 2
  · have hn4 : (n : ℝ) ^ 2 ≤ 4 := by norm_cast; nlinarith
    have hdiv : (1 : ℝ) ≤ 5 / (n : ℝ) ^ 2 := (one_le_div (by positivity)).mpr (by linarith)
    exact (by linarith : 1 - 5 / (n : ℝ) ^ 2 ≤ 0).trans measureReal_nonneg
  · push Not at hn2
    by_cases hxs : x_s = 0
    · subst hxs
      have huniv : {w : Fin m → Fin n → ℂ | ∀ x₀ : EuclideanSpace ℂ (Fin n),
          IsSpectralInitializer (fun r ↦ WithLp.toLp 2 (w r))
            (fun r ↦ ‖⟪WithLp.toLp 2 (w r), (0 : EuclideanSpace ℂ (Fin n))⟫_ℂ‖) x₀ →
          phaseDist x₀ 0 ≤ ‖(0 : EuclideanSpace ℂ (Fin n))‖ / 8} = Set.univ := by
        ext w; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        rintro x₀ ⟨u₀, _, _, rfl⟩; simp
      rw [huniv, probReal_univ]
      linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 5) (sq_nonneg (n : ℝ))]
    · let R := ‖x_s‖; have hR : 0 < R := norm_pos_iff.mpr hxs
      let u₀ := (R⁻¹ : ℝ) • x_s
      have hu₀ : ‖u₀‖ = 1 := by
        dsimp [u₀]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_cancel₀ hR.ne']
      have hxs_eq : x_s = R • u₀ := by simp [u₀, smul_smul, mul_inv_cancel₀ hR.ne']
      let μ := properComplexGaussianMeasure (0 : Fin n → ℂ) 1
      let P := Measure.pi (fun _ : Fin m ↦ μ)
      have hC₁m : C₁ * (n : ℝ) * Real.log n ≤ (m : ℝ) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C₁ 2560000)
          (Nat.cast_nonneg _)) (Real.log_nonneg (by exact_mod_cast hn))).trans hCm
      have h256m : 2560000 * (n : ℝ) * Real.log n ≤ (m : ℝ) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right C₁ 2560000)
          (Nat.cast_nonneg _)) (Real.log_nonneg (by exact_mod_cast hn))).trans hCm
      let B₁ : Set (Fin m → Fin n → ℂ) :=
        {w : Fin m → Fin n → ℂ | ¬ ‖spectralInitMatrix (fun r ↦ WithLp.toLp 2 (w r))
            (fun r ↦ ‖⟪WithLp.toLp 2 (w r), u₀⟫_ℂ‖) -
            ((1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.vecMulVec u₀.ofLp (star u₀.ofLp))‖ ≤ 1 / 400}
      have hB₁ : P.real B₁ ≤ 3 / (n : ℝ) ^ 2 := hfail₁ hn2.le hm hC₁m hu₀
      let W : Fin m → (Fin n → ℂ) → ℝ := fun _ z ↦ ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 - 1
      have hmgf (s : ℝ) (hs : |s| ≤ 1 / 4) :
          Integrable (fun z ↦ Real.exp (s * (‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 - 1))) μ ∧
          ∫ z, Real.exp (s * (‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 - 1)) ∂μ ≤ Real.exp (2 * s ^ 2) := by
        have hgm := exp_mul_norm_inner_sq_gaussian hu₀ (by linarith [(abs_le.mp hs).2] : s < 1)
        have heq (z : Fin n → ℂ) : Real.exp (s * (‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 - 1)) =
            Real.exp (-s) * Real.exp (s * ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) := by
          rw [mul_sub, mul_one, sub_eq_neg_add, Real.exp_add]
        simp_rw [heq]; refine ⟨hgm.1.const_mul _, ?_⟩
        rw [integral_const_mul, hgm.2]
        have hinv : 1 / (1 - s) ≤ Real.exp (s + 2 * s ^ 2) :=
          calc 1 / (1 - s) ≤ 1 + s + 2 * s ^ 2 :=
                (div_le_iff₀ (by linarith [(abs_le.mp hs).2])).mpr
                  (by nlinarith [sq_nonneg s, (abs_le.mp hs).2])
            _ ≤ Real.exp (s + 2 * s ^ 2) := by linarith [Real.add_one_le_exp (s + 2 * s ^ 2)]
        exact (mul_le_mul_of_nonneg_left hinv (Real.exp_pos _).le).trans_eq
          (by rw [← Real.exp_add]; congr 1; ring)
      let B₂ : Set (Fin m → Fin n → ℂ) :=
        {w : Fin m → Fin n → ℂ | (m : ℝ) / 400 ≤ |∑ r : Fin m, W r (w r)|}
      have hB₂ : P.real B₂ ≤ 2 / (n : ℝ) ^ 2 := by
        have hch := chernoff_abs_sum_pi μ (W := W) (v := fun _ ↦ 2) (t := 1 / 1600)
          (R := (m : ℝ) / 400) (by norm_num)
          (fun _ ↦ hmgf (1 / 1600) (by norm_num))
          (fun _ ↦ by simpa only [neg_sq] using hmgf (-(1 / 1600)) (by norm_num))
        have hexp_le : (∑ _r : Fin m, (2 : ℝ)) * (1 / 1600) ^ 2 - (1 / 1600) * ((m : ℝ) / 400) ≤
            -(2 * Real.log n) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hlogn1 : 1 < Real.log n := by
            rw [Real.lt_log_iff_exp_lt (by positivity)]
            exact exp_one_lt_three.trans_le (by exact_mod_cast hn2)
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith
        refine hch.trans
          ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) zero_le_two).trans_eq ?_)
        rw [show -(2 * Real.log n) = ((2 : ℕ) : ℝ) * (-Real.log n) by norm_num,
          Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by positivity)]; ring
      have hB : P.real (B₁ ∪ B₂) ≤ 5 / (n : ℝ) ^ 2 :=
        (measureReal_union_le B₁ B₂).trans ((add_le_add hB₁ hB₂).trans_eq (by ring))
      refine measureReal_univ_sub_le_of_union P (fun w ↦ ?_) hB
      by_cases hw : w ∈ B₁ ∪ B₂
      · exact Or.inr hw
      · refine Or.inl fun x₀ hx₀ ↦ ?_
        have hw1 : ‖spectralInitMatrix (fun r ↦ WithLp.toLp 2 (w r))
            (fun r ↦ ‖⟪WithLp.toLp 2 (w r), u₀⟫_ℂ‖) -
            ((1 : Matrix (Fin n) (Fin n) ℂ) +
              Matrix.vecMulVec u₀.ofLp (star u₀.ofLp))‖ ≤ 1 / 400 := by
          by_contra h; exact hw (Or.inl h)
        have hw2 : |∑ r : Fin m, W r (w r)| < (m : ℝ) / 400 := by
          by_contra h; push Not at h; exact hw (Or.inr h)
        let x₀' := (R⁻¹ : ℝ) • x₀
        have hx₀' : IsSpectralInitializer (fun r ↦ WithLp.toLp 2 (w r))
            (fun r ↦ ‖⟪WithLp.toLp 2 (w r), u₀⟫_ℂ‖) x₀' := by
          have hb : (fun r ↦ R⁻¹ * ‖⟪WithLp.toLp 2 (w r), x_s⟫_ℂ‖) =
              fun r ↦ ‖⟪WithLp.toLp 2 (w r), u₀⟫_ℂ‖ := by
            ext r; simp only [u₀, real_smul_euclidean, inner_smul_right, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
          rw [← hb]
          exact isSpectralInitializer_smul_nonneg (inv_nonneg.mpr hR.le) hx₀
        obtain ⟨u, hu_or, hmax, hx₀'_eq⟩ := hx₀'
        have hu : ‖u‖ = 1 := hu_or.resolve_right (by omega)
        let M := spectralInitMatrix (fun r ↦ WithLp.toLp 2 (w r))
          (fun r ↦ ‖⟪WithLp.toLp 2 (w r), u₀⟫_ℂ‖)
        let Tgt := (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.vecMulVec u₀.ofLp (star u₀.ofLp)
        let D := M - Tgt
        have hD_err (y : EuclideanSpace ℂ (Fin n)) (hy : ‖y‖ = 1) :
            |(star y.ofLp ⬝ᵥ (D *ᵥ y.ofLp)).re| ≤ 1 / 400 := by
          have h2 : star y.ofLp ⬝ᵥ (D *ᵥ y.ofLp) = ⟪y, WithLp.toLp 2 (D *ᵥ y.ofLp)⟫_ℂ := by
            simp [dotProduct, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
          calc |(star y.ofLp ⬝ᵥ (D *ᵥ y.ofLp)).re|
              ≤ ‖star y.ofLp ⬝ᵥ (D *ᵥ y.ofLp)‖ := Complex.abs_re_le_norm _
            _ = ‖⟪y, WithLp.toLp 2 (D *ᵥ y.ofLp)⟫_ℂ‖ := by rw [h2]
            _ ≤ ‖y‖ * ‖WithLp.toLp 2 (D *ᵥ y.ofLp)‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
            _ ≤ ‖y‖ * (‖D‖ * ‖y‖) :=
                mul_le_mul_of_nonneg_left (D.l2_opNorm_mulVec y) (norm_nonneg y)
            _ ≤ 1 / 400 := by rw [hy, one_mul, mul_one]; exact hw1
        have hray_u₀ : 2 - 1 / 400 ≤ (star u₀.ofLp ⬝ᵥ (M *ᵥ u₀.ofLp)).re := by
          have he := (abs_le.mp (hD_err u₀ hu₀)).1
          have hT : (star u₀.ofLp ⬝ᵥ (Tgt *ᵥ u₀.ofLp)).re = 2 := by
            rw [re_star_dotProduct_one_add_vecMulVec, hu₀, inner_self_eq_norm_sq_to_K, hu₀]
            simp; norm_num
          simp only [D, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at he; linarith
        have hray_u : (star u.ofLp ⬝ᵥ (M *ᵥ u.ofLp)).re ≤ 1 + ‖⟪u₀, u⟫_ℂ‖ ^ 2 + 1 / 400 := by
          have he := (abs_le.mp (hD_err u hu)).2
          have hT : (star u.ofLp ⬝ᵥ (Tgt *ᵥ u.ofLp)).re = 1 + ‖⟪u₀, u⟫_ℂ‖ ^ 2 := by
            rw [re_star_dotProduct_one_add_vecMulVec, hu, one_pow]
          simp only [D, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at he; linarith
        have hinner_sq : 1 - 1 / 200 ≤ ‖⟪u₀, u⟫_ℂ‖ ^ 2 := by linarith [hmax u₀ hu₀]
        have hinner_ge : (997 / 1000 : ℝ) ≤ ‖⟪u₀, u⟫_ℂ‖ := by nlinarith [norm_nonneg ⟪u₀, u⟫_ℂ]
        let s_avg : ℝ := (1 / (m : ℝ)) * ∑ r : Fin m, ‖⟪WithLp.toLp 2 (w r), u₀⟫_ℂ‖ ^ 2
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
        have hs_avg_bd : |s_avg - 1| ≤ 1 / 400 := by
          have heq : s_avg - 1 = (1 / (m : ℝ)) * ∑ r : Fin m, W r (w r) := by
            simp only [s_avg, W, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_one, mul_sub]
            simp_rw [norm_inner_symm (WithLp.toLp 2 (w _)) u₀]
            rw [one_div, inv_mul_cancel₀ hm_pos.ne']
          rw [heq, abs_mul, abs_of_pos (by positivity : 0 < 1 / (m : ℝ))]
          exact (mul_le_mul_of_nonneg_left hw2.le (by positivity)).trans_eq
            (by field_simp [hm_pos.ne'])
        let lam := Real.sqrt s_avg
        have hs_avg_lb : 1 - 1 / 400 ≤ s_avg := by linarith [(abs_le.mp hs_avg_bd).1]
        have hs_avg_ub : s_avg ≤ 1 + 1 / 400 := by linarith [(abs_le.mp hs_avg_bd).2]
        have hlam_ge : (998 / 1000 : ℝ) ≤ lam := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 998 / 1000)]
          exact Real.sqrt_le_sqrt (by norm_num at *; linarith)
        have hdist_u₀ : phaseDist x₀' u₀ ≤ 1 / 8 := by
          have hsq : phaseDist x₀' u₀ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
            rw [hx₀'_eq, phaseDist_sq, norm_smul, hu, mul_one,
              Real.norm_of_nonneg (Real.sqrt_nonneg _), hu₀, one_pow, Real.sq_sqrt (by linarith),
              real_smul_euclidean, inner_smul_left, Complex.conj_ofReal, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_inner_symm u u₀]
            nlinarith
          nlinarith [phaseDist_nonneg x₀' u₀]
        have hx₀_eq : x₀ = R • x₀' := by simp [x₀', smul_smul, mul_inv_cancel₀ hR.ne']
        rw [hx₀_eq, hxs_eq, phaseDist_smul_real_nonneg hR.le]
        calc R * phaseDist x₀' u₀ ≤ R * (1 / 8) := mul_le_mul_of_nonneg_left hdist_u₀ hR.le
          _ = ‖R • u₀‖ / 8 := by
              rw [norm_smul, Real.norm_of_nonneg hR.le, hu₀, mul_one]; ring

end SpectralInit

/-! ### 3. Sun--Qu--Wright Region `Z₁` and `n = 1` Global Benign Landscape -/

section SQWLandscape

/-- Sun--Qu--Wright inner negative-curvature region
`Z₁(α, x_s) = {x | ‖⟪x, x_s⟫_ℂ‖ ≤ α * ‖x_s‖ ^ 2 ∧ ‖x‖ ≤ (1 - α) * ‖x_s‖}`. -/
def sqwRegionZ1 {n : ℕ} (α : ℝ) (x_s : EuclideanSpace ℂ (Fin n)) :
    Set (EuclideanSpace ℂ (Fin n)) :=
  {x | ‖⟪x, x_s⟫_ℂ‖ ≤ α * ‖x_s‖ ^ 2 ∧ ‖x‖ ≤ (1 - α) * ‖x_s‖}

/-- Definitional unfolding of `Optimization.sqwRegionZ1`. -/
theorem sqwRegionZ1_def {n : ℕ} (α : ℝ) (x_s : EuclideanSpace ℂ (Fin n)) :
    sqwRegionZ1 α x_s =
      {x | ‖⟪x, x_s⟫_ℂ‖ ≤ α * ‖x_s‖ ^ 2 ∧ ‖x‖ ≤ (1 - α) * ‖x_s‖} := by rfl

@[simp, grind =]
theorem mem_sqwRegionZ1_iff {n : ℕ} {α : ℝ} {x_s x : EuclideanSpace ℂ (Fin n)} :
    x ∈ sqwRegionZ1 α x_s ↔ ‖⟪x, x_s⟫_ℂ‖ ≤ α * ‖x_s‖ ^ 2 ∧ ‖x‖ ≤ (1 - α) * ‖x_s‖ := Iff.rfl

private lemma secondDeriv_phaseQuarticLoss_unit_expand {n : ℕ}
    (u₀ y : EuclideanSpace ℂ (Fin n)) (c : ℂ) (z : Fin n → ℂ) :
    let w : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 z
    let g : ℂ := ⟪w, u₀⟫_ℂ
    let a : ℝ := (star ⟪w, y⟫_ℂ * g).re
    let b : ℝ := (star ⟪w, y⟫_ℂ * g).im
    4 * ((star ⟪w, c • u₀ + y⟫_ℂ * g).re) ^ 2 +
      2 * (‖⟪w, c • u₀ + y⟫_ℂ‖ ^ 2 - ‖g‖ ^ 2) * ‖g‖ ^ 2 =
      (4 * a ^ 2 + 2 * ‖⟪w, y⟫_ℂ‖ ^ 2 * ‖g‖ ^ 2) - 2 * ‖g‖ ^ 4 +
        c.re * (12 * ‖g‖ ^ 2 * a) - c.im * (4 * ‖g‖ ^ 2 * b) +
        (4 * c.re ^ 2 + 2 * ‖c‖ ^ 2) * ‖g‖ ^ 4 := by
  intro w g a b
  rw [inner_add_right, inner_smul_right]
  have h1 : (star (c * g + ⟪w, y⟫_ℂ) * g).re = c.re * ‖g‖ ^ 2 + a := by
    dsimp only [a]; simp only [star_add, star_mul, Complex.sq_norm, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]; ring
  have h2 : ‖c * g + ⟪w, y⟫_ℂ‖ ^ 2 =
      ‖c‖ ^ 2 * ‖g‖ ^ 2 + 2 * (c.re * a - c.im * b) + ‖⟪w, y⟫_ℂ‖ ^ 2 := by
    dsimp only [a, b]; simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im]; ring
  rw [h1, h2]; ring

private def sqwLin1 {m n : ℕ} (w : Fin m → Fin n → ℂ) (u₀ : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ (1 / (m : ℝ)) * ∑ r : Fin m,
        ‖⟪WithLp.toLp 2 (w r), u₀⟫_ℂ‖ ^ 2 *
          (star ⟪WithLp.toLp 2 (w r), y⟫_ℂ * ⟪WithLp.toLp 2 (w r), u₀⟫_ℂ).re
      map_add' := fun a d ↦ by
        simp only [inner_add_right, star_add, add_mul, mul_add, Complex.add_re,
          Finset.sum_add_distrib]
      map_smul' := fun r a ↦ by
        simp only [real_smul_euclidean, inner_smul_right, star_mul, Complex.star_def,
          Complex.conj_ofReal, RingHom.id_apply, smul_eq_mul]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show (starRingEnd ℂ) ⟪WithLp.toLp 2 (w k), a⟫_ℂ * (r : ℂ) *
            ⟪WithLp.toLp 2 (w k), u₀⟫_ℂ =
          (r : ℂ) * ((starRingEnd ℂ) ⟪WithLp.toLp 2 (w k), a⟫_ℂ *
            ⟪WithLp.toLp 2 (w k), u₀⟫_ℂ) by ring, re_ofReal_mul_complex]
        ring }

private def sqwLin2 {m n : ℕ} (w : Fin m → Fin n → ℂ) (u₀ : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ (1 / (m : ℝ)) * ∑ r : Fin m,
        (1 / 3 : ℝ) * ‖⟪WithLp.toLp 2 (w r), u₀⟫_ℂ‖ ^ 2 *
          (star ⟪WithLp.toLp 2 (w r), y⟫_ℂ * ⟪WithLp.toLp 2 (w r), u₀⟫_ℂ).im
      map_add' := fun a d ↦ by
        simp only [inner_add_right, star_add, add_mul, mul_add, Complex.add_im,
          Finset.sum_add_distrib]
      map_smul' := fun r a ↦ by
        simp only [real_smul_euclidean, inner_smul_right, star_mul, Complex.star_def,
          Complex.conj_ofReal, RingHom.id_apply, smul_eq_mul]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show (starRingEnd ℂ) ⟪WithLp.toLp 2 (w k), a⟫_ℂ * (r : ℂ) *
            ⟪WithLp.toLp 2 (w k), u₀⟫_ℂ =
          (r : ℂ) * ((starRingEnd ℂ) ⟪WithLp.toLp 2 (w k), a⟫_ℂ *
            ⟪WithLp.toLp 2 (w k), u₀⟫_ℂ) by ring, Complex.im_ofReal_mul]
        ring }

private lemma sqwLin1_apply {m n : ℕ} (w : Fin m → Fin n → ℂ) (u₀ y : EuclideanSpace ℂ (Fin n)) :
    sqwLin1 w u₀ y = (1 / (m : ℝ)) * ∑ r : Fin m,
      ‖⟪WithLp.toLp 2 (w r), u₀⟫_ℂ‖ ^ 2 *
        (star ⟪WithLp.toLp 2 (w r), y⟫_ℂ * ⟪WithLp.toLp 2 (w r), u₀⟫_ℂ).re := rfl

private lemma sqwLin2_apply {m n : ℕ} (w : Fin m → Fin n → ℂ) (u₀ y : EuclideanSpace ℂ (Fin n)) :
    sqwLin2 w u₀ y = (1 / (m : ℝ)) * ∑ r : Fin m,
      (1 / 3 : ℝ) * ‖⟪WithLp.toLp 2 (w r), u₀⟫_ℂ‖ ^ 2 *
        (star ⟪WithLp.toLp 2 (w r), y⟫_ℂ * ⟪WithLp.toLp 2 (w r), u₀⟫_ℂ).im := rfl

private def sqwQuadDiff {m n : ℕ} (w : Fin m → Fin n → ℂ)
    (u₀ y : EuclideanSpace ℂ (Fin n)) : ℝ :=
  (1 / (m : ℝ)) * ∑ r : Fin m,
    ((1 / 6 : ℝ) * (4 * ((star ⟪WithLp.toLp 2 (w r), y⟫_ℂ * ⟪WithLp.toLp 2 (w r), u₀⟫_ℂ).re) ^ 2 +
      2 * ‖⟪WithLp.toLp 2 (w r), y⟫_ℂ‖ ^ 2 * ‖⟪WithLp.toLp 2 (w r), u₀⟫_ℂ‖ ^ 2)) -
  (2 / 3 : ℝ) * ‖y‖ ^ 2

private lemma sqwBq_bound {m n : ℕ} (w : Fin m → Fin n → ℂ) (u₀ : EuclideanSpace ℂ (Fin n))
    {W : Submodule ℝ (EuclideanSpace ℂ (Fin n))} {N : Finset (EuclideanSpace ℂ (Fin n))}
    (hmem : ∀ y ∈ N, y ∈ W ∧ ‖y‖ ≤ 1)
    (hcov : ∀ x ∈ W, ‖x‖ ≤ 1 → ∃ y ∈ N, ‖x - y‖ ≤ 1 / 4)
    (hnet : ∀ y ∈ N, |sqwQuadDiff w u₀ y| ≤ 1 / 240) :
    ∀ y ∈ W, ‖y‖ ≤ 1 → |sqwQuadDiff w u₀ y| ≤ 2 * (1 / 240) := by
  let Bq (a d : EuclideanSpace ℂ (Fin n)) : ℝ :=
    (1 / (m : ℝ)) * ∑ r : Fin m,
      ((1 / 6 : ℝ) * (4 * (star ⟪WithLp.toLp 2 (w r), a⟫_ℂ * ⟪WithLp.toLp 2 (w r), u₀⟫_ℂ).re *
          (star ⟪WithLp.toLp 2 (w r), d⟫_ℂ * ⟪WithLp.toLp 2 (w r), u₀⟫_ℂ).re +
        2 * (star ⟪WithLp.toLp 2 (w r), a⟫_ℂ * ⟪WithLp.toLp 2 (w r), d⟫_ℂ).re *
          ‖⟪WithLp.toLp 2 (w r), u₀⟫_ℂ‖ ^ 2)) -
    (2 / 3 : ℝ) * (⟪a, d⟫_ℂ).re
  have hdiag (y : EuclideanSpace ℂ (Fin n)) : Bq y y = sqwQuadDiff w u₀ y := by
    dsimp only [Bq, sqwQuadDiff]; congr 1
    · congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [show (star ⟪WithLp.toLp 2 (w r), y⟫_ℂ * ⟪WithLp.toLp 2 (w r), y⟫_ℂ).re =
        ‖⟪WithLp.toLp 2 (w r), y⟫_ℂ‖ ^ 2 by
          rw [Complex.star_def, Complex.conj_mul']; simp [sq]]; ring
    · rw [show (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 by rw [inner_self_eq_norm_sq_to_K]; simp [sq]]
  have hsym (a d : EuclideanSpace ℂ (Fin n)) : Bq a d = Bq d a := by
    dsimp only [Bq]
    have hsym1 (r : Fin m) :
        (star ⟪WithLp.toLp 2 (w r), a⟫_ℂ * ⟪WithLp.toLp 2 (w r), d⟫_ℂ).re =
        (star ⟪WithLp.toLp 2 (w r), d⟫_ℂ * ⟪WithLp.toLp 2 (w r), a⟫_ℂ).re := by
      rw [← Complex.conj_re, ← Complex.star_def, star_mul, star_star, mul_comm]
    have hsym2 : (⟪a, d⟫_ℂ).re = (⟪d, a⟫_ℂ).re := by rw [← inner_conj_symm a d, Complex.conj_re]
    rw [hsym2]; congr 2; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hsym1 r]; ring
  have hadd_l (a b d : EuclideanSpace ℂ (Fin n)) : Bq (a + b) d = Bq a d + Bq b d := by
    dsimp only [Bq]
    simp only [inner_add_left, inner_add_right, star_add, add_mul, mul_add, Complex.add_re,
      Finset.sum_add_distrib]; ring
  have hsmul_l (r : ℝ) (u d : EuclideanSpace ℂ (Fin n)) : Bq (r • u) d = r * Bq u d := by
    dsimp only [Bq]
    have h1 (x : Fin m) (v : EuclideanSpace ℂ (Fin n)) :
        (star ⟪WithLp.toLp 2 (w x), r • u⟫_ℂ * ⟪WithLp.toLp 2 (w x), v⟫_ℂ).re =
          r * (star ⟪WithLp.toLp 2 (w x), u⟫_ℂ * ⟪WithLp.toLp 2 (w x), v⟫_ℂ).re := by
      rw [real_smul_euclidean, inner_smul_right, star_mul, Complex.star_def,
        Complex.conj_ofReal, show (starRingEnd ℂ) ⟪WithLp.toLp 2 (w x), u⟫_ℂ * (r : ℂ) *
          ⟪WithLp.toLp 2 (w x), v⟫_ℂ =
        (r : ℂ) * ((starRingEnd ℂ) ⟪WithLp.toLp 2 (w x), u⟫_ℂ *
          ⟪WithLp.toLp 2 (w x), v⟫_ℂ) by ring, re_ofReal_mul_complex, ← Complex.star_def]
    have h2 : (⟪r • u, d⟫_ℂ).re = r * (⟪u, d⟫_ℂ).re := by
      rw [real_smul_euclidean, inner_smul_left, Complex.conj_ofReal, re_ofReal_mul_complex]
    simp_rw [h1, h2]
    have hsum_smul : ∑ x : Fin m,
        (1 / 6 : ℝ) *
          (4 * (r * (star ⟪WithLp.toLp 2 (w x), u⟫_ℂ * ⟪WithLp.toLp 2 (w x), u₀⟫_ℂ).re) *
            (star ⟪WithLp.toLp 2 (w x), d⟫_ℂ * ⟪WithLp.toLp 2 (w x), u₀⟫_ℂ).re +
          2 * (r * (star ⟪WithLp.toLp 2 (w x), u⟫_ℂ * ⟪WithLp.toLp 2 (w x), d⟫_ℂ).re) *
            ‖⟪WithLp.toLp 2 (w x), u₀⟫_ℂ‖ ^ 2) =
        r * ∑ x : Fin m,
          (1 / 6 : ℝ) *
            (4 * (star ⟪WithLp.toLp 2 (w x), u⟫_ℂ * ⟪WithLp.toLp 2 (w x), u₀⟫_ℂ).re *
              (star ⟪WithLp.toLp 2 (w x), d⟫_ℂ * ⟪WithLp.toLp 2 (w x), u₀⟫_ℂ).re +
            2 * (star ⟪WithLp.toLp 2 (w x), u⟫_ℂ * ⟪WithLp.toLp 2 (w x), d⟫_ℂ).re *
              ‖⟪WithLp.toLp 2 (w x), u₀⟫_ℂ‖ ^ 2) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_smul]; ring
  have hsub_l (a b d : EuclideanSpace ℂ (Fin n)) : Bq (a - b) d = Bq a d - Bq b d := by
    rw [sub_eq_add_neg, show -b = (-1 : ℝ) • b by simp, hadd_l, hsmul_l]; ring
  have hadd_r (a b d : EuclideanSpace ℂ (Fin n)) : Bq a (b + d) = Bq a b + Bq a d := by
    rw [hsym, hadd_l, hsym b a, hsym d a]
  have hsub_r (a b d : EuclideanSpace ℂ (Fin n)) : Bq a (b - d) = Bq a b - Bq a d := by
    rw [hsym, hsub_l, hsym b a, hsym d a]
  have hall := abs_symmBilin_le_two_mul_of_quarter_net hmem hcov
    (by dsimp [Bq]; fun_prop) (by simp [Bq])
    (fun u d ↦ by rw [hsub_l, hsub_r, hsym d u]; ring)
    (fun a d ↦ by rw [hadd_l, hadd_r, hadd_r, hsub_l, hsub_r, hsub_r, hsym d a]; ring)
    (fun r u d ↦ ⟨hsmul_l r u d, by rw [hsym u (r • d), hsmul_l, hsym u d]⟩)
    (fun y hy ↦ by rw [hdiag y]; exact hnet y hy)
  exact fun y hy hyn ↦ by rw [← hdiag y]; exact hall y hy hyn

/-- Uniform negative curvature of `phaseQuarticLoss` along `x_s` on the Sun--Qu--Wright region
`sqwRegionZ1 α x_s` at `O(n (log n)³)` sample complexity. -/
theorem secondDeriv_phaseQuarticLoss_neg_on_sqwRegionZ1 :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∃ C_prob > 0,
      ∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → C * (n : ℝ) * (Real.log n) ^ 3 ≤ (m : ℝ) →
        ∀ x_s : EuclideanSpace ℂ (Fin n),
          1 - C_prob / (m : ℝ) ≤
            (Measure.pi fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin n → ℂ) 1).real
              {w : Fin m → Fin n → ℂ | ∀ x ∈ sqwRegionZ1 α x_s,
                secondDeriv (phaseQuarticLoss (fun k ↦ WithLp.toLp 2 (w k))
                  (fun k ↦ ‖⟪WithLp.toLp 2 (w k), x_s⟫_ℂ‖)) x x_s ≤ -α * ‖x_s‖ ^ 4} := by
  obtain ⟨Cq, _, hCq⟩ := pow4_net_concentration_pi (k_log := 1) (k_net := 1)
    le_rfl (by norm_num) le_rfl (by norm_num) (ha₀ := zero_le_one)
    (by norm_num : (0 : ℝ) < 1 / 240) (by norm_num : (1 / 240 : ℝ) ≤ 2)
  obtain ⟨Cl, _, hCl⟩ := pow4_net_concentration_pi (k_log := 2) (k_net := 1)
    (by norm_num) le_rfl le_rfl (by norm_num) (ha₀ := zero_le_one)
    (by norm_num : (0 : ℝ) < 1 / 480) (by norm_num : (1 / 480 : ℝ) ≤ 2)
  refine ⟨1 / 20, ⟨by norm_num, by norm_num⟩, max (4 * Cq) Cl, by positivity, 9607, by norm_num,
    fun {n m} hn hm hCm x_s ↦ ?_⟩
  let μ := properComplexGaussianMeasure (0 : Fin n → ℂ) 1
  let P := Measure.pi (fun _ : Fin m ↦ μ)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  by_cases hxs : x_s = 0
  · subst hxs
    have huniv : {w : Fin m → Fin n → ℂ | ∀ x ∈ sqwRegionZ1 (1 / 20) (0 : EuclideanSpace ℂ (Fin n)),
        secondDeriv (phaseQuarticLoss (fun k ↦ WithLp.toLp 2 (w k))
          (fun k ↦ ‖⟪WithLp.toLp 2 (w k), (0 : EuclideanSpace ℂ (Fin n))⟫_ℂ‖)) x 0 ≤
          -(1 / 20 : ℝ) * ‖(0 : EuclideanSpace ℂ (Fin n))‖ ^ 4} = Set.univ := by
      ext w; simp [secondDeriv_phaseQuarticLoss]
    rw [huniv, probReal_univ]; linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 9607) hm_pos.le]
  · let R : ℝ := ‖x_s‖
    have hR : 0 < R := norm_pos_iff.mpr hxs
    let u₀ : EuclideanSpace ℂ (Fin n) := (R⁻¹ : ℝ) • x_s
    have hu₀ : ‖u₀‖ = 1 := by
      dsimp [u₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_cancel₀ hR.ne']
    have hxs_eq : x_s = R • u₀ := by simp [u₀, smul_smul, mul_inv_cancel₀ hR.ne']
    have hreduce (w : Fin m → Fin n → ℂ)
        (hu_ok : ∀ x' ∈ sqwRegionZ1 (1 / 20) u₀,
          secondDeriv (phaseQuarticLoss (fun k ↦ WithLp.toLp 2 (w k))
            (fun k ↦ ‖⟪WithLp.toLp 2 (w k), u₀⟫_ℂ‖)) x' u₀ ≤ -(1 / 20 : ℝ)) :
        ∀ x ∈ sqwRegionZ1 (1 / 20) x_s,
          secondDeriv (phaseQuarticLoss (fun k ↦ WithLp.toLp 2 (w k))
            (fun k ↦ ‖⟪WithLp.toLp 2 (w k), x_s⟫_ℂ‖)) x x_s ≤ -(1 / 20 : ℝ) * ‖x_s‖ ^ 4 := by
      intro x hx
      let x' : EuclideanSpace ℂ (Fin n) := (R⁻¹ : ℝ) • x
      have hx' : x' ∈ sqwRegionZ1 (1 / 20) u₀ := by
        rw [mem_sqwRegionZ1_iff] at hx ⊢; have hR_eq : ‖x_s‖ = R := rfl
        refine ⟨?_, ?_⟩
        · rw [hu₀, one_pow, mul_one]; dsimp only [x', u₀]
          rw [real_smul_euclidean (R⁻¹), real_smul_euclidean (R⁻¹), inner_smul_left,
            inner_smul_right, Complex.conj_ofReal, norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
          have h1 := mul_le_mul_of_nonneg_left hx.1 (sq_nonneg R⁻¹); rw [hR_eq] at h1
          have hc1 : R⁻¹ * (R⁻¹ * ‖⟪x, x_s⟫_ℂ‖) = R⁻¹ ^ 2 * ‖⟪x, x_s⟫_ℂ‖ := by ring
          have hc2 : R⁻¹ ^ 2 * ((1 / 20 : ℝ) * R ^ 2) = 1 / 20 := by field_simp [hR.ne']
          linarith
        · rw [hu₀, mul_one]; dsimp only [x']
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
          have h1 := mul_le_mul_of_nonneg_left hx.2 (inv_nonneg.mpr hR.le); rw [hR_eq] at h1
          have hc : R⁻¹ * ((1 - 1 / 20 : ℝ) * R) = 1 - 1 / 20 := by field_simp [hR.ne']
          linarith
      have hsd_scale :
          secondDeriv (phaseQuarticLoss (fun k ↦ WithLp.toLp 2 (w k))
            (fun k ↦ ‖⟪WithLp.toLp 2 (w k), x_s⟫_ℂ‖)) x x_s =
          R ^ 4 * secondDeriv (phaseQuarticLoss (fun k ↦ WithLp.toLp 2 (w k))
            (fun k ↦ ‖⟪WithLp.toLp 2 (w k), u₀⟫_ℂ‖)) x' u₀ := by
        have hx_eq : x = R • x' := by simp [x', smul_smul, mul_inv_cancel₀ hR.ne']
        rw [secondDeriv_phaseQuarticLoss, secondDeriv_phaseQuarticLoss,
          ← mul_assoc, mul_comm (R ^ 4), mul_assoc, Finset.mul_sum (s := Finset.univ) (a := R ^ 4)]
        refine congrArg ((1 / (m : ℝ)) * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
        rw [hx_eq, hxs_eq, real_smul_euclidean R x', real_smul_euclidean R u₀,
          inner_smul_right, inner_smul_right, star_mul, Complex.star_def, Complex.conj_ofReal,
          norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
        simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [hsd_scale, show ‖x_s‖ = R from rfl]
      linarith [mul_le_mul_of_nonneg_left (hu_ok x' hx') (pow_nonneg hR.le 4)]
    have hg4_mom := norm_inner_even_pow_gaussian hu₀ 2
    have hg8_mom := norm_inner_even_pow_gaussian hu₀ 4
    let B₀ : Set (Fin m → Fin n → ℂ) := {w : Fin m → Fin n → ℂ |
      1 / 20 ≤ |(1 / (m : ℝ)) * ∑ k : Fin m, (‖⟪u₀, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2) ^ 2 - 2|}
    have hB₀ : P.real B₀ ≤ 9600 / (m : ℝ) := by
      have h8i : Integrable (fun z : Fin n → ℂ ↦ ((‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 2) ^ 2) μ := by
        simpa only [← pow_mul] using hg8_mom.1
      have hch := chebyshev_avg_pi μ hm hg4_mom.1.aestronglyMeasurable h8i
        (by norm_num : (0 : ℝ) < 1 / 20)
      have h8m : ∫ z : Fin n → ℂ, ((‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 2) ^ 2 ∂μ = 24 := by
        simpa only [← pow_mul] using hg8_mom.2.trans (by norm_num)
      rw [hg4_mom.2, h8m] at hch; exact hch.trans_eq (by norm_num; ring)
    rcases eq_or_lt_of_le hn with rfl | hn2
    · refine measureReal_univ_sub_le_of_union P (fun w ↦ ?_) (hB₀.trans (by gcongr; norm_num))
      by_cases hwB₀ : w ∈ B₀
      · exact Or.inr hwB₀
      · refine Or.inl (hreduce w fun x' hx' ↦ ?_)
        have hw_g4 : 39 / 20 ≤
            (1 / (m : ℝ)) * ∑ k : Fin m, (‖⟪u₀, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2) ^ 2 := by
          simp only [B₀, Set.mem_ofPred_eq, not_le] at hwB₀; linarith [(abs_lt.mp hwB₀).1]
        let c : ℂ := ⟪u₀, x'⟫_ℂ
        have hx'_eq : x' = c • u₀ := by
          ext i; rcases Subsingleton.elim i 0 with rfl
          have hu1_sq : ‖u₀ 0‖ ^ 2 = 1 := by
            have h := congrArg (· ^ 2) hu₀
            rwa [PiLp.norm_sq_eq_of_L2, Finset.univ_unique, Fin.default_eq_zero,
              Finset.sum_singleton, one_pow] at h
          have hu1 : ‖u₀ 0‖ = 1 :=
            (sq_eq_one_iff.mp hu1_sq).resolve_right (by linarith [norm_nonneg (u₀ 0)])
          simp only [c, PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero,
            Finset.sum_singleton, RCLike.inner_apply, PiLp.smul_apply, smul_eq_mul]
          have hnorm_sq : star (u₀ 0) * u₀ 0 = 1 := by
            rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hu1]; simp
          simp only [Complex.star_def] at hnorm_sq ⊢
          linear_combination -x'.ofLp 0 * hnorm_sq
        have hc_norm : ‖c‖ ≤ 1 / 20 := by
          have := (mem_sqwRegionZ1_iff.mp hx').1
          rwa [hu₀, one_pow, mul_one, norm_inner_symm] at this
        have hc_sq : ‖c‖ ^ 2 ≤ 1 / 400 := by
          have := pow_le_pow_left₀ (norm_nonneg c) hc_norm 2; norm_num at this; exact this
        rw [secondDeriv_phaseQuarticLoss]
        have hterm (k : Fin m) :
            4 * ((star ⟪WithLp.toLp 2 (w k), x'⟫_ℂ * ⟪WithLp.toLp 2 (w k), u₀⟫_ℂ).re) ^ 2 +
              2 * (‖⟪WithLp.toLp 2 (w k), x'⟫_ℂ‖ ^ 2 - ‖⟪WithLp.toLp 2 (w k), u₀⟫_ℂ‖ ^ 2) *
                ‖⟪WithLp.toLp 2 (w k), u₀⟫_ℂ‖ ^ 2 ≤
            (6 * (1 / 400 : ℝ) - 2) * (‖⟪u₀, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2) ^ 2 := by
          have h0 := secondDeriv_phaseQuarticLoss_unit_expand u₀ 0 c (w k); dsimp only at h0
          simp only [add_zero, inner_zero_right, star_zero, zero_mul, Complex.zero_re,
            Complex.zero_im, zero_pow two_ne_zero, mul_zero, norm_zero] at h0
          rw [hx'_eq, h0, norm_inner_symm (WithLp.toLp 2 (w k)) u₀]
          have hcre : c.re ^ 2 ≤ ‖c‖ ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm c) 2
          nlinarith only [hc_sq, hcre, sq_nonneg (‖⟪u₀, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2)]
        calc (1 / (m : ℝ)) * ∑ k : Fin m, _
            ≤ (1 / (m : ℝ)) * ∑ k : Fin m,
                (6 * (1 / 400 : ℝ) - 2) * (‖⟪u₀, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2) ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm k) (by positivity)
          _ = (6 * (1 / 400 : ℝ) - 2) *
                ((1 / (m : ℝ)) * ∑ k : Fin m, (‖⟪u₀, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2) ^ 2) := by
              rw [← Finset.mul_sum]; ring
          _ ≤ (6 * (1 / 400 : ℝ) - 2) * (39 / 20) := by nlinarith only [hw_g4]
          _ ≤ -(1 / 20 : ℝ) := by norm_num
    · have hlogn_half : (1 / 2 : ℝ) < Real.log n := half_lt_log_of_two_le (Nat.succ_le_of_lt hn2)
      have hlogn_le : Real.log n ≤ 4 * (Real.log n) ^ 3 := by
        have hsq : (1 / 4 : ℝ) ≤ (Real.log n) ^ 2 := by nlinarith only [hlogn_half]
        have hnn : 0 ≤ Real.log n := by linarith only [hlogn_half]
        have hm1 := mul_le_mul_of_nonneg_right hsq hnn
        linarith only [hm1]
      have hCqm : Cq * (n : ℝ) * (Real.log n) ^ (2 * 1 - 1) ≤ (m : ℝ) := by
        calc Cq * (n : ℝ) * (Real.log n) ^ (2 * 1 - 1)
            = Cq * (n : ℝ) * Real.log n := by simp
          _ ≤ Cq * (n : ℝ) * (4 * (Real.log n) ^ 3) :=
              mul_le_mul_of_nonneg_left hlogn_le (by positivity)
          _ = (4 * Cq) * (n : ℝ) * (Real.log n) ^ 3 := by ring
          _ ≤ max (4 * Cq) Cl * (n : ℝ) * (Real.log n) ^ 3 := by
              gcongr; exact le_max_left _ _
          _ ≤ (m : ℝ) := hCm
      have hClm : Cl * (n : ℝ) * (Real.log n) ^ (2 * 2 - 1) ≤ (m : ℝ) := by
        calc Cl * (n : ℝ) * (Real.log n) ^ (2 * 2 - 1)
            ≤ max (4 * Cq) Cl * (n : ℝ) * (Real.log n) ^ 3 := by
              gcongr; exact le_max_right _ _
          _ ≤ (m : ℝ) := hCm
      let K : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := Submodule.span ℂ {u₀}
      let W : Submodule ℝ (EuclideanSpace ℂ (Fin n)) := Kᗮ.restrictScalars ℝ
      have hW_iff (y : EuclideanSpace ℂ (Fin n)) : y ∈ W ↔ ⟪u₀, y⟫_ℂ = 0 := by
        change y ∈ Kᗮ ↔ ⟪u₀, y⟫_ℂ = 0
        refine ⟨fun hy ↦ hy u₀ (Submodule.subset_span rfl), fun hy v hv ↦ ?_⟩
        refine Submodule.span_induction ?_ (by simp)
          (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
          (fun r a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hv
        rintro _ rfl; exact hy
      obtain ⟨N, hN_mem, hN_cov, hN_card⟩ := exists_quarter_net_complex_submodule W
      let τ : ℝ := max ((2 : ℝ) * Real.log m) 10
      let E_trunc : Set (Fin m → Fin n → ℂ) :=
        {w : Fin m → Fin n → ℂ | ∀ r : Fin m, ‖⟪u₀, WithLp.toLp 2 (w r)⟫_ℂ‖ ^ 2 ≤ τ}
      have htrunc_fail : P.real E_truncᶜ ≤ 1 / (m : ℝ) := by
        refine (measureReal_exists_norm_inner_sq_gt_le hu₀
          (by linarith [le_max_right ((2 : ℝ) * Real.log m) 10])).trans ?_
        have h2log : 2 * Real.log m ≤ τ := le_max_left _ _
        have hexp : Real.exp (-τ) ≤ 1 / (m : ℝ) ^ 2 :=
          (Real.exp_le_exp.mpr (neg_le_neg h2log)).trans_eq (by
            rw [show -(2 * Real.log m) = ((2 : ℕ) : ℝ) * (-Real.log m) by norm_num,
              Real.exp_nat_mul, Real.exp_neg, Real.exp_log hm_pos]; field_simp [hm_pos.ne'])
        calc (m : ℝ) * Real.exp (-τ) ≤ (m : ℝ) * (1 / (m : ℝ) ^ 2) := by gcongr
          _ = 1 / (m : ℝ) := by field_simp [hm_pos.ne']
      let Fq : EuclideanSpace ℂ (Fin n) → (Fin n → ℂ) → ℝ := fun y z ↦
        (1 / 6 : ℝ) * (4 * ((star ⟪WithLp.toLp 2 z, y⟫_ℂ * ⟪WithLp.toLp 2 z, u₀⟫_ℂ).re) ^ 2 +
          2 * ‖⟪WithLp.toLp 2 z, y⟫_ℂ‖ ^ 2 * ‖⟪WithLp.toLp 2 z, u₀⟫_ℂ‖ ^ 2)
      let mq : EuclideanSpace ℂ (Fin n) → ℝ := fun y ↦ (2 / 3 : ℝ) * ‖y‖ ^ 2
      have hFq_four (y : EuclideanSpace ℂ (Fin n)) : Fq y = fun z ↦
          (1 / 3 : ℝ) * (⟪y, WithLp.toLp 2 z⟫_ℂ * star ⟪u₀, WithLp.toLp 2 z⟫_ℂ *
            ⟪y, WithLp.toLp 2 z⟫_ℂ * star ⟪u₀, WithLp.toLp 2 z⟫_ℂ).re +
          (2 / 3 : ℝ) * (⟪y, WithLp.toLp 2 z⟫_ℂ * star ⟪y, WithLp.toLp 2 z⟫_ℂ *
            ⟪u₀, WithLp.toLp 2 z⟫_ℂ * star ⟪u₀, WithLp.toLp 2 z⟫_ℂ).re := funext fun z ↦ by
        dsimp only [Fq]
        rw [show ⟪WithLp.toLp 2 z, y⟫_ℂ = star ⟪y, WithLp.toLp 2 z⟫_ℂ from
            (inner_conj_symm _ _).symm,
          show ⟪WithLp.toLp 2 z, u₀⟫_ℂ = star ⟪u₀, WithLp.toLp 2 z⟫_ℂ from
            (inner_conj_symm _ _).symm, star_star, norm_star, norm_star]
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
      have hFq_int (y : EuclideanSpace ℂ (Fin n)) (_ : y ∈ N) : Integrable (Fq y) μ := by
        rw [hFq_four]; exact ((integrable_re_four_inner y u₀ y u₀).const_mul _).add
          ((integrable_re_four_inner y y u₀ u₀).const_mul _)
      have hFq_mean (y : EuclideanSpace ℂ (Fin n)) (hy : y ∈ N) : ∫ z, Fq y z ∂μ = mq y := by
        rw [hFq_four, integral_add ((integrable_re_four_inner y u₀ y u₀).const_mul _)
            ((integrable_re_four_inner y y u₀ u₀).const_mul _),
          integral_const_mul, integral_const_mul, integral_re_four_inner, integral_re_four_inner]
        have hyu : ⟪u₀, y⟫_ℂ = 0 := (hW_iff y).mp (hN_mem y hy).1
        have huy : ⟪y, u₀⟫_ℂ = 0 := by rw [← inner_conj_symm, hyu, map_zero]
        have huu : ⟪u₀, u₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu₀]; simp
        have hyy : ⟪y, y⟫_ℂ = ((‖y‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; simp
        rw [huy, hyu, huu, hyy]; simp [mq, -Complex.ofReal_pow]
      have hmq_bd (y : EuclideanSpace ℂ (Fin n)) (hy : y ∈ N) : |mq y| ≤ 4 := by
        have hyn := (hN_mem y hy).2
        rw [abs_of_nonneg (by positivity)]; dsimp [mq]; nlinarith only [hyn, norm_nonneg y]
      have hFq_le_prod (y : EuclideanSpace ℂ (Fin n)) (z : Fin n → ℂ) :
          Fq y z ≤ ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 * ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 := by
        have hre : ((starRingEnd ℂ) ⟪WithLp.toLp 2 z, y⟫_ℂ * ⟪WithLp.toLp 2 z, u₀⟫_ℂ).re ^ 2 ≤
            ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 * ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 := by
          rw [← Complex.star_def, ← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) (abs_re_star_mul_le _ _ _) 2).trans_eq (by ring)
        dsimp [Fq]
        rw [norm_inner_symm (WithLp.toLp 2 z) y, norm_inner_symm (WithLp.toLp 2 z) u₀]
        linarith only [hre]
      have hFq_sq (y : EuclideanSpace ℂ (Fin n)) (_ : y ∈ N) (z : Fin n → ℂ) :
          (Fq y z) ^ 2 ≤
            1 * ((‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4 + (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4) := by
        have hp := (prod_sq_le_pow4_add (sq_nonneg ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖)
          (sq_nonneg ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖)).1
        exact ((pow_le_pow_left₀ (by dsimp [Fq]; positivity) (hFq_le_prod y z) 2).trans hp).trans_eq
          (one_mul _).symm
      have hFq_trunc (τ' : ℝ) (hτ' : 10 ≤ τ') (y : EuclideanSpace ℂ (Fin n)) (_ : y ∈ N)
          (z : Fin n → ℂ) (hz : ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 ≤ τ') :
          |Fq y z| ≤ τ' ^ 1 * (1 / 2 + ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) := by
        rw [abs_of_nonneg (by dsimp [Fq]; positivity), pow_one]
        have h1 := (hFq_le_prod y z).trans (mul_le_mul_of_nonneg_right hz (sq_nonneg _))
        linarith only [h1, hτ']
      have hq_fail := hCq hn2 hm hCqm hu₀ (fun y hy ↦ (hN_mem y hy).2) hN_card Fq mq
        hFq_int hFq_mean hmq_bd hFq_sq hFq_trunc
      rw [show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num, pow_one] at hq_fail
      let Fl1 : EuclideanSpace ℂ (Fin n) → (Fin n → ℂ) → ℝ := fun y z ↦
        ‖⟪WithLp.toLp 2 z, u₀⟫_ℂ‖ ^ 2 *
          (star ⟪WithLp.toLp 2 z, y⟫_ℂ * ⟪WithLp.toLp 2 z, u₀⟫_ℂ).re
      let Fl2 : EuclideanSpace ℂ (Fin n) → (Fin n → ℂ) → ℝ := fun y z ↦
        (1 / 3 : ℝ) * ‖⟪WithLp.toLp 2 z, u₀⟫_ℂ‖ ^ 2 *
          (star ⟪WithLp.toLp 2 z, y⟫_ℂ * ⟪WithLp.toLp 2 z, u₀⟫_ℂ).im
      have hFl1_four (y : EuclideanSpace ℂ (Fin n)) : Fl1 y = fun z ↦
          (⟪y, WithLp.toLp 2 z⟫_ℂ * star ⟪u₀, WithLp.toLp 2 z⟫_ℂ *
            ⟪u₀, WithLp.toLp 2 z⟫_ℂ * star ⟪u₀, WithLp.toLp 2 z⟫_ℂ).re := funext fun z ↦ by
        dsimp only [Fl1]
        rw [show ⟪WithLp.toLp 2 z, y⟫_ℂ = star ⟪y, WithLp.toLp 2 z⟫_ℂ from
            (inner_conj_symm _ _).symm,
          show ⟪WithLp.toLp 2 z, u₀⟫_ℂ = star ⟪u₀, WithLp.toLp 2 z⟫_ℂ from
            (inner_conj_symm _ _).symm,
          star_star, norm_star]
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
      have hFl2_eq (y : EuclideanSpace ℂ (Fin n)) (z : Fin n → ℂ) :
          Fl2 y z = -(1 / 3 : ℝ) * Fl1 ((-Complex.I) • y) z := by
        dsimp only [Fl2, Fl1]
        rw [inner_smul_right, star_mul, Complex.star_def, map_neg, Complex.conj_I, neg_neg]
        simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
      have hFl1_int (y : EuclideanSpace ℂ (Fin n)) : Integrable (Fl1 y) μ := by
        rw [hFl1_four]; exact integrable_re_four_inner y u₀ u₀ u₀
      have hFl1_mean_of_orth {y : EuclideanSpace ℂ (Fin n)} (hy : ⟪u₀, y⟫_ℂ = 0) :
          ∫ z, Fl1 y z ∂μ = 0 := by
        rw [hFl1_four, integral_re_four_inner,
          show ⟪y, u₀⟫_ℂ = 0 by rw [← inner_conj_symm, hy, map_zero]]; simp
      have hFl1_sq (y : EuclideanSpace ℂ (Fin n)) (z : Fin n → ℂ) :
          (Fl1 y z) ^ 2 ≤
            1 * ((‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4 + (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4) := by
        have hre : ((star ⟪WithLp.toLp 2 z, y⟫_ℂ * ⟪WithLp.toLp 2 z, u₀⟫_ℂ).re) ^ 2 ≤
            ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 * ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 := by
          rw [← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) (abs_re_star_mul_le _ _ _) 2).trans_eq (by ring)
        have hsq : (Fl1 y z) ^ 2 ≤
            (‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 3 * ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 := by
          dsimp only [Fl1]; rw [norm_inner_symm (WithLp.toLp 2 z) u₀, mul_pow]
          exact (mul_le_mul_of_nonneg_left hre (sq_nonneg _)).trans_eq (by ring)
        exact (hsq.trans (prod_sq_le_pow4_add (sq_nonneg _) (sq_nonneg _)).2).trans_eq
          (one_mul _).symm
      have hFl1_trunc (τ' : ℝ) (hτ' : 10 ≤ τ') (y : EuclideanSpace ℂ (Fin n)) (z : Fin n → ℂ)
          (hz : ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 ≤ τ') :
          |Fl1 y z| ≤ τ' ^ 2 * (1 / 2 + ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) := by
        dsimp only [Fl1]
        rw [norm_inner_symm (WithLp.toLp 2 z) u₀, abs_mul, abs_of_nonneg (sq_nonneg _)]
        have h1 : ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ≤ 1 / 2 + ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 := by
          nlinarith only [sq_nonneg (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ - 1 / 2)]
        have h2 : ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ≤ τ' := by
          nlinarith only [hz, hτ', norm_nonneg ⟪u₀, WithLp.toLp 2 z⟫_ℂ]
        have h3 : ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ * ‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ≤
            τ' * (1 / 2 + ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) :=
          (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans
            ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))
        exact (mul_le_mul hz (abs_re_star_mul_le _ _ _) (abs_nonneg _)
            (by linarith only [hτ'])).trans
          ((mul_le_mul_of_nonneg_left h3 (by linarith only [hτ'])).trans_eq (by ring))
      have hnrm_I (y : EuclideanSpace ℂ (Fin n)) (z : Fin n → ℂ) :
          ‖⟪(-Complex.I) • y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 = ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 := by
        rw [inner_smul_left, norm_mul, map_neg, norm_neg, RCLike.norm_conj, Complex.norm_I, one_mul]
      have hl1_fail := hCl hn2 hm hClm hu₀ (fun y hy ↦ (hN_mem y hy).2) hN_card Fl1 (fun _ ↦ 0)
        (fun y _ ↦ hFl1_int y) (fun y hy ↦ hFl1_mean_of_orth ((hW_iff y).mp (hN_mem y hy).1))
        (fun _ _ ↦ by simp) (fun y _ z ↦ hFl1_sq y z)
        (fun τ' hτ' y _ z hz ↦ hFl1_trunc τ' hτ' y z hz)
      have hl2_fail := hCl hn2 hm hClm hu₀ (fun y hy ↦ (hN_mem y hy).2) hN_card Fl2 (fun _ ↦ 0)
        (fun y _ ↦ by
          rw [show Fl2 y = fun z ↦ -(1 / 3 : ℝ) * Fl1 ((-Complex.I) • y) z from funext (hFl2_eq y)]
          exact (hFl1_int _).const_mul _)
        (fun y hy ↦ by
          rw [show Fl2 y = fun z ↦ -(1 / 3 : ℝ) * Fl1 ((-Complex.I) • y) z from funext (hFl2_eq y),
            integral_const_mul, hFl1_mean_of_orth, mul_zero]
          rw [inner_smul_right, (hW_iff y).mp (hN_mem y hy).1, mul_zero])
        (fun _ _ ↦ by simp)
        (fun y _ z ↦ by
          rw [hFl2_eq, mul_pow]; have h1 := hFl1_sq ((-Complex.I) • y) z; rw [hnrm_I] at h1
          have hnn : 0 ≤ (‖⟪u₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4 +
              (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4 := by positivity
          linarith only [h1, hnn])
        (fun τ' hτ' y _ z hz ↦ by
          rw [hFl2_eq, abs_mul, abs_of_neg (by norm_num : -(1 / 3 : ℝ) < 0), neg_neg]
          have h1 := hFl1_trunc τ' hτ' ((-Complex.I) • y) z hz; rw [hnrm_I] at h1
          have hnn : 0 ≤ τ' ^ 2 * (1 / 2 + ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) := by positivity
          linarith only [h1, hnn])
      rw [show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num, pow_one] at hl1_fail hl2_fail
      let B_net : Set (Fin m → Fin n → ℂ) :=
        E_truncᶜ ∪
        {w | w ∈ E_trunc ∧ ∃ y ∈ N, 1 / 240 ≤ |(1 / (m : ℝ)) * ∑ r : Fin m, Fq y (w r) - mq y|} ∪
        {w | w ∈ E_trunc ∧ ∃ y ∈ N, 1 / 480 ≤ |(1 / (m : ℝ)) * ∑ r : Fin m, Fl1 y (w r) - 0|} ∪
        {w | w ∈ E_trunc ∧ ∃ y ∈ N, 1 / 480 ≤ |(1 / (m : ℝ)) * ∑ r : Fin m, Fl2 y (w r) - 0|}
      have hB_total : P.real (B₀ ∪ B_net) ≤ 9607 / (m : ℝ) :=
        (measureReal_union_le _ _).trans <| (add_le_add hB₀ <|
          (measureReal_union_le _ _).trans <| add_le_add
            ((measureReal_union_le _ _).trans <| add_le_add
              ((measureReal_union_le _ _).trans <| add_le_add htrunc_fail hq_fail)
              hl1_fail)
            hl2_fail).trans_eq (by ring)
      refine measureReal_univ_sub_le_of_union P (fun w ↦ ?_) hB_total
      by_cases hw_bad : w ∈ B₀ ∪ B_net
      · exact Or.inr hw_bad
      · refine Or.inl (hreduce w fun x' hx' ↦ ?_)
        have hwB₀ : w ∉ B₀ := fun h ↦ hw_bad (Or.inl h)
        have hwEt : w ∈ E_trunc := by
          by_contra h; exact hw_bad (Or.inr (Or.inl (Or.inl (Or.inl h))))
        have hw_q_net : ∀ y ∈ N, |(1 / (m : ℝ)) * ∑ r : Fin m, Fq y (w r) - mq y| ≤ 1 / 240 := by
          intro y hy; by_contra hgt; push Not at hgt
          exact hw_bad (Or.inr (Or.inl (Or.inl (Or.inr ⟨hwEt, y, hy, hgt.le⟩))))
        have hw_l1_net : ∀ y ∈ N, |(1 / (m : ℝ)) * ∑ r : Fin m, Fl1 y (w r)| ≤ 1 / 480 := by
          intro y hy; by_contra hgt; push Not at hgt
          refine hw_bad (Or.inr (Or.inl (Or.inr ⟨hwEt, y, hy, ?_⟩))); simpa using hgt.le
        have hw_l2_net : ∀ y ∈ N, |(1 / (m : ℝ)) * ∑ r : Fin m, Fl2 y (w r)| ≤ 1 / 480 := by
          intro y hy; by_contra hgt; push Not at hgt
          refine hw_bad (Or.inr (Or.inr ⟨hwEt, y, hy, ?_⟩)); simpa using hgt.le
        have hw_g4 : 39 / 20 ≤
            (1 / (m : ℝ)) * ∑ k : Fin m, (‖⟪u₀, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2) ^ 2 := by
          simp only [B₀, Set.mem_ofPred_eq, not_le] at hwB₀; linarith [(abs_lt.mp hwB₀).1]
        have hBq_all := sqwBq_bound w u₀ hN_mem (fun x hx hxn ↦ hN_cov x hx hxn) hw_q_net
        have hL1_all := abs_linear_le_two_mul_of_quarter_net hN_mem
          (fun x hx hxn ↦ hN_cov x hx hxn) (sqwLin1 w u₀) hw_l1_net
        have hL2_all := abs_linear_le_two_mul_of_quarter_net hN_mem
          (fun x hx hxn ↦ hN_cov x hx hxn) (sqwLin2 w u₀) hw_l2_net
        let c : ℂ := ⟪u₀, x'⟫_ℂ; let y : EuclideanSpace ℂ (Fin n) := x' - c • u₀
        have hx'_decomp : x' = c • u₀ + y := (add_sub_cancel _ _).symm
        have hy_orth : ⟪u₀, y⟫_ℂ = 0 := by
          dsimp only [y, c]
          rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu₀]; simp
        have hyW : y ∈ W := (hW_iff y).mpr hy_orth
        have hc_norm : ‖c‖ ≤ 1 / 20 := by
          have := (mem_sqwRegionZ1_iff.mp hx').1
          rwa [hu₀, one_pow, mul_one, norm_inner_symm] at this
        have hy_norm_sq : ‖y‖ ^ 2 ≤ (19 / 20 : ℝ) ^ 2 := by
          have hpyth : ‖x'‖ ^ 2 = ‖c • u₀‖ ^ 2 + ‖y‖ ^ 2 := by
            rw [hx'_decomp, @norm_add_sq ℂ, inner_smul_left, hy_orth, mul_zero, map_zero,
              mul_zero, add_zero]
          have hx'_ub : ‖x'‖ ≤ 19 / 20 := by
            have := (mem_sqwRegionZ1_iff.mp hx').2; rw [hu₀, mul_one] at this; linarith
          have hx'_sq : ‖x'‖ ^ 2 ≤ (19 / 20 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx'_ub 2
          rw [norm_smul, hu₀, mul_one] at hpyth; linarith [sq_nonneg ‖c‖]
        have hy_norm : ‖y‖ ≤ 1 :=
          (abs_le_of_sq_le_sq' hy_norm_sq (by norm_num)).2.trans (by norm_num)
        have hq_y := (abs_le.mp (hBq_all y hyW hy_norm)).2
        have hq_orig : (1 / (m : ℝ)) * ∑ k : Fin m,
            (4 * ((star ⟪WithLp.toLp 2 (w k), y⟫_ℂ * ⟪WithLp.toLp 2 (w k), u₀⟫_ℂ).re) ^ 2 +
              2 * ‖⟪WithLp.toLp 2 (w k), y⟫_ℂ‖ ^ 2 * ‖⟪WithLp.toLp 2 (w k), u₀⟫_ℂ‖ ^ 2) ≤
            4 * (19 / 20 : ℝ) ^ 2 + 1 / 20 := by
          dsimp only [sqwQuadDiff] at hq_y; simp_rw [← Finset.mul_sum] at hq_y
          linarith only [hq_y, hy_norm_sq]
        have hl1_y : |sqwLin1 w u₀ y| ≤ 1 / 240 := (hL1_all y hyW hy_norm).trans (by norm_num)
        have hl2_y : |sqwLin2 w u₀ y| ≤ 1 / 240 := (hL2_all y hyW hy_norm).trans (by norm_num)
        have hcre_le : |c.re| ≤ 1 / 20 := (Complex.abs_re_le_norm c).trans hc_norm
        have hcim_le : |c.im| ≤ 1 / 20 := (Complex.abs_im_le_norm c).trans hc_norm
        have hc_quad : 4 * c.re ^ 2 + 2 * ‖c‖ ^ 2 - 2 ≤ 6 * (1 / 20 : ℝ) ^ 2 - 2 := by
          have h1 : c.re ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcre_le 2
          have h2 : ‖c‖ ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc_norm 2
          linarith only [h1, h2]
        rw [secondDeriv_phaseQuarticLoss, hx'_decomp]
        have hexp_sum : (1 / (m : ℝ)) * ∑ k : Fin m,
            (4 * ((star ⟪WithLp.toLp 2 (w k), c • u₀ + y⟫_ℂ *
              ⟪WithLp.toLp 2 (w k), u₀⟫_ℂ).re) ^ 2 +
              2 * (‖⟪WithLp.toLp 2 (w k), c • u₀ + y⟫_ℂ‖ ^ 2 -
                ‖⟪WithLp.toLp 2 (w k), u₀⟫_ℂ‖ ^ 2) * ‖⟪WithLp.toLp 2 (w k), u₀⟫_ℂ‖ ^ 2) =
            ((1 / (m : ℝ)) * ∑ k : Fin m,
              (4 * ((star ⟪WithLp.toLp 2 (w k), y⟫_ℂ * ⟪WithLp.toLp 2 (w k), u₀⟫_ℂ).re) ^ 2 +
                2 * ‖⟪WithLp.toLp 2 (w k), y⟫_ℂ‖ ^ 2 * ‖⟪WithLp.toLp 2 (w k), u₀⟫_ℂ‖ ^ 2)) +
            12 * c.re * sqwLin1 w u₀ y - 12 * c.im * sqwLin2 w u₀ y +
            (4 * c.re ^ 2 + 2 * ‖c‖ ^ 2 - 2) *
              ((1 / (m : ℝ)) * ∑ k : Fin m, (‖⟪u₀, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2) ^ 2) := by
          rw [sqwLin1_apply, sqwLin2_apply]
          simp_rw [secondDeriv_phaseQuarticLoss_unit_expand u₀ y c,
            norm_inner_symm (WithLp.toLp 2 (w _)) u₀]
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hexp_sum]
        have ht1 : 12 * c.re * sqwLin1 w u₀ y ≤ 12 * (1 / 20) * (1 / 240) :=
          (le_abs_self _).trans ((by rw [abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 12)] :
              |12 * c.re * sqwLin1 w u₀ y| = 12 * |c.re| * |sqwLin1 w u₀ y|).trans_le
            (by gcongr))
        have ht2 : -(12 * c.im * sqwLin2 w u₀ y) ≤ 12 * (1 / 20) * (1 / 240) :=
          (le_abs_self _).trans ((by rw [abs_neg, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 12)] :
              |-(12 * c.im * sqwLin2 w u₀ y)| = 12 * |c.im| * |sqwLin2 w u₀ y|).trans_le
            (by gcongr))
        nlinarith only [hq_orig, ht1, ht2, hc_quad, hw_g4]

/-- Almost-sure global benign landscape in complex dimension `n = 1` for any `1 ≤ m`:
with probability `1`, the measurement vectors span `ℂ¹` and every second-order critical point
of the empirical quartic loss recovers `x_s` up to global phase (`phaseDist x x_s = 0`). -/
theorem phaseQuarticLoss_benign_landscape_fin_one {m : ℕ} (hm : 1 ≤ m)
    (x_s : EuclideanSpace ℂ (Fin 1)) :
    (Measure.pi fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).real
      {w : Fin m → Fin 1 → ℂ |
        let v : Fin m → EuclideanSpace ℂ (Fin 1) := fun k ↦ WithLp.toLp 2 (w k)
        let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
        Submodule.span ℂ (Set.range v) = ⊤ ∧
          ∀ x : EuclideanSpace ℂ (Fin 1),
            fderiv ℝ (phaseQuarticLoss v b) x = 0 →
            (∀ h : EuclideanSpace ℂ (Fin 1), 0 ≤ secondDeriv (phaseQuarticLoss v b) x h) →
            phaseDist x x_s = 0} = 1 := by
  let μ := properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1
  let P := Measure.pi (fun _ : Fin m ↦ μ)
  let k₀ : Fin m := ⟨0, hm⟩
  let e₀ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hsingle (z : Fin 1 → ℂ) : ⟪e₀, WithLp.toLp 2 z⟫_ℂ = z 0 := by
    simp [e₀, PiLp.inner_apply, PiLp.single_apply]
  have hnonzero_prob : P.real {w : Fin m → Fin 1 → ℂ | w k₀ 0 ≠ 0} = 1 := by
    have h1 := measureReal_norm_inner_sq_gt (n := 1) he₀ le_rfl
    simp only [hsingle, neg_zero, Real.exp_zero, sq_pos_iff, ne_eq, norm_eq_zero] at h1
    rw [show {w : Fin m → Fin 1 → ℂ | w k₀ 0 ≠ 0} =
        (fun w : Fin m → Fin 1 → ℂ ↦ w k₀) ⁻¹' {z : Fin 1 → ℂ | z 0 ≠ 0} from rfl,
      ← map_measureReal_apply (measurable_pi_apply k₀)
        (isOpen_ne.preimage (continuous_apply 0)).measurableSet,
      (measurePreserving_eval (fun _ : Fin m ↦ μ) k₀).map_eq]; exact h1
  refine le_antisymm ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    (hnonzero_prob.symm.trans_le (measureReal_mono fun w hw ↦ ?_))
  simp only [Set.mem_ofPred_eq] at hw ⊢
  let v : Fin m → EuclideanSpace ℂ (Fin 1) := fun k ↦ WithLp.toLp 2 (w k)
  let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
  have hspan : Submodule.span ℂ (Set.range v) = ⊤ := by
    rw [eq_top_iff]; intro y _
    have hv0 : v k₀ = (w k₀ 0) • e₀ := by ext i; fin_cases i; simp [v, e₀]
    rw [show y = (y 0 / w k₀ 0) • v k₀ by
      rw [hv0, smul_smul, div_mul_cancel₀ _ hw]; ext i; fin_cases i; simp [e₀]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k₀, rfl⟩)
  refine ⟨hspan, fun x hgrad hcurv ↦ ?_⟩
  let S : ℝ := (1 / (m : ℝ)) * ∑ k : Fin m, ‖w k 0‖ ^ 4
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hS_pos : 0 < S := by
    have hsum_pos : 0 < ∑ k : Fin m, ‖w k 0‖ ^ 4 :=
      lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hw) 4) (Finset.single_le_sum
        (f := fun k : Fin m ↦ ‖w k 0‖ ^ 4) (fun _ _ ↦ pow_nonneg (norm_nonneg _) 4)
        (Finset.mem_univ k₀))
    dsimp [S]; positivity
  have hinner_fin1 (k : Fin m) (y : EuclideanSpace ℂ (Fin 1)) :
      ‖⟪v k, y⟫_ℂ‖ ^ 2 = ‖w k 0‖ ^ 2 * ‖y 0‖ ^ 2 := by
    simp [v, PiLp.inner_apply, RCLike.inner_apply, mul_pow, mul_comm]
  have hx_dir : fderiv ℝ (phaseQuarticLoss v b) x x = 0 := by rw [hgrad]; simp
  rw [fderiv_phaseQuarticLoss_apply, phaseQuarticGrad_def, real_smul_euclidean, inner_smul_left,
    Complex.conj_ofReal, re_ofReal_mul_complex, sum_inner, Complex.re_sum] at hx_dir
  have hgrad_eq : (1 / (m : ℝ)) * ∑ k : Fin m,
      (⟪(‖⟪v k, x⟫_ℂ‖ ^ 2 - (b k) ^ 2) • (⟪v k, x⟫_ℂ • v k), x⟫_ℂ).re =
      S * (‖x 0‖ ^ 2 - ‖x_s 0‖ ^ 2) * ‖x 0‖ ^ 2 := by
    have hterm (k : Fin m) :
        (⟪(‖⟪v k, x⟫_ℂ‖ ^ 2 - (b k) ^ 2) • (⟪v k, x⟫_ℂ • v k), x⟫_ℂ).re =
          ‖w k 0‖ ^ 4 * (‖x 0‖ ^ 2 - ‖x_s 0‖ ^ 2) * ‖x 0‖ ^ 2 := by
      dsimp only [b]; rw [real_smul_euclidean, inner_smul_left, Complex.conj_ofReal,
        re_ofReal_mul_complex, hinner_fin1, hinner_fin1, inner_smul_left]
      have hre : ((starRingEnd ℂ) ⟪v k, x⟫_ℂ * ⟪v k, x⟫_ℂ).re = ‖⟪v k, x⟫_ℂ‖ ^ 2 := by
        rw [Complex.conj_mul']; simp [sq]
      rw [hre, hinner_fin1]; ring
    simp_rw [hterm, ← Finset.sum_mul]; dsimp [S]; ring
  rw [hgrad_eq] at hx_dir
  rcases mul_eq_zero.mp (by linarith : S * (‖x 0‖ ^ 2 - ‖x_s 0‖ ^ 2) * ‖x 0‖ ^ 2 = 0) with
    h1 | hx0_sq
  · have hdiff : ‖x 0‖ ^ 2 = ‖x_s 0‖ ^ 2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hS_pos.ne')
    have h0_eq : ‖x 0‖ = ‖x_s 0‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hdiff
    rw [phaseDist_eq_sqrt, show ‖x‖ ^ 2 + ‖x_s‖ ^ 2 - 2 * ‖⟪x, x_s⟫_ℂ‖ = (‖x 0‖ - ‖x_s 0‖) ^ 2 by
      simp [PiLp.norm_sq_eq_of_L2, PiLp.inner_apply]; ring,
      h0_eq, sub_self, zero_pow two_ne_zero, Real.sqrt_zero]
  · have hx0 : x = 0 := by
      ext i; fin_cases i; exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hx0_sq)
    subst hx0; by_cases hxs0 : x_s = 0
    · subst hxs0; exact phaseDist_self 0
    · have hxs0_ne : x_s 0 ≠ 0 := fun h ↦ hxs0 (by ext i; fin_cases i; exact h)
      have hneg : secondDeriv (phaseQuarticLoss v b) 0 x_s < 0 := by
        rw [secondDeriv_phaseQuarticLoss]
        have hterm (k : Fin m) :
            4 * ((star ⟪v k, (0 : EuclideanSpace ℂ (Fin 1))⟫_ℂ * ⟪v k, x_s⟫_ℂ).re) ^ 2 +
              2 * (‖⟪v k, (0 : EuclideanSpace ℂ (Fin 1))⟫_ℂ‖ ^ 2 - (b k) ^ 2) *
                ‖⟪v k, x_s⟫_ℂ‖ ^ 2 = (-2 * ‖x_s 0‖ ^ 4) * ‖w k 0‖ ^ 4 := by
          dsimp only [b]; simp only [inner_zero_right, star_zero, zero_mul, Complex.zero_re, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, norm_zero, zero_sub]
          rw [hinner_fin1]; ring
        simp_rw [hterm, ← Finset.mul_sum]
        rw [show (1 / (m : ℝ)) * ((-2 * ‖x_s 0‖ ^ 4) * ∑ k : Fin m, ‖w k 0‖ ^ 4) =
          -2 * S * ‖x_s 0‖ ^ 4 by dsimp [S]; ring]
        nlinarith [pow_pos (norm_pos_iff.mpr hxs0_ne) 4]
      exact absurd (hcurv x_s) (not_le_of_gt hneg)

end SQWLandscape

end Optimization
