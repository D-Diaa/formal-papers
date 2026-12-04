module

public import PaperLib.Probability.Distributions.ComplexWishart.StandardizedMLE
public import PaperLib.Statistics.Asymptotic.MultivariateSalicru

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Asymptotic Normality of Complex Wishart Correlation MLEs and Variance-Inflation Witness

Asymptotic covariance matrices, consistency, $\sqrt{N}$ multivariate/radial/signed-real central
limit theorems for the standardized Wishart correlation MLEs, and the active non-real interior
witness comparing `sampleComplexCorr` and `stdComplexWishartCorrMLE`:

1. **Asymptotic covariance & scalar variance**: `stdComplexWishartCorrAsympCov`
   ($\Sigma_{\mathrm{MLE}}$) and `stdRealWishartCorrAsympVar` ($\sigma_{\mathrm{MLE}}^2$),
   symmetry, positive definiteness, and positive semidefiniteness.
2. **Algebraic Fréchet differentiability & $\sqrt{N}$-CLTs**: Fréchet differentiability of
   `hermitianStdComplexCorrMLE` and `hermitianStdRealCorrMLE` across the entire open unit disk
   (including $\rho_0 = 0$ and $r_0 = 0$), consistency, 2D Gaussian CLT, radial modulus CLT, and
   1D signed-real CLT.
3. **Non-real interior witness**: `exists_complexWishart_estimation_witness` at $L = 2$ and
   $\rho_0 = (3 + 4 i) / 10$.

## Main declarations

- `ProbabilityTheory.stdComplexWishartCorrAsympCov`,
  `ProbabilityTheory.stdRealWishartCorrAsympVar`,
  `ProbabilityTheory.posDef_stdComplexWishartCorrAsympCov`,
  `ProbabilityTheory.tendsto_measureReal_norm_stdComplexWishartCorrMLE_sub_ge`,
  `ProbabilityTheory.tendstoInDistribution_sqrt_smul_stdComplexWishartCorrMLE_sub`,
  `ProbabilityTheory.tendstoInDistribution_sqrt_mul_norm_stdComplexWishartCorrMLE_sub`,
  `ProbabilityTheory.tendsto_measureReal_abs_stdRealWishartCorrMLE_sub_ge`,
  `ProbabilityTheory.tendstoInDistribution_sqrt_mul_stdRealWishartCorrMLE_sub`
- `ProbabilityTheory.exists_complexWishart_estimation_witness`
-/

@[expose] public section

namespace ProbabilityTheory

open Filter Matrix MeasureTheory Real Set WithLp
open scoped BigOperators ComplexOrder ENNReal NNReal RealInnerProductSpace Topology

/-! ### Section 1: Asymptotic Covariance and Scalar Variance -/

/-- Asymptotic $2 \times 2$ real covariance matrix $\Sigma_{\mathrm{MLE}}(L, \rho_c)$ of
$\sqrt{N}(\Phi_{\mathbb{C}}(\widehat{\rho}_N^{\mathrm{MLE}}) - \Phi_{\mathbb{C}}(\rho_c))$. -/
noncomputable def stdComplexWishartCorrAsympCov (L : ℝ) (ρc : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((1 - ‖ρc‖ ^ 2) / (2 * L * (1 + ‖ρc‖ ^ 2))) •
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 - ρc.re ^ 2 + ρc.im ^ 2 else -(2 * ρc.re * ρc.im))
      else (if j = 0 then -(2 * ρc.re * ρc.im) else 1 + ρc.re ^ 2 - ρc.im ^ 2)

lemma stdComplexWishartCorrAsympCov_def (L : ℝ) (ρc : ℂ) :
    stdComplexWishartCorrAsympCov L ρc =
      ((1 - ‖ρc‖ ^ 2) / (2 * L * (1 + ‖ρc‖ ^ 2))) •
        Matrix.of fun i j ↦
          if i = 0 then (if j = 0 then 1 - ρc.re ^ 2 + ρc.im ^ 2 else -(2 * ρc.re * ρc.im))
          else (if j = 0 then -(2 * ρc.re * ρc.im) else 1 + ρc.re ^ 2 - ρc.im ^ 2) := rfl

@[simp, grind =]
lemma stdComplexWishartCorrAsympCov_apply_zero_zero (L : ℝ) (ρc : ℂ) :
    stdComplexWishartCorrAsympCov L ρc 0 0 =
      (1 - ‖ρc‖ ^ 2) / (2 * L * (1 + ‖ρc‖ ^ 2)) * (1 - ρc.re ^ 2 + ρc.im ^ 2) := rfl

@[simp, grind =]
lemma stdComplexWishartCorrAsympCov_apply_zero_one (L : ℝ) (ρc : ℂ) :
    stdComplexWishartCorrAsympCov L ρc 0 1 =
      (1 - ‖ρc‖ ^ 2) / (2 * L * (1 + ‖ρc‖ ^ 2)) * -(2 * ρc.re * ρc.im) := rfl

@[simp, grind =]
lemma stdComplexWishartCorrAsympCov_apply_one_zero (L : ℝ) (ρc : ℂ) :
    stdComplexWishartCorrAsympCov L ρc 1 0 =
      (1 - ‖ρc‖ ^ 2) / (2 * L * (1 + ‖ρc‖ ^ 2)) * -(2 * ρc.re * ρc.im) := rfl

@[simp, grind =]
lemma stdComplexWishartCorrAsympCov_apply_one_one (L : ℝ) (ρc : ℂ) :
    stdComplexWishartCorrAsympCov L ρc 1 1 =
      (1 - ‖ρc‖ ^ 2) / (2 * L * (1 + ‖ρc‖ ^ 2)) * (1 + ρc.re ^ 2 - ρc.im ^ 2) := rfl

/-- Scalar asymptotic variance $\sigma_{\mathrm{MLE}}^2(L, r) = (1 - r^2)^2 / (2 L (1 + r^2))$
of $\sqrt{N}(\widehat{r}_N^{\mathrm{MLE}} - r_0)$ and
$\sqrt{N}(\lVert \widehat{\rho}_N^{\mathrm{MLE}} \rVert - \lVert \rho_0 \rVert)$. -/
noncomputable def stdRealWishartCorrAsympVar (L r : ℝ) : ℝ :=
  (1 - r ^ 2) ^ 2 / (2 * L * (1 + r ^ 2))

lemma stdRealWishartCorrAsympVar_def (L r : ℝ) :
    stdRealWishartCorrAsympVar L r = (1 - r ^ 2) ^ 2 / (2 * L * (1 + r ^ 2)) := rfl

@[simp, grind =]
lemma stdRealWishartCorrAsympVar_zero (L : ℝ) :
    stdRealWishartCorrAsympVar L 0 = 1 / (2 * L) := by
  simp [stdRealWishartCorrAsympVar_def]

/-- Strict positivity of `stdRealWishartCorrAsympVar L r` for $L > 0$ and $|r| < 1$. -/
theorem stdRealWishartCorrAsympVar_pos {L r : ℝ} (hL : 0 < L) (hr : |r| < 1) :
    0 < stdRealWishartCorrAsympVar L r := by
  have hd : 0 < 1 - r ^ 2 := by nlinarith [abs_lt.mp hr]
  rw [stdRealWishartCorrAsympVar_def]
  positivity

/-- Nonnegativity of `stdRealWishartCorrAsympVar L r` for $L \ge 0$. -/
theorem stdRealWishartCorrAsympVar_nonneg {L : ℝ} (hL : 0 ≤ L) (r : ℝ) :
    0 ≤ stdRealWishartCorrAsympVar L r := by
  rw [stdRealWishartCorrAsympVar_def]
  positivity

/-- Symmetry of `stdComplexWishartCorrAsympCov L ρc`. -/
theorem isSymm_stdComplexWishartCorrAsympCov (L : ℝ) (ρc : ℂ) :
    (stdComplexWishartCorrAsympCov L ρc).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma stdComplexWishartCorrAsympCov_quadForm (L : ℝ) (ρc : ℂ) (w : Fin 2 → ℝ) :
    star w ⬝ᵥ (stdComplexWishartCorrAsympCov L ρc *ᵥ w) =
      (1 - ‖ρc‖ ^ 2) / (2 * L * (1 + ‖ρc‖ ^ 2)) *
        ((1 - ‖ρc‖ ^ 2) * (w 0 ^ 2 + w 1 ^ 2) + 2 * (ρc.im * w 0 - ρc.re * w 1) ^ 2) := by
  have hn : ‖ρc‖ ^ 2 = ρc.re ^ 2 + ρc.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
    conj_trivial, stdComplexWishartCorrAsympCov_apply_zero_zero,
    stdComplexWishartCorrAsympCov_apply_zero_one, stdComplexWishartCorrAsympCov_apply_one_zero,
    stdComplexWishartCorrAsympCov_apply_one_one]
  rw [hn]; ring

/-- Positive definiteness of `stdComplexWishartCorrAsympCov L ρc` for $L > 0$ and
$\lVert \rho_c \rVert < 1$. -/
theorem posDef_stdComplexWishartCorrAsympCov {L : ℝ} (hL : 0 < L) {ρc : ℂ} (hρ : ‖ρc‖ < 1) :
    (stdComplexWishartCorrAsympCov L ρc).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    ((Matrix.isHermitian_iff_isSymm).mpr (isSymm_stdComplexWishartCorrAsympCov L ρc)) fun w hw ↦ ?_
  rw [stdComplexWishartCorrAsympCov_quadForm]
  have hd : 0 < 1 - ‖ρc‖ ^ 2 := by nlinarith [norm_nonneg ρc]
  have hw_pos : 0 < w 0 ^ 2 + w 1 ^ 2 := by
    by_contra! hle
    have h0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    have h1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    exact hw (by ext i; fin_cases i <;> assumption)
  have hinner : 0 < (1 - ‖ρc‖ ^ 2) * (w 0 ^ 2 + w 1 ^ 2) + 2 * (ρc.im * w 0 - ρc.re * w 1) ^ 2 :=
    add_pos_of_pos_of_nonneg (mul_pos hd hw_pos) (by positivity)
  exact mul_pos (div_pos hd (by positivity)) hinner

/-- Positive semidefiniteness of `stdComplexWishartCorrAsympCov L ρc` for $L \ge 0$ and
$\lVert \rho_c \rVert \le 1$. -/
theorem posSemidef_stdComplexWishartCorrAsympCov {L : ℝ} (hL : 0 ≤ L) {ρc : ℂ} (hρ : ‖ρc‖ ≤ 1) :
    (stdComplexWishartCorrAsympCov L ρc).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((Matrix.isHermitian_iff_isSymm).mpr (isSymm_stdComplexWishartCorrAsympCov L ρc)) fun w ↦ ?_
  rw [stdComplexWishartCorrAsympCov_quadForm]
  have hd : 0 ≤ 1 - ‖ρc‖ ^ 2 := by nlinarith [norm_nonneg ρc]
  rcases hL.eq_or_lt with rfl | hL_pos
  · simp
  · exact mul_nonneg (div_nonneg hd (by positivity))
      (add_nonneg (mul_nonneg hd (add_nonneg (sq_nonneg _) (sq_nonneg _))) (by positivity))

/-! ### Section 2: Algebraic Fréchet Differentiability and Standardized $\sqrt{N}$-CLTs -/

private noncomputable def stdComplexMLECoordMap (y : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 2) :=
  complexEuclideanEquiv (hermitianStdComplexCorrMLE (wishart2CoordInv y))

private noncomputable def stdComplexMLEJacobian (ρ₀ : ℂ) : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then -ρ₀.re / (1 + ‖ρ₀‖ ^ 2)
      else if j = 1 then -ρ₀.re / (1 + ‖ρ₀‖ ^ 2)
      else if j = 2 then 1
      else 0
    else
      if j = 0 then -ρ₀.im / (1 + ‖ρ₀‖ ^ 2)
      else if j = 1 then -ρ₀.im / (1 + ‖ρ₀‖ ^ 2)
      else if j = 2 then 0
      else 1

private noncomputable def stdMLECoeff (B q : ℝ) : ℝ :=
  if q = 0 then (B - 1)⁻¹ else stdWishartCubicRoot B q / q

private lemma stdMLECoeff_cubic_identity {B q : ℝ} (hB : 3 / 2 < B) (hq : 0 ≤ q) (h2q : 2 * q < B) :
    let c := stdMLECoeff B q
    (q ^ 2 * c ^ 2 + B - 1) * (c - 1) = -(B - 2) := by
  intro c
  rcases hq.eq_or_lt with rfl | hq_pos
  · simp [c, stdMLECoeff]
    field_simp [(by linarith : B - 1 ≠ 0)]
    ring
  · have hB0 : 0 < B := by linarith
    have hspec := (stdWishartCubicRoot_spec hB0 hq_pos h2q).2
    rw [stdWishartCubic_def] at hspec
    have hc : c = stdWishartCubicRoot B q / q := by simp [c, stdMLECoeff, hq_pos.ne']
    rw [hc]
    field_simp [hq_pos.ne']
    linear_combination hspec

private lemma hermitianStdComplexCorrMLE_eq_coeff {x : (ℝ × ℝ) × ℂ} (hB : 3 / 2 < x.1.1 + x.1.2)
    (h2q : 2 * ‖x.2‖ < x.1.1 + x.1.2) :
    hermitianStdComplexCorrMLE x = ((stdMLECoeff (x.1.1 + x.1.2) ‖x.2‖ : ℝ) : ℂ) * x.2 := by
  have hnotle : ¬ x.1.1 + x.1.2 ≤ 2 * ‖x.2‖ := by linarith
  by_cases hz : x.2 = 0
  · have hnotlt : ¬ x.1.1 + x.1.2 < 1 := by linarith
    simp [hermitianStdComplexCorrMLE_def, hz, hnotlt]
  · simp [hermitianStdComplexCorrMLE_def, stdMLECoeff, hnotle, hz]

private lemma stdMLECoeff_at_two_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    stdMLECoeff (1 + 1) q = 1 := by
  have hB : (3 / 2 : ℝ) < 1 + 1 := by norm_num
  have h2q : 2 * q < 1 + 1 := by linarith
  have hid := stdMLECoeff_cubic_identity hB hq0 h2q
  have hden : 0 < q ^ 2 * stdMLECoeff (1 + 1) q ^ 2 + (1 + 1) - 1 := by
    nlinarith [sq_nonneg (q * stdMLECoeff (1 + 1) q)]
  have hsub0 : (q ^ 2 * stdMLECoeff (1 + 1) q ^ 2 + (1 + 1) - 1) *
      (stdMLECoeff (1 + 1) q - 1) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsub0).resolve_left hden.ne')

private lemma hasFDerivAt_stdComplexMLECoordMap {ρ₀ : ℂ} (hρ : ‖ρ₀‖ < 1) :
    HasFDerivAt stdComplexMLECoordMap
      (LinearMap.toContinuousLinearMap (stdComplexMLEJacobian ρ₀).toEuclideanLin)
      (wishart2CoordVec ((1, 1), ρ₀)) := by
  let θ₀ := wishart2CoordVec ((1, 1), ρ₀)
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap (stdComplexMLEJacobian ρ₀).toEuclideanLin
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hρ_eta : (⟨ρ₀.re, ρ₀.im⟩ : ℂ) = ρ₀ := by cases ρ₀; rfl
  have hθ₀_eval : stdComplexMLECoordMap θ₀ = complexEuclideanEquiv ρ₀ := by
    have hB : (3 / 2 : ℝ) < 1 + 1 := by norm_num
    have h2q : 2 * ‖ρ₀‖ < 1 + 1 := by linarith
    rw [stdComplexMLECoordMap, wishart2CoordInv_wishart2CoordVec,
      hermitianStdComplexCorrMLE_eq_coeff hB h2q, stdMLECoeff_at_two_nonneg (norm_nonneg ρ₀) hρ]
    simp
  have hopen : IsOpen {h : EuclideanSpace ℝ (Fin 4) |
      3 / 2 < (1 + h 0) + (1 + h 1) ∧
      2 * ‖(⟨ρ₀.re + h 2, ρ₀.im + h 3⟩ : ℂ)‖ < (1 + h 0) + (1 + h 1)} := by
    have hcB : Continuous (fun h : EuclideanSpace ℝ (Fin 4) ↦ (1 + h 0) + (1 + h 1)) := by
      fun_prop
    have hcZ : Continuous (fun h : EuclideanSpace ℝ (Fin 4) ↦
        ‖(⟨ρ₀.re + h 2, ρ₀.im + h 3⟩ : ℂ)‖) := by
      have hpair : Continuous (fun h : EuclideanSpace ℝ (Fin 4) ↦ (ρ₀.re + h 2, ρ₀.im + h 3)) :=
        (continuous_const.add (EuclideanSpace.proj 2).continuous).prodMk
          (continuous_const.add (EuclideanSpace.proj 3).continuous)
      exact continuous_norm.comp (Complex.equivRealProdCLM.symm.continuous.comp hpair)
    exact (isOpen_lt continuous_const hcB).inter (isOpen_lt (continuous_const.mul hcZ) hcB)
  have hmem0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ {h : EuclideanSpace ℝ (Fin 4) |
      3 / 2 < (1 + h 0) + (1 + h 1) ∧
      2 * ‖(⟨ρ₀.re + h 2, ρ₀.im + h 3⟩ : ℂ)‖ < (1 + h 0) + (1 + h 1)} := by
    refine ⟨by simp; norm_num, ?_⟩
    simp only [PiLp.zero_apply, add_zero, hρ_eta]
    linarith
  let cFn : EuclideanSpace ℝ (Fin 4) → ℝ := fun h ↦
    stdMLECoeff ((1 + h 0) + (1 + h 1)) ‖(⟨ρ₀.re + h 2, ρ₀.im + h 3⟩ : ℂ)‖
  let denomFn : EuclideanSpace ℝ (Fin 4) → ℝ := fun h ↦
    ‖(⟨ρ₀.re + h 2, ρ₀.im + h 3⟩ : ℂ)‖ ^ 2 * cFn h ^ 2 + ((1 + h 0) + (1 + h 1) - 1)
  have hdenom_ge : ∀ h, 3 / 2 < (1 + h 0) + (1 + h 1) → 1 / 2 < denomFn h := fun h hB ↦ by
    dsimp only [denomFn]
    nlinarith [sq_nonneg (‖(⟨ρ₀.re + h 2, ρ₀.im + h 3⟩ : ℂ)‖ * cFn h)]
  have hc_sub_bound : ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ (Fin 4)),
      |cFn h - 1| ≤ 2 * |h 0 + h 1| := by
    filter_upwards [hopen.mem_nhds hmem0] with h ⟨hB, h2q⟩
    have hid : denomFn h * (cFn h - 1) = -(h 0 + h 1) := by
      dsimp only [denomFn, cFn]
      linear_combination stdMLECoeff_cubic_identity hB (norm_nonneg _) h2q
    have hd_pos : 1 / 2 < denomFn h := hdenom_ge h hB
    have hd_abs : |cFn h - 1| = |h 0 + h 1| / denomFn h := by
      have := congrArg abs hid
      rw [abs_mul, abs_neg, abs_of_pos (by linarith : 0 < denomFn h)] at this
      exact (eq_div_iff (by linarith : denomFn h ≠ 0)).mpr (by linarith)
    rw [hd_abs]
    have hdiv : |h 0 + h 1| / denomFn h ≤ |h 0 + h 1| / (1 / 2) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hd_pos.le
    linarith
  have hc_lim : Tendsto cFn (𝓝 0) (𝓝 1) := by
    have hsum0 : Tendsto (fun h : EuclideanSpace ℝ (Fin 4) ↦ 2 * |h 0 + h 1|) (𝓝 0) (𝓝 0) := by
      have hc0 : Continuous (fun h : EuclideanSpace ℝ (Fin 4) ↦ 2 * |h 0 + h 1|) :=
        continuous_const.mul
          (((EuclideanSpace.proj 0).continuous.add (EuclideanSpace.proj 1).continuous).abs)
      simpa using hc0.tendsto 0
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hc_sub_bound hsum0)
  have hdenom_lim : Tendsto denomFn (𝓝 0) (𝓝 (1 + ‖ρ₀‖ ^ 2)) := by
    have hz_cont : Continuous (fun h : EuclideanSpace ℝ (Fin 4) ↦
        ‖(⟨ρ₀.re + h 2, ρ₀.im + h 3⟩ : ℂ)‖ ^ 2) := by
      have hpair : Continuous (fun h : EuclideanSpace ℝ (Fin 4) ↦ (ρ₀.re + h 2, ρ₀.im + h 3)) :=
        (continuous_const.add (EuclideanSpace.proj 2).continuous).prodMk
          (continuous_const.add (EuclideanSpace.proj 3).continuous)
      exact (continuous_norm.comp (Complex.equivRealProdCLM.symm.continuous.comp hpair)).pow 2
    have hB_cont : Continuous (fun h : EuclideanSpace ℝ (Fin 4) ↦ (1 + h 0) + (1 + h 1) - 1) := by
      fun_prop
    have hz0 : Tendsto (fun h : EuclideanSpace ℝ (Fin 4) ↦
        ‖(⟨ρ₀.re + h 2, ρ₀.im + h 3⟩ : ℂ)‖ ^ 2) (𝓝 0) (𝓝 (‖ρ₀‖ ^ 2)) := by
      simpa [hρ_eta] using hz_cont.tendsto 0
    have hB0 : Tendsto (fun h : EuclideanSpace ℝ (Fin 4) ↦ (1 + h 0) + (1 + h 1) - 1)
        (𝓝 0) (𝓝 1) := by
      simpa using hB_cont.tendsto 0
    have htarget : ‖ρ₀‖ ^ 2 * 1 ^ 2 + 1 = 1 + ‖ρ₀‖ ^ 2 := by ring
    rw [← htarget]
    exact (hz0.mul (hc_lim.pow 2)).add hB0
  let α : EuclideanSpace ℝ (Fin 4) → ℝ := fun h ↦
    -(1 / denomFn h - 1 / (1 + ‖ρ₀‖ ^ 2))
  let β : EuclideanSpace ℝ (Fin 4) → ℝ := fun h ↦
    -(1 / denomFn h)
  have hα_lim : Tendsto α (𝓝 0) (𝓝 0) := by
    have hden0 : 1 + ‖ρ₀‖ ^ 2 ≠ 0 := by positivity
    have hdiv : Tendsto (fun h ↦ 1 / denomFn h) (𝓝 0) (𝓝 (1 / (1 + ‖ρ₀‖ ^ 2))) :=
      tendsto_const_nhds.div hdenom_lim hden0
    have hsub := (hdiv.sub (tendsto_const_nhds (x := 1 / (1 + ‖ρ₀‖ ^ 2)))).neg
    simpa [α] using hsub
  have hβ_lim : Tendsto β (𝓝 0) (𝓝 (-(1 / (1 + ‖ρ₀‖ ^ 2)))) :=
    (tendsto_const_nhds.div hdenom_lim (by positivity)).neg
  have hev_diff : (fun h : EuclideanSpace ℝ (Fin 4) ↦
        stdComplexMLECoordMap (θ₀ + h) - stdComplexMLECoordMap θ₀ - L h) =ᶠ[𝓝 0]
      fun h ↦ (α h * (h 0 + h 1)) • complexEuclideanEquiv ρ₀ +
        (β h * (h 0 + h 1)) • complexEuclideanEquiv ⟨h 2, h 3⟩ := by
    filter_upwards [hopen.mem_nhds hmem0] with h ⟨hB, h2q⟩
    have hid : denomFn h * (cFn h - 1) = -(h 0 + h 1) := by
      dsimp only [denomFn, cFn]
      linear_combination stdMLECoeff_cubic_identity hB (norm_nonneg _) h2q
    have hd_pos : 1 / 2 < denomFn h := hdenom_ge h hB
    have hc_eq : cFn h - 1 = -(h 0 + h 1) / denomFn h :=
      (eq_div_iff (by linarith : denomFn h ≠ 0)).mpr (by linarith)
    have hθh : wishart2CoordInv (θ₀ + h) =
        ((1 + h 0, 1 + h 1), ⟨ρ₀.re + h 2, ρ₀.im + h 3⟩) := by
      have h0 : (θ₀ + h) 0 = 1 + h 0 := by simp [θ₀, wishart2CoordVec_apply_zero]
      have h1 : (θ₀ + h) 1 = 1 + h 1 := by simp [θ₀, wishart2CoordVec_apply_one]
      have h2 : (θ₀ + h) 2 = ρ₀.re + h 2 := by simp [θ₀, wishart2CoordVec_apply_two]
      have h3 : (θ₀ + h) 3 = ρ₀.im + h 3 := by simp [θ₀, wishart2CoordVec_apply_three]
      rw [wishart2CoordInv_def]
      exact Prod.ext (Prod.ext h0 h1) (Complex.ext h2 h3)
    have hmle_θh : hermitianStdComplexCorrMLE (wishart2CoordInv (θ₀ + h)) =
        ((cFn h : ℝ) : ℂ) * ⟨ρ₀.re + h 2, ρ₀.im + h 3⟩ := by
      rw [hθh]
      exact hermitianStdComplexCorrMLE_eq_coeff (by simpa using hB) (by simpa using h2q)
    have hcz : ((cFn h : ℝ) : ℂ) * ⟨ρ₀.re + h 2, ρ₀.im + h 3⟩ - ρ₀ =
        (⟨h 2, h 3⟩ : ℂ) + (((cFn h - 1 : ℝ) : ℂ) * ρ₀) +
          (((cFn h - 1 : ℝ) : ℂ) * ⟨h 2, h 3⟩) := by
      apply Complex.ext <;> simp <;> ring
    have hL_eq : L h = complexEuclideanEquiv
        (⟨h 2, h 3⟩ - (((((h 0 + h 1) / (1 + ‖ρ₀‖ ^ 2) : ℝ) : ℂ) * ρ₀))) := by
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, L, LinearMap.coe_toContinuousLinearMap',
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          stdComplexMLEJacobian, Matrix.of_apply, Fin.reduceEq, ↓reduceIte,
          complexEuclideanEquiv_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Complex.sub_re,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        ring
      · simp only [Fin.mk_one, Fin.isValue, L, LinearMap.coe_toContinuousLinearMap',
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          stdComplexMLEJacobian, Matrix.of_apply, Fin.reduceEq, ↓reduceIte,
          complexEuclideanEquiv_apply, PiLp.toLp_apply, Matrix.cons_val_one,
          Matrix.cons_val_zero, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        ring
    rw [stdComplexMLECoordMap, hmle_θh, hθ₀_eval, hL_eq, ← map_sub, ← map_sub, hcz]
    have hre_sub : (⟨h 2, h 3⟩ : ℂ) + (((cFn h - 1 : ℝ) : ℂ) * ρ₀) +
          (((cFn h - 1 : ℝ) : ℂ) * ⟨h 2, h 3⟩) -
          (⟨h 2, h 3⟩ - (((((h 0 + h 1) / (1 + ‖ρ₀‖ ^ 2) : ℝ) : ℂ) * ρ₀))) =
        ((α h * (h 0 + h 1) : ℝ) : ℂ) * ρ₀ + ((β h * (h 0 + h 1) : ℝ) : ℂ) * ⟨h 2, h 3⟩ := by
      rw [hc_eq]
      dsimp only [α, β]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        ring
      · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        ring
    rw [hre_sub, map_add, ← Complex.real_smul, ← Complex.real_smul, map_smul, map_smul]
  have hrem_o : (fun h : EuclideanSpace ℝ (Fin 4) ↦
        (α h * (h 0 + h 1)) • complexEuclideanEquiv ρ₀ +
          (β h * (h 0 + h 1)) • complexEuclideanEquiv ⟨h 2, h 3⟩) =o[𝓝 0]
      (fun h : EuclideanSpace ℝ (Fin 4) ↦ h) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    let kFn : EuclideanSpace ℝ (Fin 4) → ℝ := fun h ↦
      2 * ‖ρ₀‖ * |α h| + 4 * |β h| * ‖h‖
    have hk_lim : Tendsto kFn (𝓝 0) (𝓝 0) := by
      have h1 : Tendsto (fun h ↦ 2 * ‖ρ₀‖ * |α h|) (𝓝 0) (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hα_lim.abs
      have h2 : Tendsto (fun h : EuclideanSpace ℝ (Fin 4) ↦ 4 * |β h| * ‖h‖) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul hβ_lim.abs).mul (continuous_norm.tendsto 0)
      simpa [kFn] using h1.add h2
    filter_upwards [hk_lim.eventually (Iio_mem_nhds hc)] with h hk
    have hi : ∀ i : Fin 4, |h i| ≤ ‖h‖ := fun i ↦ by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h i
    have h01 : |h 0 + h 1| ≤ 2 * ‖h‖ :=
      (abs_add_le _ _).trans (by linarith [hi 0, hi 1])
    have h23 : ‖complexEuclideanEquiv ⟨h 2, h 3⟩‖ ≤ 2 * ‖h‖ := by
      rw [complexEuclideanEquiv.norm_map]
      exact (Complex.norm_le_abs_re_add_abs_im ⟨h 2, h 3⟩).trans (by linarith [hi 2, hi 3])
    calc ‖(α h * (h 0 + h 1)) • complexEuclideanEquiv ρ₀ +
            (β h * (h 0 + h 1)) • complexEuclideanEquiv ⟨h 2, h 3⟩‖
        ≤ ‖(α h * (h 0 + h 1)) • complexEuclideanEquiv ρ₀‖ +
            ‖(β h * (h 0 + h 1)) • complexEuclideanEquiv ⟨h 2, h 3⟩‖ := norm_add_le _ _
      _ = |α h| * |h 0 + h 1| * ‖ρ₀‖ +
            |β h| * |h 0 + h 1| * ‖complexEuclideanEquiv ⟨h 2, h 3⟩‖ := by
          simp only [norm_smul, Real.norm_eq_abs, abs_mul, complexEuclideanEquiv.norm_map]
      _ ≤ |α h| * (2 * ‖h‖) * ‖ρ₀‖ + |β h| * (2 * ‖h‖) * (2 * ‖h‖) := by
          gcongr
      _ = kFn h * ‖h‖ := by dsimp [kFn]; ring
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hk.le (norm_nonneg h)
  exact hrem_o.congr' hev_diff.symm EventuallyEq.rfl

private lemma stdComplexMLEJacobian_cov_eq {L : ℝ} (hL : 0 < L) (ρ₀ : ℂ) :
    stdComplexMLEJacobian ρ₀ *
        scaledComplexWishart2CovMatrix L (corrCovMatrix2 1 1 ρ₀) *
        (stdComplexMLEJacobian ρ₀).transpose =
      stdComplexWishartCorrAsympCov L ρ₀ := by
  obtain ⟨c00, c11, c01, c02, c03, c12, c13, c22, c33, c23⟩ :=
    scaledComplexWishart2CovMatrix_corrCovMatrix2_one_one L ρ₀
  have hsymm := isSymm_scaledComplexWishart2CovMatrix L (corrCovMatrix2 1 1 ρ₀)
  have c10 := (hsymm.apply 0 1).trans c01
  have c20 := (hsymm.apply 0 2).trans c02
  have c30 := (hsymm.apply 0 3).trans c03
  have c21 := (hsymm.apply 1 2).trans c12
  have c31 := (hsymm.apply 1 3).trans c13
  have c32 := (hsymm.apply 2 3).trans c23
  have hnorm : ‖ρ₀‖ ^ 2 = ρ₀.re ^ 2 + ρ₀.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hd_pos : 0 < 1 + ‖ρ₀‖ ^ 2 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_four, c00, c01, c02, c03, c10, c11, c12, c13, c20, c21, c22, c23, c30, c31,
        c32, c33, stdComplexWishartCorrAsympCov_apply_zero_zero,
        stdComplexWishartCorrAsympCov_apply_zero_one,
        stdComplexWishartCorrAsympCov_apply_one_zero,
        stdComplexWishartCorrAsympCov_apply_one_one, stdComplexMLEJacobian, Matrix.of_apply,
        Fin.reduceEq, ↓reduceIte]
      rw [hnorm]; field_simp [hL.ne', hd_pos.ne']; ring

private lemma aemeasurable_stdComplexMLECoordMap {J : Type*} {N : J → ℕ} {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) (i : J) :
    let _ : IsProbabilityMeasure (scaledComplexWishart2Measure L S) :=
      isProbabilityMeasure_scaledComplexWishart2Measure hL hS
    AEMeasurable (fun ω : Fin (N i) → (ℝ × ℝ) × ℂ ↦
        stdComplexMLECoordMap (wishart2CoordVec (wishart2SampleMean ω)))
      (Measure.pi fun _ : Fin (N i) ↦ scaledComplexWishart2Measure L S) := by
  have heq : (fun ω : Fin (N i) → (ℝ × ℝ) × ℂ ↦
        stdComplexMLECoordMap (wishart2CoordVec (wishart2SampleMean ω))) =
      fun ω ↦ complexEuclideanEquiv (stdComplexWishartCorrMLE ω) := by
    funext ω
    rw [stdComplexMLECoordMap, wishart2CoordInv_wishart2CoordVec, stdComplexWishartCorrMLE_def]
  rw [heq]
  exact (complexEuclideanEquiv.continuous.measurable.comp
    measurable_stdComplexWishartCorrMLE).aemeasurable

/-- **2D $\sqrt{N}$-CLT for `stdComplexWishartCorrMLE` across the full open unit disk**
(including $\rho_0 = 0$): for $L > 1$, $\lVert \rho_0 \rVert < 1$, and $N_i \to \infty$,
$\sqrt{N_i}\,\Phi_{\mathbb{C}}(\widehat{\rho}_{N_i}^{\mathrm{MLE}} - \rho_0)$ converges in
distribution to `multivariateGaussian 0 (stdComplexWishartCorrAsympCov L ρ₀)`. -/
theorem tendstoInDistribution_sqrt_smul_stdComplexWishartCorrMLE_sub
    {J : Type*} {l : Filter J} [l.IsCountablyGenerated] {N : J → ℕ} (hN : Tendsto N l atTop)
    {L : ℝ} (hL : 1 < L) {ρ₀ : ℂ} (hρ : ‖ρ₀‖ < 1) :
    let _ : IsProbabilityMeasure (scaledComplexWishart2Measure L (corrCovMatrix2 1 1 ρ₀)) :=
      isProbabilityMeasure_scaledComplexWishart2Measure hL
        ((posDef_corrCovMatrix2_iff 1 1 ρ₀).mpr ⟨zero_lt_one, zero_lt_one, hρ⟩)
    TendstoInDistribution
      (fun i (ω : Fin (N i) → (ℝ × ℝ) × ℂ) ↦
        √(N i : ℝ) • complexEuclideanEquiv (stdComplexWishartCorrMLE ω - ρ₀))
      l (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun i ↦ Measure.pi fun _ : Fin (N i) ↦
        scaledComplexWishart2Measure L (corrCovMatrix2 1 1 ρ₀))
      (multivariateGaussian 0 (stdComplexWishartCorrAsympCov L ρ₀)) := by
  let S := corrCovMatrix2 1 1 ρ₀
  have hS : S.PosDef := (posDef_corrCovMatrix2_iff 1 1 ρ₀).mpr ⟨zero_lt_one, zero_lt_one, hρ⟩
  let _ : IsProbabilityMeasure (scaledComplexWishart2Measure L S) :=
    isProbabilityMeasure_scaledComplexWishart2Measure hL hS
  let θ₀ := wishart2CoordVec ((1, 1), ρ₀)
  have hθ₀_eq : wishart2CoordVec (((S 0 0).re, (S 1 1).re), S 0 1) = θ₀ := by
    simp [S, θ₀, corrCovMatrix2_apply_zero_zero, corrCovMatrix2_apply_one_one,
      corrCovMatrix2_apply_zero_one]
  have hclt4 : TendstoInDistribution
      (fun i (ω : Fin (N i) → (ℝ × ℝ) × ℂ) ↦
        √(N i : ℝ) • (wishart2CoordVec (wishart2SampleMean ω) - θ₀))
      l (id : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (fun i ↦ Measure.pi fun _ : Fin (N i) ↦ scaledComplexWishart2Measure L S)
      (multivariateGaussian 0 (scaledComplexWishart2CovMatrix L S)) :=
    hθ₀_eq ▸ tendstoInDistribution_sqrt_smul_wishart2SampleMean_sub hN hL hS
  have hr : Tendsto (fun i ↦ √(N i : ℝ)) l atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hcov_psd : (scaledComplexWishart2CovMatrix L S).PosSemidef :=
    posSemidef_scaledComplexWishart2CovMatrix (by linarith) hS
  have hg := hasFDerivAt_stdComplexMLECoordMap hρ
  have hJac := stdComplexMLEJacobian_cov_eq (by linarith : 0 < L) ρ₀
  have hW : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian 0
        (stdComplexMLEJacobian ρ₀ * scaledComplexWishart2CovMatrix L S *
          (stdComplexMLEJacobian ρ₀).transpose))
      (multivariateGaussian 0 (stdComplexWishartCorrAsympCov L ρ₀)) := by
    dsimp only [S]; rw [hJac]; exact HasLaw.id
  have hdelta := tendstoInDistribution_smul_sub_multivariateGaussian_toEuclideanLin
    (S := scaledComplexWishart2CovMatrix L S) (D := stdComplexMLEJacobian ρ₀)
    (g := stdComplexMLECoordMap) (W := id) hcov_psd hr hclt4 HasLaw.id
    (aemeasurable_stdComplexMLECoordMap hL hS) hg hW
  refine hdelta.congr (fun i ↦ .of_forall fun ω ↦ ?_) (.of_forall fun _ ↦ rfl)
  have hg_θ₀ : stdComplexMLECoordMap θ₀ = complexEuclideanEquiv ρ₀ := by
    have hB : (3 / 2 : ℝ) < 1 + 1 := by norm_num
    have h2q : 2 * ‖ρ₀‖ < 1 + 1 := by linarith
    rw [stdComplexMLECoordMap, wishart2CoordInv_wishart2CoordVec,
      hermitianStdComplexCorrMLE_eq_coeff hB h2q, stdMLECoeff_at_two_nonneg (norm_nonneg ρ₀) hρ]
    simp
  have hgy : stdComplexMLECoordMap (wishart2CoordVec (wishart2SampleMean ω)) =
      complexEuclideanEquiv (stdComplexWishartCorrMLE ω) := by
    rw [stdComplexMLECoordMap, wishart2CoordInv_wishart2CoordVec, stdComplexWishartCorrMLE_def]
  rw [hgy, hg_θ₀, ← map_sub]

/-- **Consistency in probability of `stdComplexWishartCorrMLE`**: under
`(scaledComplexWishart2Measure L (corrCovMatrix2 1 1 ρ₀))^(N i)`,
`stdComplexWishartCorrMLE` converges in probability to `ρ₀`. -/
theorem tendsto_measureReal_norm_stdComplexWishartCorrMLE_sub_ge
    {J : Type*} {l : Filter J} [l.IsCountablyGenerated] {N : J → ℕ} (hN : Tendsto N l atTop)
    {L : ℝ} (hL : 1 < L) {ρ₀ : ℂ} (hρ : ‖ρ₀‖ < 1) {ε : ℝ} (hε : 0 < ε) :
    let _ : IsProbabilityMeasure (scaledComplexWishart2Measure L (corrCovMatrix2 1 1 ρ₀)) :=
      isProbabilityMeasure_scaledComplexWishart2Measure hL
        ((posDef_corrCovMatrix2_iff 1 1 ρ₀).mpr ⟨zero_lt_one, zero_lt_one, hρ⟩)
    Tendsto (fun i ↦
      (Measure.pi fun _ : Fin (N i) ↦
        scaledComplexWishart2Measure L (corrCovMatrix2 1 1 ρ₀)).real
        {ω | ε ≤ ‖stdComplexWishartCorrMLE ω - ρ₀‖}) l (𝓝 0) := by
  let _ : IsProbabilityMeasure (scaledComplexWishart2Measure L (corrCovMatrix2 1 1 ρ₀)) :=
    isProbabilityMeasure_scaledComplexWishart2Measure hL
      ((posDef_corrCovMatrix2_iff 1 1 ρ₀).mpr ⟨zero_lt_one, zero_lt_one, hρ⟩)
  have hr : Tendsto (fun i ↦ √(N i : ℝ)) l atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hclt := tendstoInDistribution_sqrt_smul_stdComplexWishartCorrMLE_sub hN hL hρ
  have hclt' : TendstoInDistribution
      (fun i (ω : Fin (N i) → (ℝ × ℝ) × ℂ) ↦
        √(N i : ℝ) •
          (complexEuclideanEquiv (stdComplexWishartCorrMLE ω) - complexEuclideanEquiv ρ₀))
      l (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun i ↦ Measure.pi fun _ : Fin (N i) ↦
        scaledComplexWishart2Measure L (corrCovMatrix2 1 1 ρ₀))
      (multivariateGaussian 0 (stdComplexWishartCorrAsympCov L ρ₀)) :=
    hclt.congr (fun _ ↦ .of_forall fun _ ↦ by rw [map_sub]) (.of_forall fun _ ↦ rfl)
  have hprob := tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hr hclt' hε
  refine hprob.congr fun i ↦ congrArg _ ?_
  ext ω
  simp only [Set.mem_ofPred_eq, ← map_sub, LinearIsometryEquiv.norm_map]

/-- **Radial modulus $\sqrt{N}$-CLT for `stdComplexWishartCorrMLE`**: when $L > 1$,
$0 < \lVert \rho_0 \rVert < 1$, and $N_i \to \infty$,
$\sqrt{N_i}(\lVert \widehat{\rho}_{N_i}^{\mathrm{MLE}} \rVert - \lVert \rho_0 \rVert)$ converges
in distribution to $\mathcal{N}(0, \sigma_{\mathrm{MLE}}^2(L, \lVert \rho_0 \rVert))$. -/
theorem tendstoInDistribution_sqrt_mul_norm_stdComplexWishartCorrMLE_sub
    {J : Type*} {l : Filter J} [l.IsCountablyGenerated] {N : J → ℕ} (hN : Tendsto N l atTop)
    {L : ℝ} (hL : 1 < L) {ρ₀ : ℂ} (hρ_pos : 0 < ‖ρ₀‖) (hρ : ‖ρ₀‖ < 1) :
    let _ : IsProbabilityMeasure (scaledComplexWishart2Measure L (corrCovMatrix2 1 1 ρ₀)) :=
      isProbabilityMeasure_scaledComplexWishart2Measure hL
        ((posDef_corrCovMatrix2_iff 1 1 ρ₀).mpr ⟨zero_lt_one, zero_lt_one, hρ⟩)
    let v : ℝ≥0 := NNReal.mk (stdRealWishartCorrAsympVar L ‖ρ₀‖)
      (stdRealWishartCorrAsympVar_nonneg (by linarith) _)
    let _ : IsProbabilityMeasure (gaussianReal 0 v) := instIsProbabilityMeasureGaussianReal 0 v
    TendstoInDistribution
      (fun i (ω : Fin (N i) → (ℝ × ℝ) × ℂ) ↦
        √(N i : ℝ) * (‖stdComplexWishartCorrMLE ω‖ - ‖ρ₀‖))
      l (id : ℝ → ℝ)
      (fun i ↦ Measure.pi fun _ : Fin (N i) ↦
        scaledComplexWishart2Measure L (corrCovMatrix2 1 1 ρ₀))
      (gaussianReal 0 v) := by
  let S := corrCovMatrix2 1 1 ρ₀
  have hS : S.PosDef := (posDef_corrCovMatrix2_iff 1 1 ρ₀).mpr ⟨zero_lt_one, zero_lt_one, hρ⟩
  let _ : IsProbabilityMeasure (scaledComplexWishart2Measure L S) :=
    isProbabilityMeasure_scaledComplexWishart2Measure hL hS
  let v : ℝ≥0 := NNReal.mk (stdRealWishartCorrAsympVar L ‖ρ₀‖)
    (stdRealWishartCorrAsympVar_nonneg (by linarith) _)
  let _ : IsProbabilityMeasure (gaussianReal 0 v) := instIsProbabilityMeasureGaussianReal 0 v
  have hclt2 := tendstoInDistribution_sqrt_smul_stdComplexWishartCorrMLE_sub hN hL hρ
  have hr : Tendsto (fun i ↦ √(N i : ℝ)) l atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  let u₀ : EuclideanSpace ℝ (Fin 2) := complexEuclideanEquiv ρ₀
  have hu₀_norm : ‖u₀‖ = ‖ρ₀‖ := complexEuclideanEquiv.norm_map ρ₀
  have hsq_d := (hasStrictFDerivAt_norm_sq u₀).hasFDerivAt
  have hgrad_norm : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖)
      (innerSL ℝ (‖u₀‖⁻¹ • u₀)) u₀ := by
    have hsq_ne : ‖u₀‖ ^ 2 ≠ 0 := (sq_pos_of_pos (hu₀_norm ▸ hρ_pos)).ne'
    have hsqrt := HasFDerivAt.sqrt hsq_d hsq_ne
    refine (hsqrt.congr_of_eventuallyEq
      (.of_forall fun x ↦ (Real.sqrt_sq (norm_nonneg x)).symm)).congr_fderiv ?_
    ext h
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]
    rw [Real.sqrt_sq (norm_nonneg u₀)]; ring
  have hclt_base : TendstoInDistribution
      (fun i (ω : Fin (N i) → (ℝ × ℝ) × ℂ) ↦
        √(N i : ℝ) • (complexEuclideanEquiv (stdComplexWishartCorrMLE ω) - u₀))
      l (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun i ↦ Measure.pi fun _ : Fin (N i) ↦ scaledComplexWishart2Measure L S)
      (multivariateGaussian 0 (stdComplexWishartCorrAsympCov L ρ₀)) :=
    hclt2.congr (fun _ ↦ .of_forall fun _ ↦ by rw [map_sub]) (.of_forall fun _ ↦ rfl)
  let g_grad := ‖u₀‖⁻¹ • u₀
  let v_rad : ℝ≥0 := ⟨g_grad.ofLp ⬝ᵥ (stdComplexWishartCorrAsympCov L ρ₀).mulVec g_grad.ofLp,
    (posSemidef_stdComplexWishartCorrAsympCov (by linarith) hρ.le).dotProduct_mulVec_nonneg _⟩
  let _ : IsProbabilityMeasure (gaussianReal 0 v_rad) :=
    instIsProbabilityMeasureGaussianReal 0 v_rad
  have hv_eq : v_rad = v := by
    apply NNReal.coe_injective
    change g_grad.ofLp ⬝ᵥ (stdComplexWishartCorrAsympCov L ρ₀).mulVec g_grad.ofLp =
      stdRealWishartCorrAsympVar L ‖ρ₀‖
    have hg0 : g_grad 0 = ρ₀.re / ‖ρ₀‖ := by
      change ‖u₀‖⁻¹ * u₀ 0 = ρ₀.re / ‖ρ₀‖
      rw [hu₀_norm]; simp [u₀, div_eq_inv_mul]
    have hg1 : g_grad 1 = ρ₀.im / ‖ρ₀‖ := by
      change ‖u₀‖⁻¹ * u₀ 1 = ρ₀.im / ‖ρ₀‖
      rw [hu₀_norm]; simp [u₀, div_eq_inv_mul]
    have hqf := stdComplexWishartCorrAsympCov_quadForm L ρ₀ g_grad.ofLp
    have hstar : star g_grad.ofLp ⬝ᵥ (stdComplexWishartCorrAsympCov L ρ₀ *ᵥ g_grad.ofLp) =
        g_grad.ofLp ⬝ᵥ (stdComplexWishartCorrAsympCov L ρ₀).mulVec g_grad.ofLp := rfl
    rw [← hstar, hqf, hg0, hg1, stdRealWishartCorrAsympVar_def]
    have hn : ‖ρ₀‖ ^ 2 = ρ₀.re ^ 2 + ρ₀.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hLpos : (0 : ℝ) < L := by linarith
    have hd_pos : 0 < 1 + ‖ρ₀‖ ^ 2 := by positivity
    field_simp [hLpos.ne', hρ_pos.ne', hd_pos.ne']
    nlinarith [hn]
  have hW : HasLaw (id : ℝ → ℝ) (gaussianReal 0 v_rad) (gaussianReal 0 v) := by
    rw [hv_eq]; exact HasLaw.id
  have hdelta := tendstoInDistribution_smul_sub_gaussianReal_of_hasFDerivAt
    (S := stdComplexWishartCorrAsympCov L ρ₀) (grad := g_grad)
    (g := fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) (W := id)
    (posSemidef_stdComplexWishartCorrAsympCov (by linarith) hρ.le) hr hclt_base HasLaw.id
    (fun _ ↦ ((continuous_norm.comp complexEuclideanEquiv.continuous).measurable.comp
      measurable_stdComplexWishartCorrMLE).aemeasurable)
    hgrad_norm hW
  refine hdelta.congr (fun _ ↦ .of_forall fun _ ↦ ?_) (.of_forall fun _ ↦ rfl)
  dsimp only
  rw [complexEuclideanEquiv.norm_map, hu₀_norm]

private noncomputable def stdRealMLECoordMap (y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  hermitianStdRealCorrMLE (wishart2CoordInv y)

private lemma hasFDerivAt_stdRealMLECoordMap {r₀ : ℝ} (hr : |r₀| < 1) :
    let v : EuclideanSpace ℝ (Fin 4) := toLp 2 ![-r₀ / (1 + r₀ ^ 2), -r₀ / (1 + r₀ ^ 2), 1, 0]
    HasFDerivAt stdRealMLECoordMap (innerSL ℝ v) (wishart2CoordVec ((1, 1), (r₀ : ℂ))) := by
  intro v
  let p0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y ↦ toLp 2 ![y 0, y 1, y 2, 0],
        map_add' := fun a b ↦ by ext i; fin_cases i <;> simp,
        map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp }
  let proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hρ : ‖(r₀ : ℂ)‖ < 1 := by simpa using hr
  have hθ : p0 (wishart2CoordVec ((1, 1), (r₀ : ℂ))) = wishart2CoordVec ((1, 1), (r₀ : ℂ)) := by
    ext i; fin_cases i <;> simp [p0]
  have hcomp : HasFDerivAt (fun y ↦ proj0 (stdComplexMLECoordMap (p0 y)))
      (proj0.comp ((LinearMap.toContinuousLinearMap
        (stdComplexMLEJacobian (r₀ : ℂ)).toEuclideanLin).comp p0))
      (wishart2CoordVec ((1, 1), (r₀ : ℂ))) :=
    proj0.hasFDerivAt.comp _ ((hθ ▸ hasFDerivAt_stdComplexMLECoordMap hρ).comp _ p0.hasFDerivAt)
  have heq : (fun y ↦ proj0 (stdComplexMLECoordMap (p0 y))) = stdRealMLECoordMap := by
    funext y
    have hwish : wishart2CoordInv (p0 y) =
        ((wishart2CoordInv y).1, ((wishart2CoordInv y).2.re : ℂ)) := by
      have h0 : (p0 y) 0 = y 0 := rfl
      have h1 : (p0 y) 1 = y 1 := rfl
      have h2 : (p0 y) 2 = y 2 := rfl
      have h3 : (p0 y) 3 = 0 := rfl
      rw [wishart2CoordInv_def, wishart2CoordInv_def]
      exact Prod.ext (Prod.ext h0 h1) (Complex.ext h2 h3)
    simp only [proj0, stdComplexMLECoordMap, stdRealMLECoordMap, hermitianStdRealCorrMLE_def,
      EuclideanSpace.coe_proj, complexEuclideanEquiv_apply, Matrix.cons_val_zero]
    rw [hwish]
  rw [heq] at hcomp
  refine hcomp.congr_fderiv ?_
  ext h
  have hv0 : v 0 = -r₀ / (1 + r₀ ^ 2) := rfl
  have hv1 : v 1 = -r₀ / (1 + r₀ ^ 2) := rfl
  have hv2 : v 2 = 1 := rfl
  have hv3 : v 3 = 0 := rfl
  have hp0 : (p0 h) 0 = h 0 := rfl
  have hp1 : (p0 h) 1 = h 1 := rfl
  have hp2 : (p0 h) 2 = h 2 := rfl
  have hp3 : (p0 h) 3 = 0 := rfl
  change ((stdComplexMLEJacobian (r₀ : ℂ)).toEuclideanLin (p0 h)) 0 = ⟪v, h⟫
  simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hp0, hp1, hp2, hp3, hv0, hv1, hv2, hv3,
    stdComplexMLEJacobian, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

/-- **1D $\sqrt{N}$-CLT for `stdRealWishartCorrMLE` across $(-1, 1)$** (including $r_0 = 0$): for
$L > 1$, $|r_0| < 1$, and $N_i \to \infty$,
$\sqrt{N_i}(\widehat{r}_{N_i}^{\mathrm{MLE}} - r_0)$ converges in distribution to
$\mathcal{N}(0, \sigma_{\mathrm{MLE}}^2(L, r_0))$. -/
theorem tendstoInDistribution_sqrt_mul_stdRealWishartCorrMLE_sub
    {J : Type*} {l : Filter J} [l.IsCountablyGenerated] {N : J → ℕ} (hN : Tendsto N l atTop)
    {L r₀ : ℝ} (hL : 1 < L) (hr : |r₀| < 1) :
    let _ : IsProbabilityMeasure (scaledComplexWishart2Measure L (corrCovMatrix2 1 1 (r₀ : ℂ))) :=
      isProbabilityMeasure_scaledComplexWishart2Measure hL
        ((posDef_corrCovMatrix2_iff 1 1 (r₀ : ℂ)).mpr
          ⟨zero_lt_one, zero_lt_one, by simpa using hr⟩)
    let v₀ : ℝ≥0 := NNReal.mk (stdRealWishartCorrAsympVar L r₀)
      (stdRealWishartCorrAsympVar_nonneg (by linarith) _)
    let _ : IsProbabilityMeasure (gaussianReal 0 v₀) := instIsProbabilityMeasureGaussianReal 0 v₀
    TendstoInDistribution
      (fun i (ω : Fin (N i) → (ℝ × ℝ) × ℂ) ↦
        √(N i : ℝ) * (stdRealWishartCorrMLE ω - r₀))
      l (id : ℝ → ℝ)
      (fun i ↦ Measure.pi fun _ : Fin (N i) ↦
        scaledComplexWishart2Measure L (corrCovMatrix2 1 1 (r₀ : ℂ)))
      (gaussianReal 0 v₀) := by
  let S := corrCovMatrix2 1 1 (r₀ : ℂ)
  have hS : S.PosDef := (posDef_corrCovMatrix2_iff 1 1 (r₀ : ℂ)).mpr
    ⟨zero_lt_one, zero_lt_one, by simpa using hr⟩
  let _ : IsProbabilityMeasure (scaledComplexWishart2Measure L S) :=
    isProbabilityMeasure_scaledComplexWishart2Measure hL hS
  let v₀ : ℝ≥0 := NNReal.mk (stdRealWishartCorrAsympVar L r₀)
    (stdRealWishartCorrAsympVar_nonneg (by linarith) _)
  let _ : IsProbabilityMeasure (gaussianReal 0 v₀) := instIsProbabilityMeasureGaussianReal 0 v₀
  let θ₀ := wishart2CoordVec ((1, 1), (r₀ : ℂ))
  have hθ₀_eq : wishart2CoordVec (((S 0 0).re, (S 1 1).re), S 0 1) = θ₀ := by
    simp [S, θ₀, corrCovMatrix2_apply_zero_zero, corrCovMatrix2_apply_one_one,
      corrCovMatrix2_apply_zero_one]
  have hclt4 : TendstoInDistribution
      (fun i (ω : Fin (N i) → (ℝ × ℝ) × ℂ) ↦
        √(N i : ℝ) • (wishart2CoordVec (wishart2SampleMean ω) - θ₀))
      l (id : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (fun i ↦ Measure.pi fun _ : Fin (N i) ↦ scaledComplexWishart2Measure L S)
      (multivariateGaussian 0 (scaledComplexWishart2CovMatrix L S)) :=
    hθ₀_eq ▸ tendstoInDistribution_sqrt_smul_wishart2SampleMean_sub hN hL hS
  have hrate : Tendsto (fun i ↦ √(N i : ℝ)) l atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hcov_psd : (scaledComplexWishart2CovMatrix L S).PosSemidef :=
    posSemidef_scaledComplexWishart2CovMatrix (by linarith) hS
  let v : EuclideanSpace ℝ (Fin 4) := toLp 2 ![-r₀ / (1 + r₀ ^ 2), -r₀ / (1 + r₀ ^ 2), 1, 0]
  have hgrad := hasFDerivAt_stdRealMLECoordMap hr
  let v_var : ℝ≥0 := ⟨v.ofLp ⬝ᵥ (scaledComplexWishart2CovMatrix L S).mulVec v.ofLp,
    hcov_psd.dotProduct_mulVec_nonneg v.ofLp⟩
  let _ : IsProbabilityMeasure (gaussianReal 0 v_var) :=
    instIsProbabilityMeasureGaussianReal 0 v_var
  have hv_eq : v_var = v₀ := by
    apply NNReal.coe_injective
    change v.ofLp ⬝ᵥ (scaledComplexWishart2CovMatrix L S).mulVec v.ofLp =
      stdRealWishartCorrAsympVar L r₀
    obtain ⟨c00, c11, c01, c02, c03, c12, c13, c22, c33, c23⟩ :=
      scaledComplexWishart2CovMatrix_corrCovMatrix2_one_one L (r₀ : ℂ)
    have hsymm := isSymm_scaledComplexWishart2CovMatrix L S
    have c10 := (hsymm.apply 0 1).trans c01
    have c20 := (hsymm.apply 0 2).trans c02
    have c30 := (hsymm.apply 0 3).trans c03
    have c21 := (hsymm.apply 1 2).trans c12
    have c31 := (hsymm.apply 1 3).trans c13
    have c32 := (hsymm.apply 2 3).trans c23
    have hv0 : v 0 = -r₀ / (1 + r₀ ^ 2) := rfl
    have hv1 : v 1 = -r₀ / (1 + r₀ ^ 2) := rfl
    have hv2 : v 2 = 1 := rfl
    have hv3 : v 3 = 0 := rfl
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
    change v 0 * (scaledComplexWishart2CovMatrix L S 0 0 * v 0 +
        scaledComplexWishart2CovMatrix L S 0 1 * v 1 +
        scaledComplexWishart2CovMatrix L S 0 2 * v 2 +
        scaledComplexWishart2CovMatrix L S 0 3 * v 3) +
      v 1 * (scaledComplexWishart2CovMatrix L S 1 0 * v 0 +
        scaledComplexWishart2CovMatrix L S 1 1 * v 1 +
        scaledComplexWishart2CovMatrix L S 1 2 * v 2 +
        scaledComplexWishart2CovMatrix L S 1 3 * v 3) +
      v 2 * (scaledComplexWishart2CovMatrix L S 2 0 * v 0 +
        scaledComplexWishart2CovMatrix L S 2 1 * v 1 +
        scaledComplexWishart2CovMatrix L S 2 2 * v 2 +
        scaledComplexWishart2CovMatrix L S 2 3 * v 3) +
      v 3 * (scaledComplexWishart2CovMatrix L S 3 0 * v 0 +
        scaledComplexWishart2CovMatrix L S 3 1 * v 1 +
        scaledComplexWishart2CovMatrix L S 3 2 * v 2 +
        scaledComplexWishart2CovMatrix L S 3 3 * v 3) = stdRealWishartCorrAsympVar L r₀
    rw [c00, c01, c02, c03, c10, c11, c12, c13, c20, c21, c22, c23, c30, c31, c32, c33,
      hv0, hv1, hv2, hv3]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, stdRealWishartCorrAsympVar_def]
    have hLpos : (0 : ℝ) < L := by linarith
    have hd_pos : 0 < 1 + r₀ ^ 2 := by positivity
    field_simp [hLpos.ne', hd_pos.ne']; ring
  have hW : HasLaw (id : ℝ → ℝ) (gaussianReal 0 v_var) (gaussianReal 0 v₀) := by
    rw [hv_eq]; exact HasLaw.id
  have hdelta := tendstoInDistribution_smul_sub_gaussianReal_of_hasFDerivAt
    (S := scaledComplexWishart2CovMatrix L S) (grad := v) (g := stdRealMLECoordMap) (W := id)
    hcov_psd hrate hclt4 HasLaw.id
    (fun i ↦ measurable_stdRealWishartCorrMLE.aemeasurable.congr (.of_forall fun ω ↦ by
      dsimp only [Function.comp_apply]
      rw [stdRealMLECoordMap, wishart2CoordInv_wishart2CoordVec, stdRealWishartCorrMLE_def]))
    hgrad hW
  refine hdelta.congr (fun _ ↦ .of_forall fun ω ↦ ?_) (.of_forall fun _ ↦ rfl)
  have hg_θ₀ : stdRealMLECoordMap θ₀ = r₀ := by
    have hB : (3 / 2 : ℝ) < 1 + 1 := by norm_num
    have h2q : 2 * ‖(r₀ : ℂ)‖ < 1 + 1 := by simpa using by linarith [hr]
    have hre := hermitianStdComplexCorrMLE_eq_coeff (x := ((1, 1), (r₀ : ℂ))) hB h2q
    have hc1 := stdMLECoeff_at_two_nonneg (norm_nonneg (r₀ : ℂ)) (by simpa using hr)
    simp only [stdRealMLECoordMap, θ₀, wishart2CoordInv_wishart2CoordVec,
      hermitianStdRealCorrMLE_def, Complex.ofReal_re]
    rw [hre, hc1]; simp
  have hgy : stdRealMLECoordMap (wishart2CoordVec (wishart2SampleMean ω)) =
      stdRealWishartCorrMLE ω := by
    rw [stdRealMLECoordMap, wishart2CoordInv_wishart2CoordVec, stdRealWishartCorrMLE_def]
  rw [hgy, hg_θ₀]

/-- **Consistency in probability of `stdRealWishartCorrMLE`**: under
`(scaledComplexWishart2Measure L (corrCovMatrix2 1 1 (r₀ : ℂ)))^(N i)`,
`stdRealWishartCorrMLE` converges in probability to `r₀`. -/
theorem tendsto_measureReal_abs_stdRealWishartCorrMLE_sub_ge
    {J : Type*} {l : Filter J} [l.IsCountablyGenerated] {N : J → ℕ} (hN : Tendsto N l atTop)
    {L r₀ : ℝ} (hL : 1 < L) (hr : |r₀| < 1) {ε : ℝ} (hε : 0 < ε) :
    let _ : IsProbabilityMeasure (scaledComplexWishart2Measure L (corrCovMatrix2 1 1 (r₀ : ℂ))) :=
      isProbabilityMeasure_scaledComplexWishart2Measure hL
        ((posDef_corrCovMatrix2_iff 1 1 (r₀ : ℂ)).mpr
          ⟨zero_lt_one, zero_lt_one, by simpa using hr⟩)
    Tendsto (fun i ↦
      (Measure.pi fun _ : Fin (N i) ↦
        scaledComplexWishart2Measure L (corrCovMatrix2 1 1 (r₀ : ℂ))).real
        {ω | ε ≤ |stdRealWishartCorrMLE ω - r₀|}) l (𝓝 0) := by
  let _ : IsProbabilityMeasure (scaledComplexWishart2Measure L (corrCovMatrix2 1 1 (r₀ : ℂ))) :=
    isProbabilityMeasure_scaledComplexWishart2Measure hL
      ((posDef_corrCovMatrix2_iff 1 1 (r₀ : ℂ)).mpr
        ⟨zero_lt_one, zero_lt_one, by simpa using hr⟩)
  have hrate : Tendsto (fun i ↦ √(N i : ℝ)) l atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hclt := tendstoInDistribution_sqrt_mul_stdRealWishartCorrMLE_sub hN hL hr
  have hprob := tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hrate hclt hε
  refine hprob.congr fun i ↦ congrArg _ ?_
  ext ω
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs]

/-! ### Section 3: Non-Real Interior Witness and Variance Inflation -/

/-- Active non-vacuity witness at $L = 2$ and $\rho_0 = (3 + 4 i) / 10 \in \mathbb{D}$
($\lVert \rho_0 \rVert = 1 / 2$): certifies positive definiteness and strictly negative
off-diagonal entries of `sampleComplexCorrAsympCov 2 ρ₀` and `stdComplexWishartCorrAsympCov 2 ρ₀`,
both 2D $\sqrt{N}$ Gaussian CLTs, and strict $(1 + \lVert \rho_0 \rVert^2) = 5 / 4$ radial
variance inflation $(1 - \lVert \rho_0 \rVert^2)^2 / (2 L) = 9 / 64 > 9 / 80 =
\sigma_{\mathrm{MLE}}^2(2, \lVert \rho_0 \rVert)$. -/
theorem exists_complexWishart_estimation_witness :
    let ρ₀ : ℂ := ⟨3 / 10, 4 / 10⟩
    let S := corrCovMatrix2 1 1 ρ₀
    let _ : IsProbabilityMeasure (scaledComplexWishart2Measure 2 S) :=
      isProbabilityMeasure_scaledComplexWishart2Measure (by norm_num)
        ((posDef_corrCovMatrix2_iff 1 1 ρ₀).mpr ⟨zero_lt_one, zero_lt_one, by
          have hn : ‖ρ₀‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num [ρ₀]
          nlinarith [norm_nonneg ρ₀]⟩)
    ‖ρ₀‖ = 1 / 2 ∧
      ρ₀.im ≠ 0 ∧
      (sampleComplexCorrAsympCov 2 ρ₀).PosDef ∧
      (stdComplexWishartCorrAsympCov 2 ρ₀).PosDef ∧
      sampleComplexCorrAsympCov 2 ρ₀ 0 1 < 0 ∧
      stdComplexWishartCorrAsympCov 2 ρ₀ 0 1 < 0 ∧
      (1 - ‖ρ₀‖ ^ 2) ^ 2 / (2 * 2) = 9 / 64 ∧
      stdRealWishartCorrAsympVar 2 ‖ρ₀‖ = 9 / 80 ∧
      stdRealWishartCorrAsympVar 2 ‖ρ₀‖ < (1 - ‖ρ₀‖ ^ 2) ^ 2 / (2 * 2) ∧
      TendstoInDistribution
        (fun (n : ℕ) (ω : Fin n → (ℝ × ℝ) × ℂ) ↦
          √(n : ℝ) • complexEuclideanEquiv (sampleComplexCorr ω - ρ₀))
        atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (fun n ↦ Measure.pi fun _ : Fin n ↦ scaledComplexWishart2Measure 2 S)
        (multivariateGaussian 0 (sampleComplexCorrAsympCov 2 ρ₀)) ∧
      TendstoInDistribution
        (fun (n : ℕ) (ω : Fin n → (ℝ × ℝ) × ℂ) ↦
          √(n : ℝ) • complexEuclideanEquiv (stdComplexWishartCorrMLE ω - ρ₀))
        atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (fun n ↦ Measure.pi fun _ : Fin n ↦ scaledComplexWishart2Measure 2 S)
        (multivariateGaussian 0 (stdComplexWishartCorrAsympCov 2 ρ₀)) := by
  let ρ₀ : ℂ := ⟨3 / 10, 4 / 10⟩
  let S := corrCovMatrix2 1 1 ρ₀
  have hnorm : ‖ρ₀‖ = 1 / 2 := by
    have hsq : ‖ρ₀‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num [ρ₀]
    nlinarith [norm_nonneg ρ₀]
  have hρ : ‖ρ₀‖ < 1 := by linarith
  have hL : (1 : ℝ) < 2 := by norm_num
  let _ : IsProbabilityMeasure (scaledComplexWishart2Measure 2 S) :=
    isProbabilityMeasure_scaledComplexWishart2Measure hL
      ((posDef_corrCovMatrix2_iff 1 1 ρ₀).mpr ⟨zero_lt_one, zero_lt_one, hρ⟩)
  have h01_samp : sampleComplexCorrAsympCov 2 ρ₀ 0 1 = -9 / 400 := by
    simp only [sampleComplexCorrAsympCov_apply_zero_one, hnorm]; norm_num [ρ₀]
  have h01_mle : stdComplexWishartCorrAsympCov 2 ρ₀ 0 1 = -9 / 250 := by
    simp only [stdComplexWishartCorrAsympCov_apply_zero_one, hnorm]; norm_num [ρ₀]
  have hv_samp : (1 - ‖ρ₀‖ ^ 2) ^ 2 / (2 * 2) = 9 / 64 := by rw [hnorm]; norm_num
  have hv_mle : stdRealWishartCorrAsympVar 2 ‖ρ₀‖ = 9 / 80 := by
    simp [stdRealWishartCorrAsympVar_def, hnorm]; norm_num
  refine ⟨hnorm, by norm_num [ρ₀],
    posDef_sampleComplexCorrAsympCov (by norm_num) hρ,
    posDef_stdComplexWishartCorrAsympCov (by norm_num) hρ,
    h01_samp.trans_lt (by norm_num), h01_mle.trans_lt (by norm_num), hv_samp, hv_mle,
    by rw [hv_mle, hv_samp]; norm_num,
    tendstoInDistribution_sqrt_smul_sampleComplexCorr_sub tendsto_id hL zero_lt_one zero_lt_one hρ,
    tendstoInDistribution_sqrt_smul_stdComplexWishartCorrMLE_sub tendsto_id hL hρ⟩

end ProbabilityTheory

end
