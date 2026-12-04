module

public import PaperLib.InformationTheory.FisherInformation.Multivariate.Basic
public import PaperLib.InformationTheory.FisherInformation.Score.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.InformationTheory.FisherInformation.DataProcessing.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Location–Scale Parametric Scores and Fisher Information for Univariate Real Gaussians

Parametric score functions, $L^2(\mathcal{N}(m, v_+))$ score elements, inner products, QMD
(`HasScoreAt` / `HasLinearScoreOpAt`), Fisher information, and $2 \times 2$ Fisher matrices for
`t ↦ gaussianReal (μ t) (v t).toNNReal` under standard Lean axioms.

## Main declarations

* `gaussianRealLocationScaleScoreFun`, `gaussianRealLocationScaleScore`: pointwise / $L^2$ score.
* `inner_gaussianRealLocationScaleScore`, `norm_sq_gaussianRealLocationScaleScore`: $L^2$ inner
  product and squared norm ($v > 0$).
* `hasScoreAt_gaussianReal_locationScale`, `fisherInfo_gaussianReal_locationScale`,
  `toReal_fisherInfo_gaussianReal_locationScale`: scalar QMD and Fisher information.
* `gaussianRealLocationScaleScoreOp`, `gaussianRealLocationScaleCoordScoreOp`,
  `hasLinearScoreOpAt_gaussianReal_locationScale`, `fisherMatrix_gaussianReal_locationScale`,
  `posDef_fisherMatrix_gaussianReal_locationScale`: linear score ops and Fisher matrix.
* `exists_gaussianReal_locationScale_fisherMatrix_witness`,
  `fisherInfo_gaussianReal_locationScale_zero_var_eq_top`: `(0, 1)` witness and `v θ = 0` blowup.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

namespace InformationTheory

/-! ### Location–Scale Pointwise Score and L² Element -/

section ScoreElement

/-- Pointwise location–scale score function for `gaussianReal m v.toNNReal`. -/
def gaussianRealLocationScaleScoreFun (m m' v v' x : ℝ) : ℝ :=
  m' * (x - m) / v + v' * ((x - m) ^ 2 / v - 1) / (2 * v)

/-- Definitional unfolding of `gaussianRealLocationScaleScoreFun`. -/
lemma gaussianRealLocationScaleScoreFun_def (m m' v v' : ℝ) :
    gaussianRealLocationScaleScoreFun m m' v v' =
      fun x ↦ m' * (x - m) / v + v' * ((x - m) ^ 2 / v - 1) / (2 * v) := by rfl

/-- Evaluation of `gaussianRealLocationScaleScoreFun m m' v v'` at `x`. -/
@[simp, grind =]
theorem gaussianRealLocationScaleScoreFun_apply (m m' v v' x : ℝ) :
    gaussianRealLocationScaleScoreFun m m' v v' x =
      m' * (x - m) / v + v' * ((x - m) ^ 2 / v - 1) / (2 * v) := by rfl

/-- Continuity of `x ↦ gaussianRealLocationScaleScoreFun m m' v v' x`. -/
@[fun_prop]
theorem continuous_gaussianRealLocationScaleScoreFun (m m' v v' : ℝ) :
    Continuous (gaussianRealLocationScaleScoreFun m m' v v') := by
  rw [gaussianRealLocationScaleScoreFun_def]; fun_prop

/-- Measurability of `x ↦ gaussianRealLocationScaleScoreFun m m' v v' x`. -/
@[fun_prop]
theorem measurable_gaussianRealLocationScaleScoreFun (m m' v v' : ℝ) :
    Measurable (gaussianRealLocationScaleScoreFun m m' v v') :=
  (continuous_gaussianRealLocationScaleScoreFun m m' v v').measurable

/-- `gaussianRealLocationScaleScoreFun m m' v v'` lies in $L^2(\mathcal{N}(m, v_+))$. -/
theorem memLp_gaussianRealLocationScaleScoreFun (m m' v v' : ℝ) :
    MemLp (gaussianRealLocationScaleScoreFun m m' v v') 2 (gaussianReal m v.toNNReal) := by
  let q : Polynomial ℝ := Polynomial.C (m' / v) * (Polynomial.X - Polynomial.C m) +
    Polynomial.C (v' / (2 * v)) * (Polynomial.C v⁻¹ * (Polynomial.X - Polynomial.C m) ^ 2 - 1)
  refine (TauCeti.memLp_two_eval_gaussianReal m v.toNNReal q).ae_eq (ae_of_all _ fun x ↦ ?_)
  simp [q]; ring

/-- $L^2(\mathcal{N}(m, v_+))$ score element of `gaussianRealLocationScaleScoreFun`. -/
def gaussianRealLocationScaleScore (m m' v v' : ℝ) : Lp ℝ 2 (gaussianReal m v.toNNReal) :=
  (memLp_gaussianRealLocationScaleScoreFun m m' v v').toLp
    (gaussianRealLocationScaleScoreFun m m' v v')

/-- Definitional unfolding of `gaussianRealLocationScaleScore`. -/
lemma gaussianRealLocationScaleScore_def (m m' v v' : ℝ) :
    gaussianRealLocationScaleScore m m' v v' = (memLp_gaussianRealLocationScaleScoreFun
      m m' v v').toLp (gaussianRealLocationScaleScoreFun m m' v v') := by rfl

/-- Almost-everywhere evaluation of `gaussianRealLocationScaleScore m m' v v'`. -/
theorem coeFn_gaussianRealLocationScaleScore (m m' v v' : ℝ) :
    (gaussianRealLocationScaleScore m m' v v' : ℝ → ℝ) =ᵐ[gaussianReal m v.toNNReal]
      fun x ↦ m' * (x - m) / v + v' * ((x - m) ^ 2 / v - 1) / (2 * v) :=
  (memLp_gaussianRealLocationScaleScoreFun m m' v v').coeFn_toLp

/-- Additivity of `gaussianRealLocationScaleScore` in the tangent parameters `(m', v')`. -/
theorem gaussianRealLocationScaleScore_add (m m₁' m₂' v v₁' v₂' : ℝ) :
    gaussianRealLocationScaleScore m (m₁' + m₂') v (v₁' + v₂') =
      gaussianRealLocationScaleScore m m₁' v v₁' +
        gaussianRealLocationScaleScore m m₂' v v₂' := by
  refine Lp.ext (by
    filter_upwards [coeFn_gaussianRealLocationScaleScore m (m₁' + m₂') v (v₁' + v₂'),
      Lp.coeFn_add (gaussianRealLocationScaleScore m m₁' v v₁') _,
      coeFn_gaussianRealLocationScaleScore m m₁' v v₁',
      coeFn_gaussianRealLocationScaleScore m m₂' v v₂'] with x hsum hadd h1 h2
    rw [hsum, hadd, Pi.add_apply, h1, h2]; ring)

/-- Scalar homogeneity of `gaussianRealLocationScaleScore` in `(m', v')`. -/
theorem gaussianRealLocationScaleScore_smul (c m m' v v' : ℝ) :
    gaussianRealLocationScaleScore m (c * m') v (c * v') =
      c • gaussianRealLocationScaleScore m m' v v' := by
  refine Lp.ext (by
    filter_upwards [coeFn_gaussianRealLocationScaleScore m (c * m') v (c * v'),
      Lp.coeFn_smul c (gaussianRealLocationScaleScore m m' v v'),
      coeFn_gaussianRealLocationScaleScore m m' v v'] with x hsm hcoe h1
    rw [hsm, hcoe, Pi.smul_apply, smul_eq_mul, h1]; ring)

end ScoreElement

/-! ### L² Inner Product and Norm of Location–Scale Scores -/

section InnerProduct

private lemma integrable_sub_pow_gaussianReal (m v : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ (x - m) ^ k) (gaussianReal m v.toNNReal) :=
  ((TauCeti.memLp_two_eval_gaussianReal m v.toNNReal
    ((Polynomial.X - Polynomial.C m) ^ k)).integrable one_le_two).congr <|
    ae_of_all _ fun x ↦ by simp

/-- Exact $L^2(\mathcal{N}(m, v))$ inner product of two location–scale scores ($v > 0$). -/
theorem inner_gaussianRealLocationScaleScore {m m₁' m₂' v v₁' v₂' : ℝ} (hv : 0 < v) :
    ⟪gaussianRealLocationScaleScore m m₁' v v₁',
        gaussianRealLocationScaleScore m m₂' v v₂'⟫_ℝ =
      m₁' * m₂' / v + v₁' * v₂' / (2 * v ^ 2) := by
  have hvc : (v.toNNReal : ℝ) = v := Real.coe_toNNReal v hv.le
  have hodd (k : ℕ) : ∫ x : ℝ, (x - m) ^ (2 * k + 1) ∂gaussianReal m v.toNNReal = 0 := by
    simpa [centralMoment, integral_id_gaussianReal] using
      TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal m v.toNNReal k
  have hm2 : ∫ x : ℝ, (x - m) ^ 2 ∂gaussianReal m v.toNNReal = v := by
    simpa [hvc] using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal m v.toNNReal 1
  have hm4 : ∫ x : ℝ, (x - m) ^ 4 ∂gaussianReal m v.toNNReal = 3 * v ^ 2 := by
    simpa [hvc] using TauCeti.Probability.integral_sub_pow_four_gaussianReal m v.toNNReal
  let a₄ := v₁' * v₂' / (4 * v ^ 4); let a₃ := (m₁' * v₂' + m₂' * v₁') / (2 * v ^ 3)
  let a₂ := m₁' * m₂' / v ^ 2 - v₁' * v₂' / (2 * v ^ 3)
  let a₁ := -(m₁' * v₂' + m₂' * v₁') / (2 * v ^ 2); let a₀ := v₁' * v₂' / (4 * v ^ 2)
  have hae : (fun x : ℝ ↦ ⟪(gaussianRealLocationScaleScore m m₁' v v₁') x,
        (gaussianRealLocationScaleScore m m₂' v v₂') x⟫_ℝ) =ᵐ[gaussianReal m v.toNNReal]
      fun x : ℝ ↦ a₄ * (x - m) ^ 4 + a₃ * (x - m) ^ 3 + a₂ * (x - m) ^ 2 +
        a₁ * (x - m) ^ 1 + a₀ * (x - m) ^ 0 := by
    filter_upwards [coeFn_gaussianRealLocationScaleScore m m₁' v v₁',
      coeFn_gaussianRealLocationScaleScore m m₂' v v₂'] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial]
    dsimp only [a₄, a₃, a₂, a₁, a₀]; field_simp [hv.ne']; ring
  have hi : ∀ k c, Integrable (fun x : ℝ ↦ c * (x - m) ^ k) (gaussianReal m v.toNNReal) :=
    fun k c ↦ (integrable_sub_pow_gaussianReal m v k).const_mul c
  rw [L2.inner_def, integral_congr_ae hae, integral_add _ (hi 0 a₀), integral_add _ (hi 1 a₁),
    integral_add _ (hi 2 a₂), integral_add (f := fun x ↦ a₄ * (x - m) ^ 4) _ (hi 3 a₃)]
  · simp_rw [integral_const_mul]
    rw [hm4, hodd 1, hm2, hodd 0, show (∫ x : ℝ, (x - m) ^ 0 ∂_) = 1 from by simp]
    dsimp only [a₄, a₃, a₂, a₁, a₀]; field_simp [hv.ne']; ring
  all_goals repeat first | exact hi _ _ | apply Integrable.add

/-- Squared $L^2(\mathcal{N}(m, v))$ norm of `gaussianRealLocationScaleScore` ($v > 0$). -/
theorem norm_sq_gaussianRealLocationScaleScore {m m' v v' : ℝ} (hv : 0 < v) :
    ‖gaussianRealLocationScaleScore m m' v v'‖ ^ 2 = m' ^ 2 / v + v' ^ 2 / (2 * v ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, inner_gaussianRealLocationScaleScore hv]; ring

end InnerProduct

/-! ### Quadratic-Mean Differentiability and Fisher Information -/

section ParametricScore

private lemma abs_exp_sub_one_sub_le_sq_mul_exp_max (z : ℝ) :
    |Real.exp z - 1 - z| ≤ z ^ 2 * Real.exp (max z 0) := by
  by_cases hz : 0 ≤ z
  · have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (z : ℂ) 2
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, div_one, div_one, ← sub_sub, show ‖Complex.exp (z : ℂ) -
        1 - (z : ℂ)‖ = |Real.exp z - 1 - z| by simp [← Complex.ofReal_exp, ← Complex.ofReal_one,
        ← Complex.ofReal_sub], Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz] at h
    rwa [max_eq_left hz]
  · push Not at hz
    rw [max_eq_right hz.le, Real.exp_zero, mul_one,
      abs_of_nonneg (by linarith [Real.add_one_le_exp z])]
    have hgz := antitone_of_hasDerivAt_nonpos (f' := fun u ↦ u + 1 - Real.exp u) (fun u ↦ by
      convert ((((hasDerivAt_pow 2 u).div_const 2).add (hasDerivAt_id u)).add_const 1).sub
        (Real.hasDerivAt_exp u) using 1; ring)
      (fun u ↦ by change u + 1 - Real.exp u ≤ 0; linarith [Real.add_one_le_exp u]) hz.le
    norm_num at hgz; linarith [sq_nonneg z]

private lemma abs_inv_mul_exp_sub_one_sub_le {t : ℝ} (ht0 : t ≠ 0) (z : ℝ) :
    |t⁻¹ * (Real.exp z - 1 - z)| ≤ |t| * (z / t) ^ 2 * Real.exp (max z 0) := by
  rw [abs_mul, abs_inv, div_pow, ← sq_abs t]
  exact (mul_le_mul_of_nonneg_left (abs_exp_sub_one_sub_le_sq_mul_exp_max z)
    (by positivity)).trans_eq (by field_simp [abs_ne_zero.mpr ht0])

private def locScaleLogSqrtRatio (m₀ v₀ m₁ v₁ x : ℝ) : ℝ :=
  (1 / 4) * Real.log (v₀ / v₁) + (x - m₀) ^ 2 / (4 * v₀) - (x - m₁) ^ 2 / (4 * v₁)

private lemma sqrt_gaussianPDFReal_eq (m₀ m₁ : ℝ) {v₀ v₁ : ℝ} (hv₀ : 0 < v₀) (hv₁ : 0 < v₁)
    (x : ℝ) :
    √(gaussianPDFReal m₁ v₁.toNNReal x) =
      √(gaussianPDFReal m₀ v₀.toNNReal x) * Real.exp (locScaleLogSqrtRatio m₀ v₀ m₁ v₁ x) := by
  refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
  rw [Real.sq_sqrt (gaussianPDFReal_nonneg _ _ _), mul_pow, Real.sq_sqrt
    (gaussianPDFReal_nonneg _ _ _), ← Real.exp_nat_mul, gaussianPDFReal_def, gaussianPDFReal_def,
    Real.coe_toNNReal v₀ hv₀.le, Real.coe_toNNReal v₁ hv₁.le, show (2 : ℕ) *
      locScaleLogSqrtRatio m₀ v₀ m₁ v₁ x = Real.log (v₀ / v₁) * (1 / 2) + ((x - m₀) ^ 2 /
      (2 * v₀) - (x - m₁) ^ 2 / (2 * v₁)) by dsimp [locScaleLogSqrtRatio]; ring,
    Real.exp_add, Real.exp_mul, Real.exp_log (div_pos hv₀ hv₁), ← Real.sqrt_eq_rpow,
    Real.sqrt_div hv₀.le v₁, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), mul_mul_mul_comm, ← Real.exp_add,
    show -(x - m₀) ^ 2 / (2 * v₀) + ((x - m₀) ^ 2 / (2 * v₀) - (x - m₁) ^ 2 / (2 * v₁)) =
      -(x - m₁) ^ 2 / (2 * v₁) by ring]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
    (Real.sqrt_pos.mpr hv₀).ne', (Real.sqrt_pos.mpr hv₁).ne']

private lemma locScaleLogSqrtRatio_upper {m₀ v₀ m₁ v₁ : ℝ} (hv₀ : 0 < v₀)
    (hm : |m₁ - m₀| ≤ 1) (hv : |v₁ - v₀| ≤ v₀ / 4) (x : ℝ) :
    locScaleLogSqrtRatio m₀ v₀ m₁ v₁ x ≤
      (1 / 12 + 10 / (3 * v₀)) + (x - m₀) ^ 2 / (12 * v₀) := by
  have hv_b := abs_le.mp hv; have hv₁_pos : 0 < v₁ := by linarith
  set y := x - m₀; set dm := m₁ - m₀
  have hdm_y : 2 * dm * y - dm ^ 2 ≤ 2 * |y| := by
    have := mul_le_mul_of_nonneg_right hm (abs_nonneg y)
    linarith [(le_abs_self (dm * y)).trans_eq (abs_mul dm y), sq_nonneg dm]
  have hd : (2 * dm * y - dm ^ 2) / (4 * v₁) ≤ (2 * |y|) / (3 * v₀) :=
    (div_le_div_of_nonneg_right hdm_y (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
  have hlog := Real.log_le_sub_one_of_pos (div_pos hv₀ hv₁_pos)
  have hdiv : v₀ / v₁ ≤ 4 / 3 := (div_le_iff₀ hv₁_pos).mpr (by linarith)
  have hq : (v₁ - v₀) / (4 * v₀ * v₁) * y ^ 2 ≤ y ^ 2 / (20 * v₀) :=
    (mul_le_mul_of_nonneg_right ((div_le_div_iff₀ (by positivity) (by positivity)).mpr
      (by nlinarith) : _ ≤ 1 / (20 * v₀)) (sq_nonneg y)).trans_eq (by ring)
  rw [show locScaleLogSqrtRatio m₀ v₀ m₁ v₁ x = (1 / 4) * Real.log (v₀ / v₁) +
      ((v₁ - v₀) / (4 * v₀ * v₁) * y ^ 2 + (2 * dm * y - dm ^ 2) / (4 * v₁)) by
    dsimp [locScaleLogSqrtRatio]; rw [show x - m₁ = y - dm by ring]
    field_simp [hv₀.ne', hv₁_pos.ne']; ring]
  linarith [show 0 ≤ (|y| - 10) ^ 2 / (30 * v₀) by positivity,
    show (|y| - 10) ^ 2 / (30 * v₀) = y ^ 2 / (30 * v₀) + 10 / (3 * v₀) - (2 * |y|) / (3 * v₀) by
      rw [sub_sq, sq_abs]; field_simp [hv₀.ne']; ring,
    show y ^ 2 / (20 * v₀) + y ^ 2 / (30 * v₀) = y ^ 2 / (12 * v₀) by field_simp [hv₀.ne']; ring]

private lemma abs_locScaleLogSqrtRatio_le {m₀ v₀ m₁ v₁ t M₁ M₂ : ℝ} (hv₀ : 0 < v₀)
    (ht0 : t ≠ 0) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hm₁ : |m₁ - m₀| ≤ 1) (hv₁ : |v₁ - v₀| ≤ v₀ / 4)
    (hm_lip : |m₁ - m₀| ≤ M₁ * |t|) (hv_lip : |v₁ - v₀| ≤ M₂ * |t|) (x : ℝ) :
    |locScaleLogSqrtRatio m₀ v₀ m₁ v₁ x / t| ≤
      ((M₂ + v₀ * M₁) / (3 * v₀ ^ 2)) * (x - m₀) ^ 2 + (M₂ / (3 * v₀) + 2 * M₁ / (3 * v₀)) := by
  have hv_b := abs_le.mp hv₁; have hv₁_pos : 0 < v₁ := by linarith
  have hlog_abs : |(1 / 4) * Real.log (v₀ / v₁)| ≤ M₂ / (3 * v₀) * |t| := by
    have hu := (Real.log_le_sub_one_of_pos (div_pos hv₀ hv₁_pos)).trans_eq
      (by field_simp [hv₁_pos.ne'] : v₀ / v₁ - 1 = (v₀ - v₁) / v₁)
    have hl := (Real.log_le_sub_one_of_pos (div_pos hv₁_pos hv₀)).trans_eq
      (by field_simp [hv₀.ne'] : v₁ / v₀ - 1 = (v₁ - v₀) / v₀)
    rw [← inv_div v₀ v₁, Real.log_inv] at hl
    have hb1 : (v₀ - v₁) / v₁ ≤ M₂ * |t| / (3 / 4 * v₀) :=
      (div_le_div_of_nonneg_right ((abs_sub_comm v₀ v₁ ▸ le_abs_self _).trans hv_lip)
        hv₁_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
    have hb2 : (v₁ - v₀) / v₀ ≤ M₂ * |t| / (3 / 4 * v₀) :=
      (div_le_div_of_nonneg_right ((le_abs_self _).trans hv_lip) hv₀.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 4)]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩)
      (by positivity)).trans_eq (by field_simp [hv₀.ne'])
  set y := x - m₀; set dm := m₁ - m₀; set dv := v₁ - v₀
  have hpoly_abs : |y ^ 2 / (4 * v₀) - (x - m₁) ^ 2 / (4 * v₁)| ≤
      ((M₂ + v₀ * M₁) / (3 * v₀ ^ 2) * y ^ 2 + 2 * M₁ / (3 * v₀)) * |t| := by
    rw [show y ^ 2 / (4 * v₀) - (x - m₁) ^ 2 / (4 * v₁) =
        (y ^ 2 * dv + 2 * v₀ * y * dm - v₀ * dm ^ 2) / (4 * v₀ * v₁) by
      rw [show x - m₁ = y - dm by ring]; field_simp [hv₀.ne', hv₁_pos.ne']; ring,
      abs_div, abs_of_pos (by positivity : 0 < 4 * v₀ * v₁)]
    have hdm2 : dm ^ 2 ≤ M₁ * |t| := by
      rw [← sq_abs dm, sq, ← one_mul (M₁ * |t|)]
      exact mul_le_mul hm₁ hm_lip (abs_nonneg _) zero_le_one
    have h2 : |2 * v₀ * y * dm| ≤ v₀ * (y ^ 2 + 1) * (M₁ * |t|) := by
      rw [show 2 * v₀ * y * dm = v₀ * (2 * y) * dm by ring, abs_mul, abs_mul,
        abs_of_pos hv₀, abs_mul, abs_of_pos two_pos]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (|y| - 1), sq_abs y])
        hv₀.le) hm_lip (abs_nonneg _) (by positivity)
    have h1 : |y ^ 2 * dv| ≤ y ^ 2 * (M₂ * |t|) := by
      simpa [abs_mul, abs_pow, sq_abs] using mul_le_mul_of_nonneg_left hv_lip (sq_nonneg y)
    have h3 : |v₀ * dm ^ 2| ≤ v₀ * (M₁ * |t|) := by
      simpa [abs_mul, abs_of_pos hv₀, abs_pow, sq_abs] using mul_le_mul_of_nonneg_left hdm2 hv₀.le
    exact (div_le_div₀ (by positivity) ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add h1 h2)) h3)) (by positivity)
      (by nlinarith : 3 * v₀ ^ 2 ≤ 4 * v₀ * v₁)).trans_eq (by field_simp [hv₀.ne']; ring)
  rw [abs_div]; refine (div_le_iff₀ (abs_pos.mpr ht0)).mpr ?_
  linarith [show |locScaleLogSqrtRatio m₀ v₀ m₁ v₁ x| ≤ |(1 / 4) * Real.log (v₀ / v₁)| +
      |y ^ 2 / (4 * v₀) - (x - m₁) ^ 2 / (4 * v₁)| by
    dsimp only [locScaleLogSqrtRatio]; rw [add_sub_assoc]; exact abs_add_le _ _]

private lemma abs_half_score_le {m₀ v₀ : ℝ} (hv₀ : 0 < v₀) (μ' v' x : ℝ) :
    |(1 / 2) * gaussianRealLocationScaleScoreFun m₀ μ' v₀ v' x| ≤
      (|μ'| / (2 * v₀) + |v'| / (4 * v₀ ^ 2)) * (x - m₀) ^ 2 +
        (|μ'| / (2 * v₀) + |v'| / (4 * v₀)) := by
  set y := x - m₀
  rw [show (1 / 2) * gaussianRealLocationScaleScoreFun m₀ μ' v₀ v' x =
    (μ' / (2 * v₀)) * y + ((v' / (4 * v₀ ^ 2)) * y ^ 2 - v' / (4 * v₀)) by
    rw [gaussianRealLocationScaleScoreFun_apply]; field_simp [hv₀.ne']; ring]
  have ha : |(μ' / (2 * v₀)) * y| ≤ (|μ'| / (2 * v₀)) * (y ^ 2 + 1) := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * v₀)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (|y| - 1), sq_abs y]) (by positivity)
  have hbc : |(v' / (4 * v₀ ^ 2)) * y ^ 2 - v' / (4 * v₀)| ≤
      (|v'| / (4 * v₀ ^ 2)) * y ^ 2 + |v'| / (4 * v₀) := by
    refine (abs_sub _ _).trans_eq ?_
    rw [abs_mul, abs_div, abs_div, abs_pow, sq_abs, abs_of_pos (by positivity : 0 < 4 * v₀ ^ 2),
      abs_of_pos (by positivity : 0 < 4 * v₀)]
  linarith [abs_add_le ((μ' / (2 * v₀)) * y) ((v' / (4 * v₀ ^ 2)) * y ^ 2 - v' / (4 * v₀))]

private lemma dqm_integrand_bound (m₀ : ℝ) {v₀ : ℝ} (hv₀ : 0 < v₀) (μ' v' M₁ M₂ : ℝ)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) :
    ∃ q : Polynomial ℝ, ∀ {m₁ v₁ t : ℝ}, t ≠ 0 → |t| ≤ 1 → |m₁ - m₀| ≤ 1 →
      |v₁ - v₀| ≤ v₀ / 4 → |m₁ - m₀| ≤ M₁ * |t| → |v₁ - v₀| ≤ M₂ * |t| → ∀ x : ℝ,
      gaussianPDFReal m₀ v₀.toNNReal x *
          (t⁻¹ * (Real.exp (locScaleLogSqrtRatio m₀ v₀ m₁ v₁ x) - 1 -
            (t / 2) * gaussianRealLocationScaleScoreFun m₀ μ' v₀ v' x)) ^ 2 ≤
        q.eval x * Real.exp (-(x - m₀) ^ 2 / (2 * ((3 / 2 * v₀).toNNReal : ℝ))) := by
  let C₀ := 1 / 12 + 10 / (3 * v₀); let A₁ := (M₂ + v₀ * M₁) / (3 * v₀ ^ 2)
  let B₁ := M₂ / (3 * v₀) + 2 * M₁ / (3 * v₀)
  let A₂ := A₁ + |μ'| / (2 * v₀) + |v'| / (4 * v₀ ^ 2)
  let B₂ := B₁ + |μ'| / (2 * v₀) + |v'| / (4 * v₀)
  let q : Polynomial ℝ := Polynomial.C (√(2 * Real.pi * v₀))⁻¹ *
    (Polynomial.C (2 * Real.exp (2 * C₀)) * (Polynomial.C A₁ * (Polynomial.X -
      Polynomial.C m₀) ^ 2 + Polynomial.C B₁) ^ 4 + Polynomial.C 2 * (Polynomial.C A₂ *
      (Polynomial.X - Polynomial.C m₀) ^ 2 + Polynomial.C B₂) ^ 2)
  refine ⟨q, fun {m₁ v₁ t} ht0 ht1 hm₁ hv₁ hm_lip hv_lip x ↦ ?_⟩
  let y := x - m₀; set z := locScaleLogSqrtRatio m₀ v₀ m₁ v₁ x
  set s := gaussianRealLocationScaleScoreFun m₀ μ' v₀ v' x
  have hz_max : max z 0 ≤ C₀ + y ^ 2 / (12 * v₀) :=
    max_le (locScaleLogSqrtRatio_upper hv₀ hm₁ hv₁ x) (by dsimp [C₀]; positivity)
  have hz_sl : |z / t| ≤ A₁ * y ^ 2 + B₁ :=
    abs_locScaleLogSqrtRatio_le hv₀ ht0 hM₁ hM₂ hm₁ hv₁ hm_lip hv_lip x
  have hterm1 : (t⁻¹ * (Real.exp z - 1 - z)) ^ 2 ≤
      Real.exp (2 * C₀) * (A₁ * y ^ 2 + B₁) ^ 4 * Real.exp (y ^ 2 / (6 * v₀)) := by
    have h1 := (abs_inv_mul_exp_sub_one_sub_le ht0 z).trans (mul_le_mul ((mul_le_mul ht1
      ((sq_abs (z / t)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) hz_sl 2) (sq_nonneg _)
      zero_le_one).trans_eq (one_mul _)) (Real.exp_le_exp.mpr hz_max)
      (by positivity) (by positivity))
    refine (sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq ?_)
    rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (C₀ + y ^ 2 / (12 * v₀)) =
      2 * C₀ + y ^ 2 / (6 * v₀) by norm_num; ring, Real.exp_add]
    exact (show ∀ a b c : ℝ, a ^ 4 * (b * c) = b * a ^ 4 * c from fun _ _ _ ↦ by ring) _ _ _
  have hsplit_sq : (t⁻¹ * (Real.exp z - 1 - (t / 2) * s)) ^ 2 ≤
      2 * (t⁻¹ * (Real.exp z - 1 - z)) ^ 2 + 2 * (z / t - (1 / 2) * s) ^ 2 := by
    rw [show t⁻¹ * (Real.exp z - 1 - (t / 2) * s) = t⁻¹ * (Real.exp z - 1 - z) +
      (z / t - (1 / 2) * s) by field_simp [ht0]; ring]
    nlinarith [sq_nonneg (t⁻¹ * (Real.exp z - 1 - z) - (z / t - (1 / 2) * s))]
  have hp₀_nn : 0 ≤ gaussianPDFReal m₀ v₀.toNNReal x := gaussianPDFReal_nonneg _ _ _
  have hp₀_exp : gaussianPDFReal m₀ v₀.toNNReal x * Real.exp (y ^ 2 / (6 * v₀)) =
      (√(2 * Real.pi * v₀))⁻¹ * Real.exp (-y ^ 2 / (3 * v₀)) := by
    rw [gaussianPDFReal_def, Real.coe_toNNReal v₀ hv₀.le, mul_assoc, ← Real.exp_add]
    congr 2; dsimp only [y]; field_simp [hv₀.ne']; ring
  have hb1 : gaussianPDFReal m₀ v₀.toNNReal x * (t⁻¹ * (Real.exp z - 1 - z)) ^ 2 ≤
      Real.exp (2 * C₀) * (A₁ * y ^ 2 + B₁) ^ 4 *
        ((√(2 * Real.pi * v₀))⁻¹ * Real.exp (-y ^ 2 / (3 * v₀))) := by
    rw [← hp₀_exp]; exact (mul_le_mul_of_nonneg_left hterm1 hp₀_nn).trans_eq (by ring)
  have hb2 : (z / t - (1 / 2) * s) ^ 2 * gaussianPDFReal m₀ v₀.toNNReal x ≤
      (A₂ * y ^ 2 + B₂) ^ 2 * ((√(2 * Real.pi * v₀))⁻¹ * Real.exp (-y ^ 2 / (3 * v₀))) :=
    mul_le_mul ((sq_abs (z / t - (1 / 2) * s)).symm ▸ pow_le_pow_left₀ (abs_nonneg _)
      (((abs_sub _ _).trans (add_le_add hz_sl (abs_half_score_le hv₀ μ' v' x))).trans_eq
        (by dsimp [A₂, B₂]; ring)) 2)
      (by rw [← hp₀_exp]; exact le_mul_of_one_le_right hp₀_nn (Real.one_le_exp (by positivity)))
      hp₀_nn (by positivity)
  have hexp_eq : -(x - m₀) ^ 2 / (2 * ((3 / 2 * v₀).toNNReal : ℝ)) = -y ^ 2 / (3 * v₀) := by
    rw [Real.coe_toNNReal (3 / 2 * v₀) (by positivity)]; dsimp only [y]; ring
  refine ((mul_le_mul_of_nonneg_left hsplit_sq hp₀_nn).trans_eq ((show ∀ p a b : ℝ,
    p * (2 * a + 2 * b) = 2 * (p * a) + 2 * (b * p) from fun _ _ _ ↦ by ring) _ _ _)).trans
    ((add_le_add (mul_le_mul_of_nonneg_left hb1 zero_le_two)
      (mul_le_mul_of_nonneg_left hb2 zero_le_two)).trans_eq ?_)
  rw [hexp_eq]; dsimp [q, y]; simp only [Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact (show ∀ a b c d e : ℝ, 2 * (b * c * (a * e)) + 2 * (d * (a * e)) =
    a * (2 * b * c + 2 * d) * e from fun _ _ _ _ _ ↦ by ring) _ _ _ _ _

private lemma hasDerivAt_shift {f : ℝ → ℝ} {f' θ : ℝ} (hf : HasDerivAt f f' θ) :
    HasDerivAt (fun t : ℝ ↦ f (θ + t)) f' 0 :=
  ((by simpa only [add_zero] using hf : HasDerivAt f f' (θ + 0)).comp 0
    (by simpa using (hasDerivAt_id (0 : ℝ)).const_add θ)).congr_deriv (mul_one f')

private lemma hasDerivAt_locScaleLogSqrtRatio {μ v : ℝ → ℝ} {μ' v' θ : ℝ}
    (hμ : HasDerivAt μ μ' θ) (hv : HasDerivAt v v' θ) (hv_pos : 0 < v θ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ locScaleLogSqrtRatio (μ θ) (v θ) (μ (θ + t)) (v (θ + t)) x)
      ((1 / 2) * gaussianRealLocationScaleScoreFun (μ θ) μ' (v θ) v' x) 0 := by
  have hμ0 := hasDerivAt_shift hμ; have hv0 := hasDerivAt_shift hv; have hv_ne := hv_pos.ne'
  have hlog : HasDerivAt (fun t : ℝ ↦ (1 / 4) * Real.log (v θ / v (θ + t)))
      (-(v' / (4 * v θ))) 0 := by
    convert (((hasDerivAt_const (0 : ℝ) (v θ)).fun_div hv0 (by simpa using hv_ne)).log
      (by simp [div_self hv_ne])).const_mul (1 / 4) using 1
    simp only [add_zero, zero_mul, zero_sub, div_self hv_ne, div_one]; field_simp [hv_ne]
  have hxm : HasDerivAt (fun t : ℝ ↦ (x - μ (θ + t)) ^ 2) (-2 * μ' * (x - μ θ)) 0 := by
    convert ((hasDerivAt_const (0 : ℝ) x).fun_sub hμ0).fun_pow 2 using 1; simp [add_zero]; ring
  dsimp only [locScaleLogSqrtRatio]
  refine ((hlog.fun_add (hasDerivAt_const 0 _)).fun_sub
    (hxm.fun_div (hv0.const_mul 4) (by simp [hv_ne]))).congr_deriv ?_
  rw [gaussianRealLocationScaleScoreFun_apply]; simp only [add_zero]; field_simp [hv_ne]; ring

private lemma dqmRemainderSq_gaussianReal_locationScale {μ v : ℝ → ℝ} {θ μ' v' : ℝ}
    (hv₀ : 0 < v θ) {t : ℝ} (hvt : 0 < v (θ + t)) :
    t⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq
        (gaussianReal (μ θ) (v θ).toNNReal) (gaussianReal (μ (θ + t)) (v (θ + t)).toNNReal)
        t (gaussianRealLocationScaleScore (μ θ) μ' (v θ) v') =
      ∫ x : ℝ, gaussianPDFReal (μ θ) (v θ).toNNReal x *
        (t⁻¹ * (Real.exp (locScaleLogSqrtRatio (μ θ) (v θ) (μ (θ + t)) (v (θ + t)) x) - 1 -
          (t / 2) * gaussianRealLocationScaleScoreFun (μ θ) μ' (v θ) v' x)) ^ 2 ∂volume := by
  have hv₀_nn : (v θ).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv₀).ne'
  rw [MeasureTheory.dqmRemainderSq_eq_integral_of_ac (gaussianReal_absolutelyContinuous _ hv₀_nn)
    (gaussianReal_absolutelyContinuous _ (Real.toNNReal_pos.mpr hvt).ne'), ← integral_const_mul]
  refine integral_congr_ae (by
    filter_upwards [rnDeriv_gaussianReal (μ θ) (v θ).toNNReal,
      rnDeriv_gaussianReal (μ (θ + t)) (v (θ + t)).toNNReal,
      (gaussianReal_absolutelyContinuous' (μ θ) hv₀_nn).ae_le
        (coeFn_gaussianRealLocationScaleScore (μ θ) μ' (v θ) v')] with x hP₀ hPt hu
    rw [hP₀, hPt, toReal_gaussianPDF, toReal_gaussianPDF, hu,
      ← gaussianRealLocationScaleScoreFun_apply,
      sqrt_gaussianPDFReal_eq (μ θ) (μ (θ + t)) hv₀ hvt x]
    set p₀x := gaussianPDFReal (μ θ) (v θ).toNNReal x
    set z := locScaleLogSqrtRatio (μ θ) (v θ) (μ (θ + t)) (v (θ + t)) x
    set s := gaussianRealLocationScaleScoreFun (μ θ) μ' (v θ) v' x
    rw [show √p₀x * Real.exp z - √p₀x - (t / 2) * s * √p₀x =
      √p₀x * (Real.exp z - 1 - (t / 2) * s) by ring, mul_pow,
      Real.sq_sqrt (gaussianPDFReal_nonneg _ _ _)]; ring)

private lemma eventually_abs_sub_le_const {f : ℝ → ℝ} {f' θ c : ℝ}
    (hf : HasDerivAt f f' θ) (hc : 0 < c) : ∀ᶠ t in 𝓝 (0 : ℝ), |f (θ + t) - f θ| ≤ c := by
  have hcont := (hasDerivAt_shift hf).continuousAt.tendsto.sub_const (f θ)
  rw [add_zero, sub_self] at hcont
  exact (Metric.tendsto_nhds.mp hcont c hc).mono fun _ ht ↦ by simpa [Real.dist_eq] using ht.le

private lemma eventually_abs_sub_le_slope {f : ℝ → ℝ} {f' θ : ℝ} (hf : HasDerivAt f f' θ) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), |f (θ + t) - f θ| ≤ (|f'| + 1) * |t| := by
  have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (θ + t) - f θ)) (𝓝[≠] 0) (𝓝 f') :=
    (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_shift hf)).congr'
      (Eventually.of_forall fun t ↦ by simp [slope_def_field, div_eq_inv_mul])
  filter_upwards [Metric.tendsto_nhds.mp hsl 1 zero_lt_one, self_mem_nhdsWithin] with t ht ht0
  rw [Real.dist_eq] at ht
  have hlt : |t⁻¹| * |f (θ + t) - f θ| ≤ |f'| + 1 := by
    rw [← abs_mul]; linarith [abs_sub_abs_le_abs_sub (t⁻¹ * (f (θ + t) - f θ)) f']
  rw [abs_inv] at hlt; exact ((inv_mul_le_iff₀ (abs_pos.mpr ht0)).mp hlt).trans_eq (mul_comm _ _)

/-- Quadratic-mean differentiability (`HasScoreAt`) of `t ↦ gaussianReal (μ t) (v t).toNNReal`
whenever `μ` and `v` are differentiable at `θ` and `0 < v θ`. -/
theorem hasScoreAt_gaussianReal_locationScale {μ v : ℝ → ℝ} {μ' v' θ : ℝ}
    (hμ : HasDerivAt μ μ' θ) (hv : HasDerivAt v v' θ) (hv_pos : 0 < v θ) :
    HasScoreAt (fun t ↦ gaussianReal (μ t) (v t).toNNReal) θ
      (gaussianRealLocationScaleScore (μ θ) μ' (v θ) v') := by
  rw [hasScoreAt_iff]; refine ⟨inferInstance, Eventually.of_forall fun _ ↦ inferInstance, ?_⟩
  let m₀ := μ θ; let v₀ := v θ; let s₀ := gaussianRealLocationScaleScoreFun m₀ μ' v₀ v'
  let p₀ := gaussianPDFReal m₀ v₀.toNNReal
  let z : ℝ → ℝ → ℝ := fun t x ↦ locScaleLogSqrtRatio m₀ v₀ (μ (θ + t)) (v (θ + t)) x
  let F : ℝ → ℝ → ℝ := fun t x ↦ p₀ x * (t⁻¹ * (Real.exp (z t x) - 1 - (t / 2) * s₀ x)) ^ 2
  obtain ⟨q, hq⟩ := dqm_integrand_bound m₀ hv_pos μ' v' (|μ'| + 1) (|v'| + 1) (by positivity)
    (by positivity)
  have hv_nhds := eventually_abs_sub_le_const hv (by positivity : 0 < v₀ / 4)
  have hlim_int : Tendsto (fun t : ℝ ↦ ∫ x, F t x ∂volume) (𝓝[≠] 0) (𝓝 0) := by
    rw [show (𝓝 (0 : ℝ)) = 𝓝 (∫ _ : ℝ, (0 : ℝ) ∂volume) by simp]
    refine tendsto_integral_filter_of_dominated_convergence (F := F) (f := fun _ ↦ (0 : ℝ))
      (l := 𝓝[≠] (0 : ℝ))
      (fun x ↦ q.eval x * Real.exp (-(x - m₀) ^ 2 / (2 * ((3 / 2 * v₀).toNNReal : ℝ))))
      (Eventually.of_forall fun t ↦ (by
        dsimp [F, p₀, z, s₀, locScaleLogSqrtRatio]
        rw [gaussianPDFReal_def m₀ v₀.toNNReal, gaussianRealLocationScaleScoreFun_def]
        fun_prop : Continuous (F t)).aestronglyMeasurable) ?_
      (TauCeti.integrable_eval_mul_gaussianEnvelope m₀ q
        (Real.toNNReal_pos.mpr (by positivity)).ne') (ae_of_all _ fun x ↦ ?_)
    · filter_upwards [nhdsWithin_le_nhds hv_nhds,
        nhdsWithin_le_nhds (eventually_abs_sub_le_const hμ zero_lt_one),
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one),
        eventually_abs_sub_le_slope hμ, eventually_abs_sub_le_slope hv,
        self_mem_nhdsWithin] with t hvt hμt ht1 hμs hvs ht0
      exact ae_of_all _ fun x ↦ (Real.norm_of_nonneg
        (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (sq_nonneg _))).symm ▸
          hq ht0 (by simpa [Real.dist_eq] using ht1 : |t| < 1).le hμt hvt hμs hvs x
    · have hderiv := hasDerivAt_locScaleLogSqrtRatio hμ hv hv_pos x
      have hsl : Tendsto (fun t : ℝ ↦ z t x / t) (𝓝[≠] 0) (𝓝 ((1 / 2) * s₀ x)) :=
        (hasDerivAt_iff_tendsto_slope.mp hderiv).congr' (Eventually.of_forall fun t ↦ by
          dsimp [z, m₀, v₀, locScaleLogSqrtRatio]; simp [slope_def_field, div_self hv_pos.ne'])
      have hterm1 : Tendsto (fun t : ℝ ↦ t⁻¹ * (Real.exp (z t x) - 1 - z t x)) (𝓝[≠] 0) (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
          tendsto_const_nhds (by simpa using (((continuous_abs.tendsto (0 : ℝ)).mono_left
            nhdsWithin_le_nhds |>.mul (hsl.pow 2)).mul (by
              simpa only [Function.comp_def, max_self, Real.exp_zero] using (Continuous.tendsto
                (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (max y 0)) 0).comp (by
                simpa [z, locScaleLogSqrtRatio, div_self hv_pos.ne'] using
                  hderiv.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))))))
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (eventually_nhdsWithin_of_forall fun t ht0 ↦
            (Real.norm_eq_abs _).symm ▸ abs_inv_mul_exp_sub_one_sub_le ht0 (z t x)))
      have hcomb : Tendsto (fun t : ℝ ↦ t⁻¹ * (Real.exp (z t x) - 1 - (t / 2) * s₀ x))
          (𝓝[≠] 0) (𝓝 0) := by
        simpa [add_sub_cancel] using (hterm1.add (hsl.sub_const ((1 / 2) * s₀ x))).congr' (by
          filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0); field_simp [ht0]; ring)
      simpa [F] using (hcomb.pow 2).const_mul (p₀ x)
  refine hlim_int.congr' (by
    filter_upwards [nhdsWithin_le_nhds hv_nhds] with t hvt
    exact (dqmRemainderSq_gaussianReal_locationScale hv_pos (by linarith [abs_le.mp hvt])).symm)

/-- Extended-real Fisher information of `t ↦ gaussianReal (μ t) (v t).toNNReal` at `θ` with
`0 < v θ`: $I(\theta) = (\mu')^2 / v(\theta) + (v')^2 / (2 v(\theta)^2)$. -/
theorem fisherInfo_gaussianReal_locationScale {μ v : ℝ → ℝ} {μ' v' θ : ℝ}
    (hμ : HasDerivAt μ μ' θ) (hv : HasDerivAt v v' θ) (hv_pos : 0 < v θ) :
    fisherInfo (fun t ↦ gaussianReal (μ t) (v t).toNNReal) θ =
      ENNReal.ofReal (μ' ^ 2 / v θ + v' ^ 2 / (2 * (v θ) ^ 2)) := by
  rw [(hasScoreAt_gaussianReal_locationScale hμ hv hv_pos).fisherInfo_eq,
    norm_sq_gaussianRealLocationScaleScore hv_pos]

/-- Real-valued Fisher information of a smooth Gaussian location–scale curve with `0 < v θ`. -/
theorem toReal_fisherInfo_gaussianReal_locationScale {μ v : ℝ → ℝ} {μ' v' θ : ℝ}
    (hμ : HasDerivAt μ μ' θ) (hv : HasDerivAt v v' θ) (hv_pos : 0 < v θ) :
    (fisherInfo (fun t ↦ gaussianReal (μ t) (v t).toNNReal) θ).toReal =
      μ' ^ 2 / v θ + v' ^ 2 / (2 * (v θ) ^ 2) := by
  rw [fisherInfo_gaussianReal_locationScale hμ hv hv_pos, ENNReal.toReal_ofReal (by positivity)]

end ParametricScore

/-! ### Multi-Parameter Score Operator, Fisher Matrix, and Sharpness Witnesses -/

section MultiParameterAndWitnesses

/-- Continuous linear location–scale score operator on `E` induced by `μ', v' : E →L[ℝ] ℝ`. -/
def gaussianRealLocationScaleScoreOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m v : ℝ) (μ' v' : E →L[ℝ] ℝ) : E →L[ℝ] Lp ℝ 2 (gaussianReal m v.toNNReal) :=
  μ'.smulRight (gaussianRealLocationScaleScore m 1 v 0) +
    v'.smulRight (gaussianRealLocationScaleScore m 0 v 1)

/-- Definitional unfolding of `gaussianRealLocationScaleScoreOp`. -/
lemma gaussianRealLocationScaleScoreOp_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m v : ℝ) (μ' v' : E →L[ℝ] ℝ) :
    gaussianRealLocationScaleScoreOp m v μ' v' =
      μ'.smulRight (gaussianRealLocationScaleScore m 1 v 0) +
        v'.smulRight (gaussianRealLocationScaleScore m 0 v 1) := by rfl

/-- Evaluation of `gaussianRealLocationScaleScoreOp m v μ' v'` on `d : E`. -/
@[simp, grind =]
theorem gaussianRealLocationScaleScoreOp_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (m v : ℝ) (μ' v' : E →L[ℝ] ℝ) (d : E) :
    gaussianRealLocationScaleScoreOp m v μ' v' d =
      gaussianRealLocationScaleScore m (μ' d) v (v' d) := by
  change μ' d • gaussianRealLocationScaleScore m 1 v 0 +
    v' d • gaussianRealLocationScaleScore m 0 v 1 = _
  rw [← gaussianRealLocationScaleScore_smul, ← gaussianRealLocationScaleScore_smul,
    ← gaussianRealLocationScaleScore_add]; simp

/-- Closed-form Fisher bilinear form of `gaussianRealLocationScaleScoreOp` for `0 < v`. -/
theorem fisherBilin_gaussianRealLocationScaleScoreOp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m v : ℝ} (hv : 0 < v) (μ' v' : E →L[ℝ] ℝ) (d₁ d₂ : E) :
    fisherBilin (gaussianRealLocationScaleScoreOp m v μ' v') d₁ d₂ =
      μ' d₁ * μ' d₂ / v + v' d₁ * v' d₂ / (2 * v ^ 2) := by
  rw [fisherBilin_apply, gaussianRealLocationScaleScoreOp_apply,
    gaussianRealLocationScaleScoreOp_apply, inner_gaussianRealLocationScaleScore hv]

private lemma hasDirectionalScoreAt_of_param_eq {Q : ℝ → Measure ℝ} {m₀ m₁ m' v₀ v₁ v' : ℝ}
    (hm : m₀ = m₁) (hv : v₀ = v₁) (h : IsProbabilityMeasure (gaussianReal m₀ v₀.toNNReal) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), IsProbabilityMeasure (Q t)) ∧ Tendsto (fun t : ℝ ↦ t⁻¹ ^ 2 *
        MeasureTheory.dqmRemainderSq (gaussianReal m₀ v₀.toNNReal) (Q t) t
          (gaussianRealLocationScaleScore m₀ m' v₀ v')) (𝓝[≠] 0) (𝓝 0)) :
    IsProbabilityMeasure (gaussianReal m₁ v₁.toNNReal) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), IsProbabilityMeasure (Q t)) ∧ Tendsto (fun t : ℝ ↦ t⁻¹ ^ 2 *
        MeasureTheory.dqmRemainderSq (gaussianReal m₁ v₁.toNNReal) (Q t) t
          (gaussianRealLocationScaleScore m₁ m' v₁ v')) (𝓝[≠] 0) (𝓝 0) := by subst hm hv; exact h

/-- Multi-parameter `HasLinearScoreOpAt` for a Gaussian location–scale family with `0 < v θ`. -/
theorem hasLinearScoreOpAt_gaussianReal_locationScale {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ v : E → ℝ} {μ' v' : E →L[ℝ] ℝ} {θ : E}
    (hμ : HasFDerivAt μ μ' θ) (hv : HasFDerivAt v v' θ) (hv_pos : 0 < v θ) :
    HasLinearScoreOpAt (fun x ↦ gaussianReal (μ x) (v x).toNNReal) θ
      (gaussianRealLocationScaleScoreOp (μ θ) (v θ) μ' v') := by
  rw [hasLinearScoreOpAt_iff]; intro d
  have hline : HasDerivAt (fun t : ℝ ↦ θ + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add θ
  have hμd : HasDerivAt (fun t : ℝ ↦ μ (θ + t • d)) (μ' d) 0 :=
    (by simpa using hμ : HasFDerivAt μ μ' (θ + (0 : ℝ) • d)).comp_hasDerivAt 0 hline
  have hvd : HasDerivAt (fun t : ℝ ↦ v (θ + t • d)) (v' d) 0 :=
    (by simpa using hv : HasFDerivAt v v' (θ + (0 : ℝ) • d)).comp_hasDerivAt 0 hline
  have hsc := hasScoreAt_iff.mp
    (hasScoreAt_gaussianReal_locationScale hμd hvd (by simpa using hv_pos))
  rw [hasDirectionalScoreAt_iff, gaussianRealLocationScaleScoreOp_apply]
  exact hasDirectionalScoreAt_of_param_eq (congrArg μ (by simp)) (congrArg v (by simp))
    ⟨hsc.1, by simpa only [zero_add] using hsc.2.1, by simpa only [zero_add] using hsc.2.2⟩

/-- Canonical two-parameter coordinate score operator on `Fin 2 → ℝ`. -/
def gaussianRealLocationScaleCoordScoreOp (m v : ℝ) :
    (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 (gaussianReal m v.toNNReal) :=
  gaussianRealLocationScaleScoreOp m v
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)

/-- Definitional unfolding of `gaussianRealLocationScaleCoordScoreOp`. -/
lemma gaussianRealLocationScaleCoordScoreOp_def (m v : ℝ) :
    gaussianRealLocationScaleCoordScoreOp m v =
      gaussianRealLocationScaleScoreOp m v
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) := by rfl

/-- Evaluation of `gaussianRealLocationScaleCoordScoreOp m v` on `d : Fin 2 → ℝ`. -/
@[simp, grind =]
theorem gaussianRealLocationScaleCoordScoreOp_apply (m v : ℝ) (d : Fin 2 → ℝ) :
    gaussianRealLocationScaleCoordScoreOp m v d =
      gaussianRealLocationScaleScore m (d 0) v (d 1) := by
  simp [gaussianRealLocationScaleCoordScoreOp_def]

/-- Coordinate `HasLinearScoreOpAt` on `Fin 2 → ℝ` at any `p` with `0 < p 1`. -/
theorem hasLinearScoreOpAt_gaussianReal_locationScale_coord {p : Fin 2 → ℝ} (hp : 0 < p 1) :
    HasLinearScoreOpAt (fun q : Fin 2 → ℝ ↦ gaussianReal (q 0) (q 1).toNNReal) p
      (gaussianRealLocationScaleCoordScoreOp (p 0) (p 1)) :=
  hasLinearScoreOpAt_gaussianReal_locationScale
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt hp

/-- Canonical $2 \times 2$ Fisher matrix at variance `v > 0`. -/
theorem fisherMatrix_gaussianReal_locationScale (m : ℝ) {v : ℝ} (hv : 0 < v) :
    fisherMatrix (gaussianRealLocationScaleCoordScoreOp m v) =
      ![![v⁻¹, 0], ![0, (2 * v ^ 2)⁻¹]] := by
  ext i j; rw [fisherMatrix_apply, gaussianRealLocationScaleCoordScoreOp_apply,
    gaussianRealLocationScaleCoordScoreOp_apply, inner_gaussianRealLocationScaleScore hv]
  fin_cases i <;> fin_cases j <;> simp

/-- Strict positive definiteness of the $2 \times 2$ Gaussian location–scale Fisher matrix. -/
theorem posDef_fisherMatrix_gaussianReal_locationScale (m : ℝ) {v : ℝ} (hv : 0 < v) :
    (fisherMatrix (gaussianRealLocationScaleCoordScoreOp m v)).PosDef := by
  rw [posDef_fisherMatrix_iff_injective, injective_iff_map_eq_zero]; intro d hd
  have hsq : d 0 ^ 2 / v + d 1 ^ 2 / (2 * v ^ 2) = 0 := by
    rw [← norm_sq_gaussianRealLocationScaleScore hv,
      ← gaussianRealLocationScaleCoordScoreOp_apply, hd, norm_zero, zero_pow two_ne_zero]
  have hpos : 0 ≤ d 0 ^ 2 / v ∧ 0 ≤ d 1 ^ 2 / (2 * v ^ 2) := ⟨by positivity, by positivity⟩
  have hd0 : d 0 = 0 :=
    sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (by linarith [hpos.2])).resolve_right hv.ne')
  have hd1 : d 1 = 0 :=
    sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (by linarith [hpos.1])).resolve_right (by positivity))
  ext i; fin_cases i <;> simp [hd0, hd1]

/-- Concrete `(0, 1)` non-degenerate witness for `HasLinearScoreOpAt` and `PosDef`. -/
theorem exists_gaussianReal_locationScale_fisherMatrix_witness :
    ∃ S : (Fin 2 → ℝ) →L[ℝ]
        Lp ℝ 2 (gaussianReal ((![0, 1] : Fin 2 → ℝ) 0) ((![0, 1] : Fin 2 → ℝ) 1).toNNReal),
      HasLinearScoreOpAt (fun q : Fin 2 → ℝ ↦ gaussianReal (q 0) (q 1).toNNReal) ![0, 1] S ∧
        fisherMatrix S = ![![1, 0], ![0, 1 / 2]] ∧ (fisherMatrix S).PosDef := by
  have hp : (0 : ℝ) < (![0, 1] : Fin 2 → ℝ) 1 := by simp
  refine ⟨_, hasLinearScoreOpAt_gaussianReal_locationScale_coord hp, ?_,
    posDef_fisherMatrix_gaussianReal_locationScale _ hp⟩
  rw [fisherMatrix_gaussianReal_locationScale _ hp]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Zero-variance Dirac singularity: if `μ' ≠ 0` and `v θ = 0`, then `fisherInfo = ∞`. -/
theorem fisherInfo_gaussianReal_locationScale_zero_var_eq_top {μ v : ℝ → ℝ} {μ' θ : ℝ}
    (hμ : HasDerivAt μ μ' θ) (hμ' : μ' ≠ 0) (hv : v θ = 0) :
    fisherInfo (fun t ↦ gaussianReal (μ t) (v t).toNNReal) θ = ∞ := by
  refine fisherInfo_of_not_exists_hasScoreAt fun ⟨u, hu⟩ ↦ ?_
  let f : ℝ → ℝ := ({μ θ} : Set ℝ).indicator 1
  have hfm : Measurable f := measurable_const.indicator (measurableSet_singleton (μ θ))
  have hd := hu.hasDerivAt_integral_of_bdd hfm ⟨1, fun x ↦ by
    dsimp [f]; rw [Set.indicator_apply]; split_ifs <;> norm_num⟩
  have hl₁ : Tendsto (fun t ↦ ∫ x, f x ∂gaussianReal (μ t) (v t).toNNReal) (𝓝[≠] θ) (𝓝 1) :=
    (by rw [hv, Real.toNNReal_zero, gaussianReal_zero_var,
      integral_dirac' f (μ θ) hfm.stronglyMeasurable]; simp [f] :
      ∫ x, f x ∂gaussianReal (μ θ) (v θ).toNNReal = 1) ▸
      hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine one_ne_zero (tendsto_nhds_unique hl₁ (tendsto_const_nhds.congr' ?_))
  filter_upwards [(hasDerivAt_iff_tendsto_slope.mp hμ).eventually_ne hμ'] with t ht
  by_cases hvt : (v t).toNNReal = 0
  · rw [hvt, gaussianReal_zero_var, integral_dirac' f (μ t) hfm.stronglyMeasurable]
    exact (Set.indicator_of_notMem
      (Set.mem_singleton_iff.not.mpr fun heq ↦ ht (by simp [slope_def_field, heq])) 1).symm
  · exact (integral_eq_zero_of_ae (ae_iff.mpr ((show {x : ℝ | ¬ f x = 0} = {μ θ} by
      ext x; by_cases hx : x = μ θ <;> simp [f, hx]) ▸
      gaussianReal_absolutelyContinuous (μ t) hvt (measure_singleton (μ θ))))).symm

end MultiParameterAndWitnesses

end InformationTheory

end
