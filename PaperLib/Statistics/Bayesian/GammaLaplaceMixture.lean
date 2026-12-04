module

public import Mathlib.Probability.Distributions.Gamma

import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Laplace.Basic

/-!
# Hierarchical Gamma–Laplace Scale Mixtures and Iteratively Reweighted $\ell_1$ Regularity

This module develops hierarchical Bayesian Gamma–Laplace scale mixtures and the majorization–
minimization theory of iteratively reweighted $\ell_1$ updates for concave log-sum penalized least
squares without rank assumptions on the design matrix: Laplace and joint Gamma–Laplace densities
built on `ProbabilityTheory.gammaPDFReal`, Lomax marginalization and shifted-shape Gamma posterior
conjugacy, coercive minimizer and trajectory existence with nontrivial `Fin 2 → ℝ` witnesses,
quadratic surrogate descent and uniform iterate/weight bounds, midpoint-convexity sign consistency,
and rank-free $\ell_2$ and $\ell_1$ step-difference convergence.

## Main declarations

- `ProbabilityTheory.laplacePDFReal`, `ProbabilityTheory.integrable_laplacePDFReal`,
  `ProbabilityTheory.integral_laplacePDFReal_eq_one`, `ProbabilityTheory.gammaLaplaceJointPDF`,
  `ProbabilityTheory.reweightedL1Weight`, `ProbabilityTheory.weightedL1Objective`,
  `ProbabilityTheory.logSumPenalizedObjective`, `ProbabilityTheory.IsIterativelyReweightedL1`.
- `ProbabilityTheory.gammaLaplaceJointPDF_eq_lomax_mul_gammaPDFReal`,
  `ProbabilityTheory.integrable_gammaLaplaceJointPDF`,
  `ProbabilityTheory.integral_gammaLaplaceJointPDF`,
  `ProbabilityTheory.inv_integral_mul_gammaLaplaceJointPDF_eq_gammaPDFReal`,
  `ProbabilityTheory.integral_mul_gammaPDFReal_posterior`.
- `ProbabilityTheory.exists_weightedL1Objective_minimizer`,
  `ProbabilityTheory.exists_isIterativelyReweightedL1`,
  `ProbabilityTheory.exists_nonzero_stationary_isIterativelyReweightedL1_fin_two`,
  `ProbabilityTheory.exists_not_isIterativelyReweightedL1_fin_two`.
- `ProbabilityTheory.sq_sub_div_two_max_sq_le_div_sub_log`,
  `ProbabilityTheory.IsIterativelyReweightedL1.logSumPenalizedObjective_quadratic_descent`,
  `ProbabilityTheory.IsIterativelyReweightedL1.logSumPenalizedObjective_succ_le`,
  `ProbabilityTheory.IsIterativelyReweightedL1.exists_norm_toLp_le`,
  `ProbabilityTheory.IsIterativelyReweightedL1.exists_pos_forall_le_wSeq`.
- `ProbabilityTheory.mulVec_eq_and_mul_nonneg_of_weightedL1Objective_minimizers`,
  `ProbabilityTheory.IsIterativelyReweightedL1.exists_norm_sub_sq_le_mul_sub`,
  `ProbabilityTheory.IsIterativelyReweightedL1.tendsto_norm_toLp_sub_atTop_zero`,
  `ProbabilityTheory.IsIterativelyReweightedL1.tendsto_l1_sub_atTop_zero`.
-/

public section

open MeasureTheory Filter Set
open scoped Topology Matrix

namespace ProbabilityTheory

/-! ### 1. Laplace density, Gamma–Laplace joint density, and reweighted $\ell_1$ objectives -/

section LaplaceAndJointPDF

/-- Real-valued probability density $p_{\mathrm{Lap}}(z; \mu, b) = \frac{1}{2b}\exp(-|z - \mu|/b)$
for $b > 0$ ($0$ for $b \le 0$) of the Laplace distribution with location $\mu$ and scale $b$. -/
noncomputable def laplacePDFReal (μ b z : ℝ) : ℝ :=
  if 0 < b then (1 / (2 * b)) * Real.exp (-|z - μ| / b) else 0

/-- Explicit conditional formula for `ProbabilityTheory.laplacePDFReal`. -/
lemma laplacePDFReal_def (μ b z : ℝ) :
    laplacePDFReal μ b z = if 0 < b then (1 / (2 * b)) * Real.exp (-|z - μ| / b) else 0 := by rfl

/-- Evaluation of `ProbabilityTheory.laplacePDFReal` at a positive scale $b > 0$. -/
lemma laplacePDFReal_of_pos {b : ℝ} (hb : 0 < b) (μ z : ℝ) :
    laplacePDFReal μ b z = (1 / (2 * b)) * Real.exp (-|z - μ| / b) := by
  rw [laplacePDFReal_def, ite_eq_left hb]

/-- Evaluation of `ProbabilityTheory.laplacePDFReal` at a nonpositive scale $b \le 0$. -/
@[simp, grind =] lemma laplacePDFReal_of_nonpos {b : ℝ} (hb : b ≤ 0) (μ z : ℝ) :
    laplacePDFReal μ b z = 0 := by rw [laplacePDFReal_def, ite_eq_right (not_lt.mpr hb)]

private lemma laplacePDFReal_eq_tauCeti (μ b z : ℝ) :
    laplacePDFReal μ b z = TauCeti.Probability.laplacePDFReal μ b z := by
  by_cases hb : 0 < b
  · rw [laplacePDFReal_of_pos hb, TauCeti.Probability.laplacePDFReal_of_pos hb, one_div]
  · rw [laplacePDFReal_of_nonpos (not_lt.mp hb),
      TauCeti.Probability.laplacePDFReal_of_nonpos (not_lt.mp hb)]

/-- The real-valued Laplace density is nonnegative at all parameters. -/
lemma laplacePDFReal_nonneg (μ b z : ℝ) : 0 ≤ laplacePDFReal μ b z := by
  rw [laplacePDFReal_eq_tauCeti]; exact TauCeti.Probability.laplacePDFReal_nonneg μ b z

/-- For positive scale $b > 0$, `ProbabilityTheory.laplacePDFReal` is strictly positive. -/
lemma laplacePDFReal_pos {b : ℝ} (hb : 0 < b) (μ z : ℝ) : 0 < laplacePDFReal μ b z := by
  rw [laplacePDFReal_eq_tauCeti]; exact TauCeti.Probability.laplacePDFReal_pos hb μ z

/-- For every location $\mu \in \mathbb{R}$ and scale $b \in \mathbb{R}$, the real-valued Laplace
density is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_laplacePDFReal (μ b : ℝ) : Integrable (laplacePDFReal μ b) := by
  rw [show laplacePDFReal μ b = TauCeti.Probability.laplacePDFReal μ b from
    funext (laplacePDFReal_eq_tauCeti μ b)]
  exact TauCeti.Probability.integrable_laplacePDFReal μ

/-- For every location $\mu \in \mathbb{R}$ and positive scale $b > 0$, the Laplace density
integrates to $1$ over $\mathbb{R}$. -/
theorem integral_laplacePDFReal_eq_one {b : ℝ} (hb : 0 < b) (μ : ℝ) :
    ∫ z, laplacePDFReal μ b z = 1 := by
  rw [show laplacePDFReal μ b = TauCeti.Probability.laplacePDFReal μ b from
    funext (laplacePDFReal_eq_tauCeti μ b)]
  exact TauCeti.Probability.integral_laplacePDFReal hb μ

/-- Hierarchical Gamma–Laplace joint scale-mixture density
$p_{\lambda_0, \alpha, r}(z, \lambda) = p_{\mathrm{Lap}}(z; 0, (\lambda_0 \lambda)^{-1})
g_{\alpha, r}(\lambda)$ for $\lambda > 0$ and $0$ for $\lambda \le 0$. -/
noncomputable def gammaLaplaceJointPDF (lam0 α r z lam : ℝ) : ℝ :=
  if 0 < lam then laplacePDFReal 0 (lam0 * lam)⁻¹ z * gammaPDFReal α r lam else 0

/-- Explicit conditional formula for `ProbabilityTheory.gammaLaplaceJointPDF`. -/
lemma gammaLaplaceJointPDF_def (lam0 α r z lam : ℝ) :
    gammaLaplaceJointPDF lam0 α r z lam =
      if 0 < lam then laplacePDFReal 0 (lam0 * lam)⁻¹ z * gammaPDFReal α r lam else 0 := by rfl

/-- Evaluation of `ProbabilityTheory.gammaLaplaceJointPDF` at $\lambda > 0$. -/
lemma gammaLaplaceJointPDF_of_pos {lam : ℝ} (hlam : 0 < lam) (lam0 α r z : ℝ) :
    gammaLaplaceJointPDF lam0 α r z lam =
      laplacePDFReal 0 (lam0 * lam)⁻¹ z * gammaPDFReal α r lam := by
  rw [gammaLaplaceJointPDF_def, ite_eq_left hlam]

/-- Evaluation of `ProbabilityTheory.gammaLaplaceJointPDF` at $\lambda \le 0$. -/
@[simp, grind =] lemma gammaLaplaceJointPDF_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) (lam0 α r z : ℝ) :
    gammaLaplaceJointPDF lam0 α r z lam = 0 := by
  rw [gammaLaplaceJointPDF_def, ite_eq_right (not_lt.mpr hlam)]

/-- Nonnegativity of `ProbabilityTheory.gammaLaplaceJointPDF` for $\alpha, r > 0$. -/
lemma gammaLaplaceJointPDF_nonneg {α r : ℝ} (hα : 0 < α) (hr : 0 < r) (lam0 z lam : ℝ) :
    0 ≤ gammaLaplaceJointPDF lam0 α r z lam := by
  rw [gammaLaplaceJointPDF_def]
  split_ifs with hlam
  · exact mul_nonneg (laplacePDFReal_nonneg 0 (lam0 * lam)⁻¹ z) (gammaPDFReal_nonneg hα hr lam)
  · exact le_rfl

end LaplaceAndJointPDF

section ReweightedL1Defs

variable {m n : Type*}

/-- Reweighted $\ell_1$ coordinate weight $w_i(z) = \frac{c}{\beta |z_i| + d_i}$ associated with
log-sum penalty parameters $c, \beta \in \mathbb{R}$ and shift vector $d \in \mathbb{R}^n$. -/
noncomputable def reweightedL1Weight (c β : ℝ) (d z : n → ℝ) (i : n) : ℝ := c / (β * |z i| + d i)

/-- Function-level formula for `ProbabilityTheory.reweightedL1Weight`. -/
lemma reweightedL1Weight_def (c β : ℝ) (d z : n → ℝ) :
    reweightedL1Weight c β d z = fun i ↦ c / (β * |z i| + d i) := by rfl

/-- Coordinatewise evaluation of `ProbabilityTheory.reweightedL1Weight`. -/
@[simp, grind =] lemma reweightedL1Weight_apply (c β : ℝ) (d z : n → ℝ) (i : n) :
    reweightedL1Weight c β d z i = c / (β * |z i| + d i) := by rfl

/-- Positivity of `ProbabilityTheory.reweightedL1Weight` when $c > 0$, $\beta \ge 0$, $d_i > 0$. -/
lemma reweightedL1Weight_pos {c β : ℝ} {d : n → ℝ} (hc : 0 < c) (hβ : 0 ≤ β) (z : n → ℝ)
    {i : n} (hd : 0 < d i) : 0 < reweightedL1Weight c β d z i :=
  div_pos hc (add_pos_of_nonneg_of_pos (mul_nonneg hβ (abs_nonneg (z i))) hd)

variable [Fintype m] [Fintype n]

/-- Weighted $\ell_1$ step objective $F_w(z) = \|y - A z\|_2^2 + \lambda_0 \sum_{i \in n} w_i |z_i|$
for design matrix $A \in \mathbb{R}^{m \times n}$, response $y \in \mathbb{R}^m$, penalty parameter
$\lambda_0 \in \mathbb{R}$, and coordinate weights $w \in \mathbb{R}^n$. -/
noncomputable def weightedL1Objective (A : Matrix m n ℝ) (y : m → ℝ) (lam0 : ℝ)
    (w z : n → ℝ) : ℝ :=
  (∑ j, (y j - (A *ᵥ z) j) ^ 2) + lam0 * ∑ i, w i * |z i|

/-- Explicit sum-of-squares plus weighted $\ell_1$ formula for `weightedL1Objective`. -/
lemma weightedL1Objective_def (A : Matrix m n ℝ) (y : m → ℝ) (lam0 : ℝ) (w z : n → ℝ) :
    weightedL1Objective A y lam0 w z =
      (∑ j, (y j - (A *ᵥ z) j) ^ 2) + lam0 * ∑ i, w i * |z i| := by rfl

/-- Euclidean `WithLp 2` norm-squared representation of `ProbabilityTheory.weightedL1Objective`. -/
lemma weightedL1Objective_eq_norm_toLp_sq_add (A : Matrix m n ℝ) (y : m → ℝ) (lam0 : ℝ)
    (w z : n → ℝ) :
    weightedL1Objective A y lam0 w z =
      ‖WithLp.toLp 2 y - WithLp.toLp 2 (A *ᵥ z)‖ ^ 2 + lam0 * ∑ i, w i * |z i| := by
  rw [weightedL1Objective_def, ← WithLp.toLp_sub, PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

/-- Concave log-sum penalized least-squares objective
$L(z) = \|y - A z\|_2^2 + \frac{\lambda_0 c}{\beta} \sum_{i \in n} \log(\beta |z_i| + d_i)$. -/
noncomputable def logSumPenalizedObjective (A : Matrix m n ℝ) (y : m → ℝ) (lam0 c β : ℝ)
    (d z : n → ℝ) : ℝ :=
  (∑ j, (y j - (A *ᵥ z) j) ^ 2) + (lam0 * c / β) * ∑ i, Real.log (β * |z i| + d i)

/-- Explicit sum-of-squares plus log-sum formula for `logSumPenalizedObjective`. -/
lemma logSumPenalizedObjective_def (A : Matrix m n ℝ) (y : m → ℝ) (lam0 c β : ℝ) (d z : n → ℝ) :
    logSumPenalizedObjective A y lam0 c β d z =
      (∑ j, (y j - (A *ᵥ z) j) ^ 2) + (lam0 * c / β) * ∑ i, Real.log (β * |z i| + d i) := by rfl

/-- Euclidean `WithLp 2` norm-squared representation of
`ProbabilityTheory.logSumPenalizedObjective`. -/
lemma logSumPenalizedObjective_eq_norm_toLp_sq_add (A : Matrix m n ℝ) (y : m → ℝ) (lam0 c β : ℝ)
    (d z : n → ℝ) :
    logSumPenalizedObjective A y lam0 c β d z =
      ‖WithLp.toLp 2 y - WithLp.toLp 2 (A *ᵥ z)‖ ^ 2 +
        (lam0 * c / β) * ∑ i, Real.log (β * |z i| + d i) := by
  rw [logSumPenalizedObjective_def, ← WithLp.toLp_sub, PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

/-- Predicate asserting that $(z^{(t)}, w^{(t)})_{t \in \mathbb{N}}$ is an iteratively reweighted
$\ell_1$ sequence: at each step $t \in \mathbb{N}$, $w^{(t+1)} = w(z^{(t)})$ and $z^{(t+1)}$ is a
global minimizer of $F_{w^{(t+1)}}$ on $\mathbb{R}^n$. -/
def IsIterativelyReweightedL1 (A : Matrix m n ℝ) (y : m → ℝ) (lam0 c β : ℝ) (d : n → ℝ)
    (zSeq wSeq : ℕ → n → ℝ) : Prop :=
  ∀ t, wSeq (t + 1) = reweightedL1Weight c β d (zSeq t) ∧
    ∀ z, weightedL1Objective A y lam0 (wSeq (t + 1)) (zSeq (t + 1)) ≤
      weightedL1Objective A y lam0 (wSeq (t + 1)) z

/-- Propositional equality unfolding `ProbabilityTheory.IsIterativelyReweightedL1`. -/
lemma isIterativelyReweightedL1_def (A : Matrix m n ℝ) (y : m → ℝ) (lam0 c β : ℝ) (d : n → ℝ)
    (zSeq wSeq : ℕ → n → ℝ) :
    IsIterativelyReweightedL1 A y lam0 c β d zSeq wSeq =
      ∀ t, wSeq (t + 1) = reweightedL1Weight c β d (zSeq t) ∧
        ∀ z, weightedL1Objective A y lam0 (wSeq (t + 1)) (zSeq (t + 1)) ≤
          weightedL1Objective A y lam0 (wSeq (t + 1)) z := by rfl

/-- Characterization of `ProbabilityTheory.IsIterativelyReweightedL1` by its step-wise weight
update and weighted $\ell_1$ optimality conditions. -/
@[simp, grind =] lemma isIterativelyReweightedL1_iff {A : Matrix m n ℝ} {y : m → ℝ} {lam0 c β : ℝ}
    {d : n → ℝ} {zSeq wSeq : ℕ → n → ℝ} :
    IsIterativelyReweightedL1 A y lam0 c β d zSeq wSeq ↔
      ∀ t, wSeq (t + 1) = reweightedL1Weight c β d (zSeq t) ∧
        ∀ z, weightedL1Objective A y lam0 (wSeq (t + 1)) (zSeq (t + 1)) ≤
          weightedL1Objective A y lam0 (wSeq (t + 1)) z := by rfl

end ReweightedL1Defs

/-! ### 2. Lomax marginalization and Gamma posterior conjugacy -/

section LomaxConjugacy

/-- Exact pointwise factorization of the Gamma–Laplace joint density across the entire real line
into the Lomax marginal $\frac{\lambda_0 \alpha r^\alpha}{2}(\lambda_0 |z| + r)^{-(\alpha+1)}$
and the conjugate Gamma posterior density $g_{\alpha + 1, \lambda_0 |z| + r}(\lambda)$. -/
theorem gammaLaplaceJointPDF_eq_lomax_mul_gammaPDFReal {lam0 α r : ℝ} (hlam0 : 0 < lam0)
    (hα : 0 < α) (hr : 0 < r) (z lam : ℝ) :
    gammaLaplaceJointPDF lam0 α r z lam =
      (lam0 * α * r ^ α / 2) * (lam0 * |z| + r) ^ (-(α + 1)) *
        gammaPDFReal (α + 1) (lam0 * |z| + r) lam := by
  have hrpost : 0 < lam0 * |z| + r :=
    add_pos_of_nonneg_of_pos (mul_nonneg hlam0.le (abs_nonneg z)) hr
  by_cases hlam : 0 < lam
  · have hb : 0 < (lam0 * lam)⁻¹ := inv_pos.mpr (mul_pos hlam0 hlam)
    rw [gammaLaplaceJointPDF_of_pos hlam, laplacePDFReal_of_pos hb,
      TauCeti.Probability.gammaPDFReal_of_nonneg hlam.le,
      TauCeti.Probability.gammaPDFReal_of_nonneg hlam.le,
      Real.Gamma_add_one hα.ne', add_sub_cancel_right]
    have hGamma_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    have hrpost_pow : (lam0 * |z| + r) ^ (-(α + 1)) * (lam0 * |z| + r) ^ (α + 1) = 1 := by
      rw [← Real.rpow_add hrpost, neg_add_cancel, Real.rpow_zero]
    have hlam_pow : lam * lam ^ (α - 1) = lam ^ α := by
      nth_rw 1 [← Real.rpow_one lam]
      rw [← Real.rpow_add hlam, add_sub_cancel]
    have hexp : Real.exp (-|z - 0| / (lam0 * lam)⁻¹) * Real.exp (-(r * lam)) =
        Real.exp (-((lam0 * |z| + r) * lam)) := by
      rw [← Real.exp_add]; congr 1; rw [sub_zero, div_inv_eq_mul]; ring
    calc (1 / (2 * (lam0 * lam)⁻¹)) * Real.exp (-|z - 0| / (lam0 * lam)⁻¹) *
          (r ^ α / Real.Gamma α * lam ^ (α - 1) * Real.exp (-(r * lam)))
      _ = (lam0 * r ^ α / (2 * Real.Gamma α)) * (lam * lam ^ (α - 1)) *
            (Real.exp (-|z - 0| / (lam0 * lam)⁻¹) * Real.exp (-(r * lam))) := by
          field_simp [hlam0.ne', hlam.ne', hGamma_ne]
      _ = (lam0 * α * r ^ α / 2) * ((lam0 * |z| + r) ^ (-(α + 1)) * (lam0 * |z| + r) ^ (α + 1)) *
            (1 / (α * Real.Gamma α) * lam ^ α * Real.exp (-((lam0 * |z| + r) * lam))) := by
          rw [hrpost_pow, hlam_pow, hexp]; field_simp [hα.ne', hGamma_ne]
      _ = (lam0 * α * r ^ α / 2) * (lam0 * |z| + r) ^ (-(α + 1)) *
            ((lam0 * |z| + r) ^ (α + 1) / (α * Real.Gamma α) * lam ^ α *
              Real.exp (-((lam0 * |z| + r) * lam))) := by ring
  · have hle : lam ≤ 0 := not_lt.mp hlam
    rw [gammaLaplaceJointPDF_of_nonpos hle]
    rcases lt_or_eq_of_le hle with hlt | rfl
    · rw [gammaPDFReal, ite_eq_right (not_le.mpr hlt), mul_zero]
    · rw [TauCeti.Probability.gammaPDFReal_of_nonneg le_rfl, add_sub_cancel_right,
        Real.zero_rpow hα.ne']
      ring

/-- For $\lambda_0, \alpha, r > 0$ and $z \in \mathbb{R}$, the hierarchical Gamma–Laplace joint
density is Lebesgue integrable in the mixing rate $\lambda$. -/
theorem integrable_gammaLaplaceJointPDF {lam0 α r : ℝ} (hlam0 : 0 < lam0) (hα : 0 < α) (hr : 0 < r)
    (z : ℝ) : Integrable (gammaLaplaceJointPDF lam0 α r z) := by
  have hrpost : 0 < lam0 * |z| + r :=
    add_pos_of_nonneg_of_pos (mul_nonneg hlam0.le (abs_nonneg z)) hr
  rw [show gammaLaplaceJointPDF lam0 α r z =
      fun lam ↦ (lam0 * α * r ^ α / 2) * (lam0 * |z| + r) ^ (-(α + 1)) *
        gammaPDFReal (α + 1) (lam0 * |z| + r) lam from
    funext (gammaLaplaceJointPDF_eq_lomax_mul_gammaPDFReal hlam0 hα hr z)]
  exact (TauCeti.Probability.integrable_gammaPDFReal (by linarith) hrpost).const_mul _

/-- Lomax marginalization formula for the hierarchical Gamma–Laplace scale mixture:
$\int_{\mathbb{R}} p_{\lambda_0, \alpha, r}(z, \lambda)\,\mathrm{d}\lambda =
\frac{\lambda_0 \alpha r^\alpha}{2}(\lambda_0 |z| + r)^{-(\alpha + 1)}$. -/
theorem integral_gammaLaplaceJointPDF {lam0 α r : ℝ} (hlam0 : 0 < lam0) (hα : 0 < α) (hr : 0 < r)
    (z : ℝ) :
    ∫ lam, gammaLaplaceJointPDF lam0 α r z lam =
      (lam0 * α * r ^ α / 2) * (lam0 * |z| + r) ^ (-(α + 1)) := by
  have hrpost : 0 < lam0 * |z| + r :=
    add_pos_of_nonneg_of_pos (mul_nonneg hlam0.le (abs_nonneg z)) hr
  have ha1 : 0 < α + 1 := by linarith
  have hg1 : ∫ lam, gammaPDFReal (α + 1) (lam0 * |z| + r) lam = 1 := by
    have hmom := TauCeti.Probability.integral_pow_gammaMeasure ha1 hrpost 0
    rw [TauCeti.Probability.integral_gammaMeasure_eq ha1 hrpost] at hmom
    simp only [Nat.cast_zero, add_zero, pow_zero, mul_one, smul_eq_mul] at hmom
    rwa [div_self (Real.Gamma_pos_of_pos ha1).ne'] at hmom
  rw [show gammaLaplaceJointPDF lam0 α r z =
      fun lam ↦ (lam0 * α * r ^ α / 2) * (lam0 * |z| + r) ^ (-(α + 1)) *
        gammaPDFReal (α + 1) (lam0 * |z| + r) lam from
    funext (gammaLaplaceJointPDF_eq_lomax_mul_gammaPDFReal hlam0 hα hr z),
    integral_const_mul, hg1, mul_one]

/-- Strict positivity of the Lomax marginal density for $\lambda_0, \alpha, r > 0$. -/
theorem integral_gammaLaplaceJointPDF_pos {lam0 α r : ℝ} (hlam0 : 0 < lam0) (hα : 0 < α)
    (hr : 0 < r) (z : ℝ) : 0 < ∫ lam, gammaLaplaceJointPDF lam0 α r z lam := by
  have hrpost : 0 < lam0 * |z| + r :=
    add_pos_of_nonneg_of_pos (mul_nonneg hlam0.le (abs_nonneg z)) hr
  rw [integral_gammaLaplaceJointPDF hlam0 hα hr z]
  positivity

/-- Normalized conditional posterior density of the mixing rate $\lambda$ given $z$: dividing the
joint density by its marginal integral yields $g_{\alpha + 1, \lambda_0 |z| + r}(\lambda)$
pointwise on $\mathbb{R}$. -/
theorem inv_integral_mul_gammaLaplaceJointPDF_eq_gammaPDFReal {lam0 α r : ℝ} (hlam0 : 0 < lam0)
    (hα : 0 < α) (hr : 0 < r) (z lam : ℝ) :
    (∫ u, gammaLaplaceJointPDF lam0 α r z u)⁻¹ * gammaLaplaceJointPDF lam0 α r z lam =
      gammaPDFReal (α + 1) (lam0 * |z| + r) lam := by
  rw [gammaLaplaceJointPDF_eq_lomax_mul_gammaPDFReal hlam0 hα hr z lam,
    ← integral_gammaLaplaceJointPDF hlam0 hα hr z,
    inv_mul_cancel_left₀ (integral_gammaLaplaceJointPDF_pos hlam0 hα hr z).ne']

/-- Posterior expectation of the mixing rate $\lambda$ under the conjugate Gamma posterior
$g_{\alpha + 1, \lambda_0 |z| + r}$, equal to $\frac{\alpha + 1}{\lambda_0 |z| + r}$. -/
theorem integral_mul_gammaPDFReal_posterior {lam0 α r : ℝ} (hlam0 : 0 < lam0) (hα : 0 < α)
    (hr : 0 < r) (z : ℝ) :
    ∫ lam, lam * gammaPDFReal (α + 1) (lam0 * |z| + r) lam = (α + 1) / (lam0 * |z| + r) := by
  have hrpost : 0 < lam0 * |z| + r :=
    add_pos_of_nonneg_of_pos (mul_nonneg hlam0.le (abs_nonneg z)) hr
  have ha1 : 0 < α + 1 := by linarith
  have hmom := TauCeti.Probability.integral_pow_gammaMeasure ha1 hrpost 1
  rw [TauCeti.Probability.integral_gammaMeasure_eq ha1 hrpost] at hmom
  simp only [Nat.cast_one, pow_one, smul_eq_mul] at hmom
  rw [show (fun x ↦ x * gammaPDFReal (α + 1) (lam0 * |z| + r) x) =
      fun x ↦ gammaPDFReal (α + 1) (lam0 * |z| + r) x * x from funext fun _ ↦ mul_comm _ _,
    hmom, Real.Gamma_add_one ha1.ne']
  have hG : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos ha1).ne'
  field_simp [hG, hrpost.ne']

end LomaxConjugacy

/-! ### 3. Weighted $\ell_1$ minimizer existence and nontrivial trajectory witnesses -/

section ExistenceAndWitnesses

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma continuous_weightedL1Objective (A : Matrix m n ℝ) (y : m → ℝ) (lam0 : ℝ)
    (w : n → ℝ) : Continuous (weightedL1Objective A y lam0 w) := by
  rw [show weightedL1Objective A y lam0 w =
      fun z : n → ℝ ↦ (∑ j, (y j - ∑ i, A j i * z i) ^ 2) + lam0 * ∑ i, w i * |z i| from
    funext fun _ ↦ by simp [weightedL1Objective_def, Matrix.mulVec, dotProduct]]
  fun_prop

/-- Whenever $\lambda_0 > 0$ and every coordinate weight $w_i > 0$, the weighted $\ell_1$ step
objective $F_w$ attains a global minimum on $\mathbb{R}^n$. -/
theorem exists_weightedL1Objective_minimizer (A : Matrix m n ℝ) (y : m → ℝ) {lam0 : ℝ}
    {w : n → ℝ} (hlam0 : 0 < lam0) (hw : ∀ i, 0 < w i) :
    ∃ zMin : n → ℝ, ∀ z : n → ℝ,
      weightedL1Objective A y lam0 w zMin ≤ weightedL1Objective A y lam0 w z := by
  let R : n → ℝ := fun i ↦ (∑ j, y j ^ 2) / (lam0 * w i)
  have hR : ∀ i, 0 ≤ R i := fun i ↦
    div_nonneg (Finset.sum_nonneg fun j _ ↦ sq_nonneg (y j)) (mul_pos hlam0 (hw i)).le
  let box : Set (n → ℝ) := Set.univ.pi fun i ↦ Icc (-R i) (R i)
  have hzero_mem : (0 : n → ℝ) ∈ box := fun i _ ↦ ⟨neg_nonpos.mpr (hR i), hR i⟩
  obtain ⟨zMin, _, hzMin⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).exists_isMinOn
    ⟨0, hzero_mem⟩ (continuous_weightedL1Objective A y lam0 w).continuousOn
  refine ⟨zMin, fun z ↦ ?_⟩
  by_cases hz : z ∈ box
  · exact hzMin hz
  · have hz0 : weightedL1Objective A y lam0 w zMin ≤ ∑ j, y j ^ 2 :=
      (hzMin hzero_mem).trans_eq (by simp [weightedL1Objective_def])
    simp only [box, mem_univ_pi, mem_Icc, not_forall, not_and_or, not_le] at hz
    obtain ⟨i₀, hi₀⟩ := hz
    have hterm : ∑ j, y j ^ 2 < lam0 * (w i₀ * |z i₀|) := by
      have habs : R i₀ < |z i₀| := hi₀.elim (fun h ↦ lt_of_lt_of_le (by linarith) (neg_le_abs _))
        (fun h ↦ lt_of_lt_of_le h (le_abs_self _))
      linarith [(div_lt_iff₀ (mul_pos hlam0 (hw i₀))).mp habs]
    have hsum_le : w i₀ * |z i₀| ≤ ∑ i, w i * |z i| :=
      Finset.single_le_sum (fun i _ ↦ mul_nonneg (hw i).le (abs_nonneg (z i))) (Finset.mem_univ i₀)
    have hres_nn : 0 ≤ ∑ j, (y j - (A *ᵥ z) j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [weightedL1Objective_def A y lam0 w z]
    linarith [hterm.le.trans (mul_le_mul_of_nonneg_left hsum_le hlam0.le)]

/-- From every initial vector $z_0 \in \mathbb{R}^n$, whenever $\lambda_0, c > 0$, $\beta \ge 0$,
and $d_i > 0$ for all $i \in n$, there exists an iteratively reweighted $\ell_1$ sequence
$(z^{(t)}, w^{(t)})_{t \in \mathbb{N}}$ with $z^{(0)} = z_0$. -/
theorem exists_isIterativelyReweightedL1 (A : Matrix m n ℝ) (y : m → ℝ) {lam0 c β : ℝ}
    {d : n → ℝ} (hlam0 : 0 < lam0) (hc : 0 < c) (hβ : 0 ≤ β) (hd : ∀ i, 0 < d i)
    (z0 : n → ℝ) :
    ∃ zSeq wSeq : ℕ → n → ℝ, zSeq 0 = z0 ∧
      IsIterativelyReweightedL1 A y lam0 c β d zSeq wSeq := by
  have hstep : ∀ zPrev : n → ℝ, ∃ zNext : n → ℝ, ∀ z : n → ℝ,
      weightedL1Objective A y lam0 (reweightedL1Weight c β d zPrev) zNext ≤
        weightedL1Objective A y lam0 (reweightedL1Weight c β d zPrev) z := fun zPrev ↦
    exists_weightedL1Objective_minimizer A y hlam0
      (fun i ↦ reweightedL1Weight_pos hc hβ zPrev (hd i))
  choose stepFn hstepFn using hstep
  let zSeq : ℕ → n → ℝ := fun t ↦ Nat.recOn t z0 fun _ zPrev ↦ stepFn zPrev
  let wSeq : ℕ → n → ℝ := fun t ↦
    Nat.recOn t (reweightedL1Weight c β d z0) fun k _ ↦ reweightedL1Weight c β d (zSeq k)
  exact ⟨zSeq, wSeq, rfl, fun t ↦ ⟨rfl, hstepFn (zSeq t)⟩⟩

/-- Explicit nontrivial positive witness on `Fin 2 → ℝ`: for the identity design $A = I_2$,
response $y = (3 / 2, 0)$, and parameters $\lambda_0 = 1$, $c = 2$, $\beta = 1$, $d = (1, 1)$,
the nonzero stationary vector $z^{(t)} = (1, 0) \ne 0$ and its weights form an iteratively
reweighted $\ell_1$ sequence. -/
theorem exists_nonzero_stationary_isIterativelyReweightedL1_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (y d : Fin 2 → ℝ) (zSeq wSeq : ℕ → Fin 2 → ℝ),
      zSeq 0 ≠ 0 ∧ IsIterativelyReweightedL1 A y 1 2 1 d zSeq wSeq := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let y : Fin 2 → ℝ := ![3 / 2, 0]
  let d : Fin 2 → ℝ := fun _ ↦ 1
  let zStar : Fin 2 → ℝ := ![1, 0]
  let wStar : Fin 2 → ℝ := reweightedL1Weight 2 1 d zStar
  refine ⟨A, y, d, fun _ ↦ zStar, fun _ ↦ wStar, fun h0 ↦ by norm_num [zStar] at h0, ?_⟩
  rw [isIterativelyReweightedL1_iff]
  refine fun _ ↦ ⟨rfl, fun z ↦ ?_⟩
  have hw0 : wStar 0 = 1 := by
    simp only [wStar, reweightedL1Weight_apply, d, zStar, Matrix.cons_val_zero, abs_one]; norm_num
  have hw1 : wStar 1 = 2 := by simp [wStar, reweightedL1Weight_apply, d, zStar]
  have hobj : ∀ u : Fin 2 → ℝ,
      weightedL1Objective A y 1 wStar u = (3 / 2 - u 0) ^ 2 + u 1 ^ 2 + (|u 0| + 2 * |u 1|) := by
    intro u
    rw [weightedL1Objective_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [A, Matrix.one_mulVec, y, Matrix.cons_val_zero, Matrix.cons_val_one, hw0, hw1]; ring
  rw [hobj zStar, hobj z, show zStar 0 = 1 from rfl, show zStar 1 = 0 from rfl, abs_one, abs_zero]
  have h0_bound : (3 / 2 - (1 : ℝ)) ^ 2 + 1 ≤ (3 / 2 - z 0) ^ 2 + |z 0| := by
    linarith [sq_nonneg (z 0 - 1), le_abs_self (z 0)]
  linarith [show (0 : ℝ) ≤ z 1 ^ 2 + 2 * |z 1| by positivity]

/-- Explicit nontrivial negative witness on `Fin 2 → ℝ`: there exist design data and sequences on
`Fin 2 → ℝ` violating `ProbabilityTheory.IsIterativelyReweightedL1`. -/
theorem exists_not_isIterativelyReweightedL1_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (y d : Fin 2 → ℝ) (zSeq wSeq : ℕ → Fin 2 → ℝ),
      ¬ IsIterativelyReweightedL1 A y 1 1 1 d zSeq wSeq := by
  refine ⟨1, 0, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun h ↦ ?_⟩
  have hw := congr_fun ((isIterativelyReweightedL1_iff.mp h 0).1) 0
  simp [reweightedL1Weight_apply] at hw

end ExistenceAndWitnesses

/-! ### 4. Scalar logarithmic inequality, quadratic surrogate descent, and uniform bounds -/

section SurrogateDescentAndBounds

/-- Sharp scalar logarithmic quadratic lower bound: for $u, v > 0$,
$\frac{(u - v)^2}{2 \max(u, v)^2} \le \frac{u - v}{v} - (\log u - \log v)$. -/
theorem sq_sub_div_two_max_sq_le_div_sub_log {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (u - v) ^ 2 / (2 * max u v ^ 2) ≤ (u - v) / v - (Real.log u - Real.log v) := by
  set M : ℝ := max u v
  have hMu : u ≤ M := le_max_left u v
  have hMv : v ≤ M := le_max_right u v
  have hM : 0 < M := lt_of_lt_of_le hv hMv
  let φ : ℝ → ℝ := fun x ↦ (x - v) / v - (Real.log x - Real.log v) - (x - v) ^ 2 / (2 * M ^ 2)
  have hderiv : ∀ x > 0, HasDerivAt φ ((x - v) * (M ^ 2 - x * v) / (x * v * M ^ 2)) x := by
    intro x hx
    have hd1 : HasDerivAt (fun t ↦ (t - v) / v) (1 / v) x := by
      simpa using ((hasDerivAt_id x).sub_const v).div_const v
    have hd2 : HasDerivAt (fun t ↦ Real.log t - Real.log v) x⁻¹ x :=
      (Real.hasDerivAt_log hx.ne').sub_const (Real.log v)
    have hd3 : HasDerivAt (fun t ↦ (t - v) ^ 2 / (2 * M ^ 2)) ((x - v) / M ^ 2) x := by
      have hsub : HasDerivAt (fun t ↦ t - v) 1 x := (hasDerivAt_id x).sub_const v
      have hp : HasDerivAt (fun t ↦ (t - v) ^ 2) (2 * (x - v)) x := by
        rw [show (fun t ↦ (t - v) ^ 2) = fun t ↦ (t - v) * (t - v) from funext fun t ↦ sq (t - v)]
        convert hsub.mul hsub using 1; ring
      convert hp.div_const (2 * M ^ 2) using 1; field_simp [hM.ne']
    convert (hd1.sub hd2).sub hd3 using 1; field_simp [hx.ne', hv.ne', hM.ne']
  have hφv : φ v = 0 := by simp [φ]
  have hnonneg : 0 ≤ φ u := by
    rcases le_total u v with huv | hvu
    · have hanti : AntitoneOn φ (Icc u v) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc u v)
          (fun x hx ↦ (hderiv x (lt_of_lt_of_le hu hx.1)).continuousAt.continuousWithinAt)
          (fun x hx ↦ ?_) fun x hx ↦ ?_
        · rw [interior_Icc] at hx
          exact (hderiv x (lt_trans hu hx.1)).differentiableAt.differentiableWithinAt
        · rw [interior_Icc] at hx
          have hxpos : 0 < x := lt_trans hu hx.1
          rw [(hderiv x hxpos).deriv]
          have hMxv : 0 ≤ M ^ 2 - x * v := by
            nlinarith [mul_le_mul (hx.2.le.trans hMv) hMv hv.le hM.le]
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) hMxv) (by positivity)
      simpa only [hφv] using hanti ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
    · have hmono : MonotoneOn φ (Icc v u) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc v u)
          (fun x hx ↦ (hderiv x (lt_of_lt_of_le hv hx.1)).continuousAt.continuousWithinAt)
          (fun x hx ↦ ?_) fun x hx ↦ ?_
        · rw [interior_Icc] at hx
          exact (hderiv x (lt_trans hv hx.1)).differentiableAt.differentiableWithinAt
        · rw [interior_Icc] at hx
          have hxpos : 0 < x := lt_trans hv hx.1
          rw [(hderiv x hxpos).deriv]
          have hMxv : 0 ≤ M ^ 2 - x * v := by
            nlinarith [mul_le_mul (hx.2.le.trans hMu) hMv hv.le hM.le]
          exact div_nonneg (mul_nonneg (by linarith [hx.1]) hMxv) (by positivity)
      simpa only [hφv] using hmono ⟨le_rfl, hvu⟩ ⟨hvu, le_rfl⟩ hvu
  dsimp only [φ] at hnonneg; linarith

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma reweightedL1_coord_quadratic_majorization {lam0 c β di a b : ℝ}
    (hlam0 : 0 < lam0) (hc : 0 < c) (hβ : 0 < β) (hd : 0 < di) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (lam0 * c / β) * Real.log (β * a + di) +
        (lam0 * c * β / 2) * ((a - b) ^ 2 / max (β * a + di) (β * b + di) ^ 2) ≤
      (lam0 * c / β) * Real.log (β * b + di) + lam0 * ((c / (β * b + di)) * (a - b)) := by
  set u : ℝ := β * a + di
  set v : ℝ := β * b + di
  have hu : 0 < u := add_pos_of_nonneg_of_pos (mul_nonneg hβ.le ha) hd
  have hv : 0 < v := add_pos_of_nonneg_of_pos (mul_nonneg hβ.le hb) hd
  have hmul := mul_le_mul_of_nonneg_left (sq_sub_div_two_max_sq_le_div_sub_log hu hv)
    (show 0 ≤ lam0 * c / β by positivity)
  have huv : u - v = β * (a - b) := by simp only [u, v]; ring
  have hlhs : (lam0 * c / β) * ((u - v) ^ 2 / (2 * max u v ^ 2)) =
      (lam0 * c * β / 2) * ((a - b) ^ 2 / max u v ^ 2) := by rw [huv]; field_simp [hβ.ne']
  have hrhs : (lam0 * c / β) * ((u - v) / v - (Real.log u - Real.log v)) =
      lam0 * ((c / v) * (a - b)) - (lam0 * c / β) * (Real.log u - Real.log v) := by
    rw [mul_sub, huv]; congr 1; field_simp [hβ.ne', hv.ne']
  rw [hlhs, hrhs] at hmul; linarith

/-- Quadratic surrogate descent along any iteratively reweighted $\ell_1$ trajectory for
$\lambda_0, c, \beta > 0$ and $d_i > 0$:
$L(z^{(t+1)}) + \frac{\lambda_0 c \beta}{2} \sum_{i \in n}
\frac{(|z^{(t+1)}_i| - |z^{(t)}_i|)^2}{\max(\beta |z^{(t+1)}_i| + d_i, \beta |z^{(t)}_i| + d_i)^2}
\le L(z^{(t)})$. -/
theorem IsIterativelyReweightedL1.logSumPenalizedObjective_quadratic_descent
    {A : Matrix m n ℝ} {y : m → ℝ} {lam0 c β : ℝ} {d : n → ℝ} {zSeq wSeq : ℕ → n → ℝ}
    (hseq : IsIterativelyReweightedL1 A y lam0 c β d zSeq wSeq)
    (hlam0 : 0 < lam0) (hc : 0 < c) (hβ : 0 < β) (hd : ∀ i, 0 < d i) (t : ℕ) :
    logSumPenalizedObjective A y lam0 c β d (zSeq (t + 1)) +
        (lam0 * c * β / 2) * ∑ i,
          (|zSeq (t + 1) i| - |zSeq t i|) ^ 2 /
            max (β * |zSeq (t + 1) i| + d i) (β * |zSeq t i| + d i) ^ 2 ≤
      logSumPenalizedObjective A y lam0 c β d (zSeq t) := by
  obtain ⟨hw, hmin⟩ := hseq t
  have hstep := hw ▸ hmin (zSeq t)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    reweightedL1_coord_quadratic_majorization hlam0 hc hβ (hd i)
      (abs_nonneg (zSeq (t + 1) i)) (abs_nonneg (zSeq t i))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← reweightedL1Weight_apply,
    mul_sub, Finset.sum_sub_distrib] at hsum
  rw [weightedL1Objective_def, weightedL1Objective_def] at hstep
  rw [logSumPenalizedObjective_def, logSumPenalizedObjective_def]
  linarith

/-- Monotone decrease $L(z^{(t+1)}) \le L(z^{(t)})$ of the concave log-sum penalized objective
along any iteratively reweighted $\ell_1$ sequence. -/
theorem IsIterativelyReweightedL1.logSumPenalizedObjective_succ_le
    {A : Matrix m n ℝ} {y : m → ℝ} {lam0 c β : ℝ} {d : n → ℝ} {zSeq wSeq : ℕ → n → ℝ}
    (hseq : IsIterativelyReweightedL1 A y lam0 c β d zSeq wSeq)
    (hlam0 : 0 < lam0) (hc : 0 < c) (hβ : 0 < β) (hd : ∀ i, 0 < d i) (t : ℕ) :
    logSumPenalizedObjective A y lam0 c β d (zSeq (t + 1)) ≤
      logSumPenalizedObjective A y lam0 c β d (zSeq t) := by
  have hdesc := hseq.logSumPenalizedObjective_quadratic_descent hlam0 hc hβ hd t
  have hnonneg : 0 ≤ (lam0 * c * β / 2) * ∑ i,
      (|zSeq (t + 1) i| - |zSeq t i|) ^ 2 /
        max (β * |zSeq (t + 1) i| + d i) (β * |zSeq t i| + d i) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
  linarith

private lemma IsIterativelyReweightedL1.antitone_logSumPenalizedObjective
    {A : Matrix m n ℝ} {y : m → ℝ} {lam0 c β : ℝ} {d : n → ℝ} {zSeq wSeq : ℕ → n → ℝ}
    (hseq : IsIterativelyReweightedL1 A y lam0 c β d zSeq wSeq)
    (hlam0 : 0 < lam0) (hc : 0 < c) (hβ : 0 < β) (hd : ∀ i, 0 < d i) :
    Antitone (fun t ↦ logSumPenalizedObjective A y lam0 c β d (zSeq t)) :=
  antitone_nat_of_succ_le (hseq.logSumPenalizedObjective_succ_le hlam0 hc hβ hd)

private lemma IsIterativelyReweightedL1.exists_abs_le
    {A : Matrix m n ℝ} {y : m → ℝ} {lam0 c β : ℝ} {d : n → ℝ} {zSeq wSeq : ℕ → n → ℝ}
    (hseq : IsIterativelyReweightedL1 A y lam0 c β d zSeq wSeq)
    (hlam0 : 0 < lam0) (hc : 0 < c) (hβ : 0 < β) (hd : ∀ i, 0 < d i) :
    ∃ M ≥ 0, ∀ t i, |zSeq t i| ≤ M := by
  let L0 := logSumPenalizedObjective A y lam0 c β d (zSeq 0)
  let baseSum := ∑ j : n, Real.log (d j)
  let C := Real.exp ((β / (lam0 * c)) * (L0 - (lam0 * c / β) * baseSum) + ∑ j : n, |Real.log (d j)|)
  refine ⟨C / β, div_nonneg (Real.exp_pos _).le hβ.le, fun t i ↦ ?_⟩
  have hLt : logSumPenalizedObjective A y lam0 c β d (zSeq t) ≤ L0 :=
    hseq.antitone_logSumPenalizedObjective hlam0 hc hβ hd (Nat.zero_le t)
  have hres : 0 ≤ ∑ j, (y j - (A *ᵥ zSeq t) j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [logSumPenalizedObjective_def] at hLt
  have hpen_le : (lam0 * c / β) * ∑ j, Real.log (β * |zSeq t j| + d j) ≤ L0 := by linarith
  have hsum_le : ∑ j, Real.log (β * |zSeq t j| + d j) ≤ (β / (lam0 * c)) * L0 := by
    calc ∑ j, Real.log (β * |zSeq t j| + d j)
      _ = (β / (lam0 * c)) * ((lam0 * c / β) * ∑ j, Real.log (β * |zSeq t j| + d j)) := by
          field_simp [hlam0.ne', hc.ne', hβ.ne']
      _ ≤ (β / (lam0 * c)) * L0 := mul_le_mul_of_nonneg_left hpen_le (by positivity)
  have hsingle : Real.log (β * |zSeq t i| + d i) - Real.log (d i) ≤
      ∑ j, (Real.log (β * |zSeq t j| + d j) - Real.log (d j)) :=
    Finset.single_le_sum (fun j _ ↦ sub_nonneg.mpr <|
      Real.log_le_log (hd j) (le_add_of_nonneg_left (mul_nonneg hβ.le (abs_nonneg _))))
      (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib] at hsingle
  have hlog_i : Real.log (β * |zSeq t i| + d i) ≤
      (β / (lam0 * c)) * (L0 - (lam0 * c / β) * baseSum) + ∑ j : n, |Real.log (d j)| := by
    have habs_i : Real.log (d i) ≤ ∑ j : n, |Real.log (d j)| :=
      (le_abs_self _).trans <|
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (Real.log (d j))) (Finset.mem_univ i)
    have halg : (β / (lam0 * c)) * L0 - baseSum =
        (β / (lam0 * c)) * (L0 - (lam0 * c / β) * baseSum) := by
      field_simp [hlam0.ne', hc.ne', hβ.ne']
    linarith
  have hexp_le := Real.exp_le_exp.mpr hlog_i
  rw [Real.exp_log (add_pos_of_nonneg_of_pos (mul_nonneg hβ.le (abs_nonneg _)) (hd i))] at hexp_le
  exact (le_div_iff₀' hβ).mpr (by linarith [hd i, show C = _ from rfl])

/-- Uniform Euclidean norm upper bound $\|z^{(t)}\|_2 \le B$ along any iteratively reweighted
$\ell_1$ sequence for $\lambda_0, c, \beta > 0$ and $d > 0$. -/
theorem IsIterativelyReweightedL1.exists_norm_toLp_le
    {A : Matrix m n ℝ} {y : m → ℝ} {lam0 c β : ℝ} {d : n → ℝ} {zSeq wSeq : ℕ → n → ℝ}
    (hseq : IsIterativelyReweightedL1 A y lam0 c β d zSeq wSeq)
    (hlam0 : 0 < lam0) (hc : 0 < c) (hβ : 0 < β) (hd : ∀ i, 0 < d i) :
    ∃ B, ∀ t, ‖WithLp.toLp 2 (zSeq t)‖ ≤ B := by
  obtain ⟨M, _, hM⟩ := hseq.exists_abs_le hlam0 hc hβ hd
  refine ⟨Real.sqrt (Fintype.card n * M ^ 2), fun t ↦ ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (zSeq t)))]
  refine Real.sqrt_le_sqrt ?_; rw [PiLp.norm_sq_eq_of_L2]
  calc ∑ i, ‖(WithLp.toLp 2 (zSeq t)).ofLp i‖ ^ 2
    _ = ∑ i, |zSeq t i| ^ 2 := by simp [Real.norm_eq_abs]
    _ ≤ ∑ _i : n, M ^ 2 := Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hM t i) 2
    _ = Fintype.card n * M ^ 2 := by simp

/-- Uniform strictly positive coordinate weight lower bound $w^{(t+1)}_i \ge w_{\min} > 0$ along
any iteratively reweighted $\ell_1$ sequence for $\lambda_0, c, \beta > 0$ and $d > 0$. -/
theorem IsIterativelyReweightedL1.exists_pos_forall_le_wSeq
    {A : Matrix m n ℝ} {y : m → ℝ} {lam0 c β : ℝ} {d : n → ℝ} {zSeq wSeq : ℕ → n → ℝ}
    (hseq : IsIterativelyReweightedL1 A y lam0 c β d zSeq wSeq)
    (hlam0 : 0 < lam0) (hc : 0 < c) (hβ : 0 < β) (hd : ∀ i, 0 < d i) :
    ∃ wMin > 0, ∀ t i, wMin ≤ wSeq (t + 1) i := by
  obtain ⟨M, hM0, hM⟩ := hseq.exists_abs_le hlam0 hc hβ hd
  let dMax : ℝ := 1 + ∑ j : n, d j
  have hdMax_pos : 0 < dMax :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ ↦ (hd j).le)
  have hdenom_pos : 0 < β * M + dMax := add_pos_of_nonneg_of_pos (mul_nonneg hβ.le hM0) hdMax_pos
  refine ⟨c / (β * M + dMax), div_pos hc hdenom_pos, fun t i ↦ ?_⟩
  rw [(hseq t).1, reweightedL1Weight_apply]
  have hdi_le : d i ≤ dMax := by
    linarith [Finset.single_le_sum (fun j _ ↦ (hd j).le) (Finset.mem_univ i),
      show dMax = 1 + ∑ j : n, d j from rfl]
  exact div_le_div_of_nonneg_left hc.le
    (add_pos_of_nonneg_of_pos (mul_nonneg hβ.le (abs_nonneg _)) (hd i))
    (add_le_add (mul_le_mul_of_nonneg_left (hM t i) hβ.le) hdi_le)

end SurrogateDescentAndBounds

/-! ### 5. Minimizer sign consistency and rank-free asymptotic regularity -/

section SignConsistencyAndAsymptoticRegularity

private lemma sq_sub_eq_sq_abs_sub_add (a b : ℝ) :
    (a - b) ^ 2 = (|a| - |b|) ^ 2 + (|a| + |b| + |a + b|) * (|a| + |b| - |a + b|) := by
  rw [show (|a| + |b| + |a + b|) * (|a| + |b| - |a + b|) = (|a| + |b|) ^ 2 - |a + b| ^ 2 by ring,
    sq_abs]
  calc (a - b) ^ 2
    _ = (|a| ^ 2 - 2 * |a| * |b| + |b| ^ 2) +
          ((|a| ^ 2 + 2 * |a| * |b| + |b| ^ 2) - (a + b) ^ 2) := by rw [sq_abs a, sq_abs b]; ring
    _ = (|a| - |b|) ^ 2 + ((|a| + |b|) ^ 2 - (a + b) ^ 2) := by ring

private lemma abs_add_abs_eq_abs_add_iff (a b : ℝ) : |a| + |b| = |a + b| ↔ 0 ≤ a * b := by
  refine ⟨fun h ↦ ?_, fun hab ↦ ?_⟩
  · have hsq : (|a| + |b|) ^ 2 = (a + b) ^ 2 := by rw [h, sq_abs]
    have hexp : |a| ^ 2 + 2 * (|a| * |b|) + |b| ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by linarith
    rw [sq_abs a, sq_abs b] at hexp; linarith [mul_nonneg (abs_nonneg a) (abs_nonneg b)]
  · have hsq : (|a| + |b|) ^ 2 = |a + b| ^ 2 := by
      rw [sq_abs]
      calc (|a| + |b|) ^ 2 = a ^ 2 + 2 * |a * b| + b ^ 2 := by
            rw [← sq_abs a, ← sq_abs b, abs_mul]; ring
        _ = (a + b) ^ 2 := by rw [abs_of_nonneg hab]; ring
    nlinarith [add_nonneg (abs_nonneg a) (abs_nonneg b), abs_nonneg (a + b)]

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma weightedL1Objective_midpoint_defect (A : Matrix m n ℝ) (y : m → ℝ) (lam0 : ℝ)
    (w u v : n → ℝ) :
    (1 / 2 : ℝ) * (weightedL1Objective A y lam0 w u + weightedL1Objective A y lam0 w v) -
        weightedL1Objective A y lam0 w ((1 / 2 : ℝ) • (u + v)) =
      (1 / 4 : ℝ) * (∑ j, ((A *ᵥ u) j - (A *ᵥ v) j) ^ 2) +
        (lam0 / 2) * ∑ i, w i * (|u i| + |v i| - |u i + v i|) := by
  have hres : (1 / 2 : ℝ) * ((∑ j, (y j - (A *ᵥ u) j) ^ 2) + ∑ j, (y j - (A *ᵥ v) j) ^ 2) -
        ∑ j, (y j - (A *ᵥ ((1 / 2 : ℝ) • (u + v))) j) ^ 2 =
      (1 / 4 : ℝ) * ∑ j, ((A *ᵥ u) j - (A *ᵥ v) j) ^ 2 := by
    simp_rw [Matrix.mulVec_smul, Matrix.mulVec_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpen : (1 / 2 : ℝ) * (lam0 * (∑ i, w i * |u i|) + lam0 * ∑ i, w i * |v i|) -
        lam0 * ∑ i, w i * |((1 / 2 : ℝ) • (u + v)) i| =
      (lam0 / 2) * ∑ i, w i * (|u i| + |v i| - |u i + v i|) := by
    have habs_half : ∀ i : n, |((1 / 2 : ℝ) • (u + v)) i| = (1 / 2 : ℝ) * |u i + v i| := fun i ↦ by
      rw [Pi.smul_apply, Pi.add_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by norm_num)]
    simp_rw [habs_half, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [weightedL1Objective_def, weightedL1Objective_def, weightedL1Objective_def]
  linarith

/-- Minimizer fitted-value invariance and coordinatewise sign consistency: whenever $\lambda_0 > 0$
and $w_i > 0$ for all $i \in n$, any two global minimizers $u, v \in \mathbb{R}^n$ of $F_w$ satisfy
$A u = A v$ and $u_i v_i \ge 0$ for all $i \in n$. -/
theorem mulVec_eq_and_mul_nonneg_of_weightedL1Objective_minimizers
    {A : Matrix m n ℝ} {y : m → ℝ} {lam0 : ℝ} {w u v : n → ℝ}
    (hlam0 : 0 < lam0) (hw : ∀ i, 0 < w i)
    (hu : ∀ z, weightedL1Objective A y lam0 w u ≤ weightedL1Objective A y lam0 w z)
    (hv : ∀ z, weightedL1Objective A y lam0 w v ≤ weightedL1Objective A y lam0 w z) :
    A *ᵥ u = A *ᵥ v ∧ ∀ i, 0 ≤ u i * v i := by
  have hdef_le : (1 / 2 : ℝ) * (weightedL1Objective A y lam0 w u +
        weightedL1Objective A y lam0 w v) -
      weightedL1Objective A y lam0 w ((1 / 2 : ℝ) • (u + v)) ≤ 0 := by
    linarith [hu ((1 / 2 : ℝ) • (u + v)), hv ((1 / 2 : ℝ) • (u + v))]
  rw [weightedL1Objective_midpoint_defect] at hdef_le
  have hterm1_nn : 0 ≤ (1 / 4 : ℝ) * ∑ j, ((A *ᵥ u) j - (A *ᵥ v) j) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hpen_each_nn : ∀ i : n, 0 ≤ w i * (|u i| + |v i| - |u i + v i|) := fun i ↦
    mul_nonneg (hw i).le (sub_nonneg.mpr (abs_add_le (u i) (v i)))
  have hterm2_nn : 0 ≤ (lam0 / 2) * ∑ i, w i * (|u i| + |v i| - |u i + v i|) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hpen_each_nn i)
  have hsum1_zero : ∑ j, ((A *ᵥ u) j - (A *ᵥ v) j) ^ 2 = 0 := by linarith
  have hsum2_zero : ∑ i, w i * (|u i| + |v i| - |u i + v i|) = 0 :=
    (mul_eq_zero.mp (show (lam0 / 2) * ∑ i, w i * (|u i| + |v i| - |u i + v i|) = 0 by linarith))
      |>.resolve_left (by positivity)
  refine ⟨funext fun j ↦ ?_, fun i ↦ ?_⟩
  · exact sub_eq_zero.mp <| sq_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        sq_nonneg ((A *ᵥ u) k - (A *ᵥ v) k)).mp hsum1_zero j (Finset.mem_univ j)
  · have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hpen_each_nn k).mp
      hsum2_zero i (Finset.mem_univ i)
    exact (abs_add_abs_eq_abs_add_iff (u i) (v i)).mp <|
      sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (hw i).ne')

private lemma weightedL1Objective_sub_le_logSumPenalizedObjective_sub
    {A : Matrix m n ℝ} {y : m → ℝ} {lam0 c β : ℝ} {d : n → ℝ}
    (hlam0 : 0 < lam0) (hc : 0 < c) (hβ : 0 < β) (hd : ∀ i, 0 < d i) (u v : n → ℝ) :
    weightedL1Objective A y lam0 (reweightedL1Weight c β d u) u -
        weightedL1Objective A y lam0 (reweightedL1Weight c β d u) v ≤
      logSumPenalizedObjective A y lam0 c β d u - logSumPenalizedObjective A y lam0 c β d v := by
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    reweightedL1_coord_quadratic_majorization hlam0 hc hβ (hd i)
      (abs_nonneg (v i)) (abs_nonneg (u i))
  have hquad_nn : 0 ≤ (lam0 * c * β / 2) * ∑ i,
      (|v i| - |u i|) ^ 2 / max (β * |v i| + d i) (β * |u i| + d i) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← reweightedL1Weight_apply,
    mul_sub, Finset.sum_sub_distrib] at hsum
  rw [weightedL1Objective_def, weightedL1Objective_def,
    logSumPenalizedObjective_def, logSumPenalizedObjective_def]
  linarith

/-- Rank-free quadratic step-difference bound: for $\lambda_0, c, \beta > 0$ and $d_i > 0$, along
any iteratively reweighted $\ell_1$ sequence $(z^{(t)}, w^{(t)})_{t \in \mathbb{N}}$ there exists
$K \ge 0$ (without any rank assumption on $A$) such that
$\|z^{(t)} - z^{(t+1)}\|_2^2 \le K (L(z^{(t)}) - L(z^{(t+1)}))$ for every $t \in \mathbb{N}$. -/
theorem IsIterativelyReweightedL1.exists_norm_sub_sq_le_mul_sub
    {A : Matrix m n ℝ} {y : m → ℝ} {lam0 c β : ℝ} {d : n → ℝ} {zSeq wSeq : ℕ → n → ℝ}
    (hseq : IsIterativelyReweightedL1 A y lam0 c β d zSeq wSeq)
    (hlam0 : 0 < lam0) (hc : 0 < c) (hβ : 0 < β) (hd : ∀ i, 0 < d i) :
    ∃ K ≥ 0, ∀ t,
      ‖WithLp.toLp 2 (zSeq t - zSeq (t + 1))‖ ^ 2 ≤
        K * (logSumPenalizedObjective A y lam0 c β d (zSeq t) -
          logSumPenalizedObjective A y lam0 c β d (zSeq (t + 1))) := by
  obtain ⟨M, hM0, hM⟩ := hseq.exists_abs_le hlam0 hc hβ hd
  obtain ⟨wMin, hwMin_pos, hwMin⟩ := hseq.exists_pos_forall_le_wSeq hlam0 hc hβ hd
  let dMax : ℝ := 1 + ∑ j : n, d j
  have hdMax_pos : 0 < dMax :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ ↦ (hd j).le)
  let U : ℝ := β * M + dMax
  have hU_pos : 0 < U := add_pos_of_nonneg_of_pos (mul_nonneg hβ.le hM0) hdMax_pos
  let K1 : ℝ := 2 * U ^ 2 / (lam0 * c * β)
  let K2 : ℝ := 8 * M / (lam0 * wMin)
  have hK1_nn : 0 ≤ K1 := by positivity
  have hK2_nn : 0 ≤ K2 := div_nonneg (by positivity) (mul_pos hlam0 hwMin_pos).le
  refine ⟨K1 + K2, add_nonneg hK1_nn hK2_nn, fun t ↦ ?_⟩
  have hdesc := hseq.logSumPenalizedObjective_quadratic_descent hlam0 hc hβ hd t
  have hsum_abs_sq : ∑ i, (|zSeq t i| - |zSeq (t + 1) i|) ^ 2 ≤
      K1 * (logSumPenalizedObjective A y lam0 c β d (zSeq t) -
        logSumPenalizedObjective A y lam0 c β d (zSeq (t + 1))) := by
    have hsum_div : (∑ i, (|zSeq t i| - |zSeq (t + 1) i|) ^ 2) / U ^ 2 ≤
        ∑ i, (|zSeq (t + 1) i| - |zSeq t i|) ^ 2 /
          max (β * |zSeq (t + 1) i| + d i) (β * |zSeq t i| + d i) ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [show (|zSeq t i| - |zSeq (t + 1) i|) ^ 2 = (|zSeq (t + 1) i| - |zSeq t i|) ^ 2 by ring]
      have hmax_pos : 0 < max (β * |zSeq (t + 1) i| + d i) (β * |zSeq t i| + d i) :=
        lt_of_lt_of_le (add_pos_of_nonneg_of_pos (mul_nonneg hβ.le (abs_nonneg _)) (hd i))
          (le_max_right _ _)
      have hdi_le : d i ≤ dMax := by
        linarith [Finset.single_le_sum (fun j _ ↦ (hd j).le) (Finset.mem_univ i),
          show dMax = 1 + ∑ j : n, d j from rfl]
      have hmax_le : max (β * |zSeq (t + 1) i| + d i) (β * |zSeq t i| + d i) ≤ U :=
        max_le (add_le_add (mul_le_mul_of_nonneg_left (hM (t + 1) i) hβ.le) hdi_le)
          (add_le_add (mul_le_mul_of_nonneg_left (hM t i) hβ.le) hdi_le)
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hmax_pos)
        (pow_le_pow_left₀ hmax_pos.le hmax_le 2)
    have hmul_div := mul_le_mul_of_nonneg_left hsum_div (show 0 ≤ lam0 * c * β / 2 by positivity)
    have hmul_K1 := mul_le_mul_of_nonneg_left (by linarith :
      (lam0 * c * β / 2) * ((∑ i, (|zSeq t i| - |zSeq (t + 1) i|) ^ 2) / U ^ 2) ≤
        logSumPenalizedObjective A y lam0 c β d (zSeq t) -
          logSumPenalizedObjective A y lam0 c β d (zSeq (t + 1))) hK1_nn
    have hcancel : K1 * ((lam0 * c * β / 2) *
        ((∑ i, (|zSeq t i| - |zSeq (t + 1) i|) ^ 2) / U ^ 2)) =
        ∑ i, (|zSeq t i| - |zSeq (t + 1) i|) ^ 2 := by
      dsimp only [K1]; field_simp [hlam0.ne', hc.ne', hβ.ne', hU_pos.ne']
    linarith
  obtain ⟨hw_eq, hmin⟩ := hseq t
  have hmid_min := hmin ((1 / 2 : ℝ) • (zSeq t + zSeq (t + 1)))
  have hmid_id := weightedL1Objective_midpoint_defect A y lam0 (wSeq (t + 1))
    (zSeq t) (zSeq (t + 1))
  have hres_nn : 0 ≤ (1 / 4 : ℝ) * ∑ j, ((A *ᵥ zSeq t) j - (A *ᵥ zSeq (t + 1)) j) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hF_le := hw_eq ▸ weightedL1Objective_sub_le_logSumPenalizedObjective_sub (A := A) (y := y)
    hlam0 hc hβ hd (zSeq t) (zSeq (t + 1))
  have hw_defect : (lam0 / 2) * ∑ i, wSeq (t + 1) i *
        (|zSeq t i| + |zSeq (t + 1) i| - |zSeq t i + zSeq (t + 1) i|) ≤
      (1 / 2 : ℝ) * (logSumPenalizedObjective A y lam0 c β d (zSeq t) -
        logSumPenalizedObjective A y lam0 c β d (zSeq (t + 1))) := by linarith
  have hcross_sum : ∑ i, (|zSeq t i| + |zSeq (t + 1) i| + |zSeq t i + zSeq (t + 1) i|) *
        (|zSeq t i| + |zSeq (t + 1) i| - |zSeq t i + zSeq (t + 1) i|) ≤
      K2 * (logSumPenalizedObjective A y lam0 c β d (zSeq t) -
        logSumPenalizedObjective A y lam0 c β d (zSeq (t + 1))) := by
    have hsum_le : ∑ i, (|zSeq t i| + |zSeq (t + 1) i| + |zSeq t i + zSeq (t + 1) i|) *
          (|zSeq t i| + |zSeq (t + 1) i| - |zSeq t i + zSeq (t + 1) i|) ≤
        (4 * M / wMin) * ∑ i, wSeq (t + 1) i *
          (|zSeq t i| + |zSeq (t + 1) i| - |zSeq t i + zSeq (t + 1) i|) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hdiff_nn : 0 ≤ |zSeq t i| + |zSeq (t + 1) i| - |zSeq t i + zSeq (t + 1) i| :=
        sub_nonneg.mpr (abs_add_le _ _)
      have h4M : |zSeq t i| + |zSeq (t + 1) i| + |zSeq t i + zSeq (t + 1) i| ≤ 4 * M := by
        linarith [abs_add_le (zSeq t i) (zSeq (t + 1) i), hM t i, hM (t + 1) i]
      calc (|zSeq t i| + |zSeq (t + 1) i| + |zSeq t i + zSeq (t + 1) i|) *
              (|zSeq t i| + |zSeq (t + 1) i| - |zSeq t i + zSeq (t + 1) i|)
        _ ≤ (4 * M) * (|zSeq t i| + |zSeq (t + 1) i| - |zSeq t i + zSeq (t + 1) i|) :=
            mul_le_mul_of_nonneg_right h4M hdiff_nn
        _ ≤ (4 * M) * ((wSeq (t + 1) i / wMin) *
              (|zSeq t i| + |zSeq (t + 1) i| - |zSeq t i + zSeq (t + 1) i|)) :=
            mul_le_mul_of_nonneg_left
              (le_mul_of_one_le_left hdiff_nn ((one_le_div hwMin_pos).mpr (hwMin t i)))
              (by positivity)
        _ = (4 * M / wMin) * (wSeq (t + 1) i *
              (|zSeq t i| + |zSeq (t + 1) i| - |zSeq t i + zSeq (t + 1) i|)) := by ring
    have hmul_defect := mul_le_mul_of_nonneg_left hw_defect hK2_nn
    have hcancel : K2 * ((lam0 / 2) * ∑ i, wSeq (t + 1) i *
          (|zSeq t i| + |zSeq (t + 1) i| - |zSeq t i + zSeq (t + 1) i|)) =
        (4 * M / wMin) * ∑ i, wSeq (t + 1) i *
          (|zSeq t i| + |zSeq (t + 1) i| - |zSeq t i + zSeq (t + 1) i|) := by
      dsimp only [K2]; field_simp [hlam0.ne', hwMin_pos.ne']; ring
    have hLdiff_nn : 0 ≤ logSumPenalizedObjective A y lam0 c β d (zSeq t) -
        logSumPenalizedObjective A y lam0 c β d (zSeq (t + 1)) :=
      sub_nonneg.mpr (hseq.logSumPenalizedObjective_succ_le hlam0 hc hβ hd t)
    linarith [mul_nonneg hK2_nn hLdiff_nn]
  rw [PiLp.norm_sq_eq_of_L2]
  have hnorm_decomp : ∑ i, ‖(WithLp.toLp 2 (zSeq t - zSeq (t + 1))).ofLp i‖ ^ 2 =
      (∑ i, (|zSeq t i| - |zSeq (t + 1) i|) ^ 2) +
        ∑ i, (|zSeq t i| + |zSeq (t + 1) i| + |zSeq t i + zSeq (t + 1) i|) *
          (|zSeq t i| + |zSeq (t + 1) i| - |zSeq t i + zSeq (t + 1) i|) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs]
    exact sq_sub_eq_sq_abs_sub_add (zSeq t i) (zSeq (t + 1) i)
  rw [hnorm_decomp, add_mul]
  linarith

/-- Rank-free Euclidean step-difference asymptotic regularity
$\lim_{t \to \infty} \|z^{(t)} - z^{(t+1)}\|_2 = 0$ along any iteratively reweighted $\ell_1$
sequence for $\lambda_0, c, \beta > 0$ and $d > 0$. -/
theorem IsIterativelyReweightedL1.tendsto_norm_toLp_sub_atTop_zero
    {A : Matrix m n ℝ} {y : m → ℝ} {lam0 c β : ℝ} {d : n → ℝ} {zSeq wSeq : ℕ → n → ℝ}
    (hseq : IsIterativelyReweightedL1 A y lam0 c β d zSeq wSeq)
    (hlam0 : 0 < lam0) (hc : 0 < c) (hβ : 0 < β) (hd : ∀ i, 0 < d i) :
    Tendsto (fun t ↦ ‖WithLp.toLp 2 (zSeq t - zSeq (t + 1))‖) atTop (𝓝 0) := by
  obtain ⟨K, _, hK⟩ := hseq.exists_norm_sub_sq_le_mul_sub hlam0 hc hβ hd
  let L : ℕ → ℝ := fun t ↦ logSumPenalizedObjective A y lam0 c β d (zSeq t)
  have hbdd : BddBelow (range L) := ⟨(lam0 * c / β) * ∑ i, Real.log (d i), by
    rintro _ ⟨t, rfl⟩; dsimp only [L]; rw [logSumPenalizedObjective_def]
    have hlog_ge : ∑ i, Real.log (d i) ≤ ∑ i, Real.log (β * |zSeq t i| + d i) :=
      Finset.sum_le_sum fun i _ ↦
        Real.log_le_log (hd i) (le_add_of_nonneg_left (mul_nonneg hβ.le (abs_nonneg _)))
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (y j - (A *ᵥ zSeq t) j),
      mul_le_mul_of_nonneg_left hlog_ge (show 0 ≤ lam0 * c / β by positivity)]⟩
  have hL_conv : Tendsto L atTop (𝓝 (⨅ t, L t)) :=
    tendsto_atTop_ciInf (hseq.antitone_logSumPenalizedObjective hlam0 hc hβ hd) hbdd
  have hdiff_zero : Tendsto (fun t ↦ K * (L t - L (t + 1))) atTop (𝓝 0) := by
    have hL_succ : Tendsto (fun t ↦ L (t + 1)) atTop (𝓝 (⨅ t, L t)) :=
      hL_conv.comp (tendsto_add_atTop_nat 1)
    have h0 := (hL_conv.sub hL_succ).const_mul K; rwa [sub_self, mul_zero] at h0
  have hsq_zero : Tendsto (fun t ↦ ‖WithLp.toLp 2 (zSeq t - zSeq (t + 1))‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) hK hdiff_zero
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)

/-- Rank-free $\ell_1$ step-difference asymptotic regularity
$\lim_{t \to \infty} \sum_{i \in n} |z^{(t)}_i - z^{(t+1)}_i| = 0$ along any iteratively reweighted
$\ell_1$ sequence for $\lambda_0, c, \beta > 0$ and $d > 0$. -/
theorem IsIterativelyReweightedL1.tendsto_l1_sub_atTop_zero
    {A : Matrix m n ℝ} {y : m → ℝ} {lam0 c β : ℝ} {d : n → ℝ} {zSeq wSeq : ℕ → n → ℝ}
    (hseq : IsIterativelyReweightedL1 A y lam0 c β d zSeq wSeq)
    (hlam0 : 0 < lam0) (hc : 0 < c) (hβ : 0 < β) (hd : ∀ i, 0 < d i) :
    Tendsto (fun t ↦ ∑ i, |zSeq t i - zSeq (t + 1) i|) atTop (𝓝 0) := by
  have hub : Tendsto (fun t ↦ (Fintype.card n : ℝ) * ‖WithLp.toLp 2 (zSeq t - zSeq (t + 1))‖)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (hseq.tendsto_norm_toLp_sub_atTop_zero hlam0 hc hβ hd).const_mul (Fintype.card n : ℝ)
  refine squeeze_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (fun t ↦ ?_) hub
  have hcoord : ∀ i : n, |zSeq t i - zSeq (t + 1) i| ≤ ‖WithLp.toLp 2 (zSeq t - zSeq (t + 1))‖ := by
    intro i; rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_; rw [PiLp.norm_sq_eq_of_L2]
    have hsingle := Finset.single_le_sum
      (f := fun k : n ↦ ‖(WithLp.toLp 2 (zSeq t - zSeq (t + 1))).ofLp k‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using hsingle
  calc ∑ i, |zSeq t i - zSeq (t + 1) i|
    _ ≤ ∑ _i : n, ‖WithLp.toLp 2 (zSeq t - zSeq (t + 1))‖ := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (Fintype.card n : ℝ) * ‖WithLp.toLp 2 (zSeq t - zSeq (t + 1))‖ := by simp

end SignConsistencyAndAsymptoticRegularity

end ProbabilityTheory
