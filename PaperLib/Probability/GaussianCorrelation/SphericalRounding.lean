module

public import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Real.Sign

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Spherical Gaussian Rounding and Hypergeometric Correlation Identity

Let $Z \in \mathbb{R}^{r \times n}$ have i.i.d. standard Gaussian entries
(`MeasureTheory.stdGaussianMatrixMeasure r n`), and let
$\mathrm{gaussianSphereProj}(Z, u) = \|Z u\|_2^{-1} Z u \in \mathbb{R}^r$ be the radial
projection onto $S^{r - 1}$ (equal to $0$ when $Z u = 0$). For unit vectors $u, v \in S^{n - 1}$
with $t = \langle u, v \rangle$, Briët, de Oliveira Filho, and Vallentin (*Theory of Computing*
10(4):77–105, 2014) proved
$$
  \mathbb{E}\bigl[\langle \mathrm{gaussianSphereProj}(Z, u),
    \mathrm{gaussianSphereProj}(Z, v) \rangle\bigr]
  = \gamma_r \, t \, {}_2F_1\!\left(\tfrac{1}{2}, \tfrac{1}{2}; \tfrac{r}{2} + 1; t^2\right),
  \qquad
  \gamma_r = \frac{2}{r}\left(\frac{\Gamma((r + 1) / 2)}{\Gamma(r / 2)}\right)^2,
$$
generalizing Grothendieck's arcsine identity at $r = 1$. Every result is proved under standard
Lean axioms.

## Main declarations

* `ProbabilityTheory.sphericalRoundingCoeff`, `ProbabilityTheory.sphericalRoundingFunc`:
  hypergeometric coefficients, odd correlation series, summability, boundary divergence, linear
  comparison bounds, and `sphericalRoundingFunc_one_eq_arcsin`.
* `ProbabilityTheory.sphericalRoundingGammaFactor`: rank-$r$ Gamma prefactor, closed forms at
  $r = 1, 2, 3$, strict ordering (`sphericalRoundingGammaFactor_one_lt_two`,
  `sphericalRoundingGammaFactor_two_lt_three`, `sphericalRoundingGammaFactor_three_lt_one`,
  `sphericalRoundingGammaFactor_one_lt_three`), and `arcsin_le_self_of_nonpos`.
* `ProbabilityTheory.gaussianSphereProj`, `ProbabilityTheory.integral_inner_gaussianSphereProj_eq`:
  radial Gaussian projection, almost-sure unit norm, Briët–de Oliveira Filho–Vallentin identity,
  Grothendieck's arcsine identity (`integral_inner_gaussianSphereProj_one_eq_arcsin`,
  `integral_sign_mul_sign_stdGaussianMatrixMeasure_one_eq_arcsin`), and $r = 1, 2, 3$ bounds.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped ENNReal NNReal Nat InnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Taylor Coefficients and Hypergeometric Correlation Function -/

section Series

/-- The $k$-th odd-power coefficient in the spherical Gaussian rounding correlation series at rank
parameter `r`. -/
def sphericalRoundingCoeff (r : ℝ) (k : ℕ) : ℝ :=
  (∏ i ∈ Finset.range k, (2 * (i : ℝ) + 1)) ^ 2 /
    ((∏ i ∈ Finset.range k, (2 * ((i : ℝ) + 1))) *
      (∏ i ∈ Finset.range k, (r + 2 * ((i : ℝ) + 1))))

theorem sphericalRoundingCoeff_def (r : ℝ) (k : ℕ) :
    sphericalRoundingCoeff r k =
      (∏ i ∈ Finset.range k, (2 * (i : ℝ) + 1)) ^ 2 /
        ((∏ i ∈ Finset.range k, (2 * ((i : ℝ) + 1))) *
          (∏ i ∈ Finset.range k, (r + 2 * ((i : ℝ) + 1)))) := by
  unfold sphericalRoundingCoeff; rfl

@[simp, grind =]
theorem sphericalRoundingCoeff_zero (r : ℝ) : sphericalRoundingCoeff r 0 = 1 := by
  simp [sphericalRoundingCoeff]

@[simp, grind =]
theorem sphericalRoundingCoeff_one (r : ℝ) : sphericalRoundingCoeff r 1 = 1 / (2 * (r + 2)) := by
  simp [sphericalRoundingCoeff]

/-- Multiplicative step recurrence for `sphericalRoundingCoeff`. -/
theorem sphericalRoundingCoeff_succ (r : ℝ) (k : ℕ) :
    sphericalRoundingCoeff r (k + 1) =
      sphericalRoundingCoeff r k *
        ((2 * (k : ℝ) + 1) ^ 2 / ((2 * ((k : ℝ) + 1)) * (r + 2 * ((k : ℝ) + 1)))) := by
  simp only [sphericalRoundingCoeff, Finset.prod_range_succ, mul_pow, div_mul_div_comm]
  congr 1; ring

/-- `sphericalRoundingCoeff r k` equals the ordinary hypergeometric coefficient
`ordinaryHypergeometricCoefficient (1 / 2) (1 / 2) (r / 2 + 1) k`. -/
theorem sphericalRoundingCoeff_eq_ordinaryHypergeometricCoefficient (r : ℝ) (k : ℕ) :
    sphericalRoundingCoeff r k =
      ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (1 / 2) (r / 2 + 1) k := by
  induction k with
  | zero => simp [ordinaryHypergeometricCoefficient]
  | succ k ih =>
    rw [sphericalRoundingCoeff_succ, ih]
    simp only [ordinaryHypergeometricCoefficient, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast]
    rcases eq_or_ne (r + 2 * ((k : ℝ) + 1)) 0 with h0 | h0
    · rw [h0, show r / 2 + 1 + (k : ℝ) = 0 by linarith]; simp
    · have hc0 : r / 2 + 1 + (k : ℝ) ≠ 0 := fun h ↦ h0 (by linarith)
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      rcases eq_or_ne ((ascPochhammer ℝ k).eval (r / 2 + 1)) 0 with hp | hp
      · rw [hp]; simp
      · rw [show r + 2 * ((k : ℝ) + 1) = 2 * (r / 2 + 1 + (k : ℝ)) by ring]
        field_simp [hc0, hk1, hfac, hp]; ring

/-- Every coefficient `sphericalRoundingCoeff r k` is strictly positive when `0 < r + 2`. -/
theorem sphericalRoundingCoeff_pos_of_add_two_pos {r : ℝ} (hr : 0 < r + 2) (k : ℕ) :
    0 < sphericalRoundingCoeff r k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sphericalRoundingCoeff_succ]
    have : 0 < r + 2 * ((k : ℝ) + 1) := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    positivity

/-- Every coefficient `sphericalRoundingCoeff r k` is nonnegative for `0 ≤ r`. -/
theorem sphericalRoundingCoeff_nonneg {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    0 ≤ sphericalRoundingCoeff r k :=
  (sphericalRoundingCoeff_pos_of_add_two_pos (by linarith) k).le

/-- For `0 ≤ r`, `sphericalRoundingCoeff r` is antitone in `k`. -/
theorem sphericalRoundingCoeff_succ_le {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    sphericalRoundingCoeff r (k + 1) ≤ sphericalRoundingCoeff r k := by
  rw [sphericalRoundingCoeff_succ]
  have hrk : 0 < r + 2 * ((k : ℝ) + 1) := by positivity
  have hle : (2 * (k : ℝ) + 1) ^ 2 / ((2 * ((k : ℝ) + 1)) * (r + 2 * ((k : ℝ) + 1))) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  nlinarith [sphericalRoundingCoeff_nonneg hr k]

/-- For `0 ≤ r`, every coefficient `sphericalRoundingCoeff r k` is at most `1`. -/
theorem sphericalRoundingCoeff_le_one {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    sphericalRoundingCoeff r k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih => exact (sphericalRoundingCoeff_succ_le hr k).trans ih

/-- For `0 < r`, the coefficient sequence `sphericalRoundingCoeff r` is summable. -/
theorem summable_sphericalRoundingCoeff {r : ℝ} (hr : 0 < r) :
    Summable (sphericalRoundingCoeff r) := by
  refine (Real.summable_ordinaryHypergeometricCoefficient (fun _ : ℕ ↦ by positivity)
    (by linarith : 0 < (r / 2 + 1) - (1 / 2 : ℝ) - (1 / 2 : ℝ))).congr fun k ↦ ?_
  rw [← sphericalRoundingCoeff_eq_ordinaryHypergeometricCoefficient,
    abs_of_nonneg (sphericalRoundingCoeff_nonneg hr.le k)]

/-- For `0 < r` and `|t| ≤ 1`, `sphericalRoundingCoeff r k * t ^ (2 * k + 1)` is summable. -/
theorem summable_sphericalRoundingCoeff_mul_odd_pow {r t : ℝ} (hr : 0 < r) (ht : |t| ≤ 1) :
    Summable (fun k : ℕ ↦ sphericalRoundingCoeff r k * t ^ (2 * k + 1)) := by
  refine Summable.of_norm_bounded (summable_sphericalRoundingCoeff hr) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sphericalRoundingCoeff_nonneg hr.le k), abs_pow]
  exact mul_le_of_le_one_right (sphericalRoundingCoeff_nonneg hr.le k)
    (pow_le_one₀ (abs_nonneg t) ht)

private lemma summable_sphericalRoundingCoeff_mul_pow_of_lt_one {r x : ℝ} (hr : 0 ≤ r)
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun k : ℕ ↦ sphericalRoundingCoeff r k * x ^ k) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one hx0 hx1) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sphericalRoundingCoeff_nonneg hr k),
    abs_of_nonneg (pow_nonneg hx0 k)]
  exact mul_le_of_le_one_left (pow_nonneg hx0 k) (sphericalRoundingCoeff_le_one hr k)

/-- For `0 ≤ r` and `|t| < 1`, `sphericalRoundingCoeff r k * t ^ (2 * k + 1)` is summable. -/
theorem summable_sphericalRoundingCoeff_mul_odd_pow_of_abs_lt_one {r t : ℝ} (hr : 0 ≤ r)
    (ht : |t| < 1) :
    Summable (fun k : ℕ ↦ sphericalRoundingCoeff r k * t ^ (2 * k + 1)) :=
  ((summable_sphericalRoundingCoeff_mul_pow_of_lt_one hr (sq_nonneg t)
    (by nlinarith [abs_lt.mp ht])).mul_left t).congr fun k ↦ by ring

/-- Harmonic lower bound `1 / (4 * k) ≤ sphericalRoundingCoeff 0 k` for all `1 ≤ k`. -/
theorem quarter_div_le_sphericalRoundingCoeff_zero {k : ℕ} (hk : 1 ≤ k) :
    1 / (4 * (k : ℝ)) ≤ sphericalRoundingCoeff 0 k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simp only [zero_add, Nat.cast_one, mul_one, sphericalRoundingCoeff_one]; norm_num
  | succ m ih =>
    have ih' := ih (Nat.le_add_left 1 m); rw [sphericalRoundingCoeff_succ]
    have hstep : 1 / (4 * ((m + 1 + 1 : ℕ) : ℝ)) ≤ (1 / (4 * ((m + 1 : ℕ) : ℝ))) *
        ((2 * ((m + 1 : ℕ) : ℝ) + 1) ^ 2 /
          ((2 * (((m + 1 : ℕ) : ℝ) + 1)) * (0 + 2 * (((m + 1 : ℕ) : ℝ) + 1)))) := by
      push_cast; rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    exact hstep.trans (by gcongr)

/-- At the critical parameter `r = 0`, `sphericalRoundingCoeff 0` is not summable. -/
theorem not_summable_sphericalRoundingCoeff_zero : ¬ Summable (sphericalRoundingCoeff 0) := by
  intro hsum
  have hlow : Summable (fun k : ℕ ↦ 1 / (4 * ((k + 1 : ℕ) : ℝ))) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ quarter_div_le_sphericalRoundingCoeff_zero (Nat.le_add_left 1 k))
      ((summable_nat_add_iff 1).mpr hsum)
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp
    ((hlow.mul_left 4).congr fun _ ↦ by field_simp))

/-- At `r = 0` and `t = -1`, `sphericalRoundingCoeff 0 k * (-1) ^ (2 * k + 1)` diverges. -/
theorem not_summable_sphericalRoundingCoeff_zero_mul_odd_pow_neg_one :
    ¬ Summable (fun k : ℕ ↦ sphericalRoundingCoeff 0 k * (-1 : ℝ) ^ (2 * k + 1)) := fun hsum ↦
  not_summable_sphericalRoundingCoeff_zero
    (hsum.neg.congr fun k ↦ by rw [Odd.neg_one_pow ⟨k, rfl⟩]; ring)

/-- Outside `[-1, 1]` (`1 < |t|`), the odd-power series diverges whenever `0 < r + 2`. -/
theorem not_summable_sphericalRoundingCoeff_mul_odd_pow_of_one_lt_abs {r t : ℝ}
    (hr : 0 < r + 2) (ht : 1 < |t|) :
    ¬ Summable (fun k : ℕ ↦ sphericalRoundingCoeff r k * t ^ (2 * k + 1)) := by
  intro hsum
  let c : ℝ := |t| ^ 2 - 1
  have hc : 0 < c := by dsimp [c]; nlinarith
  obtain ⟨K, hK⟩ := exists_nat_gt ((4 * r + 12) / (4 * c) + 1)
  let a : ℕ → ℝ := fun k ↦ sphericalRoundingCoeff r k * |t| ^ (2 * k + 1)
  have ha_pos : ∀ k : ℕ, 0 < a k := fun k ↦
    mul_pos (sphericalRoundingCoeff_pos_of_add_two_pos hr k) (pow_pos (by linarith) _)
  have ha_mono : ∀ m : ℕ, a K ≤ a (K + m) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      refine ih.trans ?_; set k := K + m
      have hk_gt : (4 * r + 12) / (4 * c) + 1 < (k : ℝ) :=
        hK.trans_le (by exact_mod_cast Nat.le_add_right K m)
      have hrk : 0 < r + 2 * ((k : ℝ) + 1) := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hk1 : 1 ≤ (k : ℝ) := by
        linarith [div_pos (by linarith : 0 < 4 * r + 12) (by positivity : 0 < 4 * c)]
      have hmul : 4 * r + 12 < 4 * c * (k : ℝ) := by
        linarith [(div_lt_iff₀ (by positivity : 0 < 4 * c)).mp
          (by linarith : (4 * r + 12) / (4 * c) < (k : ℝ))]
      have hrat : 1 ≤ ((2 * (k : ℝ) + 1) ^ 2 /
          ((2 * ((k : ℝ) + 1)) * (r + 2 * ((k : ℝ) + 1)))) * |t| ^ 2 := by
        rw [div_mul_eq_mul_div, one_le_div (by positivity), show |t| ^ 2 = c + 1 by dsimp [c]; ring]
        nlinarith [mul_pos (by linarith : (0 : ℝ) < k) (by linarith : 0 < 4 * c * k - (4 * r + 12)),
          mul_nonneg hr.le (by linarith : (0 : ℝ) ≤ k - 1)]
      rw [show K + (m + 1) = k + 1 by omega, show a (k + 1) = a k * (((2 * (k : ℝ) + 1) ^ 2 /
          ((2 * ((k : ℝ) + 1)) * (r + 2 * ((k : ℝ) + 1)))) * |t| ^ 2) by
        dsimp [a]; rw [sphericalRoundingCoeff_succ]; ring]
      nlinarith [ha_pos k]
  have ha_tendsto : Tendsto (fun m : ℕ ↦ a (K + m)) atTop (𝓝 0) :=
    (show Tendsto a atTop (𝓝 0) by
      convert hsum.norm.tendsto_atTop_zero using 1; ext k
      simp [a, abs_of_pos (sphericalRoundingCoeff_pos_of_add_two_pos hr k)]).comp
      ((tendsto_add_atTop_nat K).congr fun m ↦ Nat.add_comm m K)
  linarith [ha_pos K, ge_of_tendsto ha_tendsto (Filter.Eventually.of_forall ha_mono)]

/-- The odd hypergeometric correlation function
$\sum_{k = 0}^\infty \mathrm{sphericalRoundingCoeff}(r, k) \, t^{2k + 1}$ governing spherical
Gaussian rounding at rank parameter `r`. -/
def sphericalRoundingFunc (r t : ℝ) : ℝ := ∑' k : ℕ, sphericalRoundingCoeff r k * t ^ (2 * k + 1)

theorem sphericalRoundingFunc_def (r t : ℝ) :
    sphericalRoundingFunc r t = ∑' k : ℕ, sphericalRoundingCoeff r k * t ^ (2 * k + 1) := by
  unfold sphericalRoundingFunc; rfl

@[simp, grind =]
theorem sphericalRoundingFunc_zero (r : ℝ) : sphericalRoundingFunc r 0 = 0 := by
  simp [sphericalRoundingFunc]

/-- `sphericalRoundingFunc r` is an odd function of `t`. -/
theorem sphericalRoundingFunc_neg (r t : ℝ) :
    sphericalRoundingFunc r (-t) = -sphericalRoundingFunc r t := by
  simp only [sphericalRoundingFunc]
  simp_rw [show ∀ k : ℕ, sphericalRoundingCoeff r k * (-t) ^ (2 * k + 1) =
    -(sphericalRoundingCoeff r k * t ^ (2 * k + 1)) from fun k ↦ by
      rw [Odd.neg_pow ⟨k, rfl⟩]; ring, tsum_neg]

private lemma ordinaryHypergeometric_half_sq_eq_tsum (r t : ℝ) :
    ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) (r / 2 + 1) (t ^ 2) =
      ∑' k : ℕ, sphericalRoundingCoeff r k * (t ^ 2) ^ k := by
  rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq]
  exact tsum_congr fun k ↦ by
    rw [sphericalRoundingCoeff_eq_ordinaryHypergeometricCoefficient, smul_eq_mul]

/-- Hypergeometric representation
`sphericalRoundingFunc r t = t * ordinaryHypergeometric (1 / 2) (1 / 2) (r / 2 + 1) (t ^ 2)`. -/
theorem sphericalRoundingFunc_eq_mul_ordinaryHypergeometric (r t : ℝ) :
    sphericalRoundingFunc r t =
      t * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) (r / 2 + 1) (t ^ 2) := by
  rw [sphericalRoundingFunc, ordinaryHypergeometric_half_sq_eq_tsum, ← tsum_mul_left]
  exact tsum_congr fun _ ↦ by ring

/-- Lower bound `1 ≤ ₂F₁(1/2, 1/2; r/2 + 1; t^2)` for `0 < r` and `|t| ≤ 1`. -/
theorem one_le_ordinaryHypergeometric_half_sq {r t : ℝ} (hr : 0 < r) (ht : |t| ≤ 1) :
    1 ≤ ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) (r / 2 + 1) (t ^ 2) := by
  rw [ordinaryHypergeometric_half_sq_eq_tsum]
  have hsum : Summable (fun k : ℕ ↦ sphericalRoundingCoeff r k * (t ^ 2) ^ k) := by
    refine Summable.of_norm_bounded (summable_sphericalRoundingCoeff hr) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sphericalRoundingCoeff_nonneg hr.le k),
      abs_of_nonneg (pow_nonneg (sq_nonneg t) k)]
    exact mul_le_of_le_one_right (sphericalRoundingCoeff_nonneg hr.le k)
      (pow_le_one₀ (sq_nonneg t) (by nlinarith [abs_le.mp ht]))
  rw [show (1 : ℝ) = sphericalRoundingCoeff r 0 * (t ^ 2) ^ 0 by simp]
  exact hsum.le_tsum 0 fun k _ ↦
    mul_nonneg (sphericalRoundingCoeff_nonneg hr.le k) (pow_nonneg (sq_nonneg t) k)

/-- Lower bound `1 ≤ ₂F₁(1/2, 1/2; r/2 + 1; t^2)` for `0 ≤ r` and `|t| < 1`. -/
theorem one_le_ordinaryHypergeometric_half_sq_of_abs_lt_one {r t : ℝ} (hr : 0 ≤ r)
    (ht : |t| < 1) :
    1 ≤ ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) (r / 2 + 1) (t ^ 2) := by
  rw [ordinaryHypergeometric_half_sq_eq_tsum,
    show (1 : ℝ) = sphericalRoundingCoeff r 0 * (t ^ 2) ^ 0 by simp]
  exact (summable_sphericalRoundingCoeff_mul_pow_of_lt_one hr (sq_nonneg t)
    (by nlinarith [abs_lt.mp ht])).le_tsum 0 fun k _ ↦
      mul_nonneg (sphericalRoundingCoeff_nonneg hr k) (pow_nonneg (sq_nonneg t) k)

/-- On `[-1, 0]` with `0 < r`, `sphericalRoundingFunc r t ≤ t`. -/
theorem sphericalRoundingFunc_le_self {r t : ℝ} (hr : 0 < r) (ht_low : -1 ≤ t)
    (ht_high : t ≤ 0) : sphericalRoundingFunc r t ≤ t := by
  rw [sphericalRoundingFunc_eq_mul_ordinaryHypergeometric]
  nlinarith [one_le_ordinaryHypergeometric_half_sq hr
    (abs_le.mpr ⟨ht_low, ht_high.trans (by norm_num)⟩)]

/-- On `(-1, 0]` with `0 ≤ r`, `sphericalRoundingFunc r t ≤ t`. -/
theorem sphericalRoundingFunc_le_self_of_gt_neg_one {r t : ℝ} (hr : 0 ≤ r) (ht_low : -1 < t)
    (ht_high : t ≤ 0) : sphericalRoundingFunc r t ≤ t := by
  rw [sphericalRoundingFunc_eq_mul_ordinaryHypergeometric]
  nlinarith [one_le_ordinaryHypergeometric_half_sq_of_abs_lt_one hr
    (abs_lt.mpr ⟨ht_low, ht_high.trans_lt (by norm_num)⟩)]

/-- On `[0, 1]` with `0 < r`, `t ≤ sphericalRoundingFunc r t`. -/
theorem self_le_sphericalRoundingFunc {r t : ℝ} (hr : 0 < r) (ht_low : 0 ≤ t)
    (ht_high : t ≤ 1) : t ≤ sphericalRoundingFunc r t := by
  rw [sphericalRoundingFunc_eq_mul_ordinaryHypergeometric]
  nlinarith [one_le_ordinaryHypergeometric_half_sq hr (abs_le.mpr ⟨by linarith, ht_high⟩)]

private lemma multichoose_zero_real (p : ℝ) : Ring.multichoose p 0 = 1 :=
  Ring.multichoose_zero_right p

private lemma multichoose_succ_real (p : ℝ) (k : ℕ) :
    Ring.multichoose p (k + 1) = Ring.multichoose p k * ((p + (k : ℝ)) / ((k : ℝ) + 1)) := by
  have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer p k
  have h2 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer p (k + 1)
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h1 h2
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast, mul_assoc, ← h1] at h2
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp [hk1]
  exact mul_left_cancel₀ hfac (by linear_combination h2)

private lemma sphericalRoundingCoeff_one_mul_odd_eq_multichoose (k : ℕ) :
    sphericalRoundingCoeff 1 k * (2 * (k : ℝ) + 1) = Ring.multichoose (1 / 2 : ℝ) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sphericalRoundingCoeff_succ, multichoose_succ_real, ← ih]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk3 : (1 : ℝ) + 2 * ((k : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hk1, hk3]; ring

private lemma multichoose_nonneg_of_pos {p : ℝ} (hp : 0 < p) (k : ℕ) :
    0 ≤ Ring.multichoose p k := by
  induction k with
  | zero => rw [multichoose_zero_real]; norm_num
  | succ k ih => rw [multichoose_succ_real]; exact mul_nonneg ih (by positivity)

private lemma gamma_three_halves : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
  have h := Real.Gamma_add_one (s := (1 / 2 : ℝ)) (by norm_num)
  rwa [show (1 / 2 : ℝ) + 1 = 3 / 2 by ring, Real.Gamma_one_half_eq] at h

private lemma hasDerivAt_sphericalRoundingFunc_one {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (sphericalRoundingFunc 1) ((Real.sqrt (1 - x ^ 2))⁻¹) x := by
  let R : ℝ := (|x| + 1) / 2
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hR_lt : R < 1 := by dsimp [R]; linarith
  have hxR : x ∈ Set.Ioo (-R) R := by rw [Set.mem_Ioo, ← abs_lt]; dsimp [R]; linarith
  have h0R : (0 : ℝ) ∈ Set.Ioo (-R) R := ⟨by linarith, hR_pos⟩
  have hR2 : |R ^ 2| < 1 := by rw [abs_of_nonneg (sq_nonneg R)]; nlinarith
  have hu : Summable (fun k : ℕ ↦ Ring.multichoose (1 / 2 : ℝ) k * (R ^ 2) ^ k) :=
    (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := (1 / 2 : ℝ)) hR2).summable
  have hg : ∀ (k : ℕ) (y : ℝ), y ∈ Set.Ioo (-R) R →
      HasDerivAt (fun z : ℝ ↦ sphericalRoundingCoeff 1 k * z ^ (2 * k + 1))
        (Ring.multichoose (1 / 2 : ℝ) k * (y ^ 2) ^ k) y := fun k y _ ↦ by
    refine ((hasDerivAt_pow (2 * k + 1) y).const_mul (sphericalRoundingCoeff 1 k)).congr_deriv ?_
    rw [← sphericalRoundingCoeff_one_mul_odd_eq_multichoose k]; push_cast; ring
  have hg' : ∀ (k : ℕ) (y : ℝ), y ∈ Set.Ioo (-R) R →
      ‖Ring.multichoose (1 / 2 : ℝ) k * (y ^ 2) ^ k‖ ≤
        Ring.multichoose (1 / 2 : ℝ) k * (R ^ 2) ^ k := fun k y hy ↦ by
    have hmc := multichoose_nonneg_of_pos (by norm_num : (0 : ℝ) < 1 / 2) k
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hmc, abs_of_nonneg (pow_nonneg (sq_nonneg y) k)]
    have hy_abs : |y| < R := abs_lt.mpr hy
    have hyR : y ^ 2 ≤ R ^ 2 := by
      simpa [sq_abs] using (by nlinarith [abs_nonneg y] : |y| ^ 2 ≤ R ^ 2)
    gcongr
  have htsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg' h0R
    (summable_sphericalRoundingCoeff_mul_odd_pow_of_abs_lt_one (r := 1) (t := 0)
      (by norm_num) (by simp)) hxR
  have hx2 : |x ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg x)]
    simpa [sq_abs] using (by nlinarith [abs_nonneg x] : |x| ^ 2 < 1)
  have hval : (∑' k : ℕ, Ring.multichoose (1 / 2 : ℝ) k * (x ^ 2) ^ k) =
      (Real.sqrt (1 - x ^ 2))⁻¹ := by
    rw [(TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := (1 / 2 : ℝ)) hx2).tsum_eq,
      Real.sqrt_eq_rpow, one_div]
  rwa [hval] at htsum

/-- At rank parameter `r = 1`, `sphericalRoundingFunc 1 t = Real.arcsin t` for all `|t| ≤ 1`. -/
theorem sphericalRoundingFunc_one_eq_arcsin {t : ℝ} (ht : |t| ≤ 1) :
    sphericalRoundingFunc 1 t = Real.arcsin t := by
  rcases lt_or_eq_of_le ht with ht_lt | ht_eq
  · have hderiv : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
        HasDerivAt (fun y ↦ sphericalRoundingFunc 1 y - Real.arcsin y) 0 x := fun x hx ↦ by
      convert (hasDerivAt_sphericalRoundingFunc_one (abs_lt.mpr hx)).sub
        (Real.hasDerivAt_arcsin hx.1.ne' hx.2.ne) using 1; ring
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hderiv x hx).deriv) (abs_lt.mp ht_lt) (by simp : (0 : ℝ) ∈ Set.Ioo (-1) 1)
    simp only [sphericalRoundingFunc_zero, Real.arcsin_zero, sub_zero] at hconst
    exact sub_eq_zero.mp hconst
  · have hone : sphericalRoundingFunc 1 1 = Real.pi / 2 := by
      rw [sphericalRoundingFunc_eq_mul_ordinaryHypergeometric, one_mul,
        ordinaryHypergeometric_half_sq_eq_tsum]
      simp_rw [one_pow, mul_one, sphericalRoundingCoeff_eq_ordinaryHypergeometricCoefficient,
        show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]
      rw [Real.tsum_ordinaryHypergeometricCoefficient (fun n ↦ by positivity) (by norm_num),
        show (3 / 2 : ℝ) - 1 / 2 - 1 / 2 = 1 / 2 by ring, show (3 / 2 : ℝ) - 1 / 2 = 1 by ring,
        Real.Gamma_one, gamma_three_halves, Real.Gamma_one_half_eq]
      linarith [Real.mul_self_sqrt Real.pi_pos.le]
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp ht_eq with rfl | rfl
    · rw [hone, Real.arcsin_one]
    · rw [sphericalRoundingFunc_neg, hone, Real.arcsin_neg, Real.arcsin_one]

end Series

/-! ### 2. Rank-$r$ Gamma Prefactor -/

section GammaFactor

/-- The rank-$r$ Gamma prefactor $(2 / r) (\Gamma((r + 1) / 2) / \Gamma(r / 2))^2$. -/
def sphericalRoundingGammaFactor (r : ℕ) : ℝ :=
  (2 / (r : ℝ)) * (Real.Gamma (((r : ℝ) + 1) / 2) / Real.Gamma ((r : ℝ) / 2)) ^ 2

theorem sphericalRoundingGammaFactor_def (r : ℕ) :
    sphericalRoundingGammaFactor r =
      (2 / (r : ℝ)) * (Real.Gamma (((r : ℝ) + 1) / 2) / Real.Gamma ((r : ℝ) / 2)) ^ 2 := by
  unfold sphericalRoundingGammaFactor; rfl

@[simp, grind =]
theorem sphericalRoundingGammaFactor_zero : sphericalRoundingGammaFactor 0 = 0 := by
  simp [sphericalRoundingGammaFactor]

/-- For every positive rank `1 ≤ r`, `0 < sphericalRoundingGammaFactor r`. -/
theorem sphericalRoundingGammaFactor_pos {r : ℕ} (hr : 1 ≤ r) :
    0 < sphericalRoundingGammaFactor r := by
  rw [sphericalRoundingGammaFactor]
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have := Real.Gamma_pos_of_pos (by positivity : 0 < ((r : ℝ) + 1) / 2)
  have := Real.Gamma_pos_of_pos (by positivity : 0 < (r : ℝ) / 2); positivity

@[simp, grind =]
theorem sphericalRoundingGammaFactor_one : sphericalRoundingGammaFactor 1 = 2 / Real.pi := by
  rw [sphericalRoundingGammaFactor]; norm_num [Real.Gamma_one, Real.Gamma_one_half_eq]
  rw [Real.sq_sqrt Real.pi_pos.le, div_eq_mul_inv]

@[simp, grind =]
theorem sphericalRoundingGammaFactor_two : sphericalRoundingGammaFactor 2 = Real.pi / 4 := by
  rw [sphericalRoundingGammaFactor]; norm_num [Real.Gamma_one]
  rw [gamma_three_halves, mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring

@[simp, grind =]
theorem sphericalRoundingGammaFactor_three :
    sphericalRoundingGammaFactor 3 = 8 / (3 * Real.pi) := by
  rw [sphericalRoundingGammaFactor]; norm_num [Real.Gamma_two]
  rw [gamma_three_halves, mul_pow, Real.sq_sqrt Real.pi_pos.le]; field_simp [Real.pi_ne_zero]; ring

/-- Strict inequality `2 / π < π / 4` between the rank-1 and rank-2 Gamma prefactors. -/
theorem sphericalRoundingGammaFactor_one_lt_two : 2 / Real.pi < Real.pi / 4 := by
  rw [div_lt_div_iff₀ Real.pi_pos (by norm_num)]; nlinarith [Real.pi_gt_three]

/-- Strict inequality `π / 4 < 8 / (3 * π)` between the rank-2 and rank-3 Gamma prefactors. -/
theorem sphericalRoundingGammaFactor_two_lt_three : Real.pi / 4 < 8 / (3 * Real.pi) := by
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith [Real.pi_pos, Real.pi_lt_d2]

/-- Strict upper bound `8 / (3 * π) < 1` on the rank-3 Gamma prefactor. -/
theorem sphericalRoundingGammaFactor_three_lt_one : 8 / (3 * Real.pi) < 1 := by
  rw [div_lt_one (by positivity)]; linarith [Real.pi_gt_three]

/-- Strict inequality `2 / π < 8 / (3 * π)` between the rank-1 and rank-3 Gamma prefactors. -/
theorem sphericalRoundingGammaFactor_one_lt_three : 2 / Real.pi < 8 / (3 * Real.pi) :=
  sphericalRoundingGammaFactor_one_lt_two.trans sphericalRoundingGammaFactor_two_lt_three

/-- On `[-1, 0]`, `Real.arcsin x ≤ x`. -/
theorem arcsin_le_self_of_nonpos {x : ℝ} (hx_low : -1 ≤ x) (hx_high : x ≤ 0) :
    Real.arcsin x ≤ x := by
  rw [← sphericalRoundingFunc_one_eq_arcsin (abs_le.mpr ⟨hx_low, hx_high.trans (by norm_num)⟩)]
  exact sphericalRoundingFunc_le_self (by norm_num) hx_low hx_high

end GammaFactor

/-! ### 3. Spherical Gaussian Projection and Correlation Identity -/

section SphericalRounding

/-- Radial projection of the linear image `Z.toEuclideanLin u` onto the unit sphere in
`EuclideanSpace ℝ (Fin r)`, equal to `0` when `Z.toEuclideanLin u = 0`. -/
def gaussianSphereProj {r n : ℕ} (Z : Matrix (Fin r) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin r) :=
  ‖Z.toEuclideanLin u‖⁻¹ • Z.toEuclideanLin u

theorem gaussianSphereProj_def {r n : ℕ} (Z : Matrix (Fin r) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    gaussianSphereProj Z u = ‖Z.toEuclideanLin u‖⁻¹ • Z.toEuclideanLin u := by
  unfold gaussianSphereProj; rfl

@[simp, grind =]
theorem gaussianSphereProj_zero_right {r n : ℕ} (Z : Matrix (Fin r) (Fin n) ℝ) :
    gaussianSphereProj Z 0 = 0 := by simp [gaussianSphereProj]

@[simp, grind =]
theorem gaussianSphereProj_zero_left {r n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    gaussianSphereProj (0 : Matrix (Fin r) (Fin n) ℝ) u = 0 := by simp [gaussianSphereProj]

@[simp, grind =]
theorem gaussianSphereProj_neg_right {r n : ℕ} (Z : Matrix (Fin r) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    gaussianSphereProj Z (-u) = -gaussianSphereProj Z u := by simp [gaussianSphereProj]

/-- Positive scalar homogeneity of `gaussianSphereProj` in `u`. -/
theorem gaussianSphereProj_smul_right {r n : ℕ} (Z : Matrix (Fin r) (Fin n) ℝ) {c : ℝ}
    (hc : 0 < c) (u : EuclideanSpace ℝ (Fin n)) :
    gaussianSphereProj Z (c • u) = gaussianSphereProj Z u := by
  simp only [gaussianSphereProj, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
    mul_inv_rev, smul_smul]; rw [mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- Whenever `Z.toEuclideanLin u ≠ 0`, `gaussianSphereProj Z u` has unit Euclidean norm. -/
theorem norm_gaussianSphereProj_of_ne_zero {r n : ℕ} {Z : Matrix (Fin r) (Fin n) ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (h : Z.toEuclideanLin u ≠ 0) :
    ‖gaussianSphereProj Z u‖ = 1 := by
  rw [gaussianSphereProj, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- Dichotomy: `‖gaussianSphereProj Z u‖` is either `1` or `0`. -/
theorem norm_gaussianSphereProj_eq_one_or_eq_zero {r n : ℕ} (Z : Matrix (Fin r) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    ‖gaussianSphereProj Z u‖ = 1 ∨ ‖gaussianSphereProj Z u‖ = 0 := by
  rcases eq_or_ne (Z.toEuclideanLin u) 0 with h0 | hne
  · right; simp [gaussianSphereProj, h0]
  · left; exact norm_gaussianSphereProj_of_ne_zero hne

/-- Pointwise norm bound `‖gaussianSphereProj Z u‖ ≤ 1`. -/
theorem norm_gaussianSphereProj_le_one {r n : ℕ} (Z : Matrix (Fin r) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : ‖gaussianSphereProj Z u‖ ≤ 1 := by
  rcases norm_gaussianSphereProj_eq_one_or_eq_zero Z u with h1 | h0 <;> linarith

/-- Pointwise Cauchy–Schwarz bound `|⟪gaussianSphereProj Z u, gaussianSphereProj Z v⟫_ℝ| ≤ 1`. -/
theorem abs_inner_gaussianSphereProj_le_one {r n : ℕ} (Z : Matrix (Fin r) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    |⟪gaussianSphereProj Z u, gaussianSphereProj Z v⟫_ℝ| ≤ 1 :=
  (abs_real_inner_le_norm _ _).trans ((mul_le_mul (norm_gaussianSphereProj_le_one Z u)
    (norm_gaussianSphereProj_le_one Z v) (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1))

private lemma continuous_toEuclideanLin_apply {r n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun Z : Matrix (Fin r) (Fin n) ℝ ↦ Z.toEuclideanLin u) := by
  rw [show (fun Z : Matrix (Fin r) (Fin n) ℝ ↦ Z.toEuclideanLin u) =
      fun Z ↦ WithLp.toLp 2 (fun i : Fin r ↦ ∑ j : Fin n, Z i j * u.ofLp j) by
    ext Z i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_); fun_prop

/-- `Z ↦ gaussianSphereProj Z u` is Borel measurable on `Matrix (Fin r) (Fin n) ℝ`. -/
theorem measurable_gaussianSphereProj {r n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun Z : Matrix (Fin r) (Fin n) ℝ ↦ gaussianSphereProj Z u) :=
  (continuous_toEuclideanLin_apply u).measurable.norm.inv.smul
    (continuous_toEuclideanLin_apply u).measurable

/-- `Z ↦ ⟪gaussianSphereProj Z u, gaussianSphereProj Z v⟫_ℝ` is Borel measurable. -/
theorem measurable_inner_gaussianSphereProj {r n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun Z : Matrix (Fin r) (Fin n) ℝ ↦
      ⟪gaussianSphereProj Z u, gaussianSphereProj Z v⟫_ℝ) :=
  continuous_inner.measurable.comp
    ((measurable_gaussianSphereProj u).prodMk (measurable_gaussianSphereProj v))

/-- `Z ↦ ⟪gaussianSphereProj Z u, gaussianSphereProj Z v⟫_ℝ` is Bochner integrable under
`MeasureTheory.stdGaussianMatrixMeasure r n`. -/
theorem integrable_inner_gaussianSphereProj {r n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun Z : Matrix (Fin r) (Fin n) ℝ ↦
      ⟪gaussianSphereProj Z u, gaussianSphereProj Z v⟫_ℝ)
      (MeasureTheory.stdGaussianMatrixMeasure r n) := by
  refine Integrable.of_bound (measurable_inner_gaussianSphereProj u v).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun Z ↦ ?_)
  rw [Real.norm_eq_abs]; exact abs_inner_gaussianSphereProj_le_one Z u v

private def matrixRows {r n : ℕ} (Z : Matrix (Fin r) (Fin n) ℝ) :
    Fin r → EuclideanSpace ℝ (Fin n) := fun i ↦ WithLp.toLp 2 (Z i)

private lemma measurable_matrixRows {r n : ℕ} : Measurable (matrixRows (r := r) (n := n)) :=
  Measurable.of_eval fun i ↦ (PiLp.continuous_toLp 2 _).measurable.comp
    (Measurable.of_eval fun j ↦ (measurable_pi_apply j).comp (measurable_pi_apply i))

private lemma toEuclideanLin_eq_inner_matrixRows {r n : ℕ} (Z : Matrix (Fin r) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    Z.toEuclideanLin u = WithLp.toLp 2 (fun i : Fin r ↦ ⟪u, matrixRows Z i⟫_ℝ) := by
  ext i; simp [matrixRows, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    PiLp.inner_apply]

private lemma map_matrixRows_stdGaussianMatrixMeasure (r n : ℕ) :
    (MeasureTheory.stdGaussianMatrixMeasure r n).map matrixRows =
      Measure.pi (fun _ : Fin r ↦ stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  rw [MeasureTheory.stdGaussianMatrixMeasure_def]
  have hm_of : Measurable (fun f : Fin r × Fin n → ℝ ↦ Matrix.of fun i j ↦ f (i, j)) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ measurable_pi_apply (i, j)
  rw [Measure.map_map measurable_matrixRows hm_of]
  let e : ∀ i : Fin r, {p : Fin r × Fin n // p.1 = i} ≃ Fin n := fun i ↦
    ⟨fun p ↦ p.1.2, fun j ↦ ⟨(i, j), rfl⟩, fun ⟨⟨_, _⟩, h⟩ ↦ by subst h; rfl, fun _ ↦ rfl⟩
  have hg : ∀ i : Fin r, MeasurePreserving
      (fun h : (∀ _ : {p : Fin r × Fin n // p.1 = i}, ℝ) ↦
        WithLp.toLp 2 (fun j : Fin n ↦ h ⟨(i, j), rfl⟩))
      (Measure.pi fun _ : {p : Fin r × Fin n // p.1 = i} ↦ gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := fun i ↦ by
    have hcomp := (⟨(PiLp.continuous_toLp 2 _).measurable, map_pi_eq_stdGaussian⟩ :
      MeasurePreserving (WithLp.toLp 2) (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
        (stdGaussian (EuclideanSpace ℝ (Fin n)))).comp
      (measurePreserving_piCongrLeft (fun _ : Fin n ↦ gaussianReal 0 1) (e i))
    rwa [show (WithLp.toLp 2 ∘ ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) (e i))) =
        fun h : (∀ _ : {p : Fin r × Fin n // p.1 = i}, ℝ) ↦
          WithLp.toLp 2 (fun j : Fin n ↦ h ⟨(i, j), rfl⟩) by
      ext h j; change (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) (e i) h) j = h ⟨(i, j), rfl⟩
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]; rfl] at hcomp
  exact (TauCeti.measurePreserving_pi_fiberwise (Prod.fst : Fin r × Fin n → Fin r)
    (fun _ : Fin r × Fin n ↦ gaussianReal 0 1)
    (fun _ : Fin r ↦ stdGaussian (EuclideanSpace ℝ (Fin n))) hg).map_eq

private lemma map_inner_stdGaussian_eq_gaussianReal {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun z ↦ ⟪u, z⟫_ℝ) = gaussianReal 0 1 := by
  have hm : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪u, z⟫_ℝ) :=
    (continuous_const.inner continuous_id).measurable
  refine Measure.ext_of_charFun ?_; ext a
  rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
  simp_rw [show ∀ z : EuclideanSpace ℝ (Fin n),
    (a : ℂ) * (⟪u, z⟫_ℝ : ℂ) * Complex.I = (⟪z, a • u⟫_ℝ : ℂ) * Complex.I from fun z ↦ by
      rw [inner_smul_right, real_inner_comm]; push_cast; ring]
  rw [← charFun_apply, charFun_stdGaussian, charFun_gaussianReal, norm_smul, Real.norm_eq_abs,
    hu, mul_one, ← Complex.ofReal_pow, sq_abs]; congr 1; push_cast; ring

private lemma gaussianReal_zero_one_singleton_zero : gaussianReal 0 1 ({0} : Set ℝ) = 0 := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply _ (measurableSet_singleton 0)]
  simp

/-- For `1 ≤ r` and any nonzero vector `u`, `Z.toEuclideanLin u ≠ 0` holds almost everywhere under
`MeasureTheory.stdGaussianMatrixMeasure r n`. -/
theorem ae_toEuclideanLin_ne_zero_stdGaussianMatrixMeasure {r n : ℕ} (hr : 1 ≤ r)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    ∀ᵐ Z ∂MeasureTheory.stdGaussianMatrixMeasure r n, Z.toEuclideanLin u ≠ 0 := by
  let u₀ : EuclideanSpace ℝ (Fin n) := ‖u‖⁻¹ • u
  have hu₀ : ‖u₀‖ = 1 := by simp [u₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  let i₀ : Fin r := ⟨0, by omega⟩
  let psi : Matrix (Fin r) (Fin n) ℝ → ℝ := fun Z ↦ ⟪u₀, matrixRows Z i₀⟫_ℝ
  have hpsi_meas : Measurable psi := (continuous_const.inner continuous_id).measurable.comp
    ((measurable_pi_apply i₀).comp measurable_matrixRows)
  have hmap : (MeasureTheory.stdGaussianMatrixMeasure r n).map psi = gaussianReal 0 1 := by
    change (MeasureTheory.stdGaussianMatrixMeasure r n).map
      ((fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪u₀, z⟫_ℝ) ∘
        ((fun w : Fin r → EuclideanSpace ℝ (Fin n) ↦ w i₀) ∘ matrixRows)) = _
    rw [← Measure.map_map (by fun_prop) ((measurable_pi_apply i₀).comp measurable_matrixRows),
      ← Measure.map_map (measurable_pi_apply i₀) measurable_matrixRows,
      map_matrixRows_stdGaussianMatrixMeasure,
      (measurePreserving_eval (fun _ : Fin r ↦ stdGaussian (EuclideanSpace ℝ (Fin n))) i₀).map_eq,
      map_inner_stdGaussian_eq_gaussianReal hu₀]
  have hae_psi : ∀ᵐ Z ∂MeasureTheory.stdGaussianMatrixMeasure r n, psi Z ≠ 0 := by
    rw [ae_iff, show {Z | ¬psi Z ≠ 0} = psi ⁻¹' ({0} : Set ℝ) by ext Z; simp,
      ← Measure.map_apply hpsi_meas (measurableSet_singleton 0), hmap]
    exact gaussianReal_zero_one_singleton_zero
  filter_upwards [hae_psi] with Z hZ hZero; apply hZ
  have hi₀ := congr_arg (fun w : EuclideanSpace ℝ (Fin r) ↦ w.ofLp i₀)
    (toEuclideanLin_eq_inner_matrixRows Z u₀)
  rw [show Z.toEuclideanLin u₀ = 0 by simp [u₀, map_smul, hZero]] at hi₀; exact hi₀.symm

/-- For `1 ≤ r` and `u ≠ 0`, `‖gaussianSphereProj Z u‖ = 1` holds almost everywhere under
`MeasureTheory.stdGaussianMatrixMeasure r n`. -/
theorem ae_norm_gaussianSphereProj_eq_one {r n : ℕ} (hr : 1 ≤ r)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    ∀ᵐ Z ∂MeasureTheory.stdGaussianMatrixMeasure r n, ‖gaussianSphereProj Z u‖ = 1 := by
  filter_upwards [ae_toEuclideanLin_ne_zero_stdGaussianMatrixMeasure hr hu] with Z hZ
  exact norm_gaussianSphereProj_of_ne_zero hZ

private lemma map_orthonormal_pair_stdGaussian {n : ℕ}
    {e₁ e₂ : EuclideanSpace ℝ (Fin n)} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (h12 : ⟪e₁, e₂⟫_ℝ = 0) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun z ↦ (⟪e₁, z⟫_ℝ, ⟪e₂, z⟫_ℝ)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  let T : EuclideanSpace ℝ (Fin n) → WithLp 2 (ℝ × ℝ) :=
    fun z ↦ WithLp.toLp 2 (⟪e₁, z⟫_ℝ, ⟪e₂, z⟫_ℝ)
  have hT_meas : Measurable T := (WithLp.prod_continuous_toLp 2 ℝ ℝ).measurable.comp
    ((continuous_const.inner continuous_id).prodMk
      (continuous_const.inner continuous_id)).measurable
  have hLp : (stdGaussian (EuclideanSpace ℝ (Fin n))).map T =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (WithLp.toLp 2) := by
    refine Measure.ext_of_charFun ?_; ext q
    rw [charFun_prod, charFun_gaussianReal, charFun_gaussianReal,
      charFun_apply, integral_map hT_meas.aemeasurable (by fun_prop)]
    simp_rw [show ∀ z : EuclideanSpace ℝ (Fin n),
      ⟪T z, q⟫_ℝ = ⟪z, q.ofLp.1 • e₁ + q.ofLp.2 • e₂⟫_ℝ from fun z ↦ by
        change q.ofLp.1 * ⟪e₁, z⟫_ℝ + q.ofLp.2 * ⟪e₂, z⟫_ℝ = _
        rw [inner_add_right, inner_smul_right, inner_smul_right,
          real_inner_comm e₁ z, real_inner_comm e₂ z]]
    rw [← charFun_apply, charFun_stdGaussian, ← Complex.ofReal_pow,
      show ‖q.ofLp.1 • e₁ + q.ofLp.2 • e₂‖ ^ 2 = q.ofLp.1 ^ 2 + q.ofLp.2 ^ 2 by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          he₁, he₂, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right, h12]; ring,
      ← Complex.exp_add]; congr 1; push_cast; ring
  have hofLp := (WithLp.prod_continuous_ofLp 2 ℝ ℝ).measurable
  have := congr_arg (fun μ ↦ μ.map (WithLp.ofLp : WithLp 2 (ℝ × ℝ) → ℝ × ℝ)) hLp
  rw [Measure.map_map hofLp hT_meas,
    Measure.map_map hofLp (WithLp.prod_continuous_toLp 2 ℝ ℝ).measurable] at this
  simpa [Function.comp_def, T] using this

private lemma map_linear_comb_gaussianReal_prod {t s : ℝ} (hts : t ^ 2 + s ^ 2 = 1) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun w : ℝ × ℝ ↦ t * w.1 + s * w.2) =
      gaussianReal 0 1 := by
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, s]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hu : ‖u‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [u, Fin.sum_univ_two, hts]
  have he₁ : ‖e₁‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [e₁, Fin.sum_univ_two]
  have he₂ : ‖e₂‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [e₂, Fin.sum_univ_two]
  have h12 : ⟪e₁, e₂⟫_ℝ = 0 := by simp [e₁, e₂, PiLp.inner_apply, Fin.sum_univ_two]
  rw [← map_orthonormal_pair_stdGaussian he₁ he₂ h12, Measure.map_map (by fun_prop) (by fun_prop),
    show ((fun w : ℝ × ℝ ↦ t * w.1 + s * w.2) ∘ fun z : EuclideanSpace ℝ (Fin 2) ↦
      (⟪e₁, z⟫_ℝ, ⟪e₂, z⟫_ℝ)) = fun z ↦ ⟪u, z⟫_ℝ by
        ext z; simp [u, e₁, e₂, PiLp.inner_apply, Fin.sum_univ_two]; ring]
  exact map_inner_stdGaussian_eq_gaussianReal hu

private lemma schwinger_inv_norm {a : ℝ} (ha : 0 < a) :
    ∫ α in Ioi (0 : ℝ), Real.exp (-(α ^ 2 * a ^ 2) / 2) = Real.sqrt (Real.pi / 2) * a⁻¹ := by
  rw [show (fun α : ℝ ↦ Real.exp (-(α ^ 2 * a ^ 2) / 2)) =
      fun α ↦ Real.exp (-(a ^ 2 / 2) * α ^ 2) by ext α; ring_nf, integral_gaussian_Ioi,
    show Real.pi / (a ^ 2 / 2) = (Real.pi / 2) * (a⁻¹ * 2) ^ 2 by field_simp [ha.ne'],
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring

private lemma schwinger_prod_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ q : ℝ × ℝ, Real.exp (-(q.1 ^ 2 * a ^ 2) / 2) * Real.exp (-(q.2 ^ 2 * b ^ 2) / 2)
      ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) =
      (Real.pi / 2) * (a⁻¹ * b⁻¹) := by
  rw [integral_prod_mul (fun α : ℝ ↦ Real.exp (-(α ^ 2 * a ^ 2) / 2))
    (fun β : ℝ ↦ Real.exp (-(β ^ 2 * b ^ 2) / 2)), schwinger_inv_norm ha, schwinger_inv_norm hb]
  linear_combination (a⁻¹ * b⁻¹) * Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ Real.pi / 2)

private lemma integrableOn_schwinger {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun α : ℝ ↦ Real.exp (-(α ^ 2 * a ^ 2) / 2)) (Ioi 0) := by
  by_contra h; rw [IntegrableOn] at h; have hval := schwinger_inv_norm ha
  rw [integral_undef h] at hval
  linarith [mul_pos (Real.sqrt_pos.mpr (by positivity : 0 < Real.pi / 2)) (inv_pos.mpr ha)]

private lemma integral_mul_exp_neg_sq (b : ℝ) : ∫ x : ℝ, x * Real.exp (-b * x ^ 2) = 0 := by
  have h := integral_neg_eq_self (fun x : ℝ ↦ x * Real.exp (-b * x ^ 2)) volume
  rw [show (fun x : ℝ ↦ (-x) * Real.exp (-b * (-x) ^ 2)) =
    fun x ↦ -(x * Real.exp (-b * x ^ 2)) by ext x; ring_nf, integral_neg] at h; linarith

private lemma integral_sq_mul_exp_neg_sq {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = (2 * b)⁻¹ * Real.sqrt (Real.pi / b) := by
  let v : ℝ≥0 := ⟨(2 * b)⁻¹, by positivity⟩
  have hv : v ≠ 0 := fun h ↦ inv_ne_zero (by positivity) (congr_arg NNReal.toReal h)
  have hvar : Var[id; gaussianReal 0 v] = (v : ℝ) := variance_id_gaussianReal
  rw [variance_eq_integral aemeasurable_id] at hvar
  simp only [id_eq, integral_id_gaussianReal, sub_zero] at hvar
  rw [integral_gaussianReal_eq_integral_smul hv] at hvar
  simp_rw [show ∀ x : ℝ, gaussianPDFReal 0 v x • x ^ 2 =
      Real.sqrt (b / Real.pi) * (x ^ 2 * Real.exp (-b * x ^ 2)) from fun x ↦ by
    rw [gaussianPDFReal, show (v : ℝ) = (2 * b)⁻¹ from rfl, sub_zero, smul_eq_mul,
      show 2 * Real.pi * (2 * b)⁻¹ = Real.pi / b by field_simp [hb.ne'],
      show -x ^ 2 / (2 * (2 * b)⁻¹) = -b * x ^ 2 by field_simp [hb.ne'],
      Real.sqrt_div Real.pi_pos.le, inv_div, ← Real.sqrt_div hb.le]; ring] at hvar
  rw [integral_const_mul, show (v : ℝ) = (2 * b)⁻¹ from rfl, Real.sqrt_div hb.le] at hvar
  rw [Real.sqrt_div Real.pi_pos.le]
  set I := ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2)
  have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hsb, hsp, hb.ne'] at hvar ⊢; linear_combination hvar

private lemma exp_neg_half_quad_le_one (α β w1 w2 : ℝ) :
    Real.exp (-(α ^ 2 * w1 ^ 2 + β ^ 2 * w2 ^ 2) / 2) ≤ 1 := by
  rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg (α * w1), sq_nonneg (β * w2)]

private lemma gaussian_pair_integrable_exp (α β t s : ℝ) :
    Integrable
      (fun w : ℝ × ℝ ↦ Real.exp (-(α ^ 2 * w.1 ^ 2 + β ^ 2 * (t * w.1 + s * w.2) ^ 2) / 2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact exp_neg_half_quad_le_one α β w.1 (t * w.1 + s * w.2)

private lemma gaussian_pair_integrable_mul_exp (α β t s : ℝ) :
    Integrable (fun w : ℝ × ℝ ↦ w.1 * (t * w.1 + s * w.2) *
        Real.exp (-(α ^ 2 * w.1 ^ 2 + β ^ 2 * (t * w.1 + s * w.2) ^ 2) / 2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  refine (((hsq.const_mul (|t| + |s|)).comp_fst _).add ((hsq.const_mul |s|).comp_snd _)).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun w ↦ ?_)
  change ‖_‖ ≤ (|t| + |s|) * w.1 ^ 2 + |s| * w.2 ^ 2
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have htri : |t * w.1 + s * w.2| ≤ |t| * |w.1| + |s| * |w.2| := by
    simpa [abs_mul] using abs_add_le (t * w.1) (s * w.2)
  exact (mul_le_of_le_one_right (by positivity)
    (exp_neg_half_quad_le_one α β w.1 (t * w.1 + s * w.2))).trans
    ((mul_le_mul_of_nonneg_left htri (abs_nonneg w.1)).trans (by
      have hdiff : 0 ≤ |s| * (|w.1| - |w.2|) ^ 2 + |s| * |w.1| * |w.2| := by positivity
      linarith [show (|t| + |s|) * w.1 ^ 2 + |s| * w.2 ^ 2 - |w.1| * (|t| * |w.1| + |s| * |w.2|) =
        |s| * (|w.1| - |w.2|) ^ 2 + |s| * |w.1| * |w.2| by
          linear_combination -(|t| + |s|) * sq_abs w.1 - |s| * sq_abs w.2]))

private lemma gaussian_pair_complete_square {t s α β : ℝ} (hts : t ^ 2 + s ^ 2 = 1) (g h : ℝ) :
    Real.exp (-h ^ 2 / 2) * Real.exp (-(α ^ 2 * g ^ 2 + β ^ 2 * (t * g + s * h) ^ 2) / 2) =
      Real.exp (-(((1 + α ^ 2) * (1 + β ^ 2) - α ^ 2 * β ^ 2 * t ^ 2) -
          (1 + β ^ 2 * s ^ 2)) / (2 * (1 + β ^ 2 * s ^ 2)) * g ^ 2) *
        Real.exp (-((1 + β ^ 2 * s ^ 2) / 2) *
          (h + (β ^ 2 * t * s / (1 + β ^ 2 * s ^ 2)) * g) ^ 2) := by
  have hA : 1 + β ^ 2 * s ^ 2 ≠ 0 := by positivity
  rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [hA]
  linear_combination -g ^ 2 * β ^ 2 * (1 + α ^ 2) * hts

private lemma gaussian_pair_delta_pos {t s α β : ℝ} (hts : t ^ 2 + s ^ 2 = 1) :
    0 < (1 + α ^ 2) * (1 + β ^ 2) - α ^ 2 * β ^ 2 * t ^ 2 := by
  rw [show (1 + α ^ 2) * (1 + β ^ 2) - α ^ 2 * β ^ 2 * t ^ 2 =
    1 + α ^ 2 + β ^ 2 + α ^ 2 * β ^ 2 * s ^ 2 by linear_combination -α ^ 2 * β ^ 2 * hts]
  positivity

private lemma gaussian_pair_integral_exp {t s α β : ℝ} (hts : t ^ 2 + s ^ 2 = 1) :
    ∫ w : ℝ × ℝ, Real.exp (-(α ^ 2 * w.1 ^ 2 + β ^ 2 * (t * w.1 + s * w.2) ^ 2) / 2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ((1 + α ^ 2) * (1 + β ^ 2) - α ^ 2 * β ^ 2 * t ^ 2) ^ (-(1 / 2 : ℝ)) := by
  let A : ℝ := 1 + β ^ 2 * s ^ 2
  let Δ : ℝ := (1 + α ^ 2) * (1 + β ^ 2) - α ^ 2 * β ^ 2 * t ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hΔ : 0 < Δ := gaussian_pair_delta_pos hts
  have hsp : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsA : A ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hA _).ne'
  have hsΔ : Δ ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hΔ _).ne'
  rw [integral_prod _ (gaussian_pair_integrable_exp α β t s)]
  simp_rw [show ∀ g : ℝ, (∫ h : ℝ, Real.exp (-(α ^ 2 * g ^ 2 + β ^ 2 * (t * g + s * h) ^ 2) / 2)
      ∂gaussianReal 0 1) = A ^ (-(1 / 2 : ℝ)) * Real.exp (-(Δ - A) / (2 * A) * g ^ 2) from
    fun g ↦ by
      rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
      simp_rw [show ∀ h : ℝ,
          gaussianPDFReal 0 1 h • Real.exp (-(α ^ 2 * g ^ 2 + β ^ 2 * (t * g + s * h) ^ 2) / 2) =
            (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(Δ - A) / (2 * A) * g ^ 2) *
              Real.exp (-(A / 2) * (h + (β ^ 2 * t * s / A) * g) ^ 2) from fun h ↦ by
        rw [gaussianPDFReal, NNReal.coe_one, mul_one, mul_one, sub_zero, smul_eq_mul, mul_assoc]
        dsimp [A, Δ]; rw [gaussian_pair_complete_square hts g h, ← mul_assoc]]
      rw [integral_const_mul, integral_add_right_eq_self
          (fun u : ℝ ↦ Real.exp (-(A / 2) * u ^ 2)), integral_gaussian (A / 2),
        show Real.pi / (A / 2) = (2 * Real.pi) / A by field_simp [hA.ne'],
        Real.sqrt_div (by positivity), Real.sqrt_eq_rpow A, Real.rpow_neg hA.le]
      field_simp [hsp, hsA],
    integral_const_mul, integral_gaussianReal_eq_integral_smul one_ne_zero,
    show ∀ g : ℝ, gaussianPDFReal 0 1 g • Real.exp (-(Δ - A) / (2 * A) * g ^ 2) =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(Δ / (2 * A)) * g ^ 2) from fun g ↦ by
      rw [gaussianPDFReal, NNReal.coe_one, mul_one, mul_one, sub_zero, smul_eq_mul, mul_assoc,
        ← Real.exp_add]; congr 2; field_simp [hA.ne']; ring,
    integral_const_mul, integral_gaussian (Δ / (2 * A))]
  rw [show Real.pi / (Δ / (2 * A)) = (2 * Real.pi) * A / Δ by field_simp [hA.ne', hΔ.ne'],
    Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) A,
    Real.sqrt_mul (by positivity : 0 ≤ (2 : ℝ)) Real.pi,
    Real.sqrt_eq_rpow A, Real.sqrt_eq_rpow Δ, Real.rpow_neg hA.le, Real.rpow_neg hΔ.le]
  field_simp [hsp, hsA, hsΔ]

private lemma gaussian_pair_integral_mul_exp {t s α β : ℝ} (hts : t ^ 2 + s ^ 2 = 1) :
    ∫ w : ℝ × ℝ, w.1 * (t * w.1 + s * w.2) *
          Real.exp (-(α ^ 2 * w.1 ^ 2 + β ^ 2 * (t * w.1 + s * w.2) ^ 2) / 2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      t * ((1 + α ^ 2) * (1 + β ^ 2) - α ^ 2 * β ^ 2 * t ^ 2) ^ (-(3 / 2 : ℝ)) := by
  let A : ℝ := 1 + β ^ 2 * s ^ 2
  let Δ : ℝ := (1 + α ^ 2) * (1 + β ^ 2) - α ^ 2 * β ^ 2 * t ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hΔ : 0 < Δ := gaussian_pair_delta_pos hts
  have hsp : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsA : A ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hA _).ne'
  have hsΔ : Δ ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hΔ _).ne'
  rw [integral_prod _ (gaussian_pair_integrable_mul_exp α β t s)]
  simp_rw [show ∀ g : ℝ, (∫ h : ℝ, g * (t * g + s * h) *
        Real.exp (-(α ^ 2 * g ^ 2 + β ^ 2 * (t * g + s * h) ^ 2) / 2) ∂gaussianReal 0 1) =
      (t / A) * A ^ (-(1 / 2 : ℝ)) * (g ^ 2 * Real.exp (-(Δ - A) / (2 * A) * g ^ 2)) from
    fun g ↦ by
      rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
      let c : ℝ := (β ^ 2 * t * s / A) * g
      simp_rw [show ∀ h : ℝ,
          gaussianPDFReal 0 1 h • (g * (t * g + s * h) *
            Real.exp (-(α ^ 2 * g ^ 2 + β ^ 2 * (t * g + s * h) ^ 2) / 2)) =
            (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(Δ - A) / (2 * A) * g ^ 2) *
              ((g * s) * ((h + c) * Real.exp (-(A / 2) * (h + c) ^ 2)) +
                ((t / A) * g ^ 2) * Real.exp (-(A / 2) * (h + c) ^ 2)) from fun h ↦ by
        rw [gaussianPDFReal, NNReal.coe_one, mul_one, mul_one, sub_zero, smul_eq_mul]
        have hlin : g * (t * g + s * h) = g * s * (h + c) + (t / A) * g ^ 2 := by
          dsimp [c, A]; field_simp [hA.ne']; ring
        have hsq := gaussian_pair_complete_square (α := α) (β := β) hts g h
        dsimp [A, Δ, c] at hlin ⊢
        linear_combination (Real.sqrt (2 * Real.pi))⁻¹ * (g * (t * g + s * h)) * hsq +
          (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-((1 + α ^ 2) * (1 + β ^ 2) -
            α ^ 2 * β ^ 2 * t ^ 2 - (1 + β ^ 2 * s ^ 2)) / (2 * (1 + β ^ 2 * s ^ 2)) * g ^ 2) *
            Real.exp (-((1 + β ^ 2 * s ^ 2) / 2) *
              (h + β ^ 2 * t * s / (1 + β ^ 2 * s ^ 2) * g) ^ 2)) * hlin]
      rw [integral_const_mul, integral_add_right_eq_self
          (fun u : ℝ ↦ (g * s) * (u * Real.exp (-(A / 2) * u ^ 2)) +
            ((t / A) * g ^ 2) * Real.exp (-(A / 2) * u ^ 2)) c,
        integral_add ((integrable_mul_exp_neg_mul_sq (by positivity)).const_mul (g * s))
          ((integrable_exp_neg_mul_sq (by positivity)).const_mul ((t / A) * g ^ 2)),
        integral_const_mul, integral_const_mul,
        integral_mul_exp_neg_sq (A / 2), integral_gaussian (A / 2),
        show Real.pi / (A / 2) = (2 * Real.pi) / A by field_simp [hA.ne'],
        Real.sqrt_div (by positivity), Real.sqrt_eq_rpow A, Real.rpow_neg hA.le]
      field_simp [hsp, hsA]; ring,
    integral_const_mul, integral_gaussianReal_eq_integral_smul one_ne_zero,
    show ∀ g : ℝ, gaussianPDFReal 0 1 g • (g ^ 2 * Real.exp (-(Δ - A) / (2 * A) * g ^ 2)) =
        (Real.sqrt (2 * Real.pi))⁻¹ * (g ^ 2 * Real.exp (-(Δ / (2 * A)) * g ^ 2)) from fun g ↦ by
      rw [gaussianPDFReal, NNReal.coe_one, mul_one, mul_one, sub_zero, smul_eq_mul]
      have hexp : Real.exp (-g ^ 2 / 2) * Real.exp (-(Δ - A) / (2 * A) * g ^ 2) =
          Real.exp (-(Δ / (2 * A)) * g ^ 2) := by
        rw [← Real.exp_add]; congr 1; field_simp [hA.ne']; ring
      linear_combination (Real.sqrt (2 * Real.pi))⁻¹ * g ^ 2 * hexp,
    integral_const_mul, integral_sq_mul_exp_neg_sq (by positivity : 0 < Δ / (2 * A))]
  rw [show Real.pi / (Δ / (2 * A)) = (2 * Real.pi) * A / Δ by field_simp [hA.ne', hΔ.ne'],
    Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) A,
    Real.sqrt_mul (by positivity : 0 ≤ (2 : ℝ)) Real.pi,
    Real.sqrt_eq_rpow A, Real.sqrt_eq_rpow Δ, Real.rpow_neg hA.le,
    show Δ ^ (-(3 / 2 : ℝ)) = (Δ * Δ ^ (1 / 2 : ℝ))⁻¹ by
      rw [show -(3 / 2 : ℝ) = -(1 + (1 / 2 : ℝ)) by ring, Real.rpow_neg hΔ.le,
        Real.rpow_add hΔ, Real.rpow_one]]
  field_simp [hsp, hsA, hsΔ, hA.ne', hΔ.ne']

private lemma hypergeometric_series_coeff_identity {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    ((2 * (r : ℝ)) / Real.pi) * (Ring.multichoose (((r : ℝ) + 2) / 2) k *
        (ProbabilityTheory.beta ((2 * (k : ℝ) + 1) / 2) (((r : ℝ) + 1) / 2) / 2) ^ 2) =
      sphericalRoundingGammaFactor r * sphericalRoundingCoeff (r : ℝ) k := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  induction k with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_add, multichoose_zero_real, one_mul,
      sphericalRoundingCoeff_zero, mul_one, ProbabilityTheory.beta, sphericalRoundingGammaFactor]
    rw [show (1 / 2 : ℝ) + ((r : ℝ) + 1) / 2 = (r : ℝ) / 2 + 1 by ring,
      Real.Gamma_add_one (by positivity), Real.Gamma_one_half_eq]
    have hGr0 : Real.Gamma ((r : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    field_simp [hr_pos.ne', Real.pi_ne_zero, hGr0]; rw [Real.sq_sqrt Real.pi_pos.le]
  | succ k ih =>
    have ha_pos : 0 < (2 * (k : ℝ) + 1) / 2 := by positivity
    have hbeta : ProbabilityTheory.beta ((2 * ((k + 1 : ℕ) : ℝ) + 1) / 2) (((r : ℝ) + 1) / 2) =
        ((2 * (k : ℝ) + 1) / ((r : ℝ) + 2 * ((k : ℝ) + 1))) *
          ProbabilityTheory.beta ((2 * (k : ℝ) + 1) / 2) (((r : ℝ) + 1) / 2) := by
      rw [show (2 * ((k + 1 : ℕ) : ℝ) + 1) / 2 = (2 * (k : ℝ) + 1) / 2 + 1 by push_cast; ring,
        ProbabilityTheory.beta_add_one_left ha_pos.ne' (by positivity)]
      congr 1; field_simp [ha_pos.ne']; ring
    rw [multichoose_succ_real, hbeta, sphericalRoundingCoeff_succ]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hrk : (r : ℝ) + 2 * ((k : ℝ) + 1) ≠ 0 := by positivity
    set M := Ring.multichoose (((r : ℝ) + 2) / 2) k
    set B := ProbabilityTheory.beta ((2 * (k : ℝ) + 1) / 2) (((r : ℝ) + 1) / 2) / 2
    rw [show ProbabilityTheory.beta ((2 * (k : ℝ) + 1) / 2) (((r : ℝ) + 1) / 2) = B * 2 by
      dsimp [B]; ring, show ((2 * (r : ℝ)) / Real.pi) *
          (M * ((((r : ℝ) + 2) / 2 + (k : ℝ)) / ((k : ℝ) + 1)) *
            (((2 * (k : ℝ) + 1) / ((r : ℝ) + 2 * ((k : ℝ) + 1))) * (B * 2) / 2) ^ 2) =
        (((2 * (r : ℝ)) / Real.pi) * (M * B ^ 2)) *
          (((((r : ℝ) + 2) / 2 + (k : ℝ)) / ((k : ℝ) + 1)) *
            ((2 * (k : ℝ) + 1) / ((r : ℝ) + 2 * ((k : ℝ) + 1))) ^ 2) by ring, ih]
    field_simp [hk1, hrk]; ring

private lemma radial_beta_lintegral_eq {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    ∫⁻ α : ℝ in Ioi (0 : ℝ), ENNReal.ofReal
        (α ^ (2 * k) * (1 + α ^ 2) ^ (-((((r : ℝ) + 2) / 2) + (k : ℝ)))) =
      ENNReal.ofReal (ProbabilityTheory.beta ((2 * (k : ℝ) + 1) / 2) (((r : ℝ) + 1) / 2) / 2) := by
  let g : ℝ → ℝ := fun α ↦ α ^ (2 * k) * (1 + α ^ 2) ^ (-((((r : ℝ) + 2) / 2) + (k : ℝ)))
  have hbeta : ∫ α in Ioi (0 : ℝ), g α =
      ProbabilityTheory.beta ((2 * (k : ℝ) + 1) / 2) (((r : ℝ) + 1) / 2) / 2 := by
    have hb := TauCeti.integral_rpow_mul_one_add_sq_rpow
      (s := 2 * (k : ℝ) + 1) (r := (r : ℝ) + 2 * (k : ℝ) + 2)
      (by positivity) (by linarith [(show (1 : ℝ) ≤ r by exact_mod_cast hr)])
    rw [show ((r : ℝ) + 2 * (k : ℝ) + 2 - (2 * (k : ℝ) + 1)) / 2 = ((r : ℝ) + 1) / 2 by ring] at hb
    refine (setIntegral_congr_fun measurableSet_Ioi fun α _ ↦ ?_).trans hb
    dsimp [g]
    rw [show 2 * (k : ℝ) + 1 - 1 = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      show -((r : ℝ) + 2 * (k : ℝ) + 2) / 2 = -((((r : ℝ) + 2) / 2) + (k : ℝ)) by ring]
  have hint_g : IntegrableOn g (Ioi (0 : ℝ)) := by
    by_contra hnot; rw [IntegrableOn] at hnot; rw [integral_undef hnot] at hbeta
    linarith [half_pos (ProbabilityTheory.beta_pos (by positivity : 0 < (2 * (k : ℝ) + 1) / 2)
      (by positivity : 0 < ((r : ℝ) + 1) / 2))]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_g (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with α hα
    dsimp [g]; have : 0 < α := hα; positivity), hbeta]

private lemma schwinger_delta_integral_eq {r : ℕ} (hr : 1 ≤ r) {t : ℝ} (ht : |t| < 1) :
    ((2 * (r : ℝ)) / Real.pi) * (∫ q : ℝ × ℝ,
        ((1 + q.1 ^ 2) * (1 + q.2 ^ 2) - q.1 ^ 2 * q.2 ^ 2 * t ^ 2) ^ (-(((r : ℝ) + 2) / 2))
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))))) =
      sphericalRoundingGammaFactor r *
        ∑' k : ℕ, sphericalRoundingCoeff (r : ℝ) k * (t ^ 2) ^ k := by
  let μ_pos : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let p_exp : ℝ := ((r : ℝ) + 2) / 2
  have hp_pos : 0 < p_exp := by dsimp [p_exp]; positivity
  let Δ : ℝ × ℝ → ℝ := fun q ↦ (1 + q.1 ^ 2) * (1 + q.2 ^ 2) - q.1 ^ 2 * q.2 ^ 2 * t ^ 2
  have ht2_lt : t ^ 2 < 1 := by simpa [sq_abs] using (by nlinarith [abs_nonneg t] : |t| ^ 2 < 1)
  have hΔ_pos : ∀ q : ℝ × ℝ, 0 < Δ q := fun q ↦ by
    dsimp [Δ]
    have := mul_le_mul_of_nonneg_left ht2_lt.le (mul_nonneg (sq_nonneg q.1) (sq_nonneg q.2))
    nlinarith [sq_nonneg q.1, sq_nonneg q.2]
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun q ↦ Real.rpow_nonneg (hΔ_pos q).le _)
    (((by dsimp [Δ]; fun_prop : Measurable Δ).pow_const (-p_exp)).aestronglyMeasurable)]
  let psi : ℕ → ℝ → ℝ≥0∞ := fun k x ↦
    ENNReal.ofReal (x ^ (2 * k) * (1 + x ^ 2) ^ (-(p_exp + (k : ℝ))))
  let f_term : ℕ → ℝ × ℝ → ℝ≥0∞ := fun k q ↦
    ENNReal.ofReal (Ring.multichoose p_exp k * (t ^ 2) ^ k) * (psi k q.1 * psi k q.2)
  have hpsi_meas : ∀ k : ℕ, Measurable (psi k) := fun k ↦
    ((measurable_id.pow_const _).mul
      ((measurable_const.add (measurable_id.pow_const _)).pow_const _)).ennreal_ofReal
  have hae_expand : (fun q : ℝ × ℝ ↦ ENNReal.ofReal ((Δ q) ^ (-p_exp))) =ᵐ[μ_pos.prod μ_pos]
      fun q : ℝ × ℝ ↦ ∑' k : ℕ, f_term k q := by
    have hmem : ∀ᵐ q : ℝ × ℝ ∂(μ_pos.prod μ_pos), q ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
      dsimp [μ_pos]; rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
    filter_upwards [hmem] with q ⟨hq1, _⟩
    have h1a : 0 < 1 + q.1 ^ 2 := by positivity
    have h1b : 0 < 1 + q.2 ^ 2 := by positivity
    let z : ℝ := (q.1 ^ 2 / (1 + q.1 ^ 2)) * (q.2 ^ 2 / (1 + q.2 ^ 2)) * t ^ 2
    have hz_nn : 0 ≤ z := by dsimp [z]; positivity
    have hz_lt : z < 1 := by
      dsimp [z]
      have ha1 : q.1 ^ 2 / (1 + q.1 ^ 2) < 1 := (div_lt_one h1a).mpr (by linarith)
      have hb1 : q.2 ^ 2 / (1 + q.2 ^ 2) < 1 := (div_lt_one h1b).mpr (by linarith)
      have hab : (q.1 ^ 2 / (1 + q.1 ^ 2)) * (q.2 ^ 2 / (1 + q.2 ^ 2)) < 1 :=
        (mul_le_of_le_one_right (by positivity) hb1.le).trans_lt ha1
      exact (mul_le_of_le_one_right (by positivity) ht2_lt.le).trans_lt hab
    have h1z : 0 < 1 - z := by linarith
    have hseries_q : HasSum (fun k : ℕ ↦ (1 + q.1 ^ 2) ^ (-p_exp) * (1 + q.2 ^ 2) ^ (-p_exp) *
        (Ring.multichoose p_exp k * z ^ k)) ((Δ q) ^ (-p_exp)) := by
      rw [show Δ q = ((1 + q.1 ^ 2) * (1 + q.2 ^ 2)) * (1 - z) by
          dsimp [Δ, z]; field_simp [h1a.ne', h1b.ne'],
        Real.mul_rpow (by positivity) h1z.le, Real.mul_rpow h1a.le h1b.le,
        Real.rpow_neg h1z.le, ← one_div]
      exact (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := p_exp)
        (by rwa [abs_of_nonneg hz_nn])).mul_left _
    have hpow : ∀ {x : ℝ}, 0 < 1 + x ^ 2 → ∀ k : ℕ,
        (1 + x ^ 2) ^ (-p_exp) * (x ^ 2 / (1 + x ^ 2)) ^ k =
          x ^ (2 * k) * (1 + x ^ 2) ^ (-(p_exp + (k : ℝ))) := fun {x} hx k ↦ by
      rw [div_pow, ← pow_mul, show -(p_exp + (k : ℝ)) = -p_exp + (-(k : ℝ)) by ring,
        Real.rpow_add hx, Real.rpow_neg hx.le, Real.rpow_neg hx.le, Real.rpow_natCast]; ring
    rw [← hseries_q.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (by positivity)
      (mul_nonneg (multichoose_nonneg_of_pos hp_pos k) (pow_nonneg hz_nn k))) hseries_q.summable]
    refine tsum_congr fun k ↦ ?_
    have hmc := multichoose_nonneg_of_pos hp_pos k; have ha : 0 < q.1 := hq1
    dsimp [f_term, psi]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ q.1 ^ (2 * k) * (1 + q.1 ^ 2) ^ (-(p_exp + k))),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ Ring.multichoose p_exp k * (t ^ 2) ^ k)]
    congr 1; rw [← hpow h1a k, ← hpow h1b k]; dsimp [z]; rw [mul_pow, mul_pow]; ring
  have hf_meas : ∀ k : ℕ, Measurable (f_term k) := fun k ↦
    measurable_const.mul (((hpsi_meas k).comp measurable_fst).mul
      ((hpsi_meas k).comp measurable_snd))
  rw [lintegral_congr_ae hae_expand, lintegral_tsum fun k ↦ (hf_meas k).aemeasurable]
  simp_rw [show ∀ k : ℕ, ∫⁻ q : ℝ × ℝ, f_term k q ∂(μ_pos.prod μ_pos) =
      ENNReal.ofReal (Ring.multichoose p_exp k *
        (ProbabilityTheory.beta ((2 * (k : ℝ) + 1) / 2) (((r : ℝ) + 1) / 2) / 2) ^ 2 *
        (t ^ 2) ^ k) from fun k ↦ by
    dsimp only [f_term]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_prod_mul (hpsi_meas k).aemeasurable (hpsi_meas k).aemeasurable]
    dsimp [psi, μ_pos, p_exp]; rw [radial_beta_lintegral_eq hr k]
    have hmc := multichoose_nonneg_of_pos (by positivity : 0 < ((r : ℝ) + 2) / 2) k
    have hb_nn : 0 ≤ ProbabilityTheory.beta ((2 * (k : ℝ) + 1) / 2) (((r : ℝ) + 1) / 2) / 2 :=
      (half_pos (ProbabilityTheory.beta_pos (by positivity) (by positivity))).le
    rw [← ENNReal.ofReal_mul hb_nn, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring]
  have hsum_lhs : Summable (fun k : ℕ ↦ Ring.multichoose p_exp k *
      (ProbabilityTheory.beta ((2 * (k : ℝ) + 1) / 2) (((r : ℝ) + 1) / 2) / 2) ^ 2 *
      (t ^ 2) ^ k) := by
    have hc : (2 * (r : ℝ)) / Real.pi ≠ 0 := by positivity
    refine (((summable_sphericalRoundingCoeff_mul_pow_of_lt_one (Nat.cast_nonneg r) (sq_nonneg t)
      ht2_lt).mul_left (sphericalRoundingGammaFactor r)).mul_left
        (((2 * (r : ℝ)) / Real.pi)⁻¹)).congr fun k ↦ ?_
    dsimp [p_exp]
    exact mul_left_cancel₀ hc (by
      rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
      linear_combination -(t ^ 2) ^ k * hypergeometric_series_coeff_identity hr k)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by
      have := multichoose_nonneg_of_pos hp_pos k; positivity) hsum_lhs,
    ENNReal.toReal_ofReal (tsum_nonneg fun k ↦ by
      have := multichoose_nonneg_of_pos hp_pos k; positivity),
    ← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun k ↦ by
    dsimp [p_exp]; linear_combination (t ^ 2) ^ k * hypergeometric_series_coeff_identity hr k

private lemma abs_coord_prod_inv_norm_le_one {r : ℕ} (x y : EuclideanSpace ℝ (Fin r)) (i : Fin r) :
    |x.ofLp i| * |y.ofLp i| * (‖x‖⁻¹ * ‖y‖⁻¹) ≤ 1 := by
  have h1 : ∀ w : EuclideanSpace ℝ (Fin r), |w.ofLp i| * ‖w‖⁻¹ ≤ 1 := fun w ↦ by
    rcases eq_or_ne ‖w‖ 0 with h0 | hne
    · simp [h0]
    · rw [← div_eq_mul_inv, div_le_one (lt_of_le_of_ne (norm_nonneg _) hne.symm)]
      exact PiLp.norm_apply_le w i
  have hprod : (|x.ofLp i| * ‖x‖⁻¹) * (|y.ofLp i| * ‖y‖⁻¹) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (h1 x) (by positivity)).trans (by linarith [h1 y])
  linarith [show |x.ofLp i| * |y.ofLp i| * (‖x‖⁻¹ * ‖y‖⁻¹) =
    (|x.ofLp i| * ‖x‖⁻¹) * (|y.ofLp i| * ‖y‖⁻¹) by ring]

private lemma integral_inner_gaussianSphereProj_eq_of_abs_lt_one {r n : ℕ} (hr : 1 ≤ r)
    {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ht : |⟪u, v⟫_ℝ| < 1) :
    ∫ Z : Matrix (Fin r) (Fin n) ℝ, ⟪gaussianSphereProj Z u, gaussianSphereProj Z v⟫_ℝ
        ∂(MeasureTheory.stdGaussianMatrixMeasure r n) =
      sphericalRoundingGammaFactor r * sphericalRoundingFunc (r : ℝ) ⟪u, v⟫_ℝ := by
  let t : ℝ := ⟪u, v⟫_ℝ; let s : ℝ := Real.sqrt (1 - t ^ 2)
  have ht2 : t ^ 2 < 1 := by simpa [sq_abs] using (by nlinarith [abs_nonneg t] : |t| ^ 2 < 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hts : t ^ 2 + s ^ 2 = 1 := by dsimp [s]; rw [Real.sq_sqrt (by linarith)]; ring
  let e₁ : EuclideanSpace ℝ (Fin n) := u; let e₂ : EuclideanSpace ℝ (Fin n) := s⁻¹ • (v - t • u)
  have hdiff : ‖v - t • u‖ = s := by
    have hsq : ‖v - t • u‖ ^ 2 = s ^ 2 := by
      rw [norm_sub_sq_real, hv, inner_smul_right, norm_smul, Real.norm_eq_abs, hu,
        mul_one, sq_abs, real_inner_comm]; dsimp [t] at hts ⊢; linarith
    nlinarith [norm_nonneg (v - t • u)]
  have he₂ : ‖e₂‖ = 1 := by
    dsimp [e₂]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos), hdiff,
      inv_mul_cancel₀ hs_pos.ne']
  have h12 : ⟪e₁, e₂⟫_ℝ = 0 := by
    dsimp [e₁, e₂]; rw [inner_smul_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hu]; dsimp [t]; ring
  have hv_decomp : v = t • e₁ + s • e₂ := by
    dsimp [e₁, e₂]; rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]; abel
  let ν : Measure (Fin r → ℝ × ℝ) :=
    Measure.pi (fun _ : Fin r ↦ (gaussianReal 0 1).prod (gaussianReal 0 1))
  let X : (Fin r → ℝ × ℝ) → EuclideanSpace ℝ (Fin r) := fun p ↦ WithLp.toLp 2 fun i ↦ (p i).1
  let Y : (Fin r → ℝ × ℝ) → EuclideanSpace ℝ (Fin r) :=
    fun p ↦ WithLp.toLp 2 fun i ↦ t * (p i).1 + s * (p i).2
  have hmeas_p : Measurable (fun p : Fin r → ℝ × ℝ ↦ (X p, Y p)) :=
    ((PiLp.continuous_toLp 2 _).measurable.comp
        (Measurable.of_eval fun i ↦ continuous_fst.measurable.comp (measurable_pi_apply i))).prodMk
      ((PiLp.continuous_toLp 2 _).measurable.comp
        (Measurable.of_eval fun i ↦ ((continuous_const.mul continuous_fst).add
          (continuous_const.mul continuous_snd)).measurable.comp (measurable_pi_apply i)))
  have hlaw : (MeasureTheory.stdGaussianMatrixMeasure r n).map
      (fun Z : Matrix (Fin r) (Fin n) ℝ ↦ (Z.toEuclideanLin u, Z.toEuclideanLin v)) =
      ν.map (fun p : Fin r → ℝ × ℝ ↦ (X p, Y p)) := by
    let psi₁ : (Fin r → EuclideanSpace ℝ (Fin n)) → (Fin r → ℝ × ℝ) :=
      fun w i ↦ (⟪e₁, w i⟫_ℝ, ⟪e₂, w i⟫_ℝ)
    have hm_psi₁ : Measurable psi₁ := Measurable.of_eval fun i ↦
      ((continuous_const.inner continuous_id).prodMk
        (continuous_const.inner continuous_id)).measurable.comp (measurable_pi_apply i)
    have hmp_psi₁ : (Measure.pi fun _ : Fin r ↦ stdGaussian (EuclideanSpace ℝ (Fin n))).map psi₁ =
        ν := (measurePreserving_pi _ _ fun _ ↦ ⟨((continuous_const.inner continuous_id).prodMk
          (continuous_const.inner continuous_id)).measurable,
            map_orthonormal_pair_stdGaussian hu he₂ h12⟩).map_eq
    rw [show (fun Z : Matrix (Fin r) (Fin n) ℝ ↦ (Z.toEuclideanLin u, Z.toEuclideanLin v)) =
        (fun p ↦ (X p, Y p)) ∘ (psi₁ ∘ matrixRows) by
      funext Z; refine Prod.ext (toEuclideanLin_eq_inner_matrixRows Z u) ?_
      rw [hv_decomp, map_add, map_smul, map_smul,
        toEuclideanLin_eq_inner_matrixRows Z e₁, toEuclideanLin_eq_inner_matrixRows Z e₂]
      ext i; simp [Y, psi₁],
      ← Measure.map_map hmeas_p (hm_psi₁.comp measurable_matrixRows),
      ← Measure.map_map hm_psi₁ measurable_matrixRows, map_matrixRows_stdGaussianMatrixMeasure,
      hmp_psi₁]
  have hmeas_pair : Measurable (fun q : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r) ↦
      ⟪‖q.1‖⁻¹ • q.1, ‖q.2‖⁻¹ • q.2⟫_ℝ) :=
    continuous_inner.measurable.comp
      ((continuous_fst.measurable.norm.inv.smul continuous_fst.measurable).prodMk
        (continuous_snd.measurable.norm.inv.smul continuous_snd.measurable))
  rw [show (∫ Z : Matrix (Fin r) (Fin n) ℝ, ⟪gaussianSphereProj Z u, gaussianSphereProj Z v⟫_ℝ
      ∂(MeasureTheory.stdGaussianMatrixMeasure r n)) =
      ∫ p : Fin r → ℝ × ℝ, ⟪‖X p‖⁻¹ • X p, ‖Y p‖⁻¹ • Y p⟫_ℝ ∂ν by
    have h1 := integral_map (μ := MeasureTheory.stdGaussianMatrixMeasure r n)
      (((continuous_toEuclideanLin_apply u).prodMk
        (continuous_toEuclideanLin_apply v)).measurable).aemeasurable
      hmeas_pair.aestronglyMeasurable
    rw [hlaw] at h1
    exact h1.symm.trans (integral_map (μ := ν) hmeas_p.aemeasurable
      hmeas_pair.aestronglyMeasurable)]
  let i₀ : Fin r := ⟨0, by omega⟩
  rw [show (∫ p : Fin r → ℝ × ℝ, ⟪‖X p‖⁻¹ • X p, ‖Y p‖⁻¹ • Y p⟫_ℝ ∂ν) =
      ∑ i : Fin r, ∫ p : Fin r → ℝ × ℝ,
        (X p).ofLp i * (Y p).ofLp i * (‖X p‖⁻¹ * ‖Y p‖⁻¹) ∂ν by
    rw [show (fun p : Fin r → ℝ × ℝ ↦ ⟪‖X p‖⁻¹ • X p, ‖Y p‖⁻¹ • Y p⟫_ℝ) =
        fun p ↦ ∑ i : Fin r, (X p).ofLp i * (Y p).ofLp i * (‖X p‖⁻¹ * ‖Y p‖⁻¹) by
      ext p; simp only [inner_smul_left, inner_smul_right, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine integral_finsetSum Finset.univ fun i _ ↦
      Integrable.of_bound (by dsimp [X, Y]; fun_prop) 1 (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_inv, abs_inv, abs_norm, abs_norm]
    exact abs_coord_prod_inv_norm_le_one (X p) (Y p) i]
  simp_rw [show ∀ i : Fin r,
      (∫ p : Fin r → ℝ × ℝ, (X p).ofLp i * (Y p).ofLp i * (‖X p‖⁻¹ * ‖Y p‖⁻¹) ∂ν) =
        ∫ p : Fin r → ℝ × ℝ, (X p).ofLp i₀ * (Y p).ofLp i₀ * (‖X p‖⁻¹ * ‖Y p‖⁻¹) ∂ν from
    fun i ↦ by
      let σ : Fin r ≃ Fin r := Equiv.swap i i₀
      rw [← (measurePreserving_piCongrLeft
        (fun _ : Fin r ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)) σ).integral_comp']
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      let q : Fin r → ℝ × ℝ := MeasurableEquiv.piCongrLeft (fun _ : Fin r ↦ ℝ × ℝ) σ p
      have hq : ∀ j : Fin r, q j = p (σ.symm j) := fun j ↦ by
        simpa [q] using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin r ↦ ℝ × ℝ) σ p
          (σ.symm j)
      have hnormX : ‖X q‖ = ‖X p‖ := by
        simp only [PiLp.norm_eq_of_L2, X, hq]; congr 1
        exact Equiv.sum_comp σ.symm (fun j ↦ ‖(p j).1‖ ^ 2)
      have hnormY : ‖Y q‖ = ‖Y p‖ := by
        simp only [PiLp.norm_eq_of_L2, Y, hq]; congr 1
        exact Equiv.sum_comp σ.symm (fun j ↦ ‖t * (p j).1 + s * (p j).2‖ ^ 2)
      have hcoord : q i = p i₀ := by rw [hq]; simp [σ]
      change (X q).ofLp i * (Y q).ofLp i * (‖X q‖⁻¹ * ‖Y q‖⁻¹) = _
      simp only [X, Y, hcoord, hnormX, hnormY]]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let μ_pos : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hae_pos : ∀ (V : (Fin r → ℝ × ℝ) → EuclideanSpace ℝ (Fin r)),
      Measurable (fun p ↦ (V p).ofLp i₀) → ν.map (fun p ↦ (V p).ofLp i₀) = gaussianReal 0 1 →
      ∀ᵐ p : Fin r → ℝ × ℝ ∂ν, 0 < ‖V p‖ := fun V hmV hmapV ↦ by
    have hae0 : ∀ᵐ p : Fin r → ℝ × ℝ ∂ν, (V p).ofLp i₀ ≠ 0 := by
      rw [ae_iff, show {p | ¬(V p).ofLp i₀ ≠ 0} = (fun p ↦ (V p).ofLp i₀) ⁻¹' ({0} : Set ℝ)
          by ext p; simp, ← Measure.map_apply hmV (measurableSet_singleton 0), hmapV]
      exact gaussianReal_zero_one_singleton_zero
    filter_upwards [hae0] with p hp0; by_contra hle
    exact hp0 (congr_arg (fun w : EuclideanSpace ℝ (Fin r) ↦ w.ofLp i₀)
      (norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg _))))
  have hae_X_pos : ∀ᵐ p : Fin r → ℝ × ℝ ∂ν, 0 < ‖X p‖ := by
    refine hae_pos X (continuous_fst.measurable.comp (measurable_pi_apply i₀)) ?_
    change ν.map (Prod.fst ∘ (fun p : Fin r → ℝ × ℝ ↦ p i₀)) = _
    rw [← Measure.map_map continuous_fst.measurable (measurable_pi_apply i₀),
      (measurePreserving_eval
        (fun _ : Fin r ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)) i₀).map_eq,
      Measure.map_fst_prod]; simp
  have hae_Y_pos : ∀ᵐ p : Fin r → ℝ × ℝ ∂ν, 0 < ‖Y p‖ := by
    let linComb : ℝ × ℝ → ℝ := fun w ↦ t * w.1 + s * w.2
    have hlin : Measurable linComb := by dsimp [linComb]; fun_prop
    refine hae_pos Y (hlin.comp (measurable_pi_apply i₀)) ?_
    change ν.map (linComb ∘ (fun p : Fin r → ℝ × ℝ ↦ p i₀)) = _
    rw [← Measure.map_map hlin (measurable_pi_apply i₀),
      (measurePreserving_eval
        (fun _ : Fin r ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)) i₀).map_eq]
    exact map_linear_comb_gaussianReal_prod hts
  let H : (Fin r → ℝ × ℝ) → ℝ × ℝ → ℝ := fun p q ↦
    (X p).ofLp i₀ * (Y p).ofLp i₀ *
      (Real.exp (-(q.1 ^ 2 * ‖X p‖ ^ 2) / 2) * Real.exp (-(q.2 ^ 2 * ‖Y p‖ ^ 2) / 2))
  have hH_meas : Measurable (Function.uncurry H) := by dsimp [H, X, Y, Function.uncurry]; fun_prop
  have hH_joint : Integrable (Function.uncurry H) (ν.prod (μ_pos.prod μ_pos)) := by
    rw [integrable_prod_iff hH_meas.aestronglyMeasurable]
    refine ⟨?_, Integrable.of_bound
      (hH_meas.aestronglyMeasurable.norm.integral_prod_right') (Real.pi / 2) ?_⟩
    · filter_upwards [hae_X_pos, hae_Y_pos] with p hXp hYp
      exact ((integrableOn_schwinger hXp).mul_prod (integrableOn_schwinger hYp)).const_mul
        ((X p).ofLp i₀ * (Y p).ofLp i₀)
    · filter_upwards [hae_X_pos, hae_Y_pos] with p hXp hYp
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
        show (fun q : ℝ × ℝ ↦ ‖Function.uncurry H (p, q)‖) =
            fun q ↦ |(X p).ofLp i₀ * (Y p).ofLp i₀| *
              (Real.exp (-(q.1 ^ 2 * ‖X p‖ ^ 2) / 2) * Real.exp (-(q.2 ^ 2 * ‖Y p‖ ^ 2) / 2)) by
          ext q; rw [Real.norm_eq_abs]; dsimp [H, Function.uncurry]
          rw [abs_mul, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))],
        integral_const_mul, schwinger_prod_integral hXp hYp]
      have hle1 : |(X p).ofLp i₀ * (Y p).ofLp i₀| * (‖X p‖⁻¹ * ‖Y p‖⁻¹) ≤ 1 := by
        rw [abs_mul]; exact abs_coord_prod_inv_norm_le_one (X p) (Y p) i₀
      nlinarith [Real.pi_pos]
  rw [integral_congr_ae (show (fun p : Fin r → ℝ × ℝ ↦
        (X p).ofLp i₀ * (Y p).ofLp i₀ * (‖X p‖⁻¹ * ‖Y p‖⁻¹)) =ᵐ[ν]
      fun p ↦ (2 / Real.pi) * ∫ q : ℝ × ℝ, H p q ∂(μ_pos.prod μ_pos) by
    filter_upwards [hae_X_pos, hae_Y_pos] with p hXp hYp
    dsimp [H]; rw [integral_const_mul, schwinger_prod_integral hXp hYp]
    field_simp [Real.pi_ne_zero]), integral_const_mul, integral_integral_swap hH_joint]
  simp_rw [show ∀ q : ℝ × ℝ, (∫ p : Fin r → ℝ × ℝ, H p q ∂ν) =
      t * ((1 + q.1 ^ 2) * (1 + q.2 ^ 2) - q.1 ^ 2 * q.2 ^ 2 * t ^ 2) ^
        (-(((r : ℝ) + 2) / 2)) from fun q ↦ by
    let f : Fin r → ℝ × ℝ → ℝ := fun j w ↦
      (if j = i₀ then w.1 * (t * w.1 + s * w.2) else 1) *
        Real.exp (-(q.1 ^ 2 * w.1 ^ 2 + q.2 ^ 2 * (t * w.1 + s * w.2) ^ 2) / 2)
    rw [show (fun p : Fin r → ℝ × ℝ ↦ H p q) = fun p ↦ ∏ j : Fin r, f j (p j) by
      ext p
      have hprod_exp :
          Real.exp (-(q.1 ^ 2 * ‖X p‖ ^ 2) / 2) * Real.exp (-(q.2 ^ 2 * ‖Y p‖ ^ 2) / 2) =
            ∏ j : Fin r, Real.exp (-(q.1 ^ 2 * (p j).1 ^ 2 +
              q.2 ^ 2 * (t * (p j).1 + s * (p j).2) ^ 2) / 2) := by
        rw [← Real.exp_add, ← Real.exp_sum]; congr 1
        rw [show -(q.1 ^ 2 * ‖X p‖ ^ 2) / 2 + -(q.2 ^ 2 * ‖Y p‖ ^ 2) / 2 =
            (-1 / 2 : ℝ) * (q.1 ^ 2 * ‖X p‖ ^ 2 + q.2 ^ 2 * ‖Y p‖ ^ 2) by ring,
          show ‖X p‖ ^ 2 = ∑ j : Fin r, (p j).1 ^ 2 by simp [X, PiLp.norm_sq_eq_of_L2],
          show ‖Y p‖ ^ 2 = ∑ j : Fin r, (t * (p j).1 + s * (p j).2) ^ 2 by
            simp [Y, PiLp.norm_sq_eq_of_L2],
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      dsimp [H, f]; rw [hprod_exp, Finset.prod_mul_distrib, Finset.prod_ite_eq']; simp [X, Y],
      MeasureTheory.integral_fintype_prod_eq_prod f,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      show (∫ w : ℝ × ℝ, f i₀ w ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) =
          t * ((1 + q.1 ^ 2) * (1 + q.2 ^ 2) - q.1 ^ 2 * q.2 ^ 2 * t ^ 2) ^ (-(3 / 2 : ℝ)) by
        rw [show f i₀ = fun w : ℝ × ℝ ↦ w.1 * (t * w.1 + s * w.2) *
          Real.exp (-(q.1 ^ 2 * w.1 ^ 2 + q.2 ^ 2 * (t * w.1 + s * w.2) ^ 2) / 2) by
            ext w; simp [f]]
        exact gaussian_pair_integral_mul_exp hts,
      Finset.prod_congr rfl fun j hj ↦ show
          (∫ w : ℝ × ℝ, f j w ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) =
            ((1 + q.1 ^ 2) * (1 + q.2 ^ 2) - q.1 ^ 2 * q.2 ^ 2 * t ^ 2) ^ (-(1 / 2 : ℝ)) by
        have hj_ne : j ≠ i₀ := Finset.ne_of_mem_erase hj
        rw [show f j = fun w : ℝ × ℝ ↦
          Real.exp (-(q.1 ^ 2 * w.1 ^ 2 + q.2 ^ 2 * (t * w.1 + s * w.2) ^ 2) / 2) by
            ext w; simp [f, hj_ne]]
        exact gaussian_pair_integral_exp hts,
      Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
      Fintype.card_fin]
    let Δ : ℝ := (1 + q.1 ^ 2) * (1 + q.2 ^ 2) - q.1 ^ 2 * q.2 ^ 2 * t ^ 2
    have hΔ : 0 < Δ := gaussian_pair_delta_pos hts
    change t * Δ ^ (-(3 / 2 : ℝ)) * (Δ ^ (-(1 / 2 : ℝ))) ^ (r - 1) =
      t * Δ ^ (-(((r : ℝ) + 2) / 2))
    rw [← Real.rpow_natCast (Δ ^ (-(1 / 2 : ℝ))) (r - 1), ← Real.rpow_mul hΔ.le, mul_assoc,
      ← Real.rpow_add hΔ]
    congr 2; rw [Nat.cast_sub hr]; ring, integral_const_mul]
  rw [show (r : ℝ) * ((2 / Real.pi) * (t * ∫ q : ℝ × ℝ,
        ((1 + q.1 ^ 2) * (1 + q.2 ^ 2) - q.1 ^ 2 * q.2 ^ 2 * t ^ 2) ^ (-(((r : ℝ) + 2) / 2))
        ∂(μ_pos.prod μ_pos))) =
      t * (((2 * (r : ℝ)) / Real.pi) * ∫ q : ℝ × ℝ,
        ((1 + q.1 ^ 2) * (1 + q.2 ^ 2) - q.1 ^ 2 * q.2 ^ 2 * t ^ 2) ^ (-(((r : ℝ) + 2) / 2))
        ∂(μ_pos.prod μ_pos)) by ring,
    schwinger_delta_integral_eq hr ht, sphericalRoundingFunc_eq_mul_ordinaryHypergeometric,
    ordinaryHypergeometric_half_sq_eq_tsum]
  dsimp [t]; ring

private lemma integral_inner_gaussianSphereProj_self {r n : ℕ} (hr : 1 ≤ r)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    ∫ Z : Matrix (Fin r) (Fin n) ℝ, ⟪gaussianSphereProj Z u, gaussianSphereProj Z u⟫_ℝ
        ∂(MeasureTheory.stdGaussianMatrixMeasure r n) = 1 := by
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hae : (fun Z : Matrix (Fin r) (Fin n) ℝ ↦
      ⟪gaussianSphereProj Z u, gaussianSphereProj Z u⟫_ℝ) =ᵐ[
        MeasureTheory.stdGaussianMatrixMeasure r n] fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_norm_gaussianSphereProj_eq_one hr hu_ne] with Z hZ
    rw [real_inner_self_eq_norm_sq, hZ, one_pow]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

private lemma sphericalRoundingGammaFactor_mul_func_one {r : ℕ} (hr : 1 ≤ r) :
    sphericalRoundingGammaFactor r * sphericalRoundingFunc (r : ℝ) 1 = 1 := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  rw [sphericalRoundingFunc_eq_mul_ordinaryHypergeometric, one_mul,
    ordinaryHypergeometric_half_sq_eq_tsum]
  simp_rw [one_pow, mul_one, sphericalRoundingCoeff_eq_ordinaryHypergeometricCoefficient]
  rw [Real.tsum_ordinaryHypergeometricCoefficient (fun k ↦ by positivity) (by linarith),
    show ((r : ℝ) / 2 + 1) - 1 / 2 - 1 / 2 = (r : ℝ) / 2 by ring,
    show ((r : ℝ) / 2 + 1) - 1 / 2 = ((r : ℝ) + 1) / 2 by ring,
    sphericalRoundingGammaFactor, Real.Gamma_add_one (by positivity : (r : ℝ) / 2 ≠ 0)]
  have hG1 : Real.Gamma ((r : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG2 : Real.Gamma (((r : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hr_pos.ne', hG1, hG2]

/-- **Briët–de Oliveira Filho–Vallentin Spherical Gaussian Rounding Identity**: for every rank
`1 ≤ r` and unit vectors `u, v ∈ EuclideanSpace ℝ (Fin n)`, the expected inner product of the
radial Gaussian projections `gaussianSphereProj Z u` and `gaussianSphereProj Z v` equals
`sphericalRoundingGammaFactor r * sphericalRoundingFunc (r : ℝ) ⟪u, v⟫_ℝ`. -/
theorem integral_inner_gaussianSphereProj_eq {r n : ℕ} (hr : 1 ≤ r)
    (u v : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∫ Z : Matrix (Fin r) (Fin n) ℝ, ⟪gaussianSphereProj Z u, gaussianSphereProj Z v⟫_ℝ
        ∂(MeasureTheory.stdGaussianMatrixMeasure r n) =
      sphericalRoundingGammaFactor r * sphericalRoundingFunc (r : ℝ) ⟪u, v⟫_ℝ := by
  have habs_le : |⟪u, v⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm u v).trans (by rw [hu, hv, mul_one])
  rcases lt_or_eq_of_le habs_le with ht_lt | ht_eq
  · exact integral_inner_gaussianSphereProj_eq_of_abs_lt_one hr hu hv ht_lt
  · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp ht_eq with ht1 | htm1
    · have hvu : v = u := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
        rw [norm_sub_sq_real, hu, hv, real_inner_comm, ht1]; ring)))
      subst hvu; rw [real_inner_self_eq_norm_sq, hu, one_pow,
        integral_inner_gaussianSphereProj_self hr hu, sphericalRoundingGammaFactor_mul_func_one hr]
    · have hvu : v = -u := eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
        rw [norm_add_sq_real, hu, hv, real_inner_comm, htm1]; ring)))
      subst hvu; simp only [gaussianSphereProj_neg_right, inner_neg_right, integral_neg,
        sphericalRoundingFunc_neg, mul_neg]
      rw [integral_inner_gaussianSphereProj_self hr hu, real_inner_self_eq_norm_sq, hu, one_pow,
        sphericalRoundingGammaFactor_mul_func_one hr]

/-- Hypergeometric form of the spherical Gaussian rounding identity. -/
theorem integral_inner_gaussianSphereProj_eq_ordinaryHypergeometric {r n : ℕ} (hr : 1 ≤ r)
    (u v : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∫ Z : Matrix (Fin r) (Fin n) ℝ, ⟪gaussianSphereProj Z u, gaussianSphereProj Z v⟫_ℝ
        ∂(MeasureTheory.stdGaussianMatrixMeasure r n) =
      sphericalRoundingGammaFactor r * ⟪u, v⟫_ℝ *
        ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) ((r : ℝ) / 2 + 1) (⟪u, v⟫_ℝ ^ 2) := by
  rw [integral_inner_gaussianSphereProj_eq hr u v hu hv,
    sphericalRoundingFunc_eq_mul_ordinaryHypergeometric]; ring

/-- Upper bound `≤ sphericalRoundingGammaFactor r * ⟪u, v⟫_ℝ` whenever `⟪u, v⟫_ℝ ≤ 0`. -/
theorem integral_inner_gaussianSphereProj_le_of_inner_nonpos {r n : ℕ} (hr : 1 ≤ r)
    (u v : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ ≤ 0) :
    (∫ Z : Matrix (Fin r) (Fin n) ℝ, ⟪gaussianSphereProj Z u, gaussianSphereProj Z v⟫_ℝ
        ∂(MeasureTheory.stdGaussianMatrixMeasure r n)) ≤
      sphericalRoundingGammaFactor r * ⟪u, v⟫_ℝ := by
  rw [integral_inner_gaussianSphereProj_eq hr u v hu hv]
  have hlow : -1 ≤ ⟪u, v⟫_ℝ := (abs_le.mp ((abs_real_inner_le_norm u v).trans
    (by rw [hu, hv, mul_one]))).1
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  exact mul_le_mul_of_nonneg_left (sphericalRoundingFunc_le_self hr_pos hlow huv)
    (sphericalRoundingGammaFactor_pos hr).le

/-- At rank `r = 1`, `gaussianSphereProj Z u 0 = Real.sign (Z.toEuclideanLin u 0)`. -/
theorem gaussianSphereProj_one_apply {n : ℕ} (Z : Matrix (Fin 1) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    gaussianSphereProj Z u 0 = Real.sign (Z.toEuclideanLin u 0) := by
  dsimp [gaussianSphereProj]
  have hnorm : ‖Z.toEuclideanLin u‖ = |Z.toEuclideanLin u 0| := by
    rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]
  change ‖Z.toEuclideanLin u‖⁻¹ * (Z.toEuclideanLin u).ofLp 0 =
    Real.sign ((Z.toEuclideanLin u).ofLp 0)
  rw [hnorm]; set x : ℝ := (Z.toEuclideanLin u).ofLp 0
  rcases lt_trichotomy x 0 with hx | hx0 | hx
  · rw [abs_of_neg hx, Real.sign_of_neg hx, ← neg_inv, neg_mul, inv_mul_cancel₀ hx.ne]
  · simp [hx0]
  · rw [abs_of_pos hx, Real.sign_of_pos hx, inv_mul_cancel₀ hx.ne']

/-- At rank `r = 1`, `⟪gaussianSphereProj Z u, gaussianSphereProj Z v⟫_ℝ` equals
`Real.sign (Z.toEuclideanLin u 0) * Real.sign (Z.toEuclideanLin v 0)`. -/
theorem inner_gaussianSphereProj_one_eq_sign_mul_sign {n : ℕ} (Z : Matrix (Fin 1) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪gaussianSphereProj Z u, gaussianSphereProj Z v⟫_ℝ =
      Real.sign (Z.toEuclideanLin u 0) * Real.sign (Z.toEuclideanLin v 0) := by
  simp only [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    RCLike.inner_apply, conj_trivial]
  change gaussianSphereProj Z v 0 * gaussianSphereProj Z u 0 = _
  rw [gaussianSphereProj_one_apply, gaussianSphereProj_one_apply, mul_comm]

/-- **Grothendieck's Arcsine Identity**: at rank `r = 1`, the expected inner product of
`gaussianSphereProj Z u` and `gaussianSphereProj Z v` is `(2 / Real.pi) * Real.arcsin ⟪u, v⟫_ℝ`. -/
theorem integral_inner_gaussianSphereProj_one_eq_arcsin {n : ℕ}
    (u v : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∫ Z : Matrix (Fin 1) (Fin n) ℝ, ⟪gaussianSphereProj Z u, gaussianSphereProj Z v⟫_ℝ
        ∂(MeasureTheory.stdGaussianMatrixMeasure 1 n) = (2 / Real.pi) * Real.arcsin ⟪u, v⟫_ℝ := by
  rw [integral_inner_gaussianSphereProj_eq le_rfl u v hu hv, sphericalRoundingGammaFactor_one]
  norm_num; rw [sphericalRoundingFunc_one_eq_arcsin ((abs_real_inner_le_norm u v).trans
    (by rw [hu, hv, mul_one]))]

/-- Sign-product formulation of Grothendieck's arcsine identity at rank `r = 1`. -/
theorem integral_sign_mul_sign_stdGaussianMatrixMeasure_one_eq_arcsin {n : ℕ}
    (u v : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∫ Z : Matrix (Fin 1) (Fin n) ℝ,
        Real.sign (Z.toEuclideanLin u 0) * Real.sign (Z.toEuclideanLin v 0)
        ∂(MeasureTheory.stdGaussianMatrixMeasure 1 n) = (2 / Real.pi) * Real.arcsin ⟪u, v⟫_ℝ := by
  simp_rw [← inner_gaussianSphereProj_one_eq_sign_mul_sign]
  exact integral_inner_gaussianSphereProj_one_eq_arcsin u v hu hv

/-- Rank `r = 1` upper bound `(2 / Real.pi) * ⟪u, v⟫_ℝ` when `⟪u, v⟫_ℝ ≤ 0`. -/
theorem integral_inner_gaussianSphereProj_one_le_of_inner_nonpos {n : ℕ}
    (u v : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ ≤ 0) :
    (∫ Z : Matrix (Fin 1) (Fin n) ℝ, ⟪gaussianSphereProj Z u, gaussianSphereProj Z v⟫_ℝ
        ∂(MeasureTheory.stdGaussianMatrixMeasure 1 n)) ≤ (2 / Real.pi) * ⟪u, v⟫_ℝ := by
  simpa [sphericalRoundingGammaFactor_one] using
    integral_inner_gaussianSphereProj_le_of_inner_nonpos (r := 1) le_rfl u v hu hv huv

/-- Rank `r = 2` specialization of the spherical Gaussian rounding identity. -/
theorem integral_inner_gaussianSphereProj_two {n : ℕ}
    (u v : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∫ Z : Matrix (Fin 2) (Fin n) ℝ, ⟪gaussianSphereProj Z u, gaussianSphereProj Z v⟫_ℝ
        ∂(MeasureTheory.stdGaussianMatrixMeasure 2 n) =
      (Real.pi / 4) * sphericalRoundingFunc 2 ⟪u, v⟫_ℝ := by
  simpa [sphericalRoundingGammaFactor_two] using
    integral_inner_gaussianSphereProj_eq (r := 2) (by decide) u v hu hv

/-- Rank `r = 2` upper bound `(Real.pi / 4) * ⟪u, v⟫_ℝ` when `⟪u, v⟫_ℝ ≤ 0`. -/
theorem integral_inner_gaussianSphereProj_two_le_of_inner_nonpos {n : ℕ}
    (u v : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ ≤ 0) :
    (∫ Z : Matrix (Fin 2) (Fin n) ℝ, ⟪gaussianSphereProj Z u, gaussianSphereProj Z v⟫_ℝ
        ∂(MeasureTheory.stdGaussianMatrixMeasure 2 n)) ≤ (Real.pi / 4) * ⟪u, v⟫_ℝ := by
  simpa [sphericalRoundingGammaFactor_two] using
    integral_inner_gaussianSphereProj_le_of_inner_nonpos (r := 2) (by decide) u v hu hv huv

/-- Rank `r = 3` specialization of the spherical Gaussian rounding identity. -/
theorem integral_inner_gaussianSphereProj_three {n : ℕ}
    (u v : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∫ Z : Matrix (Fin 3) (Fin n) ℝ, ⟪gaussianSphereProj Z u, gaussianSphereProj Z v⟫_ℝ
        ∂(MeasureTheory.stdGaussianMatrixMeasure 3 n) =
      (8 / (3 * Real.pi)) * sphericalRoundingFunc 3 ⟪u, v⟫_ℝ := by
  simpa [sphericalRoundingGammaFactor_three] using
    integral_inner_gaussianSphereProj_eq (r := 3) (by decide) u v hu hv

/-- Rank `r = 3` upper bound `(8 / (3 * Real.pi)) * ⟪u, v⟫_ℝ` when `⟪u, v⟫_ℝ ≤ 0`. -/
theorem integral_inner_gaussianSphereProj_three_le_of_inner_nonpos {n : ℕ}
    (u v : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ ≤ 0) :
    (∫ Z : Matrix (Fin 3) (Fin n) ℝ, ⟪gaussianSphereProj Z u, gaussianSphereProj Z v⟫_ℝ
        ∂(MeasureTheory.stdGaussianMatrixMeasure 3 n)) ≤ (8 / (3 * Real.pi)) * ⟪u, v⟫_ℝ := by
  simpa [sphericalRoundingGammaFactor_three] using
    integral_inner_gaussianSphereProj_le_of_inner_nonpos (r := 3) (by decide) u v hu hv huv

end SphericalRounding

end ProbabilityTheory
