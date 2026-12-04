module

public import PaperLib.Probability.AntiConcentration.KolmogorovRogozin
public import PaperLib.Probability.RandomMatrix.Discrete.QuantileMixture
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Cosine Phase Subadditivity, Box Wiener Limits, and Sublevel Density Bounds

This module establishes the Fourier-analytic foundations for relative anti-concentration of
three-point discrete random walks on linear subspaces:
1. Square-root subadditivity $\sqrt{f(\theta + \eta)} \le \sqrt{f(\theta)} + \sqrt{f(\eta)}$ of the
   cosine-increment phase functional $f(\theta) = \sum_{j=1}^n (1 - \cos \theta_j)$, together with
   pointwise upper and lower Gaussian-type bounds for general and symmetric three-point
   characteristic functions (`ProbabilityTheory.cubeCosineSum_le_exp`,
   `ProbabilityTheory.cubeCosineSum_symm_ge_exp`).
2. The multi-dimensional Wiener cosine limit on $[-T, T]^r$
   (`ProbabilityTheory.tendsto_box_cosine_average_eq_zero_prob`), expressing the exact
   kernel-hitting probability $\mathbb{P}(L(Y) = 0)$ of a finite three-point ensemble as the
   $T \to \infty$ average of `ProbabilityTheory.cubeCosineSum` over `ProbabilityTheory.boxCube`.
3. A one-dimensional phase sublevel Lebesgue density bound
   (`ProbabilityTheory.exists_large_period_sublevel_le`) derived by combining the single-scale
   Kolmogorov--Rogozin inequality with the 1D Wiener limit.

## Main declarations

- `ProbabilityTheory.cosinePhaseSum`, `ProbabilityTheory.sqrt_cosinePhaseSum_add_le`,
  `ProbabilityTheory.cosinePhaseSum_add_le`: cosine phase functional and square-root subadditivity.
- `ProbabilityTheory.cubeCosineSum`, `ProbabilityTheory.cubeCosineSum_le_exp`,
  `ProbabilityTheory.cubeCosineSum_symm_ge_exp`: finite-cube cosine expectation and exponential
  phase comparison inequalities.
- `ProbabilityTheory.boxCube`, `ProbabilityTheory.tendsto_box_cosine_average_eq_zero_prob`:
  multi-dimensional Wiener box cosine identity for $\mathbb{P}(L(Y) = 0)$.
- `ProbabilityTheory.exists_large_period_sublevel_le`: uniform Lebesgue measure bound on
  $\{t \in [0, P) : f(t v) \le 16 U_0\}$ when $|\mathrm{supp}(v)| \ge s_0$.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Phase Subadditivity and Three-Point Characteristic Bounds -/

section PhaseInequalities

/-- Sum of cosine phase increments $\sum_{j} (1 - \cos(\theta_j))$ over `Fin n`. -/
noncomputable def cosinePhaseSum {n : ℕ} (θ : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, (1 - Real.cos (θ j))

/-- Definitional unfolding of `ProbabilityTheory.cosinePhaseSum`. -/
lemma cosinePhaseSum_def {n : ℕ} (θ : Fin n → ℝ) :
    cosinePhaseSum θ = ∑ j : Fin n, (1 - Real.cos (θ j)) := rfl

lemma cosinePhaseSum_nonneg {n : ℕ} (θ : Fin n → ℝ) : 0 ≤ cosinePhaseSum θ :=
  Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (Real.cos_le_one (θ j))

@[simp]
lemma cosinePhaseSum_zero (n : ℕ) : cosinePhaseSum (0 : Fin n → ℝ) = 0 := by
  simp [cosinePhaseSum]

lemma cosinePhaseSum_neg {n : ℕ} (θ : Fin n → ℝ) :
    cosinePhaseSum (-θ) = cosinePhaseSum θ := by
  simp [cosinePhaseSum, Real.cos_neg]

private lemma one_sub_cos_eq_two_sin_sq (t : ℝ) :
    1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
  have h : t = 2 * (t / 2) := by ring
  conv_lhs => rw [h, Real.cos_two_mul']
  linarith [Real.cos_sq_add_sin_sq (t / 2)]

lemma one_sub_cos_le_sq (t : ℝ) : 1 - Real.cos t ≤ t ^ 2 := by
  rw [one_sub_cos_eq_two_sin_sq]
  have hsin : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
    rw [← sq_abs, ← sq_abs (t / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  nlinarith

private lemma sqrt_one_sub_cos_add_le (x y : ℝ) :
    Real.sqrt (1 - Real.cos (x + y)) ≤
      Real.sqrt (1 - Real.cos x) + Real.sqrt (1 - Real.cos y) := by
  rw [one_sub_cos_eq_two_sin_sq (x + y), one_sub_cos_eq_two_sin_sq x,
    one_sub_cos_eq_two_sin_sq y]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 2)
  have hsplit : (x + y) / 2 = x / 2 + y / 2 := by ring
  rw [hsplit, Real.sin_add]
  calc
    |Real.sin (x / 2) * Real.cos (y / 2) + Real.cos (x / 2) * Real.sin (y / 2)|
      ≤ |Real.sin (x / 2) * Real.cos (y / 2)| + |Real.cos (x / 2) * Real.sin (y / 2)| :=
        abs_add_le _ _
    _ = |Real.sin (x / 2)| * |Real.cos (y / 2)| + |Real.cos (x / 2)| * |Real.sin (y / 2)| := by
        rw [abs_mul, abs_mul]
    _ ≤ |Real.sin (x / 2)| * 1 + 1 * |Real.sin (y / 2)| := by
        gcongr
        · exact Real.abs_cos_le_one _
        · exact Real.abs_cos_le_one _
    _ = |Real.sin (x / 2)| + |Real.sin (y / 2)| := by ring

/-- **Square-root subadditivity of `cosinePhaseSum`**:
$\sqrt{f(\theta + \eta)} \le \sqrt{f(\theta)} + \sqrt{f(\eta)}$. -/
lemma sqrt_cosinePhaseSum_add_le {n : ℕ} (θ η : Fin n → ℝ) :
    Real.sqrt (cosinePhaseSum (θ + η)) ≤
      Real.sqrt (cosinePhaseSum θ) + Real.sqrt (cosinePhaseSum η) := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  let a : Fin n → ℝ := fun j ↦ Real.sqrt (1 - Real.cos (θ j))
  let b : Fin n → ℝ := fun j ↦ Real.sqrt (1 - Real.cos (η j))
  have ha_sq : ∀ j, a j ^ 2 = 1 - Real.cos (θ j) :=
    fun j ↦ Real.sq_sqrt (sub_nonneg.mpr (Real.cos_le_one _))
  have hb_sq : ∀ j, b j ^ 2 = 1 - Real.cos (η j) :=
    fun j ↦ Real.sq_sqrt (sub_nonneg.mpr (Real.cos_le_one _))
  have hterm : ∀ j, 1 - Real.cos (θ j + η j) ≤ a j ^ 2 + b j ^ 2 + 2 * (a j * b j) := fun j ↦ by
    have h1 := sqrt_one_sub_cos_add_le (θ j) (η j)
    have h2 : (Real.sqrt (1 - Real.cos (θ j + η j))) ^ 2 ≤ (a j + b j) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [Real.sq_sqrt (sub_nonneg.mpr (Real.cos_le_one _))] at h2
    linarith [h2]
  have hsum_le : cosinePhaseSum (θ + η) ≤
      cosinePhaseSum θ + cosinePhaseSum η + 2 * ∑ j : Fin n, a j * b j := by
    calc
      cosinePhaseSum (θ + η) = ∑ j : Fin n, (1 - Real.cos (θ j + η j)) := rfl
      _ ≤ ∑ j : Fin n, (a j ^ 2 + b j ^ 2 + 2 * (a j * b j)) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = ∑ j, a j ^ 2 + ∑ j, b j ^ 2 + 2 * ∑ j, a j * b j := by
          simp [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = cosinePhaseSum θ + cosinePhaseSum η + 2 * ∑ j, a j * b j := by
          simp_rw [ha_sq, hb_sq]; rfl
  have hcs_sq : (∑ j : Fin n, a j * b j) ^ 2 ≤ cosinePhaseSum θ * cosinePhaseSum η := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    simpa only [ha_sq, hb_sq, cosinePhaseSum] using h
  have hcs : ∑ j : Fin n, a j * b j ≤
      Real.sqrt (cosinePhaseSum θ) * Real.sqrt (cosinePhaseSum η) := by
    have h1 := Real.sqrt_le_sqrt hcs_sq
    rw [Real.sqrt_sq (Finset.sum_nonneg fun j _ ↦ by positivity),
      Real.sqrt_mul (cosinePhaseSum_nonneg θ)] at h1
    exact h1
  have hrhs : (Real.sqrt (cosinePhaseSum θ) + Real.sqrt (cosinePhaseSum η)) ^ 2 =
      cosinePhaseSum θ + cosinePhaseSum η +
        2 * (Real.sqrt (cosinePhaseSum θ) * Real.sqrt (cosinePhaseSum η)) := by
    nlinarith [Real.sq_sqrt (cosinePhaseSum_nonneg θ), Real.sq_sqrt (cosinePhaseSum_nonneg η)]
  linarith

lemma cosinePhaseSum_add_le {n : ℕ} {θ η : Fin n → ℝ} {A B : ℝ}
    (hθ : cosinePhaseSum θ ≤ A) (hη : cosinePhaseSum η ≤ B) :
    cosinePhaseSum (θ + η) ≤ (Real.sqrt A + Real.sqrt B) ^ 2 := by
  have h1 : Real.sqrt (cosinePhaseSum (θ + η)) ≤ Real.sqrt A + Real.sqrt B :=
    (sqrt_cosinePhaseSum_add_le θ η).trans
      (add_le_add (Real.sqrt_le_sqrt hθ) (Real.sqrt_le_sqrt hη))
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  rwa [Real.sq_sqrt (cosinePhaseSum_nonneg _)] at h2

private lemma exp_neg_two_mul_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have hq : 1 + 2 * u + (2 * u) ^ 2 / 2 ≤ Real.exp (2 * u) :=
    Real.quadratic_le_exp_of_nonneg (by positivity)
  have hpoly : 1 ≤ (1 - u) * (1 + 2 * u + (2 * u) ^ 2 / 2) := by nlinarith
  have hmul : 1 ≤ (1 - u) * Real.exp (2 * u) :=
    hpoly.trans (mul_le_mul_of_nonneg_left hq (by linarith))
  have hexp_pos : 0 < Real.exp (-2 * u) := Real.exp_pos _
  have hprod := mul_le_mul_of_nonneg_left hmul hexp_pos.le
  have hcancel : Real.exp (-2 * u) * ((1 - u) * Real.exp (2 * u)) = 1 - u := by
    calc
      Real.exp (-2 * u) * ((1 - u) * Real.exp (2 * u))
        = (1 - u) * (Real.exp (-2 * u) * Real.exp (2 * u)) := by ring
      _ = (1 - u) * Real.exp (-2 * u + 2 * u) := by rw [← Real.exp_add]
      _ = 1 - u := by simp
  linarith

private noncomputable def threePointChar (α z a c θ : ℝ) : ℂ :=
  ∑ k : Fin 3, (threePointWeight α k : ℂ) * Complex.exp (↑(θ * threePointEval z a c k) * Complex.I)

private lemma norm_threePointChar_le_exp {α : ℝ} (hα0 : 0 ≤ α) (hα1 : 2 * α ≤ 1)
    (z a c θ : ℝ) :
    ‖threePointChar α z a c θ‖ ≤ Real.exp (-α ^ 2 * (1 - Real.cos (θ * (c - a)))) := by
  let u₁ : ℝ := θ * (a - z)
  let u₂ : ℝ := θ * (c - z)
  let w : ℂ := ((1 - 2 * α : ℝ) : ℂ) + (α : ℂ) * Complex.exp (↑u₁ * Complex.I) +
    (α : ℂ) * Complex.exp (↑u₂ * Complex.I)
  have hfactor : threePointChar α z a c θ = Complex.exp (↑(θ * z) * Complex.I) * w := by
    simp only [threePointChar, Fin.sum_univ_three, threePointWeight_zero, threePointWeight_one,
      threePointWeight_two, threePointEval_zero, threePointEval_one, threePointEval_two, w]
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc]
    have he1 : Complex.exp (↑(θ * z) * Complex.I) * (α : ℂ) * Complex.exp (↑u₁ * Complex.I) =
        (α : ℂ) * Complex.exp (↑(θ * a) * Complex.I) := by
      rw [mul_comm (Complex.exp _) (α : ℂ), mul_assoc, ← Complex.exp_add]
      congr 2; push_cast [u₁]; ring
    have he2 : Complex.exp (↑(θ * z) * Complex.I) * (α : ℂ) * Complex.exp (↑u₂ * Complex.I) =
        (α : ℂ) * Complex.exp (↑(θ * c) * Complex.I) := by
      rw [mul_comm (Complex.exp _) (α : ℂ), mul_assoc, ← Complex.exp_add]
      congr 2; push_cast [u₂]; ring
    rw [he1, he2]; ring
  have hnorm_eq : ‖threePointChar α z a c θ‖ ^ 2 = Complex.normSq w := by
    rw [hfactor, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.sq_norm]
  have hre : w.re = (1 - 2 * α) + α * Real.cos u₁ + α * Real.cos u₂ := by
    simp [w, Complex.exp_ofReal_mul_I_re]
  have him : w.im = α * Real.sin u₁ + α * Real.sin u₂ := by
    simp [w, Complex.exp_ofReal_mul_I_im]
  have hnormSq : Complex.normSq w ≤ 1 - 2 * α ^ 2 * (1 - Real.cos (θ * (c - a))) := by
    rw [Complex.normSq_apply, hre, him]
    have h1 : Real.cos u₁ ^ 2 + Real.sin u₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq u₁
    have h2 : Real.cos u₂ ^ 2 + Real.sin u₂ ^ 2 = 1 := Real.cos_sq_add_sin_sq u₂
    have hdiff : u₂ - u₁ = θ * (c - a) := by dsimp [u₁, u₂]; ring
    have hcos_sub : Real.cos u₂ * Real.cos u₁ + Real.sin u₂ * Real.sin u₁ =
        Real.cos (θ * (c - a)) := by
      rw [← hdiff, Real.cos_sub]
    have hc1 : Real.cos u₁ ≤ 1 := Real.cos_le_one u₁
    have hc2 : Real.cos u₂ ≤ 1 := Real.cos_le_one u₂
    have hnonneg : 0 ≤ 2 * α * (1 - 2 * α) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hexp_sq : 1 - 2 * α ^ 2 * (1 - Real.cos (θ * (c - a))) ≤
      (Real.exp (-α ^ 2 * (1 - Real.cos (θ * (c - a))))) ^ 2 := by
    have hle := Real.add_one_le_exp (-2 * α ^ 2 * (1 - Real.cos (θ * (c - a))))
    have hsq : Real.exp (-2 * α ^ 2 * (1 - Real.cos (θ * (c - a)))) =
        (Real.exp (-α ^ 2 * (1 - Real.cos (θ * (c - a))))) ^ 2 := by
      rw [pow_two (Real.exp _), ← Real.exp_add]
      congr 1; ring
    linarith
  have hsq_le : ‖threePointChar α z a c θ‖ ^ 2 ≤
      (Real.exp (-α ^ 2 * (1 - Real.cos (θ * (c - a))))) ^ 2 := by
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (Real.exp_nonneg _)] at hsqrt

private lemma threePointChar_symm_eq (α d θ : ℝ) :
    threePointChar α 0 (-d) d θ = ((1 - 2 * α * (1 - Real.cos (θ * d)) : ℝ) : ℂ) := by
  simp only [threePointChar, Fin.sum_univ_three, threePointWeight_zero, threePointWeight_one,
    threePointWeight_two, threePointEval_zero, threePointEval_one, threePointEval_two, mul_zero,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  have hneg : ((θ * -d : ℝ) : ℂ) * Complex.I = ↑(-(θ * d)) * Complex.I := by
    push_cast; ring
  rw [hneg]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    ring

/-- Finite-cube cosine expectation $\sum_\kappa (\prod_j w_\alpha(\kappa_j)) \cos(\sum_j \theta_j
E_{z_j, a_j, c_j}(\kappa_j))$. -/
noncomputable def cubeCosineSum {n : ℕ} (α : ℝ) (z a c θ : Fin n → ℝ) : ℝ :=
  ∑ κ : Fin n → Fin 3,
    (∏ j : Fin n, threePointWeight α (κ j)) *
      Real.cos (∑ j : Fin n, θ j * threePointEval (z j) (a j) (c j) (κ j))

/-- Definitional unfolding of `ProbabilityTheory.cubeCosineSum`. -/
lemma cubeCosineSum_def {n : ℕ} (α : ℝ) (z a c θ : Fin n → ℝ) :
    cubeCosineSum α z a c θ =
      ∑ κ : Fin n → Fin 3,
        (∏ j : Fin n, threePointWeight α (κ j)) *
          Real.cos (∑ j : Fin n, θ j * threePointEval (z j) (a j) (c j) (κ j)) := rfl

private lemma cubeCosineSum_eq_re_prod {n : ℕ} (α : ℝ) (z a c θ : Fin n → ℝ) :
    cubeCosineSum α z a c θ = (∏ j : Fin n, threePointChar α (z j) (a j) (c j) (θ j)).re := by
  simp only [threePointChar]
  rw [Fintype.prod_sum]
  have hterm : ∀ κ : Fin n → Fin 3,
      (∏ j : Fin n, (threePointWeight α (κ j) : ℂ) *
        Complex.exp (↑(θ j * threePointEval (z j) (a j) (c j) (κ j)) * Complex.I)) =
      ((∏ j : Fin n, threePointWeight α (κ j) : ℝ) : ℂ) *
        Complex.exp (↑(∑ j : Fin n, θ j * threePointEval (z j) (a j) (c j) (κ j)) * Complex.I) := by
    intro κ
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
    congr 1
    · simp
    · congr 1
      simp [Finset.sum_mul]
  simp_rw [hterm]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- Pointwise upper bound on `cubeCosineSum` by $\exp(-\alpha^2 f(\theta \cdot (c - a)))$. -/
lemma cubeCosineSum_le_exp {n : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : 2 * α ≤ 1)
    (z a c θ : Fin n → ℝ) :
    cubeCosineSum α z a c θ ≤
      Real.exp (-α ^ 2 * cosinePhaseSum (fun j ↦ θ j * (c j - a j))) := by
  rw [cubeCosineSum_eq_re_prod]
  calc
    (∏ j : Fin n, threePointChar α (z j) (a j) (c j) (θ j)).re
      ≤ ‖∏ j : Fin n, threePointChar α (z j) (a j) (c j) (θ j)‖ := Complex.re_le_norm _
    _ = ∏ j : Fin n, ‖threePointChar α (z j) (a j) (c j) (θ j)‖ := norm_prod _ _
    _ ≤ ∏ j : Fin n, Real.exp (-α ^ 2 * (1 - Real.cos (θ j * (c j - a j)))) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          (fun j _ ↦ norm_threePointChar_le_exp hα0 hα1 (z j) (a j) (c j) (θ j))
    _ = Real.exp (∑ j : Fin n, (-α ^ 2 * (1 - Real.cos (θ j * (c j - a j))))) :=
        (Real.exp_sum _ _).symm
    _ = Real.exp (-α ^ 2 * cosinePhaseSum (fun j ↦ θ j * (c j - a j))) := by
        rw [← Finset.mul_sum]; rfl

lemma cubeCosineSum_symm_eq_prod {n : ℕ} (α : ℝ) (d θ : Fin n → ℝ) :
    cubeCosineSum α 0 (-d) d θ =
      ∏ j : Fin n, (1 - 2 * α * (1 - Real.cos (θ j * d j))) := by
  rw [cubeCosineSum_eq_re_prod]
  simp_rw [Pi.zero_apply, Pi.neg_apply, threePointChar_symm_eq]
  norm_cast

/-- Pointwise lower bound on the symmetric `cubeCosineSum` by $\exp(-4 \alpha f(\theta \cdot d))$
when $0 \le \alpha \le 1/8$. -/
lemma cubeCosineSum_symm_ge_exp {n : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα8 : α ≤ 1 / 8)
    (d θ : Fin n → ℝ) :
    Real.exp (-4 * α * cosinePhaseSum (fun j ↦ θ j * d j)) ≤
      cubeCosineSum α 0 (-d) d θ := by
  rw [cubeCosineSum_symm_eq_prod]
  have hfactor : ∀ j : Fin n,
      Real.exp (-4 * α * (1 - Real.cos (θ j * d j))) ≤
        1 - 2 * α * (1 - Real.cos (θ j * d j)) := fun j ↦ by
    have hcos_ge : -1 ≤ Real.cos (θ j * d j) := Real.neg_one_le_cos _
    have hcos_le : Real.cos (θ j * d j) ≤ 1 := Real.cos_le_one _
    have hu0 : 0 ≤ 2 * α * (1 - Real.cos (θ j * d j)) := by nlinarith
    have hu1 : 2 * α * (1 - Real.cos (θ j * d j)) ≤ 1 / 2 := by nlinarith
    have hexp := exp_neg_two_mul_le_one_sub hu0 hu1
    have heq : -2 * (2 * α * (1 - Real.cos (θ j * d j))) =
        -4 * α * (1 - Real.cos (θ j * d j)) := by ring
    rwa [heq] at hexp
  calc
    Real.exp (-4 * α * cosinePhaseSum (fun j ↦ θ j * d j))
      = Real.exp (∑ j : Fin n, (-4 * α * (1 - Real.cos (θ j * d j)))) := by
          rw [← Finset.mul_sum]; rfl
    _ = ∏ j : Fin n, Real.exp (-4 * α * (1 - Real.cos (θ j * d j))) := Real.exp_sum _ _
    _ ≤ ∏ j : Fin n, (1 - 2 * α * (1 - Real.cos (θ j * d j))) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Real.exp_nonneg _) (fun j _ ↦ hfactor j)

end PhaseInequalities

/-! ### Multi-Dimensional Box Wiener Cosine Identity -/

section WienerBoxLimit

/-- Centered $r$-dimensional cube $[-T, T]^r \subseteq (\mathrm{Fin}\, r \to \mathbb{R})$. -/
def boxCube (r : ℕ) (T : ℝ) : Set (Fin r → ℝ) :=
  Set.univ.pi fun _ : Fin r ↦ Icc (-T) T

lemma measurableSet_boxCube (r : ℕ) (T : ℝ) : MeasurableSet (boxCube r T) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

lemma isCompact_boxCube (r : ℕ) (T : ℝ) : IsCompact (boxCube r T) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

lemma volume_boxCube (r : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    volume (boxCube r T) = ENNReal.ofReal ((2 * T) ^ r) := by
  unfold boxCube
  change Measure.pi (fun _ : Fin r ↦ (volume : Measure ℝ)) (Set.univ.pi fun _ ↦ Icc (-T) T) = _
  rw [Measure.pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, two_mul, Finset.prod_const, Finset.card_fin,
    ENNReal.ofReal_pow (by linarith : 0 ≤ T + T)]

private lemma norm_setIntegral_cexp_Icc_le {T : ℝ} (hT : 0 < T) (y : ℝ) :
    ‖∫ θ in Icc (-T) T, Complex.exp (↑(θ * y) * Complex.I)‖ ≤ 2 * T := by
  calc
    ‖∫ θ in Icc (-T) T, Complex.exp (↑(θ * y) * Complex.I)‖
      ≤ ∫ θ in Icc (-T) T, ‖Complex.exp (↑(θ * y) * Complex.I)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ _θ in Icc (-T) T, (1 : ℝ) := by
        simp_rw [Complex.norm_exp_ofReal_mul_I]
    _ = volume.real (Icc (-T) T) := by simp
    _ = 2 * T := by
        rw [Measure.real, Real.volume_Icc, sub_neg_eq_add,
          ENNReal.toReal_ofReal (by linarith)]
        ring

private lemma norm_setIntegral_cexp_Icc_le_inv {T : ℝ} (hT : 0 < T) {y : ℝ} (hy : y ≠ 0) :
    ‖∫ θ in Icc (-T) T, Complex.exp (↑(θ * y) * Complex.I)‖ ≤ 2 / |y| := by
  have hab : -T ≤ T := by linarith
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  let c₀ : ℂ := (y : ℂ) * Complex.I
  have hc₀_norm : ‖c₀‖ = |y| := by simp [c₀]
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0
    have := congr_arg Norm.norm h0
    simp [hc₀_norm, hy] at this
  let F : ℝ → ℂ := fun θ ↦ Complex.exp (↑(θ * y) * Complex.I) / c₀
  have hderiv : ∀ θ ∈ uIcc (-T) T,
      HasDerivAt F (Complex.exp (↑(θ * y) * Complex.I)) θ := fun θ _ ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ ((t * y : ℝ) : ℂ) * Complex.I) c₀ θ := by
      simpa [c₀, one_mul] using
        (((hasDerivAt_id θ).mul_const y).ofReal_comp).mul_const Complex.I
    have hd2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (↑(t * y) * Complex.I))
        (Complex.exp (↑(θ * y) * Complex.I) * c₀) θ := hd1.cexp
    simpa [F, mul_div_cancel_right₀ _ hc₀_ne] using hd2.div_const c₀
  have hcont_exp : Continuous (fun θ : ℝ ↦ Complex.exp (↑(θ * y) * Complex.I)) := by fun_prop
  have hint : IntervalIntegrable (fun θ : ℝ ↦ Complex.exp (↑(θ * y) * Complex.I))
      volume (-T) T := hcont_exp.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hFT : ‖F T‖ = 1 / |y| := by
    dsimp [F]; rw [norm_div, Complex.norm_exp_ofReal_mul_I, hc₀_norm]
  have hFnegT : ‖F (-T)‖ = 1 / |y| := by
    dsimp [F]; rw [norm_div, Complex.norm_exp_ofReal_mul_I, hc₀_norm]
  calc
    ‖F T - F (-T)‖ ≤ ‖F T‖ + ‖F (-T)‖ := norm_sub_le _ _
    _ = 1 / |y| + 1 / |y| := by rw [hFT, hFnegT]
    _ = 2 / |y| := by ring

private lemma tendsto_box_integral_cos {r : ℕ} (y : Fin r → ℝ) :
    Tendsto (fun T : ℝ ↦ ((2 * T) ^ r)⁻¹ *
      ∫ ξ in boxCube r T, Real.cos (∑ l : Fin r, ξ l * y l))
      atTop (𝓝 (if y = 0 then 1 else 0)) := by
  have hfactor : ∀ T : ℝ, 0 < T →
      ((2 * T) ^ r)⁻¹ * (∫ ξ in boxCube r T, Real.cos (∑ l : Fin r, ξ l * y l)) =
        (∏ l : Fin r, (((2 * T)⁻¹ : ℝ) : ℂ) *
          ∫ θ in Icc (-T) T, Complex.exp (↑(θ * y l) * Complex.I)).re := by
    intro T hT
    have hcont : Continuous (fun ξ : Fin r → ℝ ↦
        ∏ l : Fin r, Complex.exp (↑(ξ l * y l) * Complex.I)) := by fun_prop
    have hint : IntegrableOn (fun ξ : Fin r → ℝ ↦
        ∏ l : Fin r, Complex.exp (↑(ξ l * y l) * Complex.I)) (boxCube r T) volume :=
      ContinuousOn.integrableOn_compact (isCompact_boxCube r T) hcont.continuousOn
    have hcos_eq : ∀ ξ : Fin r → ℝ,
        Real.cos (∑ l : Fin r, ξ l * y l) =
          (∏ l : Fin r, Complex.exp (↑(ξ l * y l) * Complex.I)).re := fun ξ ↦ by
      rw [← Complex.exp_sum]
      have hsum : (∑ l : Fin r, ((ξ l * y l : ℝ) : ℂ) * Complex.I) =
          ↑(∑ l : Fin r, ξ l * y l) * Complex.I := by
        simp [Finset.sum_mul]
      rw [hsum, Complex.exp_ofReal_mul_I_re]
    simp_rw [hcos_eq]
    have hre_int : (∫ ξ in boxCube r T,
        (∏ l : Fin r, Complex.exp (↑(ξ l * y l) * Complex.I)).re) =
        (∫ ξ in boxCube r T,
          ∏ l : Fin r, Complex.exp (↑(ξ l * y l) * Complex.I)).re := by
      simpa only [RCLike.re_to_complex] using integral_re hint
    rw [hre_int]
    have hpi_int : (∫ ξ in boxCube r T,
        ∏ l : Fin r, Complex.exp (↑(ξ l * y l) * Complex.I)) =
        ∏ l : Fin r, ∫ θ in Icc (-T) T, Complex.exp (↑(θ * y l) * Complex.I) := by
      unfold boxCube
      change (∫ ξ, ∏ l : Fin r, Complex.exp (↑(ξ l * y l) * Complex.I)
          ∂(Measure.pi fun _ : Fin r ↦ (volume : Measure ℝ)).restrict
            (Set.univ.pi fun _ ↦ Icc (-T) T)) = _
      rw [Measure.restrict_pi_pi]
      exact integral_fintype_prod_eq_prod
        (μ := fun _ : Fin r ↦ (volume : Measure ℝ).restrict (Icc (-T) T))
        (fun l (θ : ℝ) ↦ Complex.exp (↑(θ * y l) * Complex.I))
    rw [hpi_int, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    have hpow_cast : ((((2 * T)⁻¹ : ℝ) : ℂ) ^ r) = ((((2 * T) ^ r)⁻¹ : ℝ) : ℂ) := by
      norm_cast
      exact inv_pow (2 * T) r
    rw [hpow_cast, Complex.re_ofReal_mul]
  by_cases hy : y = 0
  · subst hy
    simp only [↓reduceIte]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [hfactor T hT]
    have h1 : (((2 * T)⁻¹ : ℝ) : ℂ) *
        (∫ θ in Icc (-T) T, Complex.exp (↑(θ * (0 : ℝ)) * Complex.I)) = 1 := by
      simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, setIntegral_const,
        Real.volume_real_Icc_of_le (by linarith : -T ≤ T), sub_neg_eq_add, Complex.real_smul,
        mul_one]
      have h2T : (T + T : ℝ) = 2 * T := by ring
      rw [h2T, ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity), Complex.ofReal_one]
    simp only [Pi.zero_apply]
    rw [Finset.prod_congr rfl (fun _ _ ↦ h1), Finset.prod_const_one, Complex.one_re]
  · simp only [hy, ↓reduceIte]
    obtain ⟨l₀, hl₀⟩ : ∃ l₀ : Fin r, y l₀ ≠ 0 := Function.ne_iff.mp hy
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hbound_tendsto : Tendsto (fun T : ℝ ↦ |y l₀|⁻¹ * T⁻¹) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = |y l₀|⁻¹ * 0 := by ring
      rw [h0]
      exact tendsto_const_nhds.mul tendsto_inv_atTop_zero
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_tendsto
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [hfactor T hT]
    let g : Fin r → ℂ := fun l ↦
      (((2 * T)⁻¹ : ℝ) : ℂ) * ∫ θ in Icc (-T) T, Complex.exp (↑(θ * y l) * Complex.I)
    have hg_le_one : ∀ l : Fin r, ‖g l‖ ≤ 1 := fun l ↦ by
      dsimp [g]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc
        (2 * T)⁻¹ * ‖∫ θ in Icc (-T) T, Complex.exp (↑(θ * y l) * Complex.I)‖
          ≤ (2 * T)⁻¹ * (2 * T) :=
            mul_le_mul_of_nonneg_left (norm_setIntegral_cexp_Icc_le hT (y l)) (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    have hg_l₀ : ‖g l₀‖ ≤ |y l₀|⁻¹ * T⁻¹ := by
      dsimp [g]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc
        (2 * T)⁻¹ * ‖∫ θ in Icc (-T) T, Complex.exp (↑(θ * y l₀) * Complex.I)‖
          ≤ (2 * T)⁻¹ * (2 / |y l₀|) :=
            mul_le_mul_of_nonneg_left (norm_setIntegral_cexp_Icc_le_inv hT hl₀) (by positivity)
        _ = |y l₀|⁻¹ * T⁻¹ := by field_simp [hT.ne', abs_ne_zero.mpr hl₀]
    calc
      ‖(∏ l : Fin r, g l).re‖ = |(∏ l : Fin r, g l).re| := Real.norm_eq_abs _
      _ ≤ ‖∏ l : Fin r, g l‖ := Complex.abs_re_le_norm _
      _ = ∏ l : Fin r, ‖g l‖ := norm_prod _ _
      _ = (∏ l ∈ Finset.univ.erase l₀, ‖g l‖) * ‖g l₀‖ :=
          (Finset.prod_erase_mul Finset.univ (fun l ↦ ‖g l‖) (Finset.mem_univ l₀)).symm
      _ ≤ 1 * (|y l₀|⁻¹ * T⁻¹) := by
          refine mul_le_mul ?_ hg_l₀ (norm_nonneg _) zero_le_one
          calc
            ∏ l ∈ Finset.univ.erase l₀, ‖g l‖ ≤ ∏ _l ∈ Finset.univ.erase l₀, (1 : ℝ) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun l _ ↦ hg_le_one l)
            _ = 1 := Finset.prod_const_one
      _ = |y l₀|⁻¹ * T⁻¹ := one_mul _

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {c : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (c i))) :
    Tendsto (fun T : ℝ ↦ ∑ i ∈ s, f i T) atTop (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Multi-dimensional Wiener box cosine limit**: for any linear map $L : \mathbb{R}^n \to
\mathbb{R}^r$ and three-point parameters $(z, a, c)$ under `threePointCubeMeasure (Fin n) α`
($0 \le \alpha \le 1/2$), the normalized box integral of `cubeCosineSum` converges as $T \to
\infty$ to the exact kernel-hitting probability $\mathbb{P}(L(Y) = 0)$. -/
theorem tendsto_box_cosine_average_eq_zero_prob {n r : ℕ} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : 2 * α ≤ 1)
    (L_map : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (z a c : Fin n → ℝ) :
    let θOf : (Fin r → ℝ) → (Fin n → ℝ) :=
      fun ξ j ↦ ∑ l : Fin r, ξ l * L_map (Pi.single j 1) l
    Tendsto (fun T : ℝ ↦ ((2 * T) ^ r)⁻¹ *
      ∫ ξ in boxCube r T, cubeCosineSum α z a c (θOf ξ))
      atTop
      (𝓝 ((threePointCubeMeasure (Fin n) α).real
        {κ : Fin n → Fin 3 | L_map (fun j ↦ threePointEval (z j) (a j) (c j) (κ j)) = 0})) := by
  classical
  intro θOf
  let Y : (Fin n → Fin 3) → (Fin n → ℝ) := fun κ j ↦ threePointEval (z j) (a j) (c j) (κ j)
  have hinner : ∀ (ξ : Fin r → ℝ) (κ : Fin n → Fin 3),
      (∑ j : Fin n, θOf ξ j * Y κ j) = ∑ l : Fin r, ξ l * L_map (Y κ) l := fun ξ κ ↦ by
    have hY_sum : Y κ = ∑ j : Fin n, Y κ j • Pi.single j (1 : ℝ) := by
      ext j'; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hY_sum, map_sum]
    simp_rw [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [θOf, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hswap : ∀ T : ℝ,
      ((2 * T) ^ r)⁻¹ * (∫ ξ in boxCube r T, cubeCosineSum α z a c (θOf ξ)) =
        ∑ κ : Fin n → Fin 3, (∏ j : Fin n, threePointWeight α (κ j)) *
          (((2 * T) ^ r)⁻¹ * ∫ ξ in boxCube r T, Real.cos (∑ l : Fin r, ξ l * L_map (Y κ) l)) := by
    intro T
    have hcube : ∀ ξ : Fin r → ℝ,
        cubeCosineSum α z a c (θOf ξ) =
          ∑ κ : Fin n → Fin 3, (∏ j : Fin n, threePointWeight α (κ j)) *
            Real.cos (∑ l : Fin r, ξ l * L_map (Y κ) l) := fun ξ ↦
      Finset.sum_congr rfl fun κ _ ↦ by rw [← hinner ξ κ]
    simp_rw [hcube]
    have hint : ∀ κ : Fin n → Fin 3,
        IntegrableOn (fun ξ : Fin r → ℝ ↦
          (∏ j : Fin n, threePointWeight α (κ j)) * Real.cos (∑ l : Fin r, ξ l * L_map (Y κ) l))
          (boxCube r T) volume := fun κ ↦ by
      have hcont : Continuous (fun ξ : Fin r → ℝ ↦
          (∏ j : Fin n, threePointWeight α (κ j)) *
            Real.cos (∑ l : Fin r, ξ l * L_map (Y κ) l)) := by fun_prop
      exact ContinuousOn.integrableOn_compact (isCompact_boxCube r T) hcont.continuousOn
    have hsum_int : ∀ s : Finset (Fin n → Fin 3),
        (∫ ξ in boxCube r T,
          ∑ κ ∈ s, (∏ j : Fin n, threePointWeight α (κ j)) *
            Real.cos (∑ l : Fin r, ξ l * L_map (Y κ) l)) =
          ∑ κ ∈ s, ∫ ξ in boxCube r T,
            (∏ j : Fin n, threePointWeight α (κ j)) *
              Real.cos (∑ l : Fin r, ξ l * L_map (Y κ) l) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hint_s : IntegrableOn (fun ξ : Fin r → ℝ ↦
            ∑ κ ∈ s, (∏ j : Fin n, threePointWeight α (κ j)) *
              Real.cos (∑ l : Fin r, ξ l * L_map (Y κ) l)) (boxCube r T) volume :=
          ContinuousOn.integrableOn_compact (isCompact_boxCube r T)
            (by fun_prop : Continuous _).continuousOn
        simp_rw [Finset.sum_insert ha]
        rw [integral_add (hint a) hint_s, ih]
    rw [hsum_int Finset.univ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [integral_const_mul]
    ring
  simp_rw [hswap]
  rw [threePointCubeMeasure_real_apply_eq_sum hα0 hα1]
  have hrhs : (∑ κ : Fin n → Fin 3,
      {κ : Fin n → Fin 3 | L_map (Y κ) = 0}.indicator
        (fun κ ↦ ∏ i : Fin n, threePointWeight α (κ i)) κ) =
      ∑ κ : Fin n → Fin 3,
        (∏ j : Fin n, threePointWeight α (κ j)) * (if L_map (Y κ) = 0 then 1 else 0) := by
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    by_cases h0 : L_map (Y κ) = 0 <;> simp [h0]
  rw [hrhs]
  exact tendsto_sum_finset Finset.univ fun κ _ ↦
    (tendsto_box_integral_cos (L_map (Y κ))).const_mul _

end WienerBoxLimit

/-! ### 1D Kolmogorov--Rogozin Phase Sublevel Density Bound -/

section SublevelDensity

private lemma levyConcInterval_symmThreePoint_quarter_le {v : ℝ} (hv : v ≠ 0) {l : ℝ}
    (hl0 : 0 < l) (hlv : l < |v|) :
    levyConcInterval (threePointEval 0 (-v) v) (threePointLaw (1 / 8)) l ≤ 3 / 4 := by
  have h18_0 : (0 : ℝ) ≤ 1 / 8 := by norm_num
  have h18_1 : 2 * (1 / 8 : ℝ) ≤ 1 := by norm_num
  have : IsProbabilityMeasure (threePointLaw (1 / 8)) :=
    isProbabilityMeasure_threePointLaw h18_0 h18_1
  rw [levyConcInterval_def]
  refine csSup_le ⟨_, 0, rfl⟩ ?_
  rintro _ ⟨a, rfl⟩
  let S : Set (Fin 3) := {k : Fin 3 | a ≤ threePointEval 0 (-v) v k ∧
    threePointEval 0 (-v) v k ≤ a + l}
  change (threePointLaw (1 / 8)).real S ≤ 3 / 4
  have hnot01 : ¬((0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S) := by
    rintro ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩
    simp only [threePointEval_zero, threePointEval_one] at h0a h0b h1a h1b
    rcases lt_or_gt_of_ne hv with hneg | hpos
    · rw [abs_of_neg hneg] at hlv; linarith
    · rw [abs_of_pos hpos] at hlv; linarith
  have hnot02 : ¬((0 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S) := by
    rintro ⟨⟨h0a, h0b⟩, ⟨h2a, h2b⟩⟩
    simp only [threePointEval_zero, threePointEval_two] at h0a h0b h2a h2b
    rcases lt_or_gt_of_ne hv with hneg | hpos
    · rw [abs_of_neg hneg] at hlv; linarith
    · rw [abs_of_pos hpos] at hlv; linarith
  have hnot12 : ¬((1 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S) := by
    rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
    simp only [threePointEval_one, threePointEval_two] at h1a h1b h2a h2b
    rcases lt_or_gt_of_ne hv with hneg | hpos
    · rw [abs_of_neg hneg] at hlv; linarith
    · rw [abs_of_pos hpos] at hlv; linarith
  by_cases h0 : (0 : Fin 3) ∈ S
  · have h1 : (1 : Fin 3) ∉ S := fun h ↦ hnot01 ⟨h0, h⟩
    have h2 : (2 : Fin 3) ∉ S := fun h ↦ hnot02 ⟨h0, h⟩
    have hS : S = {0} := by ext k; fin_cases k <;> simp [h0, h1, h2]
    rw [hS, threePointLaw_real_singleton h18_0 h18_1 0, threePointWeight_zero]
    norm_num
  · by_cases h1 : (1 : Fin 3) ∈ S
    · have h2 : (2 : Fin 3) ∉ S := fun h ↦ hnot12 ⟨h1, h⟩
      have hS : S = {1} := by ext k; fin_cases k <;> simp [h0, h1, h2]
      rw [hS, threePointLaw_real_singleton h18_0 h18_1 1, threePointWeight_one]
      norm_num
    · by_cases h2 : (2 : Fin 3) ∈ S
      · have hS : S = {2} := by ext k; fin_cases k <;> simp [h0, h1, h2]
        rw [hS, threePointLaw_real_singleton h18_0 h18_1 2, threePointWeight_two]
        norm_num
      · have hS : S = ∅ := by ext k; fin_cases k <;> simp [h0, h1, h2]
        rw [hS, measureReal_empty]
        norm_num

/-- **1D Kolmogorov--Rogozin phase sublevel density bound**: when $v \in \mathbb{R}^n$ has at least
$s_0$ nonzero coordinates and $s_0 > (16 M C_{\mathrm{KR}} e^{8 U_0})^2$, there exists $P_{\min}
\ge 1$ such that for all $P \ge P_{\min}$,
$\mathrm{Leb}(\{t \in [0, P) : f(t v) \le 16 U_0\}) \le P / (2 M)$. -/
theorem exists_large_period_sublevel_le {n : ℕ} {v : Fin n → ℝ} {s₀ : ℕ}
    (hs₀ : 1 ≤ s₀) (hsupp : s₀ ≤ (Finset.univ.filter fun j : Fin n ↦ v j ≠ 0).card)
    (U₀ : ℝ) (M_nat : ℕ) (hM_pos : 1 ≤ M_nat)
    (hs₀_large : (16 * (M_nat : ℝ) * kolmogorovRogozinConst * Real.exp (8 * U₀)) ^ 2 < (s₀ : ℝ)) :
    ∃ P_min : ℝ, 1 ≤ P_min ∧ ∀ P : ℝ, P_min ≤ P →
      volume.real {t : ℝ | 0 ≤ t ∧ t < P ∧ cosinePhaseSum (fun j ↦ t * v j) ≤ 16 * U₀} ≤
        P / (2 * (M_nat : ℝ)) := by
  let μZ : Measure (Fin n → Fin 3) := threePointCubeMeasure (Fin n) (1 / 8)
  have h18_0 : (0 : ℝ) ≤ 1 / 8 := by norm_num
  have h18_1 : 2 * (1 / 8 : ℝ) ≤ 1 := by norm_num
  have : IsProbabilityMeasure μZ := isProbabilityMeasure_threePointCubeMeasure (Fin n) h18_0 h18_1
  have : IsProbabilityMeasure (threePointLaw (1 / 8)) :=
    isProbabilityMeasure_threePointLaw h18_0 h18_1
  let Sv : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ v j ≠ 0
  have hSv_ne : Sv.Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hsupp)
  let l_min : ℝ := (Sv.inf' hSv_ne fun j ↦ |v j|) / 2
  have hl_pos : 0 < l_min := by
    dsimp [l_min]
    refine half_pos ((Finset.lt_inf'_iff hSv_ne).mpr fun j hj ↦ ?_)
    exact abs_pos.mpr (Finset.mem_filter.mp hj).2
  let Y : Fin n → (Fin n → Fin 3) → ℝ := fun j κ ↦ threePointEval 0 (-v j) (v j) (κ j)
  have hindep : iIndepFun Y μZ :=
    (iIndepFun_eval_threePointCubeMeasure (Fin n) h18_0 h18_1).comp
      (fun j ↦ threePointEval 0 (-v j) (v j)) (fun _ ↦ measurable_of_countable _)
  have hY_meas : ∀ j ∈ Sv, Measurable (Y j) := fun _ _ ↦ measurable_of_countable _
  have hlevy_coord : ∀ j ∈ Sv, 1 / 4 ≤ 1 - levyConcInterval (Y j) μZ l_min := by
    intro j hj
    have hvj : v j ≠ 0 := (Finset.mem_filter.mp hj).2
    have hlv : l_min < |v j| := by
      have hinf : Sv.inf' hSv_ne (fun i ↦ |v i|) ≤ |v j| := Finset.inf'_le _ hj
      have hpos : 0 < |v j| := abs_pos.mpr hvj
      dsimp [l_min]; linarith
    have hmap : μZ.map (fun κ ↦ κ j) = threePointLaw (1 / 8) := by
      simpa [μZ, threePointCubeMeasure_def] using
        (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ threePointLaw (1 / 8)) j).map_eq
    have hident : IdentDistrib (Y j) (threePointEval 0 (-v j) (v j)) μZ (threePointLaw (1 / 8)) :=
      { aemeasurable_fst := (measurable_of_countable _).aemeasurable
        aemeasurable_snd := (measurable_of_countable _).aemeasurable
        map_eq := by
          have hm_proj : Measurable (fun κ : Fin n → Fin 3 ↦ κ j) := measurable_pi_apply j
          have hm_ev : Measurable (threePointEval 0 (-v j) (v j)) := measurable_of_countable _
          rw [← hmap, Measure.map_map hm_ev hm_proj]
          rfl }
    rw [hident.levyConcInterval_eq]
    linarith [levyConcInterval_symmThreePoint_quarter_le hvj hl_pos hlv]
  have hkr := hindep.levyConcInterval_sum_mul_sqrt_one_sub_le Sv hY_meas hl_pos
  have hdisp : Real.sqrt ((s₀ : ℝ) / 4) ≤
      Real.sqrt (∑ j ∈ Sv, (1 - levyConcInterval (Y j) μZ l_min)) := by
    refine Real.sqrt_le_sqrt ?_
    calc
      (s₀ : ℝ) / 4 ≤ (Sv.card : ℝ) * (1 / 4) := by
        have hcard : (s₀ : ℝ) ≤ (Sv.card : ℝ) := Nat.cast_le.mpr hsupp
        linarith
      _ = ∑ _j ∈ Sv, (1 / 4 : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ ∑ j ∈ Sv, (1 - levyConcInterval (Y j) μZ l_min) := Finset.sum_le_sum hlevy_coord
  have hsum_eq : ∀ κ : Fin n → Fin 3, (∑ j : Fin n, Y j κ) = ∑ j ∈ Sv, Y j κ := fun κ ↦ by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    have hv0 : v j = 0 := by simpa [Sv] using hj
    simp only [Y, hv0, neg_zero]
    rcases κ j with ⟨_ | _ | _ | _, hlt⟩
    · rfl
    · rfl
    · rfl
    · omega
  have hzero_prob_le : μZ.real {κ | ∑ j : Fin n, Y j κ = 0} ≤
      2 * kolmogorovRogozinConst / Real.sqrt (s₀ : ℝ) := by
    have hprob_le_levy : μZ.real {κ | ∑ j ∈ Sv, Y j κ = 0} ≤
        levyConcInterval (fun κ ↦ ∑ j ∈ Sv, Y j κ) μZ l_min := by
      calc
        μZ.real {κ | ∑ j ∈ Sv, Y j κ = 0}
          ≤ μZ.real {κ | (∑ j ∈ Sv, Y j κ) ∈ Icc 0 (0 + l_min)} :=
            measureReal_mono fun κ (h0 : _ = 0) ↦ ⟨by linarith, by linarith⟩
        _ ≤ levyConcInterval (fun κ ↦ ∑ j ∈ Sv, Y j κ) μZ l_min :=
            measureReal_mem_Icc_le_levyConcInterval (fun κ ↦ ∑ j ∈ Sv, Y j κ) μZ 0 l_min
    simp_rw [hsum_eq]
    have hpos_s₀ : 0 < Real.sqrt (s₀ : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt_div : Real.sqrt ((s₀ : ℝ) / 4) = Real.sqrt (s₀ : ℝ) / 2 := by
      rw [Real.sqrt_div (by positivity), hsqrt4]
    have hmul_le : μZ.real {κ | ∑ j ∈ Sv, Y j κ = 0} * (Real.sqrt (s₀ : ℝ) / 2) ≤
        kolmogorovRogozinConst := by
      calc
        μZ.real {κ | ∑ j ∈ Sv, Y j κ = 0} * (Real.sqrt (s₀ : ℝ) / 2)
          = μZ.real {κ | ∑ j ∈ Sv, Y j κ = 0} * Real.sqrt ((s₀ : ℝ) / 4) := by rw [hsqrt_div]
        _ ≤ levyConcInterval (fun κ ↦ ∑ j ∈ Sv, Y j κ) μZ l_min *
              Real.sqrt (∑ j ∈ Sv, (1 - levyConcInterval (Y j) μZ l_min)) :=
            mul_le_mul hprob_le_levy hdisp (by positivity) (levyConcInterval_nonneg _ _ _)
        _ ≤ kolmogorovRogozinConst := hkr
    rw [le_div_iff₀ hpos_s₀]
    linarith
  have hstrict_target :
      2 * kolmogorovRogozinConst / Real.sqrt (s₀ : ℝ) <
        1 / (4 * (M_nat : ℝ) * Real.exp (8 * U₀)) := by
    have hsqrt_gt : 16 * (M_nat : ℝ) * kolmogorovRogozinConst * Real.exp (8 * U₀) <
        Real.sqrt (s₀ : ℝ) := by
      have hpos_lhs : 0 ≤ 16 * (M_nat : ℝ) * kolmogorovRogozinConst * Real.exp (8 * U₀) := by
        have := kolmogorovRogozinConst_pos
        positivity
      have hlt := Real.sqrt_lt_sqrt (sq_nonneg _) hs₀_large
      rwa [Real.sqrt_sq hpos_lhs] at hlt
    have hM_real : (0 : ℝ) < (M_nat : ℝ) := by positivity
    have hexp_pos : 0 < Real.exp (8 * U₀) := Real.exp_pos _
    have hKR_pos : 0 < kolmogorovRogozinConst := kolmogorovRogozinConst_pos
    have hs_pos : 0 < Real.sqrt (s₀ : ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [div_lt_div_iff₀ hs_pos (by positivity)]
    nlinarith
  let L1 : (Fin n → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) :=
    { toFun := fun x _ ↦ ∑ j : Fin n, x j
      map_add' := fun x y ↦ by ext _; simp [Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by ext _; simp [Finset.mul_sum] }
  have hwiener := tendsto_box_cosine_average_eq_zero_prob h18_0 h18_1 L1 0 (-v) v
  have hset_eq : {κ : Fin n → Fin 3 |
      L1 (fun j ↦ threePointEval ((0 : Fin n → ℝ) j) ((-v) j) (v j) (κ j)) = 0} =
      {κ : Fin n → Fin 3 | ∑ j : Fin n, Y j κ = 0} := by
    ext κ
    simp [L1, Y, funext_iff]
  rw [hset_eq] at hwiener
  have hlim_lt : μZ.real {κ | ∑ j : Fin n, Y j κ = 0} <
      1 / (4 * (M_nat : ℝ) * Real.exp (8 * U₀)) :=
    hzero_prob_le.trans_lt hstrict_target
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp (hwiener.eventually (Iio_mem_nhds hlim_lt))
  refine ⟨max 1 P₀, le_max_left 1 P₀, fun P hP ↦ ?_⟩
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one ((le_max_left 1 P₀).trans hP)
  have hP_ge : P₀ ≤ P := (le_max_right 1 P₀).trans hP
  have havg_lt : ((2 * P) ^ 1)⁻¹ *
      (∫ ξ in boxCube 1 P,
        cubeCosineSum (1 / 8) 0 (-v) v (fun j ↦ ∑ l : Fin 1, ξ l * L1 (Pi.single j 1) l)) <
      1 / (4 * (M_nat : ℝ) * Real.exp (8 * U₀)) := hP₀ P hP_ge
  have hint_1d : (∫ ξ in boxCube 1 P,
      cubeCosineSum (1 / 8) 0 (-v) v (fun j ↦ ∑ l : Fin 1, ξ l * L1 (Pi.single j 1) l)) =
      ∫ t in Icc (-P) P, cubeCosineSum (1 / 8) 0 (-v) v (fun _ ↦ t) := by
    have hL1_single : ∀ j : Fin n, L1 (Pi.single j 1) 0 = 1 := fun j ↦ by
      simp [L1, Pi.single_apply]
    have hcomp : ∀ ξ : Fin 1 → ℝ,
        cubeCosineSum (1 / 8) 0 (-v) v (fun j ↦ ∑ l : Fin 1, ξ l * L1 (Pi.single j 1) l) =
          ∏ l : Fin 1, cubeCosineSum (1 / 8) 0 (-v) v (fun _ ↦ ξ l) := fun ξ ↦ by
      simp [hL1_single]
    simp_rw [hcomp]
    unfold boxCube
    change (∫ ξ, ∏ l : Fin 1, cubeCosineSum (1 / 8) 0 (-v) v (fun _ ↦ ξ l)
        ∂(Measure.pi fun _ : Fin 1 ↦ (volume : Measure ℝ)).restrict
          (Set.univ.pi fun _ ↦ Icc (-P) P)) = _
    rw [Measure.restrict_pi_pi,
      integral_fintype_prod_eq_prod
        (μ := fun _ : Fin 1 ↦ (volume : Measure ℝ).restrict (Icc (-P) P))
        (fun (_ : Fin 1) (t : ℝ) ↦ cubeCosineSum (1 / 8) 0 (-v) v (fun _ ↦ t))]
    simp
  rw [hint_1d, pow_one] at havg_lt
  let E16 : Set ℝ := {t : ℝ | 0 ≤ t ∧ t < P ∧ cosinePhaseSum (fun j ↦ t * v j) ≤ 16 * U₀}
  have hE16_meas : MeasurableSet E16 := by
    have hcont : Continuous (fun t : ℝ ↦ cosinePhaseSum (fun j ↦ t * v j)) := by
      unfold cosinePhaseSum
      fun_prop
    exact measurableSet_Ici.inter
      (measurableSet_Iio.inter (isClosed_le hcont continuous_const).measurableSet)
  have hE16_sub : E16 ⊆ Icc (-P) P := fun t ht ↦ ⟨by linarith [ht.1], ht.2.1.le⟩
  have hnonneg_int : ∀ t : ℝ, 0 ≤ cubeCosineSum (1 / 8) 0 (-v) v (fun _ ↦ t) := fun t ↦
    (Real.exp_nonneg _).trans (cubeCosineSum_symm_ge_exp h18_0 (le_refl _) v (fun _ ↦ t))
  have hint_cont : IntegrableOn (fun t : ℝ ↦ cubeCosineSum (1 / 8) 0 (-v) v (fun _ ↦ t))
      (Icc (-P) P) volume := by
    have hcont : Continuous (fun t : ℝ ↦ cubeCosineSum (1 / 8) 0 (-v) v (fun _ ↦ t)) := by
      simp_rw [cubeCosineSum_symm_eq_prod]
      fun_prop
    exact ContinuousOn.integrableOn_compact isCompact_Icc hcont.continuousOn
  have hlower_E16 : Real.exp (-8 * U₀) * volume.real E16 ≤
      ∫ t in Icc (-P) P, cubeCosineSum (1 / 8) 0 (-v) v (fun _ ↦ t) := by
    have hpt : ∀ t ∈ E16, Real.exp (-8 * U₀) ≤ cubeCosineSum (1 / 8) 0 (-v) v (fun _ ↦ t) := by
      intro t ht
      refine (Real.exp_le_exp.mpr ?_).trans
        (cubeCosineSum_symm_ge_exp h18_0 (le_refl _) v (fun _ ↦ t))
      linarith [ht.2.2]
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ Real.exp (-8 * U₀)) E16 volume :=
      integrableOn_const (hs := ((measure_mono hE16_sub).trans_lt
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne)
    calc
      Real.exp (-8 * U₀) * volume.real E16
        = ∫ _t in E16, Real.exp (-8 * U₀) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ t in E16, cubeCosineSum (1 / 8) 0 (-v) v (fun _ ↦ t) :=
          setIntegral_mono_on hconst_int (hint_cont.mono_set hE16_sub) hE16_meas hpt
      _ ≤ ∫ t in Icc (-P) P, cubeCosineSum (1 / 8) 0 (-v) v (fun _ ↦ t) :=
          setIntegral_mono_set hint_cont (Eventually.of_forall hnonneg_int)
            (Eventually.of_forall hE16_sub)
  have hint_upper : (∫ t in Icc (-P) P, cubeCosineSum (1 / 8) 0 (-v) v (fun _ ↦ t)) ≤
      P / (2 * (M_nat : ℝ) * Real.exp (8 * U₀)) := by
    have h2P : 0 < 2 * P := by linarith
    have hlt := (inv_mul_lt_iff₀ h2P).mp havg_lt
    have hrhs_eq : 2 * P * (1 / (4 * (M_nat : ℝ) * Real.exp (8 * U₀))) =
        P / (2 * (M_nat : ℝ) * Real.exp (8 * U₀)) := by ring
    linarith
  have hcomb : Real.exp (-8 * U₀) * volume.real E16 ≤
      P / (2 * (M_nat : ℝ) * Real.exp (8 * U₀)) := hlower_E16.trans hint_upper
  have hmul := mul_le_mul_of_nonneg_left hcomb (Real.exp_nonneg (8 * U₀))
  have hlhs_eq : Real.exp (8 * U₀) * (Real.exp (-8 * U₀) * volume.real E16) = volume.real E16 := by
    rw [← mul_assoc, ← Real.exp_add]
    simp
  have hrhs_eq : Real.exp (8 * U₀) * (P / (2 * (M_nat : ℝ) * Real.exp (8 * U₀))) =
      P / (2 * (M_nat : ℝ)) := by
    have hexp_ne : Real.exp (8 * U₀) ≠ 0 := (Real.exp_pos _).ne'
    have hM_ne : (M_nat : ℝ) ≠ 0 := by positivity
    field_simp [hexp_ne, hM_ne]
  linarith

end SublevelDensity

end ProbabilityTheory
