module

public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.StochasticDifferentialEquation.EulerMaruyama
public import TauCeti.Probability.BrownianMotion.Geometric.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Multiplicative-Noise Euler–Maruyama Moments and Order-1 Weak Convergence for GBM

Specializes `ProbabilityTheory.eulerMaruyamaGrid` to the linear multiplicative-noise stochastic
differential equation $dS_t = \mu S_t\,dt + \sigma S_t\,dW_t$ on a filtered pre-Brownian motion
(`TauCeti.Probability.IsFilteredPreBrownianReal`), comparing the uniform-step Euler–Maruyama scheme
against the closed-form solution `TauCeti.Probability.geometricBrownianMotion`:

1. **Exact continuous second moment and ODE characterization**:
   `∫ ω, (geometricBrownianMotion x μ σ W T ω) ^ 2 ∂P = x ^ 2 * exp ((2 * μ + σ ^ 2) * T)`,
   strict positivity for $x \ne 0$, and uniqueness of the Itô second-moment ODE
   $m'(t) = (2\mu + \sigma^2) m(t)$ with $m(0) = x^2$.
2. **Exact Euler–Maruyama first and second moments**:
   for step size $h \ge 0$, adaptedness, $L^2(P)$ integrability, and exact multiplicative
   recurrences
   $\mathbb{E}[X_{n+1}] = (1 + \mu h)\,\mathbb{E}[X_n]$ and
   $\mathbb{E}[X_{n+1}^2] = (1 + (2\mu + \sigma^2)h + \mu^2 h^2)\,\mathbb{E}[X_n^2]$
   derived directly from filtered Brownian increment independence and orthogonality.
3. **Quantitative $O(h)$ weak convergence order**:
   explicit non-asymptotic bounds and `Asymptotics.IsBigO` weak convergence of order $1$ in
   $h = T / N$ for both $f(z) = z$ and $f(z) = z^2$, together with a concrete Wiener-space witness
   showing strictly nonzero discretization error at every finite $N \ge 1$.

## Main declarations

* `ProbabilityTheory.gbmEulerGrid`, `ProbabilityTheory.gbmEulerGrid_def`,
  `ProbabilityTheory.gbmEulerGrid_zero`, `ProbabilityTheory.gbmEulerGrid_succ`,
  `ProbabilityTheory.gbmEulerGrid_succ_factor`.
* `ProbabilityTheory.gbmWeakError`, `ProbabilityTheory.gbmWeakError_def`,
  `ProbabilityTheory.gbmEulerSecondMomentErrorConst`,
  `ProbabilityTheory.gbmEulerSecondMomentErrorConst_def`.
* `ProbabilityTheory.integral_sq_geometricBrownianMotion`,
  `ProbabilityTheory.integral_sq_geometricBrownianMotion_pos`,
  `ProbabilityTheory.eq_integral_sq_geometricBrownianMotion_of_hasDerivAt`.
* `ProbabilityTheory.stronglyMeasurable_gbmEulerGrid`,
  `ProbabilityTheory.memLp_gbmEulerGrid`,
  `ProbabilityTheory.integral_gbmEulerGrid_succ`,
  `ProbabilityTheory.integral_gbmEulerGrid`,
  `ProbabilityTheory.integral_sq_gbmEulerGrid_succ`,
  `ProbabilityTheory.integral_sq_gbmEulerGrid`,
  `ProbabilityTheory.integral_sq_gbmEulerGrid_const`.
* `ProbabilityTheory.abs_gbmWeakError_id_le`,
  `ProbabilityTheory.isBigO_gbmWeakError_id`,
  `ProbabilityTheory.abs_gbmWeakError_sq_le`,
  `ProbabilityTheory.isBigO_gbmWeakError_sq`,
  `ProbabilityTheory.tendsto_gbmWeakError_sq`.
* `ProbabilityTheory.exists_gluedWiener_gbmEuler_witness`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics Set Real TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Definitions -/

section Definitions

variable {Ω : Type*}

/-- Uniform-step Euler–Maruyama grid discretization of geometric Brownian motion
$dS_t = \mu S_t\,dt + \sigma S_t\,dW_t$ with step size $h \ge 0$ and initial condition $\xi$. -/
def gbmEulerGrid (μ σ : ℝ) (h : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (ξ : Ω → ℝ) : ℕ → Ω → ℝ :=
  eulerMaruyamaGrid (fun x ↦ μ * x) (fun x ↦ σ * x) (fun k ↦ k • h) W ξ

/-- Definitional expansion of `gbmEulerGrid` as a specialization of `eulerMaruyamaGrid`. -/
lemma gbmEulerGrid_def (μ σ : ℝ) (h : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (ξ : Ω → ℝ) :
    gbmEulerGrid μ σ h W ξ =
      eulerMaruyamaGrid (fun x ↦ μ * x) (fun x ↦ σ * x) (fun k ↦ k • h) W ξ := rfl

/-- Initial value $X_0 = \xi$ of `gbmEulerGrid`. -/
@[simp, grind =] theorem gbmEulerGrid_zero (μ σ : ℝ) (h : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (ξ : Ω → ℝ) :
    gbmEulerGrid μ σ h W ξ 0 = ξ := rfl

/-- One-step recursion for `gbmEulerGrid` at step $n + 1$. -/
@[simp, grind =] theorem gbmEulerGrid_succ (μ σ : ℝ) (h : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (ξ : Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    gbmEulerGrid μ σ h W ξ (n + 1) ω =
      gbmEulerGrid μ σ h W ξ n ω +
        μ * gbmEulerGrid μ σ h W ξ n ω * (h : ℝ) +
        σ * gbmEulerGrid μ σ h W ξ n ω * (W ((n + 1) • h) ω - W (n • h) ω) := by
  have hdt : (((n + 1) • h : ℝ≥0) : ℝ) - ((n • h : ℝ≥0) : ℝ) = (h : ℝ) := by
    push_cast
    ring
  rw [gbmEulerGrid_def, eulerMaruyamaGrid_succ, eulerMaruyamaStep_apply, hdt]

/-- Multiplicative factor form of a single `gbmEulerGrid` step. -/
theorem gbmEulerGrid_succ_factor (μ σ : ℝ) (h : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (ξ : Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    gbmEulerGrid μ σ h W ξ (n + 1) ω =
      gbmEulerGrid μ σ h W ξ n ω *
        (1 + μ * (h : ℝ) + σ * (W ((n + 1) • h) ω - W (n • h) ω)) := by
  rw [gbmEulerGrid_succ]
  ring

/-- Weak error $\mathbb{E}[f(X_N^{(T/N)})] - \mathbb{E}[f(S_T)]$ of the $N$-step Euler–Maruyama
approximation of geometric Brownian motion at horizon $T$ against a test function $f$. -/
def gbmWeakError [MeasurableSpace Ω] (x μ σ : ℝ) (T : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (f : ℝ → ℝ) (N : ℕ) : ℝ :=
  (∫ ω, f (gbmEulerGrid μ σ (T / (N : ℝ≥0)) W (fun _ ↦ x) N ω) ∂P) -
    ∫ ω, f (geometricBrownianMotion x μ σ W T ω) ∂P

/-- Definitional expansion of `gbmWeakError`. -/
lemma gbmWeakError_def [MeasurableSpace Ω] (x μ σ : ℝ) (T : ℝ≥0) (W : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (f : ℝ → ℝ) (N : ℕ) :
    gbmWeakError x μ σ T W P f N =
      (∫ ω, f (gbmEulerGrid μ σ (T / (N : ℝ≥0)) W (fun _ ↦ x) N ω) ∂P) -
        ∫ ω, f (geometricBrownianMotion x μ σ W T ω) ∂P := rfl

/-- Explicit non-asymptotic $O(h)$ error constant for the quadratic weak error
$|\mathbb{E}[(X_N^{(T/N)})^2] - \mathbb{E}[S_T^2]|$. -/
def gbmEulerSecondMomentErrorConst (x μ σ T : ℝ) : ℝ :=
  let a := 2 * μ + σ ^ 2
  let b := μ ^ 2
  x ^ 2 * T * exp ((|a| + b * T) * T) * (b + a ^ 2 * exp (|a| * T))

/-- Definitional expansion of `gbmEulerSecondMomentErrorConst`. -/
lemma gbmEulerSecondMomentErrorConst_def (x μ σ T : ℝ) :
    gbmEulerSecondMomentErrorConst x μ σ T =
      x ^ 2 * T * exp ((|2 * μ + σ ^ 2| + μ ^ 2 * T) * T) *
        (μ ^ 2 + (2 * μ + σ ^ 2) ^ 2 * exp (|2 * μ + σ ^ 2| * T)) := rfl

/-- Nonnegativity of `gbmEulerSecondMomentErrorConst` for $T \ge 0$. -/
theorem gbmEulerSecondMomentErrorConst_nonneg (x μ σ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ gbmEulerSecondMomentErrorConst x μ σ T := by
  rw [gbmEulerSecondMomentErrorConst_def]
  positivity

end Definitions

/-! ### Elementary exponential and power-difference estimates -/

section AnalyticBounds

private lemma abs_pow_sub_pow_le_of_le {M u v : ℝ} (hM : 1 ≤ M) (hu : |u| ≤ M) (hv : |v| ≤ M)
    (N : ℕ) : |u ^ N - v ^ N| ≤ (N : ℝ) * M ^ N * |u - v| := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hM0 : 0 ≤ M := zero_le_one.trans hM
    have hpow_le : M ^ n ≤ M ^ (n + 1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (pow_nonneg hM0 n) hM
    have hsplit : u ^ (n + 1) - v ^ (n + 1) = (u - v) * u ^ n + v * (u ^ n - v ^ n) := by ring
    calc
      |u ^ (n + 1) - v ^ (n + 1)|
          ≤ |(u - v) * u ^ n| + |v * (u ^ n - v ^ n)| := by rw [hsplit]; exact abs_add_le _ _
      _ = |u - v| * |u| ^ n + |v| * |u ^ n - v ^ n| := by rw [abs_mul, abs_pow, abs_mul]
      _ ≤ |u - v| * M ^ n + M * ((n : ℝ) * M ^ n * |u - v|) := by
            gcongr
      _ = (M ^ n + (n : ℝ) * M ^ (n + 1)) * |u - v| := by rw [pow_succ]; ring
      _ ≤ (M ^ (n + 1) + (n : ℝ) * M ^ (n + 1)) * |u - v| := by gcongr
      _ = ((n + 1 : ℕ) : ℝ) * M ^ (n + 1) * |u - v| := by push_cast; ring

private lemma abs_exp_sub_one_sub_le {R y : ℝ} (hR : 0 ≤ R) (hy : y ≤ R) :
    |exp y - 1 - y| ≤ exp R * y ^ 2 := by
  have hnn : 0 ≤ exp y - 1 - y := by linarith [add_one_le_exp y]
  rw [abs_of_nonneg hnn]
  have h1 : exp y - 1 - y ≤ exp R * y ^ 2 := by
    let g : ℝ → ℝ := fun t ↦ exp t - 1 - t
    have hdg : ∀ t, HasDerivAt g (exp t - 1) t := fun t ↦
      ((hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id' t)
    rcases le_total 0 y with hy0 | hy0
    · rcases eq_or_lt_of_le hy0 with rfl | hy_pos
      · simp
      · obtain ⟨c, ⟨hc0, hcy⟩, hmc⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ exp t - 1) hy_pos
          (fun t _ ↦ (hdg t).continuousAt.continuousWithinAt) (fun t _ ↦ hdg t)
        have hgc : g y = (exp c - 1) * y := by
          have hg0 : g 0 = 0 := by simp [g]
          rw [hg0, sub_zero, sub_zero, eq_div_iff hy_pos.ne'] at hmc
          linarith
        have hc_le : c ≤ R := hcy.le.trans hy
        obtain ⟨d, ⟨hd0, hdc⟩, hmd⟩ := exists_hasDerivAt_eq_slope exp exp hc0
          (fun t _ ↦ continuous_exp.continuousAt.continuousWithinAt) (fun t _ ↦ hasDerivAt_exp t)
        have hec : exp c - 1 = exp d * c := by
          rw [exp_zero, sub_zero, eq_div_iff hc0.ne'] at hmd
          linarith
        have h_expd : exp d ≤ exp R := exp_le_exp.mpr (hdc.le.trans hc_le)
        calc
          exp y - 1 - y = exp d * c * y := by rw [show exp y - 1 - y = g y from rfl, hgc, hec]
          _ ≤ exp R * y * y := by
              have h1 : exp d * c ≤ exp R * y :=
                mul_le_mul h_expd hcy.le hc0.le (exp_nonneg R)
              exact mul_le_mul_of_nonneg_right h1 hy0
          _ = exp R * y ^ 2 := by ring
    · rcases eq_or_lt_of_le hy0 with rfl | hy_neg
      · simp
      · obtain ⟨c, ⟨hyc, hc0⟩, hmc⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ exp t - 1) hy_neg
          (fun t _ ↦ (hdg t).continuousAt.continuousWithinAt) (fun t _ ↦ hdg t)
        have hgc : g y = (exp c - 1) * y := by
          have hg0 : g 0 = 0 := by simp [g]
          rw [hg0, zero_sub, zero_sub, eq_div_iff (neg_ne_zero.mpr hy_neg.ne)] at hmc
          linarith
        have hce : 0 ≤ 1 - exp c := by linarith [exp_le_one_iff.mpr hc0.le]
        have h1ec : 1 - exp c ≤ -c := by linarith [add_one_le_exp c]
        have hny : 0 ≤ -y := by linarith
        have hnc : -c ≤ -y := by linarith
        have hprod : (1 - exp c) * (-y) ≤ (-y) * (-y) :=
          mul_le_mul_of_nonneg_right (h1ec.trans hnc) hny
        have h1le : 1 ≤ exp R := one_le_exp hR
        calc
          exp y - 1 - y = (1 - exp c) * (-y) := by
              rw [show exp y - 1 - y = g y from rfl, hgc]; ring
          _ ≤ 1 * y ^ 2 := by linarith
          _ ≤ exp R * y ^ 2 := mul_le_mul_of_nonneg_right h1le (sq_nonneg y)
  exact h1

/-- Explicit $O(h)$ deterministic bound comparing the $N$-step Euler–Maruyama second-moment
growth factor $(1 + (2\mu + \sigma^2)h + \mu^2 h^2)^N$ with $\exp((2\mu + \sigma^2)T)$ for
$h = T / N$ ($N \ge 1$). -/
theorem abs_pow_secondMomentFactor_sub_exp_le (x μ σ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {N : ℕ} (hN : 1 ≤ N) :
    let h := T / (N : ℝ)
    |x ^ 2 * (1 + (2 * μ + σ ^ 2) * h + μ ^ 2 * h ^ 2) ^ N -
        x ^ 2 * exp ((2 * μ + σ ^ 2) * T)| ≤
      gbmEulerSecondMomentErrorConst x μ σ T * h := by
  intro h
  set a := 2 * μ + σ ^ 2
  set b := μ ^ 2
  have hb : 0 ≤ b := sq_nonneg μ
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hh0 : 0 ≤ h := div_nonneg hT hN_pos.le
  have hhT : h ≤ T := div_le_self hT hN_ge
  have hNh : (N : ℝ) * h = T := mul_div_cancel₀ T hN_pos.ne'
  set u := 1 + a * h + b * h ^ 2
  set v := exp (a * h)
  set M := exp ((|a| + b * T) * h)
  have hM1 : 1 ≤ M := one_le_exp (by positivity)
  have huM : |u| ≤ M := by
    have h1 : |u| ≤ 1 + |a * h + b * h ^ 2| := by
      simpa [u, add_assoc] using abs_add_le 1 (a * h + b * h ^ 2)
    have h2 : |a * h + b * h ^ 2| ≤ |a| * h + b * h ^ 2 := by
      calc |a * h + b * h ^ 2|
          ≤ |a * h| + |b * h ^ 2| := abs_add_le _ _
        _ = |a| * h + b * h ^ 2 := by
            rw [abs_mul, abs_of_nonneg hh0, abs_mul, abs_of_nonneg hb, abs_of_nonneg (sq_nonneg h)]
    have h3 : b * h ^ 2 ≤ b * T * h := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhT hb) hh0
    linarith [add_one_le_exp ((|a| + b * T) * h)]
  have hvM : |v| ≤ M := by
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith [le_abs_self a, mul_nonneg hb hT]) hh0)
  have hMN : M ^ N = exp ((|a| + b * T) * T) := by
    rw [← exp_nat_mul]; congr 1
    calc (N : ℝ) * ((|a| + b * T) * h) = (|a| + b * T) * ((N : ℝ) * h) := by ring
      _ = (|a| + b * T) * T := by rw [hNh]
  have hvN : v ^ N = exp (a * T) := by
    rw [← exp_nat_mul]; congr 1
    calc (N : ℝ) * (a * h) = a * ((N : ℝ) * h) := by ring
      _ = a * T := by rw [hNh]
  have huv : |u - v| ≤ (b + a ^ 2 * exp (|a| * T)) * h ^ 2 := by
    have h_ah : a * h ≤ |a| * T :=
      (mul_le_mul_of_nonneg_right (le_abs_self a) hh0).trans
        (mul_le_mul_of_nonneg_left hhT (abs_nonneg a))
    have hrem := abs_exp_sub_one_sub_le (mul_nonneg (abs_nonneg a) hT) h_ah
    calc |u - v|
        = |b * h ^ 2 - (exp (a * h) - 1 - a * h)| := by congr 1; dsimp [u, v]; ring
      _ ≤ |b * h ^ 2| + |exp (a * h) - 1 - a * h| := abs_sub _ _
      _ ≤ b * h ^ 2 + exp (|a| * T) * (a * h) ^ 2 := by
          rw [abs_of_nonneg (mul_nonneg hb (sq_nonneg h))]; linarith
      _ = (b + a ^ 2 * exp (|a| * T)) * h ^ 2 := by ring
  have hpow := abs_pow_sub_pow_le_of_le hM1 huM hvM N
  rw [hMN, hvN] at hpow
  calc |x ^ 2 * u ^ N - x ^ 2 * exp (a * T)|
      = x ^ 2 * |u ^ N - exp (a * T)| := by rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg x)]
    _ ≤ x ^ 2 * ((N : ℝ) * exp ((|a| + b * T) * T) * |u - v|) :=
        mul_le_mul_of_nonneg_left hpow (sq_nonneg x)
    _ ≤ x ^ 2 * ((N : ℝ) * exp ((|a| + b * T) * T) *
          ((b + a ^ 2 * exp (|a| * T)) * h ^ 2)) := by gcongr
    _ = x ^ 2 * ((N : ℝ) * h) * exp ((|a| + b * T) * T) *
          (b + a ^ 2 * exp (|a| * T)) * h := by ring
    _ = gbmEulerSecondMomentErrorConst x μ σ T * h := by
        rw [hNh, gbmEulerSecondMomentErrorConst_def]

/-- Explicit $O(h)$ deterministic bound comparing $(1 + \mu h)^N$ with $\exp(\mu T)$ for
$h = T / N$ ($N \ge 1$). -/
theorem abs_pow_firstMomentFactor_sub_exp_le (x μ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {N : ℕ} (hN : 1 ≤ N) :
    let h := T / (N : ℝ)
    |x * (1 + μ * h) ^ N - x * exp (μ * T)| ≤
      (|x| * T * μ ^ 2 * exp (2 * |μ| * T)) * h := by
  intro h
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hh0 : 0 ≤ h := div_nonneg hT hN_pos.le
  have hhT : h ≤ T := div_le_self hT hN_ge
  have hNh : (N : ℝ) * h = T := mul_div_cancel₀ T hN_pos.ne'
  set u := 1 + μ * h
  set v := exp (μ * h)
  set M := exp (|μ| * h)
  have hM1 : 1 ≤ M := one_le_exp (by positivity)
  have huM : |u| ≤ M := by
    have h1 : |u| ≤ 1 + |μ| * h := by
      calc |1 + μ * h| ≤ |1| + |μ * h| := abs_add_le _ _
        _ = 1 + |μ| * h := by rw [abs_one, abs_mul, abs_of_nonneg hh0]
    linarith [add_one_le_exp (|μ| * h)]
  have hvM : |v| ≤ M := by
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self μ) hh0)
  have hMN : M ^ N = exp (|μ| * T) := by
    rw [← exp_nat_mul]; congr 1; calc (N : ℝ) * (|μ| * h) = |μ| * ((N : ℝ) * h) := by ring
      _ = |μ| * T := by rw [hNh]
  have hvN : v ^ N = exp (μ * T) := by
    rw [← exp_nat_mul]; congr 1; calc (N : ℝ) * (μ * h) = μ * ((N : ℝ) * h) := by ring
      _ = μ * T := by rw [hNh]
  have huv : |u - v| ≤ exp (|μ| * T) * μ ^ 2 * h ^ 2 := by
    have hμh : μ * h ≤ |μ| * T :=
      (mul_le_mul_of_nonneg_right (le_abs_self μ) hh0).trans
        (mul_le_mul_of_nonneg_left hhT (abs_nonneg μ))
    have hrem := abs_exp_sub_one_sub_le (mul_nonneg (abs_nonneg μ) hT) hμh
    rw [show u - v = -(exp (μ * h) - 1 - μ * h) by dsimp [u, v]; ring, abs_neg]
    calc |exp (μ * h) - 1 - μ * h|
        ≤ exp (|μ| * T) * (μ * h) ^ 2 := hrem
      _ = exp (|μ| * T) * μ ^ 2 * h ^ 2 := by ring
  have hpow := abs_pow_sub_pow_le_of_le hM1 huM hvM N
  rw [hMN, hvN] at hpow
  calc |x * u ^ N - x * exp (μ * T)|
      = |x| * |u ^ N - exp (μ * T)| := by rw [← mul_sub, abs_mul]
    _ ≤ |x| * ((N : ℝ) * exp (|μ| * T) * |u - v|) := mul_le_mul_of_nonneg_left hpow (abs_nonneg x)
    _ ≤ |x| * ((N : ℝ) * exp (|μ| * T) * (exp (|μ| * T) * μ ^ 2 * h ^ 2)) := by gcongr
    _ = |x| * ((N : ℝ) * h) * μ ^ 2 * (exp (|μ| * T) * exp (|μ| * T)) * h := by ring
    _ = (|x| * T * μ ^ 2 * exp (2 * |μ| * T)) * h := by
        rw [hNh, ← exp_add]; congr 3; ring

end AnalyticBounds

/-! ### Exact continuous and Euler–Maruyama moments for geometric Brownian motion -/

section ContinuousAndGridMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ}

/-- Exact second moment of geometric Brownian motion:
$\mathbb{E}[S_T^2] = x^2 \exp((2\mu + \sigma^2) T)$. -/
theorem integral_sq_geometricBrownianMotion (hW : IsPreBrownianReal W P) (x μ σ : ℝ) (T : ℝ≥0) :
    ∫ ω, geometricBrownianMotion x μ σ W T ω ^ 2 ∂P =
      x ^ 2 * exp ((2 * μ + σ ^ 2) * (T : ℝ)) := by
  have hsq (ω : Ω) :
      geometricBrownianMotion x μ σ W T ω ^ 2 =
        |geometricBrownianMotion x μ σ W T ω| ^ (2 : ℝ) := by
    rw [rpow_two, sq_abs]
  simp_rw [hsq, abs_rpow_geometricBrownianMotion, integral_const_mul,
    hW.integral_exponentialMartingale, mul_one, rpow_two, sq_abs]
  congr 2
  ring

/-- Strict positivity of the second moment of geometric Brownian motion for $x \ne 0$. -/
theorem integral_sq_geometricBrownianMotion_pos (hW : IsPreBrownianReal W P) {x : ℝ} (hx : x ≠ 0)
    (μ σ : ℝ) (T : ℝ≥0) :
    0 < ∫ ω, geometricBrownianMotion x μ σ W T ω ^ 2 ∂P := by
  rw [integral_sq_geometricBrownianMotion hW]
  exact mul_pos (sq_pos_of_ne_zero hx) (exp_pos _)

/-- Uniqueness of the Itô second-moment ODE $m'(t) = (2\mu + \sigma^2) m(t)$, $m(0) = x^2$,
showing that its solution at time $T$ coincides with $\mathbb{E}[S_T^2]$. -/
theorem eq_integral_sq_geometricBrownianMotion_of_hasDerivAt (hW : IsPreBrownianReal W P)
    (x μ σ : ℝ) (T : ℝ≥0) {m : ℝ → ℝ} (hm0 : m 0 = x ^ 2)
    (hderiv : ∀ t : ℝ, HasDerivAt m ((2 * μ + σ ^ 2) * m t) t) :
    m (T : ℝ) = ∫ ω, geometricBrownianMotion x μ σ W T ω ^ 2 ∂P := by
  set a := 2 * μ + σ ^ 2
  let g : ℝ → ℝ := fun t ↦ m t * exp (-(a * t))
  have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ exp (-(a * s))) (exp (-(a * t)) * -(a * 1)) t :=
      (((hasDerivAt_id' t).const_mul a).neg).exp
    exact ((hderiv t).mul h1).congr_deriv (by ring)
  have hg_eq : g (T : ℝ) = g 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hg_deriv t).differentiableAt)
      (fun t ↦ (hg_deriv t).deriv) (T : ℝ) 0
  have hmT : m (T : ℝ) = x ^ 2 * exp (a * (T : ℝ)) := by
    dsimp [g] at hg_eq
    rw [mul_zero, neg_zero, exp_zero, mul_one, hm0] at hg_eq
    calc m (T : ℝ)
        = (m (T : ℝ) * exp (-(a * (T : ℝ)))) * exp (a * (T : ℝ)) := by
            rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
      _ = x ^ 2 * exp (a * (T : ℝ)) := by rw [hg_eq]
  rw [hmT, integral_sq_geometricBrownianMotion hW]

/-- Strong $\mathcal{F}_{n \cdot h}$-measurability of `gbmEulerGrid`. -/
theorem stronglyMeasurable_gbmEulerGrid (μ σ : ℝ) (h : ℝ≥0) (hW : Adapted ℱ W)
    (hξ : StronglyMeasurable[ℱ 0] ξ) (n : ℕ) :
    StronglyMeasurable[ℱ (n • h)] (gbmEulerGrid μ σ h W ξ n) :=
  stronglyMeasurable_eulerMaruyamaGrid (N := n) (measurable_const_mul μ) (measurable_const_mul σ)
    (fun _ _ _ _ hij ↦ nsmul_le_nsmul_left h.coe_nonneg hij) hW (zero_nsmul h ▸ hξ) le_rfl

/-- Square-integrability of every iterate of `gbmEulerGrid` when $\xi \in L^2(P)$. -/
theorem memLp_gbmEulerGrid (μ σ : ℝ) (h : ℝ≥0) (hW : IsFilteredPreBrownianReal ℱ W P)
    (hξm : StronglyMeasurable[ℱ 0] ξ) (hξ₂ : MemLp ξ 2 P) (n : ℕ) :
    MemLp (gbmEulerGrid μ σ h W ξ n) 2 P :=
  memLp_eulerMaruyamaGrid_of_lipschitz (N := n) (L := max |μ| |σ|)
    (fun x y ↦ by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    (fun x y ↦ by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
    (fun _ _ _ _ hij ↦ nsmul_le_nsmul_left h.coe_nonneg hij) hW (zero_nsmul h ▸ hξm) hξ₂ le_rfl

/-- Exact one-step first-moment recurrence $\mathbb{E}[X_{n+1}] = (1 + \mu h)\,\mathbb{E}[X_n]$
for `gbmEulerGrid`. -/
theorem integral_gbmEulerGrid_succ (μ σ : ℝ) (h : ℝ≥0) (hW : IsFilteredPreBrownianReal ℱ W P)
    (hξm : StronglyMeasurable[ℱ 0] ξ) (hξ₂ : MemLp ξ 2 P) (n : ℕ) :
    ∫ ω, gbmEulerGrid μ σ h W ξ (n + 1) ω ∂P =
      (1 + μ * (h : ℝ)) * ∫ ω, gbmEulerGrid μ σ h W ξ n ω ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hX₂ := memLp_gbmEulerGrid μ σ h hW hξm hξ₂ n
  have hX₁ := hX₂.integrable one_le_two
  have hrec := integral_eulerMaruyamaGrid_succ (b := fun x ↦ μ * x) (σ := fun x ↦ σ * x)
    (τ := fun k ↦ k • h) (N := n + 1) (measurable_const_mul μ) (measurable_const_mul σ)
    (fun _ _ _ _ hij ↦ nsmul_le_nsmul_left h.coe_nonneg hij) hW (zero_nsmul h ▸ hξm)
    (Nat.lt_succ_self n) hX₁ (hX₁.const_mul μ) (hX₂.const_mul σ)
  change ∫ ω, gbmEulerGrid μ σ h W ξ (n + 1) ω ∂P =
    (∫ ω, gbmEulerGrid μ σ h W ξ n ω ∂P) +
      (((n + 1) • h : ℝ≥0) - ((n • h : ℝ≥0) : ℝ)) *
        ∫ ω, μ * gbmEulerGrid μ σ h W ξ n ω ∂P at hrec
  have hdt : (((n + 1) • h : ℝ≥0) : ℝ) - ((n • h : ℝ≥0) : ℝ) = (h : ℝ) := by
    push_cast
    ring
  rw [hrec, hdt, integral_const_mul]
  ring

/-- Closed-form first moment $\mathbb{E}[X_n] = (1 + \mu h)^n\,\mathbb{E}[\xi]$ for
`gbmEulerGrid`. -/
theorem integral_gbmEulerGrid (μ σ : ℝ) (h : ℝ≥0) (hW : IsFilteredPreBrownianReal ℱ W P)
    (hξm : StronglyMeasurable[ℱ 0] ξ) (hξ₂ : MemLp ξ 2 P) (n : ℕ) :
    ∫ ω, gbmEulerGrid μ σ h W ξ n ω ∂P = (1 + μ * (h : ℝ)) ^ n * ∫ ω, ξ ω ∂P := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [integral_gbmEulerGrid_succ μ σ h hW hξm hξ₂ k, ih, pow_succ']
    ring

/-- Exact one-step second-moment recurrence
$\mathbb{E}[X_{n+1}^2] = (1 + (2\mu + \sigma^2)h + \mu^2 h^2)\,\mathbb{E}[X_n^2]$
for multiplicative-noise `gbmEulerGrid`. -/
theorem integral_sq_gbmEulerGrid_succ (μ σ : ℝ) (h : ℝ≥0) (hW : IsFilteredPreBrownianReal ℱ W P)
    (hξm : StronglyMeasurable[ℱ 0] ξ) (hξ₂ : MemLp ξ 2 P) (n : ℕ) :
    ∫ ω, gbmEulerGrid μ σ h W ξ (n + 1) ω ^ 2 ∂P =
      (1 + (2 * μ + σ ^ 2) * (h : ℝ) + μ ^ 2 * (h : ℝ) ^ 2) *
        ∫ ω, gbmEulerGrid μ σ h W ξ n ω ^ 2 ∂P := by
  let Xn := gbmEulerGrid μ σ h W ξ n
  have hXm : StronglyMeasurable[ℱ (n • h)] Xn :=
    stronglyMeasurable_gbmEulerGrid μ σ h hW.adapted hξm n
  have hX₂ : MemLp Xn 2 P := memLp_gbmEulerGrid μ σ h hW hξm hξ₂ n
  have hstep : n • h ≤ (n + 1) • h := nsmul_le_nsmul_left h.coe_nonneg (Nat.le_succ n)
  let U : Ω → ℝ := fun ω ↦ (1 + μ * (h : ℝ)) * Xn ω
  let V : Ω → ℝ := fun ω ↦ σ * Xn ω
  have heq (ω : Ω) :
      gbmEulerGrid μ σ h W ξ (n + 1) ω = U ω + V ω * (W ((n + 1) • h) ω - W (n • h) ω) := by
    rw [gbmEulerGrid_succ]
    dsimp [U, V, Xn]
    ring
  simp_rw [heq]
  rw [integral_add_mul_sub_sq hW hstep (hXm.const_mul _) (hXm.const_mul _)
    (hX₂.const_mul _) (hX₂.const_mul _)]
  have hU_sq : ∫ ω, U ω ^ 2 ∂P = (1 + μ * (h : ℝ)) ^ 2 * ∫ ω, Xn ω ^ 2 ∂P := by
    simp_rw [U, mul_pow, integral_const_mul]
  have hV_sq : ∫ ω, V ω ^ 2 ∂P = σ ^ 2 * ∫ ω, Xn ω ^ 2 ∂P := by
    simp_rw [V, mul_pow, integral_const_mul]
  have hdt : (((n + 1) • h : ℝ≥0) : ℝ) - ((n • h : ℝ≥0) : ℝ) = (h : ℝ) := by
    push_cast
    ring
  rw [hU_sq, hV_sq, hdt]
  dsimp only [Xn]
  ring

/-- Closed-form second moment
$\mathbb{E}[X_n^2] = (1 + (2\mu + \sigma^2)h + \mu^2 h^2)^n\,\mathbb{E}[\xi^2]$
for `gbmEulerGrid`. -/
theorem integral_sq_gbmEulerGrid (μ σ : ℝ) (h : ℝ≥0) (hW : IsFilteredPreBrownianReal ℱ W P)
    (hξm : StronglyMeasurable[ℱ 0] ξ) (hξ₂ : MemLp ξ 2 P) (n : ℕ) :
    ∫ ω, gbmEulerGrid μ σ h W ξ n ω ^ 2 ∂P =
      (1 + (2 * μ + σ ^ 2) * (h : ℝ) + μ ^ 2 * (h : ℝ) ^ 2) ^ n * ∫ ω, ξ ω ^ 2 ∂P := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [integral_sq_gbmEulerGrid_succ μ σ h hW hξm hξ₂ k, ih, pow_succ']
    ring

/-- Closed-form second moment for deterministic initial value $\xi \equiv x$:
$\mathbb{E}[(X_n^{(h)})^2] = x^2 (1 + (2\mu + \sigma^2)h + \mu^2 h^2)^n$. -/
theorem integral_sq_gbmEulerGrid_const (x μ σ : ℝ) (h : ℝ≥0)
    (hW : IsFilteredPreBrownianReal ℱ W P) (n : ℕ) :
    ∫ ω, gbmEulerGrid μ σ h W (fun _ ↦ x) n ω ^ 2 ∂P =
      x ^ 2 * (1 + (2 * μ + σ ^ 2) * (h : ℝ) + μ ^ 2 * (h : ℝ) ^ 2) ^ n := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [integral_sq_gbmEulerGrid μ σ h hW stronglyMeasurable_const (memLp_const x) n,
    integral_const, probReal_univ, one_smul, mul_comm]

end ContinuousAndGridMoments

/-! ### Order-1 weak convergence for geometric Brownian motion -/

section WeakConvergence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- Explicit $O(h)$ weak error bound for the identity test function $f(z) = z$ at horizon $T$
with $N \ge 1$ steps. -/
theorem abs_gbmWeakError_id_le (hW : IsFilteredPreBrownianReal ℱ W P) (x μ σ : ℝ) (T : ℝ≥0)
    {N : ℕ} (hN : 1 ≤ N) :
    |gbmWeakError x μ σ T W P id N| ≤
      (|x| * (T : ℝ) * μ ^ 2 * exp (2 * |μ| * (T : ℝ))) * ((T : ℝ) / (N : ℝ)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [gbmWeakError_def]
  simp only [id_eq]
  rw [integral_gbmEulerGrid μ σ (T / (N : ℝ≥0)) hW stronglyMeasurable_const (memLp_const x) N,
    integral_const, probReal_univ, one_smul,
    hW.toIsPreBrownianReal.integral_geometricBrownianMotion,
    NNReal.coe_div, NNReal.coe_natCast, mul_comm _ x]
  exact abs_pow_firstMomentFactor_sub_exp_le x μ T.coe_nonneg hN

/-- Order-1 weak convergence of the Euler–Maruyama scheme for geometric Brownian motion against
$f(z) = z$: $\mathbb{E}[X_N^{(T/N)}] - \mathbb{E}[S_T] = O(T / N)$ as $N \to \infty$. -/
theorem isBigO_gbmWeakError_id (hW : IsFilteredPreBrownianReal ℱ W P) (x μ σ : ℝ) (T : ℝ≥0) :
    (fun N : ℕ ↦ gbmWeakError x μ σ T W P id N) =O[atTop]
      (fun N : ℕ ↦ (T : ℝ) / (N : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨|x| * (T : ℝ) * μ ^ 2 * exp (2 * |μ| * (T : ℝ)),
    eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg T.coe_nonneg (Nat.cast_nonneg N))]
  exact abs_gbmWeakError_id_le hW x μ σ T hN

/-- Explicit $O(h)$ weak error bound for the quadratic test function $f(z) = z^2$ at horizon $T$
with $N \ge 1$ steps. -/
theorem abs_gbmWeakError_sq_le (hW : IsFilteredPreBrownianReal ℱ W P) (x μ σ : ℝ) (T : ℝ≥0)
    {N : ℕ} (hN : 1 ≤ N) :
    |gbmWeakError x μ σ T W P (· ^ 2) N| ≤
      gbmEulerSecondMomentErrorConst x μ σ (T : ℝ) * ((T : ℝ) / (N : ℝ)) := by
  rw [gbmWeakError_def, integral_sq_gbmEulerGrid_const x μ σ (T / (N : ℝ≥0)) hW N,
    integral_sq_geometricBrownianMotion hW.toIsPreBrownianReal x μ σ T,
    NNReal.coe_div, NNReal.coe_natCast]
  exact abs_pow_secondMomentFactor_sub_exp_le x μ σ T.coe_nonneg hN

/-- Order-1 weak convergence of the Euler–Maruyama scheme for geometric Brownian motion against
the smooth polynomial-growth test function $f(z) = z^2$:
$\mathbb{E}[(X_N^{(T/N)})^2] - \mathbb{E}[S_T^2] = O(T / N)$ as $N \to \infty$. -/
theorem isBigO_gbmWeakError_sq (hW : IsFilteredPreBrownianReal ℱ W P) (x μ σ : ℝ) (T : ℝ≥0) :
    (fun N : ℕ ↦ gbmWeakError x μ σ T W P (· ^ 2) N) =O[atTop]
      (fun N : ℕ ↦ (T : ℝ) / (N : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨gbmEulerSecondMomentErrorConst x μ σ (T : ℝ),
    eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg T.coe_nonneg (Nat.cast_nonneg N))]
  exact abs_gbmWeakError_sq_le hW x μ σ T hN

/-- Convergence to $0$ of the quadratic weak error as the grid refines ($N \to \infty$). -/
theorem tendsto_gbmWeakError_sq (hW : IsFilteredPreBrownianReal ℱ W P) (x μ σ : ℝ) (T : ℝ≥0) :
    Tendsto (fun N : ℕ ↦ gbmWeakError x μ σ T W P (· ^ 2) N) atTop (𝓝 0) := by
  have h0 : Tendsto (fun N : ℕ ↦ (T : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact (isBigO_gbmWeakError_sq hW x μ σ T).trans_tendsto h0

end WeakConvergence

/-! ### Domain-authentic Wiener-space witness -/

section Witness

/-- Concrete Wiener-space witness on `stdWienerInfinitePi` for driftless unit-volatility
geometric Brownian motion ($x = 1, \mu = 0, \sigma = 1, T = 1$): the continuous second moment is
$e$, every $N$-step Euler–Maruyama second moment is $(1 + 1/N)^N < e$ (non-trivial discretization
error), and the weak error is $O(1 / N)$ as $N \to \infty$. -/
theorem exists_gluedWiener_gbmEuler_witness :
    let W := gluedWienerProcess
    let P := stdWienerInfinitePi
    (∫ ω, geometricBrownianMotion 1 0 1 W 1 ω ^ 2 ∂P = exp 1) ∧
    (∀ N : ℕ, 1 ≤ N →
      ∫ ω, gbmEulerGrid 0 1 (1 / (N : ℝ≥0)) W (fun _ ↦ 1) N ω ^ 2 ∂P =
        (1 + 1 / (N : ℝ)) ^ N) ∧
    (∀ N : ℕ, 1 ≤ N → gbmWeakError 1 0 1 1 W P (· ^ 2) N < 0) ∧
    ((fun N : ℕ ↦ gbmWeakError 1 0 1 1 W P (· ^ 2) N) =O[atTop]
      (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ))) := by
  have hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using integral_sq_geometricBrownianMotion hW.toIsPreBrownianReal 1 0 1 1
  · intro N _
    simpa using integral_sq_gbmEulerGrid_const 1 0 1 (1 / (N : ℝ≥0)) hW N
  · intro N hN
    rw [gbmWeakError_def, integral_sq_gbmEulerGrid_const 1 0 1 (1 / (N : ℝ≥0)) hW N,
      integral_sq_geometricBrownianMotion hW.toIsPreBrownianReal 1 0 1 1]
    simp only [one_pow, one_mul, mul_zero, zero_add, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_natCast, zero_pow two_ne_zero, zero_mul, add_zero, mul_one, sub_lt_zero]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt : 1 + 1 / (N : ℝ) < exp (1 / (N : ℝ)) := by
      linarith [add_one_lt_exp (div_ne_zero one_ne_zero hN_pos.ne')]
    have hpow := pow_lt_pow_left₀ hlt (by positivity) (by omega : N ≠ 0)
    rw [← exp_nat_mul, mul_one_div_cancel hN_pos.ne'] at hpow
    exact hpow
  · simpa using isBigO_gbmWeakError_sq hW 1 0 1 1

end Witness

end ProbabilityTheory

end
