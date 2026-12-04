module

public import PaperLib.Probability.MarkovChain.PrimitiveMixing
public import PaperLib.Probability.StochasticApproximation.MarkovChainProcess
public import PaperLib.Probability.StochasticApproximation.SmoothLpLyapunov

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Constant-Stepsize Markovian Stochastic Approximation for Sup-Norm Contractions

This module develops finite-sample theory for constant-stepsize stochastic approximation
$\theta_{t+1} = \theta_t + \alpha(f(\theta_t, \zeta_t) - \theta_t)$ of $\ell_\infty$-contraction
operators $F(x) = \sum_{z \in Z} \nu(z) f(x, z)$ driven by a geometrically mixing finite-state
Markov chain $(\zeta_t)_{t \ge 0}$ under standard Lean axioms, building on the smooth regularized
$\ell_{2m}$ Moreau–Lyapunov potential `ProbabilityTheory.smoothLpPotential` from
`PaperLib.Probability.StochasticApproximation.SmoothLpLyapunov`:

- `ProbabilityTheory.contractionSAConstant`: universal prefactor
  $2^{21}(\max(A_1, 0) + 1)^3$.
- `ProbabilityTheory.norm_fixedPoint_le_div`: fixed-point bound $\|x^\star\|_\infty \le
  B_1 / (1 - \beta)$.
- `ProbabilityTheory.exists_stepsize_contraction_markovian_sa` and
  `ProbabilityTheory.exists_stepsize_contraction_markovian_sa_of_le`: explicit constant stepsize
  $\alpha > 0$ and horizon $T = \mathcal{O}\bigl(\frac{\log(|I|+2)\log(1/\varepsilon)}
  {(1-\kappa)(1-\beta)^3 \varepsilon^2}\bigr)$ achieving
  $\mathbb{E}[\|\theta_T - x^\star\|_\infty] \le \varepsilon$.
- `ProbabilityTheory.exists_contraction_markovian_sa_flipChain_witness`: non-degenerate witness
  instantiating the theorem on `Matrix.flipChainFinTwo`.

## Main declarations

* `ProbabilityTheory.contractionSAConstant`
* `ProbabilityTheory.contractionSAConstant_def`
* `ProbabilityTheory.contractionSAConstant_apply`
* `ProbabilityTheory.contractionSAConstant_pos`
* `ProbabilityTheory.norm_fixedPoint_le_div`
* `ProbabilityTheory.exists_stepsize_contraction_markovian_sa`
* `ProbabilityTheory.exists_stepsize_contraction_markovian_sa_of_le`
* `ProbabilityTheory.exists_contraction_markovian_sa_flipChain_witness`
-/

public section

open scoped BigOperators Matrix NNReal ENNReal Topology
open Filter Finset MeasureTheory

namespace ProbabilityTheory

section ContractionSampleComplexity

/-- Explicit universal prefactor $2^{21} (\max(A_1, 0) + 1)^3$ in the sample-complexity bound
for constant-stepsize Markovian stochastic approximation of sup-norm contractions, depending
solely on the Lipschitz constant $A_1$ of $f(\cdot, z)$. -/
noncomputable def contractionSAConstant (A₁ : ℝ) : ℝ :=
  (2 : ℝ) ^ 21 * (max A₁ 0 + 1) ^ 3

/-- Definitional formula for `contractionSAConstant`. -/
theorem contractionSAConstant_def :
    contractionSAConstant = fun A₁ : ℝ ↦ (2 : ℝ) ^ 21 * (max A₁ 0 + 1) ^ 3 := by
  ext A₁; rw [contractionSAConstant]

/-- Evaluation formula for `contractionSAConstant`. -/
@[simp, grind =]
theorem contractionSAConstant_apply (A₁ : ℝ) :
    contractionSAConstant A₁ = (2 : ℝ) ^ 21 * (max A₁ 0 + 1) ^ 3 := by
  rw [contractionSAConstant]

/-- `contractionSAConstant A₁` is strictly positive for all $A_1 \in \mathbb{R}$. -/
theorem contractionSAConstant_pos (A₁ : ℝ) : 0 < contractionSAConstant A₁ := by
  rw [contractionSAConstant_apply]
  have h1 : 0 < max A₁ 0 + 1 := by linarith [le_max_right A₁ 0]
  positivity

/-- A fixed point $x^\star = F(x^\star)$ of a $\beta$-contraction $F(x) = \sum_z \nu(z) f(x, z)$
with $\|f(0, z)\| \le B_1$ satisfies $\|x^\star\| \le B_1 / (1 - \beta)$. -/
theorem norm_fixedPoint_le_div {ι Z : Type*} [Fintype ι] [Fintype Z]
    {F : (ι → ℝ) → (ι → ℝ)} {f : (ι → ℝ) → Z → (ι → ℝ)} {ν : Z → ℝ}
    {β B₁ : ℝ} {xStar : ι → ℝ} (hν_prob : IsProbDist ν)
    (hβ₁ : β < 1) (hF_fix : F xStar = xStar)
    (hF_contr : ∀ x y : ι → ℝ, ‖F x - F y‖ ≤ β * ‖x - y‖)
    (hf_mean : ∀ x : ι → ℝ, (fun i ↦ ∑ z : Z, ν z * f x z i) = F x)
    (hf_zero : ∀ z : Z, ‖f 0 z‖ ≤ B₁) :
    ‖xStar‖ ≤ B₁ / (1 - β) := by
  obtain ⟨z₀⟩ := hν_prob.nonempty
  have hB₁ : 0 ≤ B₁ := (norm_nonneg (f 0 z₀)).trans (hf_zero z₀)
  have hF0 : ‖F 0‖ ≤ B₁ := by
    refine (pi_norm_le_iff_of_nonneg hB₁).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, ← congrFun (hf_mean 0) i]
    calc |∑ z : Z, ν z * f 0 z i|
        ≤ ∑ z : Z, |ν z * f 0 z i| := abs_sum_le_sum_abs _ _
      _ = ∑ z : Z, ν z * |f 0 z i| := sum_congr rfl fun z _ ↦ by
          rw [abs_mul, abs_of_nonneg (hν_prob.nonneg z)]
      _ ≤ ∑ z : Z, ν z * B₁ := sum_le_sum fun z _ ↦
          mul_le_mul_of_nonneg_left ((norm_le_pi_norm (f 0 z) i).trans (hf_zero z))
            (hν_prob.nonneg z)
      _ = B₁ := by rw [← sum_mul, hν_prob.sum_eq_one, one_mul]
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have hle : ‖xStar‖ ≤ β * ‖xStar‖ + B₁ := by
    calc ‖xStar‖
        = ‖F xStar‖ := by rw [hF_fix]
      _ = ‖(F xStar - F 0) + F 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖F xStar - F 0‖ + ‖F 0‖ := norm_add_le _ _
      _ ≤ β * ‖xStar - 0‖ + B₁ := add_le_add (hF_contr xStar 0) hF0
      _ = β * ‖xStar‖ + B₁ := by rw [sub_zero]
  rw [le_div_iff₀ h1β]
  linarith

private lemma exp_half_le_two_and_half_le_log_three :
    Real.exp (1 / 2 : ℝ) ≤ 2 ∧ (1 / 2 : ℝ) ≤ Real.log 3 := by
  have h12 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [Real.exp_neg] at h12
    have h2 : (2 : ℝ)⁻¹ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by linarith
    exact (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mp h2
  refine ⟨hexp, ?_⟩
  rw [← Real.log_exp (1 / 2 : ℝ)]
  exact Real.log_le_log (Real.exp_pos _) (by linarith)

private lemma card_add_one_rpow_le_two {d m : ℕ} (hd : 1 ≤ d)
    (hm : 2 * Real.log ((d : ℝ) + 2) ≤ (m : ℝ)) :
    ((d : ℝ) + 1) ^ ((1 : ℝ) / (m : ℝ)) ≤ 2 := by
  obtain ⟨hexp, hlog3⟩ := exp_half_le_two_and_half_le_log_three
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log ((d : ℝ) + 2) :=
    hlog3.trans (Real.log_le_log (by norm_num) (by linarith))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlog_le : Real.log ((d : ℝ) + 1) * ((1 : ℝ) / (m : ℝ)) ≤ 1 / 2 := by
    have h1 : Real.log ((d : ℝ) + 1) ≤ Real.log ((d : ℝ) + 2) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [mul_one_div, div_le_iff₀ hm_pos]
    linarith
  rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < (d : ℝ) + 1)]
  exact (Real.exp_le_exp.mpr hlog_le).trans hexp

private lemma card_rpow_le_two {d m : ℕ} (hd : 1 ≤ d)
    (hm : 2 * Real.log ((d : ℝ) + 2) ≤ (m : ℝ)) :
    (d : ℝ) ^ ((1 : ℝ) / (m : ℝ)) ≤ 2 := by
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hm_nn : (0 : ℝ) ≤ (1 : ℝ) / (m : ℝ) := by positivity
  exact (Real.rpow_le_rpow hd_nn (by linarith) hm_nn).trans (card_add_one_rpow_le_two hd hm)

private lemma card_rpow_half_le_two {d m : ℕ} (hd : 1 ≤ d) (hm1 : 1 ≤ m)
    (hm : 2 * Real.log ((d : ℝ) + 2) ≤ (m : ℝ)) :
    (d : ℝ) ^ (1 / (2 * (m : ℝ))) ≤ 2 := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp : 1 / (2 * (m : ℝ)) ≤ (1 : ℝ) / (m : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hm_pos]; linarith
  exact (Real.rpow_le_rpow_of_exponent_le hd1 hexp).trans (card_rpow_le_two hd hm)

private lemma card_rpow_half_mul_beta_le {d m : ℕ} {β : ℝ} (hd : 1 ≤ d)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hm : 2 * Real.log ((d : ℝ) + 2) / (1 - β) ≤ (m : ℝ)) :
    (d : ℝ) ^ (1 / (2 * (m : ℝ))) * β ≤ 1 - (1 - β) / 2 := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  obtain ⟨_, hlog3⟩ := exp_half_le_two_and_half_le_log_three
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log ((d : ℝ) + 2) :=
    hlog3.trans (Real.log_le_log (by norm_num) (by linarith))
  have hm_pos : (0 : ℝ) < (m : ℝ) :=
    lt_of_lt_of_le (div_pos (by linarith) h1β) hm
  let s : ℝ := (1 - β) / 4
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have h1s_pos : 0 < 1 - s := by dsimp [s]; linarith
  have hexp_s : Real.exp s ≤ (1 - s)⁻¹ := by
    have h1 : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
    rw [Real.exp_neg] at h1
    have h2 : ((1 - s)⁻¹)⁻¹ ≤ (Real.exp s)⁻¹ := by rwa [inv_inv]
    exact (inv_le_inv₀ (inv_pos.mpr h1s_pos) (Real.exp_pos s)).mp h2
  have hlog_d : Real.log (d : ℝ) * (1 / (2 * (m : ℝ))) ≤ s := by
    have hld : Real.log (d : ℝ) ≤ Real.log ((d : ℝ) + 2) :=
      Real.log_le_log (by linarith) (by linarith)
    have hmul : 2 * Real.log ((d : ℝ) + 2) ≤ (1 - β) * (m : ℝ) := by
      have := (div_le_iff₀ h1β).mp hm; linarith
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    dsimp [s]; linarith
  have hrpow : (d : ℝ) ^ (1 / (2 * (m : ℝ))) ≤ (1 - s)⁻¹ := by
    rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < (d : ℝ))]
    exact (Real.exp_le_exp.mpr hlog_d).trans hexp_s
  calc (d : ℝ) ^ (1 / (2 * (m : ℝ))) * β
      ≤ (1 - s)⁻¹ * β := mul_le_mul_of_nonneg_right hrpow hβ₀
    _ ≤ 1 - (1 - β) / 2 := by
        rw [inv_mul_le_iff₀ h1s_pos]
        dsimp [s]; nlinarith

private lemma one_sub_mul_le_pow {u : ℝ} (hu₁ : u ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * u ≤ (1 - u) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (1 - (k : ℝ) * u) * (1 - u) ≤ (1 - u) ^ k * (1 - u) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    rw [pow_succ]; push_cast
    nlinarith [sq_nonneg u]

private lemma affine_geom_le {u : ℕ → ℝ} {r F_fl : ℝ} (hr₁ : r ≤ 1)
    (hF : 0 ≤ F_fl) (hstep : ∀ k : ℕ, u (k + 1) ≤ (1 - r) * u k + r * F_fl) (k : ℕ) :
    u k ≤ (1 - r) ^ k * u 0 + F_fl := by
  have hsub : ∀ n : ℕ, u n - F_fl ≤ (1 - r) ^ n * (u 0 - F_fl) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : u (n + 1) - F_fl ≤ (1 - r) * (u n - F_fl) := by linarith [hstep n]
      have h2 : (1 - r) * (u n - F_fl) ≤ (1 - r) * ((1 - r) ^ n * (u 0 - F_fl)) :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      calc u (n + 1) - F_fl
          ≤ (1 - r) * ((1 - r) ^ n * (u 0 - F_fl)) := h1.trans h2
        _ = (1 - r) ^ (n + 1) * (u 0 - F_fl) := by rw [pow_succ']; ring
  have hpow_nn : 0 ≤ (1 - r) ^ k * F_fl := mul_nonneg (pow_nonneg (by linarith) k) hF
  linarith [hsub k]

private lemma log_forty_and_eight_hundred :
    Real.log 40 ≤ 6 ∧ ∀ A : ℝ, 1 ≤ A → Real.log (832 * A) ≤ 11 * A := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp_pow (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
    calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) h2 n
      _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  have h40 : Real.log 40 ≤ 6 := by
    have h6 := hexp_pow 6; norm_num at h6
    rw [← Real.log_exp (6 : ℝ)]; exact Real.log_le_log (by norm_num) (by linarith)
  refine ⟨h40, fun A hA ↦ ?_⟩
  have h832 : Real.log 832 ≤ 10 := by
    have h10 := hexp_pow 10; norm_num at h10
    rw [← Real.log_exp (10 : ℝ)]; exact Real.log_le_log (by norm_num) (by linarith)
  have hlogA : Real.log A ≤ A - 1 := by
    have hexpA : A ≤ Real.exp (A - 1) := by linarith [Real.add_one_le_exp (A - 1)]
    rw [← Real.log_exp (A - 1)]; exact Real.log_le_log (by linarith) hexpA
  rw [Real.log_mul (by norm_num) (by linarith)]; linarith

private lemma sa_step_growth_and_drift {ι Z : Type*} [Fintype ι]
    {F : (ι → ℝ) → (ι → ℝ)} {f : (ι → ℝ) → Z → (ι → ℝ)}
    {β A₁ B₁ M : ℝ} {xStar : ι → ℝ}
    (hβ₁ : β < 1) (hF_fix : F xStar = xStar)
    (hF_contr : ∀ x y : ι → ℝ, ‖F x - F y‖ ≤ β * ‖x - y‖)
    (hA₁ : 0 ≤ A₁) (hf_lip : ∀ (x y : ι → ℝ) (z : Z), ‖f x z - f y z‖ ≤ A₁ * ‖x - y‖)
    (hB₁ : 0 ≤ B₁) (hf_zero : ∀ z : Z, ‖f 0 z‖ ≤ B₁)
    (hM : ‖xStar‖ + B₁ + 1 ≤ M) :
    (∀ (x : ι → ℝ) (z : Z), ‖f x z - x‖ ≤ (A₁ + 1) * (‖x - xStar‖ + M)) ∧
    (∀ (x : ι → ℝ) (z : Z), ‖f x z - F x‖ ≤ (A₁ + 1) * (‖x - xStar‖ + M)) ∧
    (∀ (x y : ι → ℝ) (z : Z), ‖(f x z - F x) - (f y z - F y)‖ ≤ (A₁ + 1) * ‖x - y‖) := by
  have hfx_star (x : ι → ℝ) (z : Z) :
      ‖f x z - xStar‖ ≤ A₁ * ‖x - xStar‖ + (A₁ + 1) * ‖xStar‖ + B₁ := by
    calc ‖f x z - xStar‖
        = ‖(f x z - f 0 z) + f 0 z - xStar‖ := by rw [sub_add_cancel]
      _ ≤ ‖(f x z - f 0 z) + f 0 z‖ + ‖xStar‖ := norm_sub_le _ _
      _ ≤ ‖f x z - f 0 z‖ + ‖f 0 z‖ + ‖xStar‖ := by gcongr; exact norm_add_le _ _
      _ ≤ A₁ * ‖x - 0‖ + B₁ + ‖xStar‖ := by gcongr; exacts [hf_lip x 0 z, hf_zero z]
      _ = A₁ * ‖(x - xStar) + xStar‖ + B₁ + ‖xStar‖ := by rw [sub_zero, sub_add_cancel]
      _ ≤ A₁ * (‖x - xStar‖ + ‖xStar‖) + B₁ + ‖xStar‖ := by gcongr; exact norm_add_le _ _
      _ = A₁ * ‖x - xStar‖ + (A₁ + 1) * ‖xStar‖ + B₁ := by ring
  have hAM : (A₁ + 1) * ‖xStar‖ + B₁ ≤ (A₁ + 1) * M := by
    have : (A₁ + 1) * ‖xStar‖ + B₁ ≤ (A₁ + 1) * (‖xStar‖ + B₁ + 1) := by nlinarith
    exact this.trans (mul_le_mul_of_nonneg_left hM (by linarith))
  refine ⟨fun x z ↦ ?_, fun x z ↦ ?_, fun x y z ↦ ?_⟩
  · calc ‖f x z - x‖
        = ‖(f x z - xStar) - (x - xStar)‖ := by abel_nf
      _ ≤ ‖f x z - xStar‖ + ‖x - xStar‖ := norm_sub_le _ _
      _ ≤ (A₁ * ‖x - xStar‖ + (A₁ + 1) * ‖xStar‖ + B₁) + ‖x - xStar‖ := by
          gcongr; exact hfx_star x z
      _ ≤ (A₁ + 1) * ‖x - xStar‖ + (A₁ + 1) * M := by linarith
      _ = (A₁ + 1) * (‖x - xStar‖ + M) := by ring
  · have hFx : ‖F x - xStar‖ ≤ 1 * ‖x - xStar‖ := by
      have h1 : ‖F x - xStar‖ ≤ β * ‖x - xStar‖ := by
        have := hF_contr x xStar; rwa [hF_fix] at this
      exact h1.trans (mul_le_mul_of_nonneg_right hβ₁.le (norm_nonneg _))
    calc ‖f x z - F x‖
        = ‖(f x z - xStar) - (F x - xStar)‖ := by abel_nf
      _ ≤ ‖f x z - xStar‖ + ‖F x - xStar‖ := norm_sub_le _ _
      _ ≤ (A₁ * ‖x - xStar‖ + (A₁ + 1) * ‖xStar‖ + B₁) + 1 * ‖x - xStar‖ :=
          add_le_add (hfx_star x z) hFx
      _ ≤ (A₁ + 1) * ‖x - xStar‖ + (A₁ + 1) * M := by linarith
      _ = (A₁ + 1) * (‖x - xStar‖ + M) := by ring
  · have hFxy : ‖F x - F y‖ ≤ 1 * ‖x - y‖ :=
      (hF_contr x y).trans (mul_le_mul_of_nonneg_right hβ₁.le (norm_nonneg _))
    calc ‖(f x z - F x) - (f y z - F y)‖
        = ‖(f x z - f y z) - (F x - F y)‖ := by abel_nf
      _ ≤ ‖f x z - f y z‖ + ‖F x - F y‖ := norm_sub_le _ _
      _ ≤ A₁ * ‖x - y‖ + 1 * ‖x - y‖ := add_le_add (hf_lip x y z) hFxy
      _ = (A₁ + 1) * ‖x - y‖ := by ring

private lemma sa_trajectory_window_bounds {ι Z : Type*} [Fintype ι]
    {f : (ι → ℝ) → Z → (ι → ℝ)} {α A M : ℝ} {θ₀ xStar : ι → ℝ}
    (hα : 0 ≤ α) (hA : 0 ≤ A) (hM0 : 0 ≤ M)
    (hstep : ∀ (x : ι → ℝ) (z : Z), ‖f x z - x‖ ≤ A * (‖x - xStar‖ + M))
    (ζ : ℕ → Z) {τ : ℕ} (hατ : α * A * (max 1 τ : ℝ) ≤ 1 / 4) :
    (‖markovianSAIterate f α θ₀ ζ τ - xStar‖ + M ≤ 2 * (‖θ₀ - xStar‖ + M)) ∧
    ∀ t : ℕ, τ ≤ t →
      (‖markovianSAIterate f α θ₀ ζ (t - τ) - xStar‖ + M ≤
        2 * (‖markovianSAIterate f α θ₀ ζ t - xStar‖ + M)) ∧
      (‖markovianSAIterate f α θ₀ ζ t - markovianSAIterate f α θ₀ ζ (t - τ)‖ ≤
        2 * α * A * (τ : ℝ) * (‖markovianSAIterate f α θ₀ ζ t - xStar‖ + M)) := by
  let θ : ℕ → ι → ℝ := markovianSAIterate f α θ₀ ζ
  let R : ℕ → ℝ := fun s ↦ ‖θ s - xStar‖ + M
  have hR_nn (s : ℕ) : 0 ≤ R s := add_nonneg (norm_nonneg _) hM0
  have hmax1 : (1 : ℝ) ≤ (max 1 τ : ℝ) := by exact_mod_cast le_max_left 1 τ
  have hτ_le : (τ : ℝ) ≤ (max 1 τ : ℝ) := by exact_mod_cast le_max_right 1 τ
  have hαA_le : α * A ≤ 1 / 4 := by
    have : α * A * 1 ≤ α * A * (max 1 τ : ℝ) :=
      mul_le_mul_of_nonneg_left hmax1 (mul_nonneg hα hA)
    linarith
  have hinc (s : ℕ) : ‖θ (s + 1) - θ s‖ ≤ α * A * R s := by
    have heq : θ (s + 1) - θ s = α • (f (θ s) (ζ s) - θ s) := by
      dsimp [θ]; rw [markovianSAIterate_succ, add_sub_cancel_left]
    rw [heq, norm_smul, Real.norm_of_nonneg hα, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hstep (θ s) (ζ s)) hα
  have hR_fwd (s : ℕ) : R (s + 1) ≤ (1 + α * A) * R s := by
    dsimp [R]
    have htri : ‖θ (s + 1) - xStar‖ ≤ ‖θ s - xStar‖ + ‖θ (s + 1) - θ s‖ := by
      calc ‖θ (s + 1) - xStar‖ = ‖(θ s - xStar) + (θ (s + 1) - θ s)‖ := by abel_nf
        _ ≤ ‖θ s - xStar‖ + ‖θ (s + 1) - θ s‖ := norm_add_le _ _
    linarith [hinc s]
  have hR_bwd (s : ℕ) : (1 - α * A) * R s ≤ R (s + 1) := by
    dsimp [R]
    have htri : ‖θ s - xStar‖ ≤ ‖θ (s + 1) - xStar‖ + ‖θ (s + 1) - θ s‖ := by
      calc ‖θ s - xStar‖ = ‖(θ (s + 1) - xStar) - (θ (s + 1) - θ s)‖ := by abel_nf
        _ ≤ ‖θ (s + 1) - xStar‖ + ‖θ (s + 1) - θ s‖ := norm_sub_le _ _
    linarith [hinc s]
  have hR_bwd_iter (u k : ℕ) : (1 - α * A) ^ k * R u ≤ R (u + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_succ, pow_succ']
      calc (1 - α * A) * (1 - α * A) ^ k * R u
          = (1 - α * A) * ((1 - α * A) ^ k * R u) := by ring
        _ ≤ (1 - α * A) * R (u + k) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ R (u + k + 1) := hR_bwd (u + k)
  have hR_fwd_iter (k : ℕ) : R k ≤ (1 + α * A) ^ k * R 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      calc R (k + 1) ≤ (1 + α * A) * R k := hR_fwd k
        _ ≤ (1 + α * A) * ((1 + α * A) ^ k * R 0) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (1 + α * A) * (1 + α * A) ^ k * R 0 := by ring
  have htele (u d : ℕ) : ‖θ (u + d) - θ u‖ ≤ ∑ j ∈ range d, ‖θ (u + j + 1) - θ (u + j)‖ := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [sum_range_succ, show u + (d + 1) = u + d + 1 by omega]
      calc ‖θ (u + d + 1) - θ u‖
          = ‖(θ (u + d) - θ u) + (θ (u + d + 1) - θ (u + d))‖ := by abel_nf
        _ ≤ ‖θ (u + d) - θ u‖ + ‖θ (u + d + 1) - θ (u + d)‖ := norm_add_le _ _
        _ ≤ (∑ j ∈ range d, ‖θ (u + j + 1) - θ (u + j)‖) +
              ‖θ (u + d + 1) - θ (u + d)‖ := add_le_add_left ih _
  refine ⟨?_, fun t ht ↦ ?_⟩
  · have hexp : (1 + α * A) ^ τ ≤ 2 := by
      have h1 : 1 + α * A ≤ Real.exp (α * A) := by linarith [Real.add_one_le_exp (α * A)]
      have h2 : (1 + α * A) ^ τ ≤ Real.exp ((τ : ℝ) * (α * A)) := by
        calc (1 + α * A) ^ τ ≤ Real.exp (α * A) ^ τ := pow_le_pow_left₀ (by positivity) h1 τ
          _ = Real.exp ((τ : ℝ) * (α * A)) := by rw [← Real.exp_nat_mul]
      have h3 : (τ : ℝ) * (α * A) ≤ 1 / 2 := by
        have : α * A * (τ : ℝ) ≤ α * A * (max 1 τ : ℝ) :=
          mul_le_mul_of_nonneg_left hτ_le (mul_nonneg hα hA)
        linarith
      exact h2.trans ((Real.exp_le_exp.mpr h3).trans exp_half_le_two_and_half_le_log_three.1)
    have hR0_eq : R 0 = ‖θ₀ - xStar‖ + M := by dsimp [R, θ]; rw [markovianSAIterate_zero]
    exact (hR_fwd_iter τ).trans ((mul_le_mul_of_nonneg_right hexp (hR_nn 0)).trans_eq
      (by rw [hR0_eq]))
  · have hRu_le (u : ℕ) (hu1 : t - τ ≤ u) (hu2 : u ≤ t) : R u ≤ 2 * R t := by
      let k : ℕ := t - u
      have huk : u + k = t := Nat.add_sub_of_le hu2
      have hkτ : (k : ℝ) ≤ (max 1 τ : ℝ) := by
        have : k ≤ τ := by omega
        exact (Nat.cast_le.mpr this).trans hτ_le
      have hpow_ge : (1 / 2 : ℝ) ≤ (1 - α * A) ^ k := by
        have hbern := one_sub_mul_le_pow (u := α * A) (by linarith) k
        have hku : (k : ℝ) * (α * A) ≤ 1 / 4 := by
          have : α * A * (k : ℝ) ≤ α * A * (max 1 τ : ℝ) :=
            mul_le_mul_of_nonneg_left hkτ (mul_nonneg hα hA)
          linarith
        linarith
      have hiter := hR_bwd_iter u k
      rw [huk] at hiter
      have hhalf : (1 / 2 : ℝ) * R u ≤ (1 - α * A) ^ k * R u :=
        mul_le_mul_of_nonneg_right hpow_ge (hR_nn u)
      linarith
    refine ⟨hRu_le (t - τ) le_rfl (Nat.sub_le t τ), ?_⟩
    have hadd : t - τ + τ = t := Nat.sub_add_cancel ht
    calc ‖θ t - θ (t - τ)‖
        = ‖θ (t - τ + τ) - θ (t - τ)‖ := by rw [hadd]
      _ ≤ ∑ j ∈ range τ, ‖θ (t - τ + j + 1) - θ (t - τ + j)‖ := htele (t - τ) τ
      _ ≤ ∑ _j ∈ range τ, (2 * α * A * R t) := by
          refine sum_le_sum fun j hj ↦ ?_
          have hj_lt : j < τ := mem_range.mp hj
          have h1 := hinc (t - τ + j)
          have h2 := hRu_le (t - τ + j) (by omega) (by omega)
          have h3 : α * A * R (t - τ + j) ≤ α * A * (2 * R t) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg hα hA)
          linarith
      _ = 2 * α * A * (τ : ℝ) * R t := by simp [card_range]; ring

private lemma smoothLpPotential_step_pointwise
    {ι Z : Type*} [Fintype ι] [Nonempty ι]
    {F : (ι → ℝ) → (ι → ℝ)} {f : (ι → ℝ) → Z → (ι → ℝ)}
    {β A₁ B₁ M α δ : ℝ} {θ₀ xStar : ι → ℝ} {m τ : ℕ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hF_fix : F xStar = xStar)
    (hF_contr : ∀ x y : ι → ℝ, ‖F x - F y‖ ≤ β * ‖x - y‖)
    (hA₁ : 0 ≤ A₁) (hf_lip : ∀ (x y : ι → ℝ) (z : Z), ‖f x z - f y z‖ ≤ A₁ * ‖x - y‖)
    (hB₁ : 0 ≤ B₁) (hf_zero : ∀ z : Z, ‖f 0 z‖ ≤ B₁)
    (hM_ge : ‖xStar‖ + B₁ + 1 ≤ M) (hm1 : 1 ≤ m)
    (hm_lb : 2 * Real.log ((Fintype.card ι : ℝ) + 2) / (1 - β) ≤ (m : ℝ))
    (hδ : 0 < δ) (hα : 0 < α)
    (hατ : α * (A₁ + 1) * (max 1 τ : ℝ) ≤ 1 / 4)
    (ζ : ℕ → Z) {t : ℕ} (ht : τ ≤ t) :
    smoothLpPotential m δ (markovianSAIterate f α θ₀ ζ (t + 1) - xStar) ≤
      (1 + α * (-(1 - β) + 20 * (8 * (m : ℝ)) * (A₁ + 1) ^ 2 * (max 1 τ : ℝ) * α)) *
        smoothLpPotential m δ (markovianSAIterate f α θ₀ ζ t - xStar) +
      (α * δ ^ 2 + 10 * (8 * (m : ℝ)) * (A₁ + 1) ^ 2 * (max 1 τ : ℝ) * M ^ 2 * α ^ 2) +
      α * ∑ i : ι, smoothLpGrad m δ (markovianSAIterate f α θ₀ ζ (t - τ) - xStar) i *
        (f (markovianSAIterate f α θ₀ ζ (t - τ)) (ζ t) i -
          F (markovianSAIterate f α θ₀ ζ (t - τ)) i) := by
  let A : ℝ := A₁ + 1
  let L : ℝ := 8 * (m : ℝ)
  let τp : ℝ := (max 1 τ : ℝ)
  have hA_ge1 : 1 ≤ A := by dsimp [A]; linarith
  have hM_ge1 : 1 ≤ M := le_trans (by linarith [norm_nonneg xStar]) hM_ge
  have hL_ge8 : 8 ≤ L := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    dsimp [L]; linarith
  have hτp_ge1 : 1 ≤ τp := by dsimp [τp]; exact_mod_cast le_max_left 1 τ
  have hτ_le_τp : (τ : ℝ) ≤ τp := by dsimp [τp]; exact_mod_cast le_max_right 1 τ
  have hd_ge1 : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hm_lb0 : 2 * Real.log ((Fintype.card ι : ℝ) + 2) ≤ (m : ℝ) := by
    obtain ⟨_, hlog3⟩ := exp_half_le_two_and_half_le_log_three
    have hlog_pos : 0 < Real.log ((Fintype.card ι : ℝ) + 2) := by
      have hcard : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hd_ge1
      have h3 : (3 : ℝ) ≤ (Fintype.card ι : ℝ) + 2 := by linarith
      exact lt_of_lt_of_le (by norm_num) (hlog3.trans (Real.log_le_log (by norm_num) h3))
    exact (le_div_self (a := 2 * Real.log ((Fintype.card ι : ℝ) + 2))
      (by positivity) (sub_pos.mpr hβ₁) (by linarith)).trans hm_lb
  have hcard_1m : (Fintype.card ι : ℝ) ^ ((1 : ℝ) / (m : ℝ)) ≤ 2 := card_rpow_le_two hd_ge1 hm_lb0
  have hcard_2m : (Fintype.card ι : ℝ) ^ (1 / (2 * (m : ℝ))) ≤ 2 :=
    card_rpow_half_le_two hd_ge1 hm1 hm_lb0
  have hcard_β : (Fintype.card ι : ℝ) ^ (1 / (2 * (m : ℝ))) * β ≤ 1 - (1 - β) / 2 :=
    card_rpow_half_mul_beta_le hd_ge1 hβ₀ hβ₁ hm_lb
  obtain ⟨hstep_gx, hstep_Δ, hlip_Δ⟩ :=
    sa_step_growth_and_drift hβ₁ hF_fix hF_contr hA₁ hf_lip hB₁ hf_zero hM_ge
  obtain ⟨_, hwin⟩ := sa_trajectory_window_bounds hα.le (by linarith : 0 ≤ A)
    (by linarith : 0 ≤ M) hstep_gx ζ hατ
  obtain ⟨hR_lag, hdiff_lag⟩ := hwin t ht
  let θ : ℕ → ι → ℝ := markovianSAIterate f α θ₀ ζ
  set z_t : ι → ℝ := θ t - xStar
  set z_lag : ι → ℝ := θ (t - τ) - xStar
  set R_t : ℝ := ‖z_t‖ + M
  have hΦ_nn : 0 ≤ smoothLpPotential m δ z_t := smoothLpPotential_nonneg hm1 hδ z_t
  have hRt_sq : R_t ^ 2 ≤ 4 * smoothLpPotential m δ z_t + 2 * M ^ 2 := by
    have h1 : R_t ^ 2 ≤ 2 * ‖z_t‖ ^ 2 + 2 * M ^ 2 := by
      dsimp [R_t]; nlinarith [sq_nonneg (‖z_t‖ - M)]
    linarith [half_norm_sq_le_smoothLpPotential hm1 hδ z_t]
  have hstep_eq : θ (t + 1) - xStar = z_t + α • (f (θ t) (ζ t) - θ t) := by
    dsimp [θ, z_t]; rw [markovianSAIterate_succ]; abel
  have htaylor := smoothLpPotential_add_le hm1 hδ z_t (α • (f (θ t) (ζ t) - θ t))
  rw [← hstep_eq] at htaylor
  have hLm_le : (4 * (m : ℝ)) * (Fintype.card ι : ℝ) ^ ((1 : ℝ) / (m : ℝ)) ≤ L := by
    dsimp [L]; nlinarith
  have hquad : ((4 * (m : ℝ)) * (Fintype.card ι : ℝ) ^ ((1 : ℝ) / (m : ℝ)) / 2) *
        ‖α • (f (θ t) (ζ t) - θ t)‖ ^ 2 ≤
      2 * L * A ^ 2 * α ^ 2 * smoothLpPotential m δ z_t + L * A ^ 2 * M ^ 2 * α ^ 2 := by
    have hn : ‖α • (f (θ t) (ζ t) - θ t)‖ ≤ α * A * R_t := by
      rw [norm_smul, Real.norm_of_nonneg hα.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hstep_gx (θ t) (ζ t)) hα.le
    have hn_sq : ‖α • (f (θ t) (ζ t) - θ t)‖ ^ 2 ≤ α ^ 2 * A ^ 2 * R_t ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hn 2; linarith
    calc ((4 * (m : ℝ)) * (Fintype.card ι : ℝ) ^ ((1 : ℝ) / (m : ℝ)) / 2) *
          ‖α • (f (θ t) (ζ t) - θ t)‖ ^ 2
        ≤ (L / 2) * (α ^ 2 * A ^ 2 * R_t ^ 2) :=
          mul_le_mul (by linarith) hn_sq (sq_nonneg _) (by positivity)
      _ ≤ (L / 2) * (α ^ 2 * A ^ 2 * (4 * smoothLpPotential m δ z_t + 2 * M ^ 2)) := by gcongr
      _ = 2 * L * A ^ 2 * α ^ 2 * smoothLpPotential m δ z_t + L * A ^ 2 * M ^ 2 * α ^ 2 := by ring
  set D_t : ℝ := ∑ i : ι, smoothLpGrad m δ z_t i * (F (θ t) i - θ t i)
  set E₁ : ℝ := ∑ i : ι, smoothLpGrad m δ z_t i *
    ((f (θ t) (ζ t) i - F (θ t) i) - (f (θ (t - τ)) (ζ t) i - F (θ (t - τ)) i))
  set E₂ : ℝ := ∑ i : ι, (smoothLpGrad m δ z_t i - smoothLpGrad m δ z_lag i) *
    (f (θ (t - τ)) (ζ t) i - F (θ (t - τ)) i)
  set E₃ : ℝ := ∑ i : ι, smoothLpGrad m δ z_lag i * (f (θ (t - τ)) (ζ t) i - F (θ (t - τ)) i)
  have hdecomp : (∑ i : ι, smoothLpGrad m δ z_t i *
        (α • (f (θ t) (ζ t) - θ t)) i) = α * (D_t + E₁ + E₂ + E₃) := by
    dsimp [D_t, E₁, E₂, E₃]
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    ring
  have hDt : D_t ≤ -(1 - β) * smoothLpPotential m δ z_t + δ ^ 2 :=
    smoothLpGrad_contraction_drift hm1 hδ hβ₀ hF_fix hF_contr hcard_β (θ t)
  have hE₁ : E₁ ≤ 12 * α * A ^ 2 * (τ : ℝ) * smoothLpPotential m δ z_t +
      4 * α * A ^ 2 * (τ : ℝ) * M ^ 2 := by
    let Δdiff : ι → ℝ := (f (θ t) (ζ t) - F (θ t)) - (f (θ (t - τ)) (ζ t) - F (θ (t - τ)))
    have hnorm_Δ : ‖Δdiff‖ ≤ 2 * α * A ^ 2 * (τ : ℝ) * R_t := by
      calc ‖Δdiff‖ ≤ A * ‖θ t - θ (t - τ)‖ := hlip_Δ (θ t) (θ (t - τ)) (ζ t)
        _ ≤ A * (2 * α * A * (τ : ℝ) * R_t) := mul_le_mul_of_nonneg_left hdiff_lag (by positivity)
        _ = 2 * α * A ^ 2 * (τ : ℝ) * R_t := by ring
    have hgrad_l1 : ∑ i : ι, |smoothLpGrad m δ z_t i| ≤ 2 * √(2 * smoothLpPotential m δ z_t) :=
      (sum_abs_smoothLpGrad_le hm1 hδ z_t).trans
        (mul_le_mul_of_nonneg_right hcard_2m (Real.sqrt_nonneg _))
    have hamgm :
        2 * √(2 * smoothLpPotential m δ z_t) * R_t ≤ 6 * smoothLpPotential m δ z_t + 2 * M ^ 2 := by
      have hsq : √(2 * smoothLpPotential m δ z_t) ^ 2 = 2 * smoothLpPotential m δ z_t :=
        Real.sq_sqrt (by positivity)
      nlinarith [sq_nonneg (√(2 * smoothLpPotential m δ z_t) - R_t)]
    calc E₁ ≤ ∑ i : ι, |smoothLpGrad m δ z_t i| * |Δdiff i| :=
          sum_le_sum fun i _ ↦ (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ ∑ i : ι, |smoothLpGrad m δ z_t i| * ‖Δdiff‖ := sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (norm_le_pi_norm Δdiff i) (abs_nonneg _)
      _ = (∑ i : ι, |smoothLpGrad m δ z_t i|) * ‖Δdiff‖ := (sum_mul ..).symm
      _ ≤ (2 * √(2 * smoothLpPotential m δ z_t)) * (2 * α * A ^ 2 * (τ : ℝ) * R_t) :=
          mul_le_mul hgrad_l1 hnorm_Δ (norm_nonneg _) (by positivity)
      _ = 2 * α * A ^ 2 * (τ : ℝ) * (2 * √(2 * smoothLpPotential m δ z_t) * R_t) := by ring
      _ ≤ 2 * α * A ^ 2 * (τ : ℝ) * (6 * smoothLpPotential m δ z_t + 2 * M ^ 2) :=
          mul_le_mul_of_nonneg_left hamgm (by positivity)
      _ = 12 * α * A ^ 2 * (τ : ℝ) * smoothLpPotential m δ z_t +
            4 * α * A ^ 2 * (τ : ℝ) * M ^ 2 := by ring
  have hE₂ : E₂ ≤ 16 * L * α * A ^ 2 * (τ : ℝ) * smoothLpPotential m δ z_t +
      8 * L * α * A ^ 2 * (τ : ℝ) * M ^ 2 := by
    let Δlag : ι → ℝ := f (θ (t - τ)) (ζ t) - F (θ (t - τ))
    have hnorm_lag : ‖Δlag‖ ≤ 2 * A * R_t :=
      (hstep_Δ (θ (t - τ)) (ζ t)).trans
        ((mul_le_mul_of_nonneg_left hR_lag (by positivity)).trans_eq (by ring))
    have hgrad_lip : ∑ i : ι, |smoothLpGrad m δ z_t i - smoothLpGrad m δ z_lag i| ≤
        L * (2 * α * A * (τ : ℝ) * R_t) := by
      have hsub : z_t - z_lag = θ t - θ (t - τ) := by dsimp [z_t, z_lag]; abel
      calc ∑ i : ι, |smoothLpGrad m δ z_t i - smoothLpGrad m δ z_lag i|
          ≤ ((4 * (m : ℝ)) * (Fintype.card ι : ℝ) ^ ((1 : ℝ) / (m : ℝ))) * ‖z_t - z_lag‖ :=
            sum_abs_smoothLpGrad_sub_le hm1 hδ z_t z_lag
        _ ≤ L * (2 * α * A * (τ : ℝ) * R_t) := by
            rw [hsub]
            exact mul_le_mul hLm_le hdiff_lag (norm_nonneg _) (by positivity)
    calc E₂ ≤ ∑ i : ι, |smoothLpGrad m δ z_t i - smoothLpGrad m δ z_lag i| * |Δlag i| :=
          sum_le_sum fun i _ ↦ (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ ∑ i : ι, |smoothLpGrad m δ z_t i - smoothLpGrad m δ z_lag i| * ‖Δlag‖ :=
          sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (norm_le_pi_norm Δlag i) (abs_nonneg _)
      _ = (∑ i : ι, |smoothLpGrad m δ z_t i - smoothLpGrad m δ z_lag i|) * ‖Δlag‖ :=
          (sum_mul ..).symm
      _ ≤ (L * (2 * α * A * (τ : ℝ) * R_t)) * (2 * A * R_t) :=
          mul_le_mul hgrad_lip hnorm_lag (norm_nonneg _) (by positivity)
      _ = 4 * L * α * A ^ 2 * (τ : ℝ) * R_t ^ 2 := by ring
      _ ≤ 4 * L * α * A ^ 2 * (τ : ℝ) * (4 * smoothLpPotential m δ z_t + 2 * M ^ 2) :=
          mul_le_mul_of_nonneg_left hRt_sq (by positivity)
      _ = 16 * L * α * A ^ 2 * (τ : ℝ) * smoothLpPotential m δ z_t +
            8 * L * α * A ^ 2 * (τ : ℝ) * M ^ 2 := by ring
  have h12_le : 12 * (τ : ℝ) ≤ 2 * L * τp := by
    calc 12 * (τ : ℝ) ≤ (2 * L) * (τ : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg τ)
      _ ≤ (2 * L) * τp := mul_le_mul_of_nonneg_left hτ_le_τp (by positivity)
  have h16_le : 16 * L * (τ : ℝ) ≤ 16 * L * τp :=
    mul_le_mul_of_nonneg_left hτ_le_τp (by positivity)
  have h2L_le : 2 * L ≤ 2 * L * τp :=
    le_mul_of_one_le_right (by positivity) hτp_ge1
  have hcoeff_Φ : 12 * (τ : ℝ) + 16 * L * (τ : ℝ) + 2 * L ≤ 20 * L * τp := by linarith
  have h4_le : 4 * (τ : ℝ) ≤ L * τp := by
    calc 4 * (τ : ℝ) ≤ L * (τ : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg τ)
      _ ≤ L * τp := mul_le_mul_of_nonneg_left hτ_le_τp (by positivity)
  have h8_le : 8 * L * (τ : ℝ) ≤ 8 * L * τp :=
    mul_le_mul_of_nonneg_left hτ_le_τp (by positivity)
  have hL_le : L ≤ L * τp := le_mul_of_one_le_right (by positivity) hτp_ge1
  have hcoeff_M : 4 * (τ : ℝ) + 8 * L * (τ : ℝ) + L ≤ 10 * L * τp := by linarith
  rw [hdecomp] at htaylor
  have hcomb1 : (12 * (τ : ℝ) + 16 * L * (τ : ℝ) + 2 * L) *
        (A ^ 2 * α ^ 2 * smoothLpPotential m δ z_t) ≤
      20 * L * τp * (A ^ 2 * α ^ 2 * smoothLpPotential m δ z_t) :=
    mul_le_mul_of_nonneg_right hcoeff_Φ (by positivity)
  have hcomb2 : (4 * (τ : ℝ) + 8 * L * (τ : ℝ) + L) * (A ^ 2 * M ^ 2 * α ^ 2) ≤
      10 * L * τp * (A ^ 2 * M ^ 2 * α ^ 2) :=
    mul_le_mul_of_nonneg_right hcoeff_M (by positivity)
  have hα_lin : α * (D_t + E₁ + E₂ + E₃) ≤
      α * ((-(1 - β) + (12 * (τ : ℝ) + 16 * L * (τ : ℝ)) * A ^ 2 * α) *
          smoothLpPotential m δ z_t +
        δ ^ 2 + (4 * (τ : ℝ) + 8 * L * (τ : ℝ)) * A ^ 2 * M ^ 2 * α + E₃) := by
    refine mul_le_mul_of_nonneg_left ?_ hα.le
    linarith [hDt, hE₁, hE₂]
  have hsum_all : smoothLpPotential m δ (θ (t + 1) - xStar) ≤
      (1 + α * (-(1 - β) + 20 * L * A ^ 2 * τp * α)) * smoothLpPotential m δ z_t +
      (α * δ ^ 2 + 10 * L * A ^ 2 * τp * M ^ 2 * α ^ 2) + α * E₃ := by
    calc smoothLpPotential m δ (θ (t + 1) - xStar)
        ≤ smoothLpPotential m δ z_t + α * (D_t + E₁ + E₂ + E₃) +
            ((4 * (m : ℝ)) * (Fintype.card ι : ℝ) ^ ((1 : ℝ) / (m : ℝ)) / 2) *
              ‖α • (f (θ t) (ζ t) - θ t)‖ ^ 2 := htaylor
      _ ≤ smoothLpPotential m δ z_t +
            α * ((-(1 - β) + (12 * (τ : ℝ) + 16 * L * (τ : ℝ)) * A ^ 2 * α) *
                smoothLpPotential m δ z_t +
              δ ^ 2 + (4 * (τ : ℝ) + 8 * L * (τ : ℝ)) * A ^ 2 * M ^ 2 * α + E₃) +
            (2 * L * A ^ 2 * α ^ 2 * smoothLpPotential m δ z_t + L * A ^ 2 * M ^ 2 * α ^ 2) := by
          gcongr
      _ = smoothLpPotential m δ z_t + α * (-(1 - β) * smoothLpPotential m δ z_t + δ ^ 2 + E₃) +
            (12 * (τ : ℝ) + 16 * L * (τ : ℝ) + 2 * L) *
              (A ^ 2 * α ^ 2 * smoothLpPotential m δ z_t) +
            (4 * (τ : ℝ) + 8 * L * (τ : ℝ) + L) * (A ^ 2 * M ^ 2 * α ^ 2) := by ring
      _ ≤ smoothLpPotential m δ z_t + α * (-(1 - β) * smoothLpPotential m δ z_t + δ ^ 2 + E₃) +
            20 * L * τp * (A ^ 2 * α ^ 2 * smoothLpPotential m δ z_t) +
            10 * L * τp * (A ^ 2 * M ^ 2 * α ^ 2) := by gcongr
      _ = (1 + α * (-(1 - β) + 20 * L * A ^ 2 * τp * α)) * smoothLpPotential m δ z_t +
            (α * δ ^ 2 + 10 * L * A ^ 2 * τp * M ^ 2 * α ^ 2) + α * E₃ := by ring
  exact hsum_all

private lemma expected_E₃_mixing_le
    {ι Z Ω : Type*} [Fintype ι] [Nonempty ι] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : (ι → ℝ) → (ι → ℝ)} {f : (ι → ℝ) → Z → (ι → ℝ)}
    {P_Z : Matrix Z Z ℝ} {ν : Z → ℝ} {ζ : ℕ → Ω → Z}
    {β A₁ B₁ M α δ : ℝ} (θ₀ : ι → ℝ) {xStar : ι → ℝ} {m τ : ℕ}
    (hν_prob : IsProbDist ν) (hchain : IsFiniteMarkovChain P_Z μ ζ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hF_fix : F xStar = xStar)
    (hF_contr : ∀ x y : ι → ℝ, ‖F x - F y‖ ≤ β * ‖x - y‖)
    (hf_mean : ∀ x : ι → ℝ, (fun i ↦ ∑ z : Z, ν z * f x z i) = F x)
    (hA₁ : 0 ≤ A₁) (hf_lip : ∀ (x y : ι → ℝ) (z : Z), ‖f x z - f y z‖ ≤ A₁ * ‖x - y‖)
    (hB₁ : 0 ≤ B₁) (hf_zero : ∀ z : Z, ‖f 0 z‖ ≤ B₁)
    (hM_ge : ‖xStar‖ + B₁ + 1 ≤ M) (hm1 : 1 ≤ m)
    (hm_lb : 2 * Real.log ((Fintype.card ι : ℝ) + 2) / (1 - β) ≤ (m : ℝ))
    (hδ : 0 < δ) (hδM : δ ^ 2 ≤ M ^ 2) (hα : 0 < α)
    (hατ : α * (A₁ + 1) * (max 1 τ : ℝ) ≤ 1 / 4)
    {t : ℕ} (ht : τ ≤ t) :
    ∫ ω, (∑ i : ι, smoothLpGrad m δ
        (markovianSAIterate f α θ₀ (fun u ↦ ζ u ω) (t - τ) - xStar) i *
      (f (markovianSAIterate f α θ₀ (fun u ↦ ζ u ω) (t - τ)) (ζ t ω) i -
        F (markovianSAIterate f α θ₀ (fun u ↦ ζ u ω) (t - τ)) i)) ∂μ ≤
      96 * (A₁ + 1) * P_Z.maxTvDist ν τ *
        ∫ ω, smoothLpPotential m δ (markovianSAIterate f α θ₀ (fun u ↦ ζ u ω) t - xStar) ∂μ +
      52 * (A₁ + 1) * M ^ 2 * P_Z.maxTvDist ν τ := by
  let A : ℝ := A₁ + 1
  let η : ℝ := P_Z.maxTvDist ν τ
  have hA_ge1 : 1 ≤ A := by dsimp [A]; linarith
  have hM_ge1 : 1 ≤ M := le_trans (by linarith [norm_nonneg xStar]) hM_ge
  have hη_nn : 0 ≤ η := Matrix.maxTvDist_nonneg P_Z ν τ
  have hd_ge1 : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hm_lb0 : 2 * Real.log ((Fintype.card ι : ℝ) + 2) ≤ (m : ℝ) := by
    obtain ⟨_, hlog3⟩ := exp_half_le_two_and_half_le_log_three
    have hlog_pos : 0 < Real.log ((Fintype.card ι : ℝ) + 2) := by
      have hcard : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hd_ge1
      have h3 : (3 : ℝ) ≤ (Fintype.card ι : ℝ) + 2 := by linarith
      exact lt_of_lt_of_le (by norm_num) (hlog3.trans (Real.log_le_log (by norm_num) h3))
    exact (le_div_self (a := 2 * Real.log ((Fintype.card ι : ℝ) + 2))
      (by positivity) (sub_pos.mpr hβ₁) (by linarith)).trans hm_lb
  have hcard_add1 : ((Fintype.card ι : ℝ) + 1) ^ ((1 : ℝ) / (m : ℝ)) ≤ 2 :=
    card_add_one_rpow_le_two hd_ge1 hm_lb0
  have hcard_2m : (Fintype.card ι : ℝ) ^ (1 / (2 * (m : ℝ))) ≤ 2 :=
    card_rpow_half_le_two hd_ge1 hm1 hm_lb0
  obtain ⟨hstep_gx, hstep_Δ, _⟩ :=
    sa_step_growth_and_drift hβ₁ hF_fix hF_contr hA₁ hf_lip hB₁ hf_zero hM_ge
  let θ : ℕ → Ω → ι → ℝ := fun s ω ↦ markovianSAIterate f α θ₀ (fun u ↦ ζ u ω) s
  obtain ⟨H_t, hH_t⟩ := exists_markovianSAIterate_prefix_fn f α θ₀ t
  obtain ⟨H_lag, hH_lag⟩ := exists_markovianSAIterate_prefix_fn f α θ₀ (t - τ)
  have hint_Φ : Integrable (fun ω ↦ smoothLpPotential m δ (θ t ω - xStar)) μ := by
    have heq : (fun ω ↦ smoothLpPotential m δ (θ t ω - xStar)) =
        fun ω ↦ smoothLpPotential m δ (H_t (fun i : Fin t ↦ ζ i.val ω) - xStar) := by
      ext ω; dsimp [θ]; rw [hH_t]
    rw [heq]
    exact hchain.integrable_prefix t (fun hist ↦ smoothLpPotential m δ (H_t hist - xStar))
  let g₃ : (Fin (t - τ + 1) → Z) → Z → ℝ := fun hist z' ↦
    let θ_l := H_lag (fun i : Fin (t - τ) ↦ hist ⟨i.val, by omega⟩)
    ∑ i : ι, smoothLpGrad m δ (θ_l - xStar) i * (f θ_l z' i - F θ_l i)
  have hE₃_eq : ∫ ω, (∑ i : ι, smoothLpGrad m δ (θ (t - τ) ω - xStar) i *
        (f (θ (t - τ) ω) (ζ t ω) i - F (θ (t - τ) ω) i)) ∂μ =
      ∫ ω, g₃ (fun i : Fin (t - τ + 1) ↦ ζ i.val ω) (ζ (t - τ + τ) ω) ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Nat.sub_add_cancel ht]
    dsimp [g₃, θ]; rw [hH_lag]
  rw [hE₃_eq, hchain.integral_prefix_future_eq (t - τ) τ g₃]
  have hint_lhs : Integrable (fun ω ↦ ∑ z' : Z, (P_Z ^ τ) (ζ (t - τ) ω) z' *
      g₃ (fun i : Fin (t - τ + 1) ↦ ζ i.val ω) z') μ := by
    let H : (Fin (t - τ + 1) → Z) → ℝ :=
      fun hist ↦ ∑ z' : Z, (P_Z ^ τ) (hist (Fin.last (t - τ))) z' * g₃ hist z'
    exact hchain.integrable_prefix (t - τ + 1) H
  have hint_rhs : Integrable (fun ω ↦
      96 * A * η * smoothLpPotential m δ (θ t ω - xStar) + 52 * A * M ^ 2 * η) μ :=
    (hint_Φ.const_mul _).add (integrable_const _)
  have hpt_mix (ω : Ω) : (∑ z' : Z, (P_Z ^ τ) (ζ (t - τ) ω) z' *
        g₃ (fun i : Fin (t - τ + 1) ↦ ζ i.val ω) z') ≤
      96 * A * η * smoothLpPotential m δ (θ t ω - xStar) + 52 * A * M ^ 2 * η := by
    obtain ⟨_, hwin⟩ := sa_trajectory_window_bounds hα.le (by linarith : 0 ≤ A)
      (by linarith : 0 ≤ M) hstep_gx (fun u ↦ ζ u ω) hατ
    obtain ⟨hR_lag, _⟩ := hwin t ht
    set θ_l : ι → ℝ := θ (t - τ) ω
    set z_l : ι → ℝ := θ_l - xStar
    set z_t : ι → ℝ := θ t ω - xStar
    set R_l : ℝ := ‖z_l‖ + M
    set R_t : ℝ := ‖z_t‖ + M
    have hg₃_val (z' : Z) : g₃ (fun i : Fin (t - τ + 1) ↦ ζ i.val ω) z' =
        ∑ i : ι, smoothLpGrad m δ z_l i * (f θ_l z' i - F θ_l i) := by
      dsimp [g₃, z_l, θ_l, θ]; rw [hH_lag]
    simp_rw [hg₃_val]
    let w : Z → ℝ := fun z' ↦ ∑ i : ι, smoothLpGrad m δ z_l i * (f θ_l z' i - F θ_l i)
    have hw_mean : ∑ z' : Z, ν z' * w z' = 0 := by
      dsimp [w]; simp_rw [mul_sum]; rw [sum_comm]
      have hzero (i : ι) :
          ∑ z' : Z, ν z' * (smoothLpGrad m δ z_l i * (f θ_l z' i - F θ_l i)) = 0 := by
        have h1 : ∑ z' : Z, ν z' * f θ_l z' i = F θ_l i := congrFun (hf_mean θ_l) i
        calc ∑ z' : Z, ν z' * (smoothLpGrad m δ z_l i * (f θ_l z' i - F θ_l i))
            = smoothLpGrad m δ z_l i *
                ((∑ z' : Z, ν z' * f θ_l z' i) - (∑ z' : Z, ν z') * F θ_l i) := by
              rw [sum_mul, ← sum_sub_distrib, mul_sum]
              exact sum_congr rfl fun z' _ ↦ by ring
          _ = 0 := by rw [h1, hν_prob.sum_eq_one, one_mul, sub_self, mul_zero]
      exact sum_eq_zero fun i _ ↦ hzero i
    have hw_bd (z' : Z) : |w z'| ≤ 2 * A * √(2 * smoothLpPotential m δ z_l) * R_l := by
      have hgrad_l1 : ∑ i : ι, |smoothLpGrad m δ z_l i| ≤ 2 * √(2 * smoothLpPotential m δ z_l) :=
        (sum_abs_smoothLpGrad_le hm1 hδ z_l).trans
          (mul_le_mul_of_nonneg_right hcard_2m (Real.sqrt_nonneg _))
      have hΔ : ‖f θ_l z' - F θ_l‖ ≤ A * R_l := hstep_Δ θ_l z'
      calc |w z'| ≤ ∑ i : ι, |smoothLpGrad m δ z_l i * (f θ_l z' i - F θ_l i)| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : ι, |smoothLpGrad m δ z_l i| * ‖f θ_l z' - F θ_l‖ := sum_le_sum fun i _ ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (f θ_l z' - F θ_l) i) (abs_nonneg _)
        _ = (∑ i : ι, |smoothLpGrad m δ z_l i|) * ‖f θ_l z' - F θ_l‖ := (sum_mul ..).symm
        _ ≤ (2 * √(2 * smoothLpPotential m δ z_l)) * (A * R_l) :=
            mul_le_mul hgrad_l1 hΔ (norm_nonneg _) (by positivity)
        _ = 2 * A * √(2 * smoothLpPotential m δ z_l) * R_l := by ring
    have htv_le : ProbabilityTheory.tvDistVec ((P_Z ^ τ) (ζ (t - τ) ω)) ν ≤ η := by
      dsimp [η]; rw [Matrix.maxTvDist_eq_sup']
      exact le_sup' (fun x : Z ↦ ProbabilityTheory.tvDistVec ((P_Z ^ τ) x) ν)
        (mem_univ (ζ (t - τ) ω))
    have htv_pair : ∑ z' : Z, (P_Z ^ τ) (ζ (t - τ) ω) z' * w z' ≤
        2 * A * η * (2 * √(2 * smoothLpPotential m δ z_l) * R_l) := by
      have hsub : ∑ z' : Z, (P_Z ^ τ) (ζ (t - τ) ω) z' * w z' =
          ∑ z' : Z, ((P_Z ^ τ) (ζ (t - τ) ω) z' - ν z') * w z' := by
        simp_rw [sub_mul]; rw [sum_sub_distrib, hw_mean, sub_zero]
      rw [hsub]
      calc ∑ z' : Z, ((P_Z ^ τ) (ζ (t - τ) ω) z' - ν z') * w z'
          ≤ ∑ z' : Z, |(P_Z ^ τ) (ζ (t - τ) ω) z' - ν z'| *
              (2 * A * √(2 * smoothLpPotential m δ z_l) * R_l) := by
            refine sum_le_sum fun z' _ ↦ ?_
            calc ((P_Z ^ τ) (ζ (t - τ) ω) z' - ν z') * w z'
                ≤ |((P_Z ^ τ) (ζ (t - τ) ω) z' - ν z') * w z'| := le_abs_self _
              _ = |(P_Z ^ τ) (ζ (t - τ) ω) z' - ν z'| * |w z'| := abs_mul _ _
              _ ≤ |(P_Z ^ τ) (ζ (t - τ) ω) z' - ν z'| *
                    (2 * A * √(2 * smoothLpPotential m δ z_l) * R_l) :=
                  mul_le_mul_of_nonneg_left (hw_bd z') (abs_nonneg _)
        _ = (2 * ProbabilityTheory.tvDistVec ((P_Z ^ τ) (ζ (t - τ) ω)) ν) *
              (2 * A * √(2 * smoothLpPotential m δ z_l) * R_l) := by
            rw [← sum_mul, ProbabilityTheory.tvDistVec_apply]; ring
        _ ≤ (2 * η) * (2 * A * √(2 * smoothLpPotential m δ z_l) * R_l) :=
            mul_le_mul_of_nonneg_right (by linarith)
              (mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
                (add_nonneg (norm_nonneg _) (by linarith)))
        _ = 2 * A * η * (2 * √(2 * smoothLpPotential m δ z_l) * R_l) := by ring
    have hlag_to_cur : 2 * √(2 * smoothLpPotential m δ z_l) * R_l ≤
        48 * smoothLpPotential m δ z_t + 26 * M ^ 2 := by
      have hΦ_l : smoothLpPotential m δ z_l ≤ R_l ^ 2 + M ^ 2 := by
        have h1 := smoothLpPotential_le_card_rpow_mul hm1 hδ z_l
        have h2 : (1 / 2 : ℝ) * ((Fintype.card ι : ℝ) + 1) ^ ((1 : ℝ) / (m : ℝ)) ≤ 1 := by
          linarith
        have h3 : ‖z_l‖ ^ 2 ≤ R_l ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (by dsimp [R_l]; linarith) 2
        have h4 : (1 / 2 : ℝ) * ((Fintype.card ι : ℝ) + 1) ^ ((1 : ℝ) / (m : ℝ)) *
            (‖z_l‖ ^ 2 + δ ^ 2) ≤ 1 * (‖z_l‖ ^ 2 + δ ^ 2) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
        linarith
      have hamgm : 2 * √(2 * smoothLpPotential m δ z_l) * R_l ≤
          2 * smoothLpPotential m δ z_l + R_l ^ 2 := by
        have hsq : √(2 * smoothLpPotential m δ z_l) ^ 2 = 2 * smoothLpPotential m δ z_l :=
          Real.sq_sqrt (mul_nonneg (by norm_num) (smoothLpPotential_nonneg hm1 hδ z_l))
        nlinarith [sq_nonneg (√(2 * smoothLpPotential m δ z_l) - R_l)]
      have hRl_sq : R_l ^ 2 ≤ 4 * R_t ^ 2 := by
        have hnn : 0 ≤ R_l := add_nonneg (norm_nonneg _) (by linarith)
        have := pow_le_pow_left₀ hnn hR_lag 2
        linarith
      have hRt_sq : R_t ^ 2 ≤ 4 * smoothLpPotential m δ z_t + 2 * M ^ 2 := by
        have h1 : R_t ^ 2 ≤ 2 * ‖z_t‖ ^ 2 + 2 * M ^ 2 := by
          dsimp [R_t]; nlinarith [sq_nonneg (‖z_t‖ - M)]
        linarith [half_norm_sq_le_smoothLpPotential hm1 hδ z_t]
      linarith
    calc ∑ z' : Z, (P_Z ^ τ) (ζ (t - τ) ω) z' * w z'
        ≤ 2 * A * η * (2 * √(2 * smoothLpPotential m δ z_l) * R_l) := htv_pair
      _ ≤ 2 * A * η * (48 * smoothLpPotential m δ z_t + 26 * M ^ 2) :=
          mul_le_mul_of_nonneg_left hlag_to_cur (by positivity)
      _ = 96 * A * η * smoothLpPotential m δ z_t + 52 * A * M ^ 2 * η := by ring
  refine (integral_mono hint_lhs hint_rhs hpt_mix).trans_eq ?_
  rw [integral_add (hint_Φ.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul]

private lemma expected_smoothLpPotential_step_le
    {ι Z Ω : Type*} [Fintype ι] [Nonempty ι] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : (ι → ℝ) → (ι → ℝ)} {f : (ι → ℝ) → Z → (ι → ℝ)}
    {P_Z : Matrix Z Z ℝ} {ν : Z → ℝ} {ζ : ℕ → Ω → Z}
    {β A₁ B₁ M α δ : ℝ} (θ₀ : ι → ℝ) {xStar : ι → ℝ} {m τ : ℕ}
    (hν_prob : IsProbDist ν) (hchain : IsFiniteMarkovChain P_Z μ ζ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hF_fix : F xStar = xStar)
    (hF_contr : ∀ x y : ι → ℝ, ‖F x - F y‖ ≤ β * ‖x - y‖)
    (hf_mean : ∀ x : ι → ℝ, (fun i ↦ ∑ z : Z, ν z * f x z i) = F x)
    (hA₁ : 0 ≤ A₁) (hf_lip : ∀ (x y : ι → ℝ) (z : Z), ‖f x z - f y z‖ ≤ A₁ * ‖x - y‖)
    (hB₁ : 0 ≤ B₁) (hf_zero : ∀ z : Z, ‖f 0 z‖ ≤ B₁)
    (hM_ge : ‖xStar‖ + B₁ + 1 ≤ M) (hm1 : 1 ≤ m)
    (hm_lb : 2 * Real.log ((Fintype.card ι : ℝ) + 2) / (1 - β) ≤ (m : ℝ))
    (hδ : 0 < δ) (hδM : δ ^ 2 ≤ M ^ 2) (hα : 0 < α)
    (hατ : α * (A₁ + 1) * (max 1 τ : ℝ) ≤ 1 / 4)
    {t : ℕ} (ht : τ ≤ t) :
    ∫ ω, smoothLpPotential m δ (markovianSAIterate f α θ₀ (fun s ↦ ζ s ω) (t + 1) - xStar) ∂μ ≤
      (1 + α * (-(1 - β) + 20 * (8 * (m : ℝ)) * (A₁ + 1) ^ 2 * (max 1 τ : ℝ) * α +
          96 * (A₁ + 1) * P_Z.maxTvDist ν τ)) *
        ∫ ω, smoothLpPotential m δ (markovianSAIterate f α θ₀ (fun s ↦ ζ s ω) t - xStar) ∂μ +
      (α * δ ^ 2 + 52 * α * (A₁ + 1) * M ^ 2 * P_Z.maxTvDist ν τ +
        10 * (8 * (m : ℝ)) * (A₁ + 1) ^ 2 * (max 1 τ : ℝ) * M ^ 2 * α ^ 2) := by
  let θ : ℕ → Ω → ι → ℝ := fun s ω ↦ markovianSAIterate f α θ₀ (fun u ↦ ζ u ω) s
  let E₃ : Ω → ℝ := fun ω ↦
    ∑ i : ι, smoothLpGrad m δ (θ (t - τ) ω - xStar) i *
      (f (θ (t - τ) ω) (ζ t ω) i - F (θ (t - τ) ω) i)
  have hint_Φ (s : ℕ) : Integrable (fun ω ↦ smoothLpPotential m δ (θ s ω - xStar)) μ := by
    obtain ⟨H, hH⟩ := exists_markovianSAIterate_prefix_fn f α θ₀ s
    have heq : (fun ω ↦ smoothLpPotential m δ (θ s ω - xStar)) =
        fun ω ↦ smoothLpPotential m δ (H (fun i : Fin s ↦ ζ i.val ω) - xStar) := by
      ext ω; dsimp [θ]; rw [hH]
    rw [heq]
    exact hchain.integrable_prefix s (fun hist ↦ smoothLpPotential m δ (H hist - xStar))
  have hint_E₃ : Integrable E₃ μ := by
    obtain ⟨H_lag, hH_lag⟩ := exists_markovianSAIterate_prefix_fn f α θ₀ (t - τ)
    let H : (Fin (t + 1) → Z) → ℝ := fun full ↦
      let θ_l := H_lag (fun i : Fin (t - τ) ↦ full ⟨i.val, by omega⟩)
      ∑ i : ι, smoothLpGrad m δ (θ_l - xStar) i * (f θ_l (full (Fin.last t)) i - F θ_l i)
    have heq : E₃ = fun ω ↦ H (fun j : Fin (t + 1) ↦ ζ j.val ω) := by
      ext ω; dsimp [E₃, θ, H]; rw [hH_lag]
    rw [heq]
    exact hchain.integrable_prefix (t + 1) H
  have hpt (ω : Ω) :
      smoothLpPotential m δ (θ (t + 1) ω - xStar) ≤
        (1 + α * (-(1 - β) + 20 * (8 * (m : ℝ)) * (A₁ + 1) ^ 2 * (max 1 τ : ℝ) * α)) *
          smoothLpPotential m δ (θ t ω - xStar) +
        (α * δ ^ 2 + 10 * (8 * (m : ℝ)) * (A₁ + 1) ^ 2 * (max 1 τ : ℝ) * M ^ 2 * α ^ 2) +
        α * E₃ ω :=
    smoothLpPotential_step_pointwise hβ₀ hβ₁ hF_fix hF_contr hA₁ hf_lip hB₁ hf_zero hM_ge
      hm1 hm_lb hδ hα hατ (fun u ↦ ζ u ω) ht
  have hE₃_int := expected_E₃_mixing_le θ₀ hν_prob hchain hβ₀ hβ₁ hF_fix hF_contr hf_mean
    hA₁ hf_lip hB₁ hf_zero hM_ge hm1 hm_lb hδ hδM hα hατ ht
  set c₁ : ℝ := 1 + α * (-(1 - β) + 20 * (8 * (m : ℝ)) * (A₁ + 1) ^ 2 * (max 1 τ : ℝ) * α)
  set c₂ : ℝ := α * δ ^ 2 + 10 * (8 * (m : ℝ)) * (A₁ + 1) ^ 2 * (max 1 τ : ℝ) * M ^ 2 * α ^ 2
  have hsp1 : Integrable (fun ω ↦ c₁ * smoothLpPotential m δ (θ t ω - xStar)) μ :=
    (hint_Φ t).const_mul _
  have hsp2 : Integrable (fun ω ↦ α * E₃ ω) μ := hint_E₃.const_mul _
  have hint_step := integral_mono (hint_Φ (t + 1)) ((hsp1.add (integrable_const c₂)).add hsp2) hpt
  dsimp only [Pi.add_apply] at hint_step
  rw [integral_add (f := fun ω ↦ c₁ * smoothLpPotential m δ (θ t ω - xStar) + c₂)
        (g := fun ω ↦ α * E₃ ω) (hsp1.add (integrable_const c₂)) hsp2,
      integral_add (f := fun ω ↦ c₁ * smoothLpPotential m δ (θ t ω - xStar))
        (g := fun _ ↦ c₂) hsp1 (integrable_const c₂),
      integral_const_mul, integral_const, probReal_univ, one_smul, integral_const_mul] at hint_step
  have hmul_E₃ : α * ∫ ω, E₃ ω ∂μ ≤
      α * (96 * (A₁ + 1) * P_Z.maxTvDist ν τ * ∫ ω, smoothLpPotential m δ (θ t ω - xStar) ∂μ +
        52 * (A₁ + 1) * M ^ 2 * P_Z.maxTvDist ν τ) :=
    mul_le_mul_of_nonneg_left hE₃_int hα.le
  dsimp [c₁, c₂, θ, E₃] at hint_step hmul_E₃ ⊢
  linarith only [hint_step, hmul_E₃]

private lemma sa_tau_upper_bound {A M ε μ_c C_mix κ : ℝ} {τ : ℕ}
    (hA_ge1 : 1 ≤ A) (hε : 0 < ε) (hM_ge_eps : ε ≤ M)
    (hμ_pos : 0 < μ_c) (hμ_le1 : μ_c ≤ 1)
    (hC_mix : 1 ≤ C_mix) (h1κ_pos : 0 < 1 - κ) (h1κ_le1 : 1 - κ ≤ 1)
    (hτ_ub : (τ : ℝ) ≤ (Real.log C_mix +
        Real.log (max 1 (1 / (μ_c * ε ^ 2 / (832 * A * M ^ 2))))) / (1 - κ) + 1) :
    (max 1 τ : ℝ) ≤ 14 * A * (Real.log C_mix + Real.log (max 2 (M / (ε * μ_c))) + 1) / (1 - κ) := by
  let η_tgt : ℝ := μ_c * ε ^ 2 / (832 * A * M ^ 2)
  let L₁ : ℝ := Real.log C_mix + Real.log (max 2 (M / (ε * μ_c))) + 1
  have hM_pos : 0 < M := lt_of_lt_of_le hε hM_ge_eps
  have hη_pos : 0 < η_tgt := by positivity
  obtain ⟨_, hlog832⟩ := log_forty_and_eight_hundred
  have hinv_ge1 : 1 ≤ 1 / η_tgt := by
    dsimp [η_tgt]
    rw [one_div_div, le_div_iff₀ (by positivity)]
    have h1 : ε ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hε.le hM_ge_eps 2
    nlinarith
  have hmax_inv : max 1 (1 / η_tgt) = 1 / η_tgt := max_eq_right hinv_ge1
  have hinv_le : 1 / η_tgt ≤ (832 * A) * max 2 (M / (ε * μ_c)) ^ 2 := by
    dsimp [η_tgt]
    rw [one_div_div]
    have h1 : M / (ε * μ_c) ≤ max 2 (M / (ε * μ_c)) := le_max_right _ _
    have h2 : (M / (ε * μ_c)) ^ 2 ≤ max 2 (M / (ε * μ_c)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : M ^ 2 / (μ_c * ε ^ 2) ≤ (M / (ε * μ_c)) ^ 2 := by
      rw [div_pow, mul_pow]
      refine div_le_div_of_nonneg_left (sq_nonneg M) (by positivity) ?_
      have hμ2 : μ_c ^ 2 ≤ μ_c := by nlinarith
      exact (mul_le_mul_of_nonneg_left hμ2 (sq_nonneg ε)).trans_eq (by ring)
    calc 832 * A * M ^ 2 / (μ_c * ε ^ 2)
        = (832 * A) * (M ^ 2 / (μ_c * ε ^ 2)) := by ring
      _ ≤ (832 * A) * max 2 (M / (ε * μ_c)) ^ 2 :=
          mul_le_mul_of_nonneg_left (h3.trans h2) (by positivity)
  have hlog_inv : Real.log (max 1 (1 / η_tgt)) ≤
      11 * A + 2 * Real.log (max 2 (M / (ε * μ_c))) := by
    rw [hmax_inv]
    have h1 := Real.log_le_log (by positivity) hinv_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
    linarith [hlog832 A hA_ge1]
  have hL₁_ge1 : 1 ≤ L₁ := by
    have hlc : 0 ≤ Real.log C_mix := Real.log_nonneg hC_mix
    have hlm : 0 ≤ Real.log (max 2 (M / (ε * μ_c))) :=
      Real.log_nonneg (le_trans (by norm_num) (le_max_left 2 _))
    dsimp [L₁]; linarith
  have hτ_real_ub : (τ : ℝ) ≤ 14 * A * L₁ / (1 - κ) := by
    have hnum : Real.log C_mix + Real.log (max 1 (1 / η_tgt)) + (1 - κ) ≤ 14 * A * L₁ := by
      have hlc : 0 ≤ Real.log C_mix := Real.log_nonneg hC_mix
      have hlm : 0 ≤ Real.log (max 2 (M / (ε * μ_c))) :=
        Real.log_nonneg (le_trans (by norm_num) (le_max_left 2 _))
      dsimp [L₁]; nlinarith
    calc (τ : ℝ)
        ≤ (Real.log C_mix + Real.log (max 1 (1 / η_tgt))) / (1 - κ) + 1 := hτ_ub
      _ = (Real.log C_mix + Real.log (max 1 (1 / η_tgt)) + (1 - κ)) / (1 - κ) := by
          field_simp
      _ ≤ 14 * A * L₁ / (1 - κ) := div_le_div_of_nonneg_right hnum h1κ_pos.le
  have h1_ub : (1 : ℝ) ≤ 14 * A * L₁ / (1 - κ) := by
    rw [le_div_iff₀ h1κ_pos]; nlinarith
  exact max_le h1_ub hτ_real_ub

private lemma sa_horizon_upper_bound {A₁ M ε μ_c κ L τp L₁ L₂ logd d_init : ℝ} {τ K : ℕ}
    (hA₁ : 0 ≤ A₁) (hε : 0 < ε) (hM_ge_eps : ε ≤ M) (hM_ge1 : 1 ≤ M)
    (hμ_pos : 0 < μ_c) (hμ_le1 : μ_c ≤ 1) (h1κ_pos : 0 < 1 - κ)
    (hlogd_ge : 1 / 2 ≤ logd) (hL₁_ge1 : 1 ≤ L₁) (hL₂_ge1 : 1 ≤ L₂)
    (hL_pos : 0 < L) (hL_ub : L ≤ 48 * logd / μ_c)
    (hτ_le : (τ : ℝ) ≤ τp) (hτp_ge1 : 1 ≤ τp)
    (hτp_ub : τp ≤ 14 * (A₁ + 1) * L₁ / (1 - κ))
    (hd_nn : 0 ≤ d_init)
    (hL₂_eq : L₂ = Real.log (max 2 ((d_init + M) / ε)) + 1)
    (hK_le : (K : ℝ) ≤
      (1 / ((μ_c * ε ^ 2 / (160 * L * (A₁ + 1) ^ 2 * τp * M ^ 2)) * μ_c / 2)) *
        Real.log (40 * ((d_init + M) / ε) ^ 2) + 1) :
    ((τ + K : ℕ) : ℝ) ≤
      contractionSAConstant A₁ * (logd * L₁ * M ^ 2 * L₂) /
        ((1 - κ) * μ_c ^ 3 * ε ^ 2) + 1 := by
  let A : ℝ := A₁ + 1
  have hA_ge1 : 1 ≤ A := by dsimp [A]; linarith
  have hA_eq : max A₁ 0 + 1 = A := by rw [max_eq_left hA₁]
  have hM_pos : 0 < M := lt_of_lt_of_le hε hM_ge_eps
  have hlogd_pos : 0 < logd := by linarith
  have hden_pos : 0 < (1 - κ) * μ_c ^ 3 * ε ^ 2 := by positivity
  let r : ℝ := (μ_c * ε ^ 2 / (160 * L * A ^ 2 * τp * M ^ 2)) * μ_c / 2
  have hr_pos : 0 < r := by positivity
  have hinv_r : 1 / r ≤ (320 * 672 * A ^ 3 * logd * L₁ * M ^ 2) / ((1 - κ) * μ_c ^ 3 * ε ^ 2) := by
    have h1r_eq : 1 / r = 320 * L * A ^ 2 * τp * M ^ 2 / (μ_c ^ 2 * ε ^ 2) := by
      dsimp [r]; field_simp; ring
    have hLAτ : L * A ^ 2 * τp ≤ 672 * A ^ 3 * logd * L₁ / ((1 - κ) * μ_c) := by
      have h1 : L * A ^ 2 * τp ≤ (48 * logd / μ_c) * A ^ 2 * (14 * A * L₁ / (1 - κ)) := by
        have hstep1 : L * A ^ 2 ≤ (48 * logd / μ_c) * A ^ 2 :=
          mul_le_mul_of_nonneg_right hL_ub (by positivity)
        exact mul_le_mul hstep1 hτp_ub (by positivity) (by positivity)
      calc L * A ^ 2 * τp
          ≤ (48 * logd / μ_c) * A ^ 2 * (14 * A * L₁ / (1 - κ)) := h1
        _ = 672 * A ^ 3 * logd * L₁ / ((1 - κ) * μ_c) := by field_simp; ring
    rw [h1r_eq]
    calc 320 * L * A ^ 2 * τp * M ^ 2 / (μ_c ^ 2 * ε ^ 2)
        = (L * A ^ 2 * τp) * (320 * M ^ 2 / (μ_c ^ 2 * ε ^ 2)) := by ring
      _ ≤ (672 * A ^ 3 * logd * L₁ / ((1 - κ) * μ_c)) * (320 * M ^ 2 / (μ_c ^ 2 * ε ^ 2)) :=
          mul_le_mul_of_nonneg_right hLAτ (by positivity)
      _ = (320 * 672 * A ^ 3 * logd * L₁ * M ^ 2) / ((1 - κ) * μ_c ^ 3 * ε ^ 2) := by
          field_simp
  have hratio_ge1 : 1 ≤ 40 * ((d_init + M) / ε) ^ 2 := by
    have h1 : 1 ≤ (d_init + M) / ε := by rw [one_le_div hε]; linarith
    have h2 : 1 ≤ ((d_init + M) / ε) ^ 2 := by nlinarith
    linarith
  have hlog_ratio : Real.log (40 * ((d_init + M) / ε) ^ 2) ≤ 6 * L₂ := by
    have hq_pos : 0 < (d_init + M) / ε := by positivity
    have h1 : Real.log ((d_init + M) / ε) ≤ Real.log (max 2 ((d_init + M) / ε)) :=
      Real.log_le_log hq_pos (le_max_right _ _)
    have h2 : 0 ≤ Real.log (max 2 ((d_init + M) / ε)) :=
      Real.log_nonneg (le_trans (by norm_num) (le_max_left 2 _))
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, hL₂_eq]
    linarith [log_forty_and_eight_hundred.1]
  have hK_term : (1 / r) * Real.log (40 * ((d_init + M) / ε) ^ 2) ≤
      (1290240 * A ^ 3 * (logd * L₁ * M ^ 2 * L₂)) / ((1 - κ) * μ_c ^ 3 * ε ^ 2) := by
    calc (1 / r) * Real.log (40 * ((d_init + M) / ε) ^ 2)
        ≤ ((320 * 672 * A ^ 3 * logd * L₁ * M ^ 2) / ((1 - κ) * μ_c ^ 3 * ε ^ 2)) * (6 * L₂) :=
          mul_le_mul hinv_r hlog_ratio (Real.log_nonneg hratio_ge1) (by positivity)
      _ = (1290240 * A ^ 3 * (logd * L₁ * M ^ 2 * L₂)) / ((1 - κ) * μ_c ^ 3 * ε ^ 2) := by ring
  have hτ_term :
      (τ : ℝ) ≤ (28 * A ^ 3 * (logd * L₁ * M ^ 2 * L₂)) / ((1 - κ) * μ_c ^ 3 * ε ^ 2) := by
    have hA_cub : A ≤ A ^ 3 := by nlinarith [sq_nonneg A]
    have h2logd : 1 ≤ 2 * logd := by linarith
    have hεM : ε ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hε.le hM_ge_eps 2
    have hμ_cub : μ_c ^ 3 ≤ 1 := pow_le_one₀ hμ_pos.le hμ_le1
    have hnum_le : 14 * A * L₁ * (μ_c ^ 3 * ε ^ 2) ≤ 28 * A ^ 3 * (logd * L₁ * M ^ 2 * L₂) := by
      have h1_part : 14 * A * L₁ ≤ 14 * A ^ 3 * L₁ :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h1 : 14 * A * L₁ * (μ_c ^ 3 * ε ^ 2) ≤ 14 * A ^ 3 * L₁ * (1 * M ^ 2) :=
        mul_le_mul h1_part (mul_le_mul hμ_cub hεM (sq_nonneg ε) zero_le_one)
          (by positivity) (by positivity)
      have h2 : 14 * A ^ 3 * L₁ * (1 * M ^ 2) ≤
          (14 * A ^ 3 * L₁ * M ^ 2) * (2 * logd) * L₂ := by
        calc 14 * A ^ 3 * L₁ * (1 * M ^ 2)
            = (14 * A ^ 3 * L₁ * M ^ 2) * 1 * 1 := by ring
          _ ≤ (14 * A ^ 3 * L₁ * M ^ 2) * (2 * logd) * L₂ :=
              mul_le_mul (mul_le_mul_of_nonneg_left h2logd (by positivity)) hL₂_ge1
                zero_le_one (by positivity)
      linarith
    have hdiv_le : 14 * A * L₁ / (1 - κ) ≤
        (28 * A ^ 3 * (logd * L₁ * M ^ 2 * L₂)) / ((1 - κ) * μ_c ^ 3 * ε ^ 2) := by
      rw [div_le_div_iff₀ h1κ_pos hden_pos]
      calc 14 * A * L₁ * ((1 - κ) * μ_c ^ 3 * ε ^ 2)
          = (14 * A * L₁ * (μ_c ^ 3 * ε ^ 2)) * (1 - κ) := by ring
        _ ≤ (28 * A ^ 3 * (logd * L₁ * M ^ 2 * L₂)) * (1 - κ) :=
            mul_le_mul_of_nonneg_right hnum_le h1κ_pos.le
    exact (hτ_le.trans hτp_ub).trans hdiv_le
  have hconst_le : (1290268 : ℝ) ≤ (2 : ℝ) ^ 21 := by norm_num
  have hbig : (1290268 * A ^ 3 * (logd * L₁ * M ^ 2 * L₂)) / ((1 - κ) * μ_c ^ 3 * ε ^ 2) ≤
      contractionSAConstant A₁ * (logd * L₁ * M ^ 2 * L₂) / ((1 - κ) * μ_c ^ 3 * ε ^ 2) := by
    rw [contractionSAConstant_apply, hA_eq]
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hconst_le (by positivity)) (by positivity)
  have hK_le' : (K : ℝ) ≤ (1 / r) * Real.log (40 * ((d_init + M) / ε) ^ 2) + 1 := hK_le
  rw [Nat.cast_add]
  have hsum : (τ : ℝ) + (1 / r) * Real.log (40 * ((d_init + M) / ε) ^ 2) ≤
      (1290268 * A ^ 3 * (logd * L₁ * M ^ 2 * L₂)) / ((1 - κ) * μ_c ^ 3 * ε ^ 2) := by
    calc (τ : ℝ) + (1 / r) * Real.log (40 * ((d_init + M) / ε) ^ 2)
        ≤ (28 * A ^ 3 * (logd * L₁ * M ^ 2 * L₂)) / ((1 - κ) * μ_c ^ 3 * ε ^ 2) +
            (1290240 * A ^ 3 * (logd * L₁ * M ^ 2 * L₂)) / ((1 - κ) * μ_c ^ 3 * ε ^ 2) :=
          add_le_add hτ_term hK_term
      _ = (1290268 * A ^ 3 * (logd * L₁ * M ^ 2 * L₂)) / ((1 - κ) * μ_c ^ 3 * ε ^ 2) := by ring
  linarith

/-- Finite-sample complexity of constant-stepsize Markovian stochastic approximation for a
$\beta$-contraction $F$ in the $\ell_\infty$ norm driven by a geometrically mixing finite-state
Markov chain $\zeta_t$: for every target accuracy $\varepsilon > 0$, there exist a constant
stepsize $\alpha > 0$ and horizon $T \in \mathbb{N}$ achieving
$\mathbb{E}[\|\theta_T - x^\star\|_\infty] \le \varepsilon$ with explicit polynomial-logarithmic
sample complexity and universal prefactor `contractionSAConstant A₁`. -/
theorem exists_stepsize_contraction_markovian_sa
    {ι Z Ω : Type*} [Fintype ι] [Nonempty ι] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : (ι → ℝ) → (ι → ℝ)} {f : (ι → ℝ) → Z → (ι → ℝ)}
    {P_Z : Matrix Z Z ℝ} {ν : Z → ℝ} {ζ : ℕ → Ω → Z}
    {β A₁ B₁ C_mix κ : ℝ} (θ₀ xStar : ι → ℝ)
    (_hP_Z : IsStochasticMatrix P_Z) (hν_prob : IsProbDist ν)
    (hchain : IsFiniteMarkovChain P_Z μ ζ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hF_fix : F xStar = xStar)
    (hF_contr : ∀ x y : ι → ℝ, ‖F x - F y‖ ≤ β * ‖x - y‖)
    (hf_mean : ∀ x : ι → ℝ, (fun i ↦ ∑ z : Z, ν z * f x z i) = F x)
    (hA₁ : 0 ≤ A₁) (hf_lip : ∀ (x y : ι → ℝ) (z : Z), ‖f x z - f y z‖ ≤ A₁ * ‖x - y‖)
    (hB₁ : 0 ≤ B₁) (hf_zero : ∀ z : Z, ‖f 0 z‖ ≤ B₁)
    (hC_mix : 1 ≤ C_mix) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hmix : ∀ k : ℕ, P_Z.maxTvDist ν k ≤ C_mix * κ ^ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (α : ℝ) (T : ℕ), 0 < α ∧
      (T : ℝ) ≤ contractionSAConstant A₁ *
        (Real.log ((Fintype.card ι : ℝ) + 2) *
          (Real.log C_mix +
            Real.log (max 2 (max ε (‖xStar‖ + B₁ + 1) / (ε * (1 - β)))) + 1) *
          max ε (‖xStar‖ + B₁ + 1) ^ 2 *
          (Real.log (max 2 ((‖θ₀ - xStar‖ + max ε (‖xStar‖ + B₁ + 1)) / ε)) + 1)) /
        ((1 - κ) * (1 - β) ^ 3 * ε ^ 2) + 1 ∧
      ∫ ω, ‖markovianSAIterate f α θ₀ (fun t ↦ ζ t ω) T - xStar‖ ∂μ ≤ ε := by
  let μ_c : ℝ := 1 - β
  have hμ_pos : 0 < μ_c := sub_pos.mpr hβ₁
  have hμ_le1 : μ_c ≤ 1 := by dsimp [μ_c]; linarith
  have h1κ_pos : 0 < 1 - κ := sub_pos.mpr hκ₁
  have h1κ_le1 : 1 - κ ≤ 1 := by linarith
  let M : ℝ := max ε (‖xStar‖ + B₁ + 1)
  have hM_ge_eps : ε ≤ M := le_max_left _ _
  have hM_ge_base : ‖xStar‖ + B₁ + 1 ≤ M := le_max_right _ _
  have hM_ge1 : 1 ≤ M := le_trans (by linarith [norm_nonneg xStar]) hM_ge_base
  have hM_pos : 0 < M := lt_of_lt_of_le hε hM_ge_eps
  obtain ⟨_, hlog3⟩ := exp_half_le_two_and_half_le_log_three
  have hd_ge1 : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hlogd_ge : (1 / 2 : ℝ) ≤ Real.log ((Fintype.card ι : ℝ) + 2) := by
    have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hd_ge1
    exact hlog3.trans (Real.log_le_log (by norm_num) (by linarith))
  let L₁ : ℝ := Real.log C_mix + Real.log (max 2 (M / (ε * μ_c))) + 1
  let L₂ : ℝ := Real.log (max 2 ((‖θ₀ - xStar‖ + M) / ε)) + 1
  have hL₁_ge1 : 1 ≤ L₁ := by
    have h1 : 0 ≤ Real.log C_mix := Real.log_nonneg hC_mix
    have h2 : 0 ≤ Real.log (max 2 (M / (ε * μ_c))) :=
      Real.log_nonneg (le_trans (by norm_num) (le_max_left 2 _))
    dsimp [L₁]; linarith
  have hL₂_ge1 : 1 ≤ L₂ := by
    have h2 : 0 ≤ Real.log (max 2 ((‖θ₀ - xStar‖ + M) / ε)) :=
      Real.log_nonneg (le_trans (by norm_num) (le_max_left 2 _))
    dsimp [L₂]; linarith
  by_cases hinit : ‖θ₀ - xStar‖ ≤ ε
  · refine ⟨1, 0, zero_lt_one, ?_, ?_⟩
    · rw [Nat.cast_zero]
      have hpos_num : 0 ≤ contractionSAConstant A₁ *
          (Real.log ((Fintype.card ι : ℝ) + 2) * L₁ * M ^ 2 * L₂) /
          ((1 - κ) * μ_c ^ 3 * ε ^ 2) := by
        have := (contractionSAConstant_pos A₁).le
        positivity
      dsimp [L₁, L₂, M, μ_c] at hpos_num
      linarith
    · simp only [markovianSAIterate_zero, integral_const, probReal_univ, one_smul]
      exact hinit
  let A : ℝ := A₁ + 1
  have hA_ge1 : 1 ≤ A := by dsimp [A]; linarith
  let X_m : ℝ := 2 * Real.log ((Fintype.card ι : ℝ) + 2) / μ_c
  let m : ℕ := Nat.ceil X_m + 1
  have hm1 : 1 ≤ m := by omega
  have hm_lb : 2 * Real.log ((Fintype.card ι : ℝ) + 2) / μ_c ≤ (m : ℝ) := by
    have h1 : X_m ≤ (Nat.ceil X_m : ℝ) := Nat.le_ceil X_m
    push_cast [m]; dsimp [X_m] at h1; linarith
  have hm_ub : (m : ℝ) ≤ 6 * Real.log ((Fintype.card ι : ℝ) + 2) / μ_c := by
    have harg_nn : 0 ≤ X_m := by dsimp [X_m]; positivity
    have hceil := (Nat.ceil_lt_add_one harg_nn).le
    have h1_le : 1 ≤ X_m := by dsimp [X_m]; rw [le_div_iff₀ hμ_pos]; linarith
    have h3X : 3 * X_m = 6 * Real.log ((Fintype.card ι : ℝ) + 2) / μ_c := by dsimp [X_m]; ring
    push_cast [m]; linarith
  let L : ℝ := 8 * (m : ℝ)
  have hL_ge8 : 8 ≤ L := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    dsimp [L]; linarith
  have hL_ub : L ≤ 48 * Real.log ((Fintype.card ι : ℝ) + 2) / μ_c := by
    have h8 : 8 * (6 * Real.log ((Fintype.card ι : ℝ) + 2) / μ_c) =
        48 * Real.log ((Fintype.card ι : ℝ) + 2) / μ_c := by ring
    dsimp [L]; linarith
  let δ : ℝ := ε * √μ_c / 6
  have hδ_pos : 0 < δ := by positivity
  have hδ_sq : δ ^ 2 = ε ^ 2 * μ_c / 36 := by
    dsimp [δ]; rw [div_pow, mul_pow, Real.sq_sqrt hμ_pos.le]; norm_num
  have hδM : δ ^ 2 ≤ M ^ 2 := by
    have h1 : ε ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hε.le hM_ge_eps 2
    rw [hδ_sq]; nlinarith
  let η_tgt : ℝ := μ_c * ε ^ 2 / (832 * A * M ^ 2)
  have hη_tgt_pos : 0 < η_tgt := by positivity
  obtain ⟨τ, hτ_mix, hτ_ub⟩ :=
    Matrix.exists_maxTvDist_le_of_geometric hC_mix hκ₀ hκ₁ hmix hη_tgt_pos
  let τp : ℝ := (max 1 τ : ℝ)
  have hτp_ge1 : 1 ≤ τp := by dsimp [τp]; exact_mod_cast le_max_left 1 τ
  have hτ_le_τp : (τ : ℝ) ≤ τp := by dsimp [τp]; exact_mod_cast le_max_right 1 τ
  have hτp_ub : τp ≤ 14 * A * L₁ / (1 - κ) :=
    sa_tau_upper_bound hA_ge1 hε hM_ge_eps hμ_pos hμ_le1 hC_mix h1κ_pos h1κ_le1 hτ_ub
  let α : ℝ := μ_c * ε ^ 2 / (160 * L * A ^ 2 * τp * M ^ 2)
  have hα_pos : 0 < α := by positivity
  have hεM_sq : ε ^ 2 / M ^ 2 ≤ 1 :=
    div_le_one_of_le₀ (pow_le_pow_left₀ hε.le hM_ge_eps 2) (by positivity)
  have hατ : α * A * τp ≤ 1 / 4 := by
    have heq : α * A * τp = (μ_c / (160 * L * A)) * (ε ^ 2 / M ^ 2) := by
      dsimp [α]; field_simp
    rw [heq]
    have h1 : μ_c / (160 * L * A) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have hLA : 8 ≤ L * A :=
        calc (8 : ℝ) = 8 * 1 := by ring
          _ ≤ L * A := mul_le_mul hL_ge8 hA_ge1 zero_le_one (by linarith only [hL_ge8])
      calc μ_c ≤ 1 := hμ_le1
        _ ≤ 1 / 4 * (160 * 8) := by norm_num
        _ ≤ 1 / 4 * (160 * L * A) := by nlinarith only [hLA]
    exact (mul_le_mul h1 hεM_sq (div_nonneg (sq_nonneg ε) (sq_nonneg M)) (by norm_num)).trans_eq
      (by norm_num)
  let V : ℕ → ℝ := fun s ↦
    ∫ ω, smoothLpPotential m δ (markovianSAIterate f α θ₀ (fun u ↦ ζ u ω) s - xStar) ∂μ
  let r : ℝ := α * μ_c / 2
  have hr_pos : 0 < r := by positivity
  have hr_le1 : r ≤ 1 := by
    have hα_le1 : α ≤ 1 := by
      have : α * 1 * 1 ≤ α * A * τp := by gcongr
      linarith only [this, hατ]
    have hαμ : α * μ_c ≤ 1 * 1 := mul_le_mul hα_le1 hμ_le1 hμ_pos.le zero_le_one
    dsimp [r]; linarith only [hαμ]
  let F_fl : ℝ := 3 * ε ^ 2 / 8
  have hV_step (k : ℕ) : V (τ + k + 1) ≤ (1 - r) * V (τ + k) + r * F_fl := by
    have hstep := expected_smoothLpPotential_step_le θ₀ hν_prob hchain hβ₀ hβ₁ hF_fix hF_contr
      hf_mean hA₁ hf_lip hB₁ hf_zero hM_ge_base hm1 hm_lb hδ_pos hδM hα_pos hατ
      (Nat.le_add_right τ k)
    have hV_nn : 0 ≤ V (τ + k) :=
      integral_nonneg fun ω ↦ smoothLpPotential_nonneg hm1 hδ_pos _
    have hc1 : 20 * L * A ^ 2 * τp * α ≤ μ_c / 4 := by
      have heq : 20 * L * A ^ 2 * τp * α = (μ_c / 8) * (ε ^ 2 / M ^ 2) := by
        dsimp [α]; field_simp; ring
      rw [heq]
      exact (mul_le_mul_of_nonneg_left hεM_sq (by linarith only [hμ_pos])).trans
        (by linarith only [hμ_pos])
    have hc2 : 96 * A * P_Z.maxTvDist ν τ ≤ μ_c / 4 := by
      have h1 : 96 * A * P_Z.maxTvDist ν τ ≤ 96 * A * η_tgt :=
        mul_le_mul_of_nonneg_left hτ_mix (by positivity)
      have h2 : 96 * A * η_tgt = (96 / 832 : ℝ) * μ_c * (ε ^ 2 / M ^ 2) := by
        dsimp [η_tgt]; field_simp
      have h3 : (96 / 832 : ℝ) * μ_c * (ε ^ 2 / M ^ 2) ≤ (96 / 832 : ℝ) * μ_c * 1 :=
        mul_le_mul_of_nonneg_left hεM_sq (by positivity)
      linarith only [h1, h2, h3, hμ_pos]
    have hrate : 1 + α * (-μ_c + 20 * L * A ^ 2 * τp * α + 96 * A * P_Z.maxTvDist ν τ) ≤
        1 - r := by
      have hsum : -μ_c + 20 * L * A ^ 2 * τp * α + 96 * A * P_Z.maxTvDist ν τ ≤ -μ_c / 2 := by
        linarith only [hc1, hc2]
      have hmul : α * (-μ_c + 20 * L * A ^ 2 * τp * α + 96 * A * P_Z.maxTvDist ν τ) ≤
          α * (-μ_c / 2) := mul_le_mul_of_nonneg_left hsum hα_pos.le
      dsimp [r]; linarith only [hmul]
    have hb1 : α * δ ^ 2 ≤ r * (ε ^ 2 / 8) := by
      rw [hδ_sq]; dsimp [r]
      calc α * (ε ^ 2 * μ_c / 36) = (1 / 36 : ℝ) * (α * μ_c * ε ^ 2) := by ring
        _ ≤ (1 / 16 : ℝ) * (α * μ_c * ε ^ 2) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = α * μ_c / 2 * (ε ^ 2 / 8) := by ring
    have hb2 : 52 * α * A * M ^ 2 * P_Z.maxTvDist ν τ ≤ r * (ε ^ 2 / 8) := by
      have h1 : 52 * α * A * M ^ 2 * P_Z.maxTvDist ν τ ≤ 52 * α * A * M ^ 2 * η_tgt :=
        mul_le_mul_of_nonneg_left hτ_mix (by positivity)
      have h2 : 52 * α * A * M ^ 2 * η_tgt = r * (ε ^ 2 / 8) := by
        dsimp [η_tgt, r]; field_simp; norm_num
      linarith only [h1, h2]
    have hb3 : 10 * L * A ^ 2 * τp * M ^ 2 * α ^ 2 = r * (ε ^ 2 / 8) := by
      dsimp [α, r]; field_simp; ring
    dsimp [V, A, L, τp, μ_c, F_fl] at hstep hrate hb1 hb2 hb3 hV_nn ⊢
    have hmul_V := mul_le_mul_of_nonneg_right hrate hV_nn
    linarith only [hstep, hrate, hb1, hb2, hb3, hmul_V]
  have hV_τ : V τ ≤ 5 * (‖θ₀ - xStar‖ + M) ^ 2 := by
    obtain ⟨hstep_gx, _, _⟩ :=
      sa_step_growth_and_drift hβ₁ hF_fix hF_contr hA₁ hf_lip hB₁ hf_zero hM_ge_base
    have hd_lb0 : 2 * Real.log ((Fintype.card ι : ℝ) + 2) ≤ (m : ℝ) :=
      (le_div_self (by positivity) hμ_pos hμ_le1).trans hm_lb
    have hcard_add1 : ((Fintype.card ι : ℝ) + 1) ^ ((1 : ℝ) / (m : ℝ)) ≤ 2 :=
      card_add_one_rpow_le_two hd_ge1 hd_lb0
    obtain ⟨H_τ, hH_τ⟩ := exists_markovianSAIterate_prefix_fn f α θ₀ τ
    have hint_τ : Integrable
        (fun ω ↦ smoothLpPotential m δ
          (markovianSAIterate f α θ₀ (fun u ↦ ζ u ω) τ - xStar)) μ := by
      have heq : (fun ω ↦ smoothLpPotential m δ
            (markovianSAIterate f α θ₀ (fun u ↦ ζ u ω) τ - xStar)) =
          fun ω ↦ smoothLpPotential m δ (H_τ (fun i : Fin τ ↦ ζ i.val ω) - xStar) := by
        ext ω; rw [hH_τ]
      rw [heq]
      exact hchain.integrable_prefix τ (fun hist ↦ smoothLpPotential m δ (H_τ hist - xStar))
    have hpt_τ (ω : Ω) : smoothLpPotential m δ
        (markovianSAIterate f α θ₀ (fun u ↦ ζ u ω) τ - xStar) ≤
        5 * (‖θ₀ - xStar‖ + M) ^ 2 := by
      obtain ⟨hRτ, _⟩ := sa_trajectory_window_bounds hα_pos.le (by linarith) hM_pos.le
        hstep_gx (fun u ↦ ζ u ω) hατ
      have hnorm_τ : ‖markovianSAIterate f α θ₀ (fun u ↦ ζ u ω) τ - xStar‖ ≤
          2 * (‖θ₀ - xStar‖ + M) := by linarith
      have hsq_τ : ‖markovianSAIterate f α θ₀ (fun u ↦ ζ u ω) τ - xStar‖ ^ 2 ≤
          4 * (‖θ₀ - xStar‖ + M) ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hnorm_τ 2; linarith
      have hδ_le_R0 : δ ^ 2 ≤ (‖θ₀ - xStar‖ + M) ^ 2 :=
        hδM.trans (pow_le_pow_left₀ hM_pos.le (by linarith [norm_nonneg (θ₀ - xStar)]) 2)
      have hup := smoothLpPotential_le_card_rpow_mul hm1 hδ_pos
        (markovianSAIterate f α θ₀ (fun u ↦ ζ u ω) τ - xStar)
      have hhalf_card : (1 / 2 : ℝ) * ((Fintype.card ι : ℝ) + 1) ^ ((1 : ℝ) / (m : ℝ)) ≤ 1 := by
        linarith
      have hup2 : (1 / 2 : ℝ) * ((Fintype.card ι : ℝ) + 1) ^ ((1 : ℝ) / (m : ℝ)) *
          (‖markovianSAIterate f α θ₀ (fun u ↦ ζ u ω) τ - xStar‖ ^ 2 + δ ^ 2) ≤
          1 * (‖markovianSAIterate f α θ₀ (fun u ↦ ζ u ω) τ - xStar‖ ^ 2 + δ ^ 2) :=
        mul_le_mul_of_nonneg_right hhalf_card (by positivity)
      linarith
    exact (integral_mono hint_τ (integrable_const _) hpt_τ).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  let ratio : ℝ := 40 * ((‖θ₀ - xStar‖ + M) / ε) ^ 2
  have hratio_ge1 : 1 ≤ ratio := by
    have h1 : 1 ≤ (‖θ₀ - xStar‖ + M) / ε :=
      (one_le_div hε).mpr (by linarith only [norm_nonneg (θ₀ - xStar), hM_ge_eps, hε])
    have h2 : 1 ≤ ((‖θ₀ - xStar‖ + M) / ε) ^ 2 :=
      calc (1 : ℝ) = 1 ^ 2 := by norm_num
        _ ≤ ((‖θ₀ - xStar‖ + M) / ε) ^ 2 := pow_le_pow_left₀ zero_le_one h1 2
    calc (1 : ℝ) ≤ 40 * 1 := by norm_num
      _ ≤ 40 * ((‖θ₀ - xStar‖ + M) / ε) ^ 2 := mul_le_mul_of_nonneg_left h2 (by norm_num)
  have hratio_pos : 0 < ratio := lt_of_lt_of_le zero_lt_one hratio_ge1
  let K : ℕ := Nat.ceil ((1 / r) * Real.log ratio)
  let T : ℕ := τ + K
  have hV_T : V T ≤ ε ^ 2 / 2 := by
    have hgeom := affine_geom_le (u := fun k ↦ V (τ + k)) hr_le1
      (by positivity) hV_step K
    have hKr : Real.log ratio ≤ (K : ℝ) * r := by
      have h1 : (1 / r) * Real.log ratio ≤ (K : ℝ) := Nat.le_ceil _
      have h2 := mul_le_mul_of_nonneg_right h1 hr_pos.le
      have hcancel : (1 / r) * Real.log ratio * r = Real.log ratio := by
        field_simp [hr_pos.ne']
      linarith only [h2, hcancel]
    have h1r_pow : (1 - r) ^ K ≤ ratio⁻¹ := by
      have h1 : 1 - r ≤ Real.exp (-r) := by linarith only [Real.add_one_le_exp (-r)]
      have h2 : (1 - r) ^ K ≤ Real.exp (-(r * (K : ℝ))) := by
        calc (1 - r) ^ K ≤ Real.exp (-r) ^ K := pow_le_pow_left₀ (by linarith only [hr_le1]) h1 K
          _ = Real.exp (-(r * (K : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have h3 : -(r * (K : ℝ)) ≤ Real.log (ratio⁻¹) := by
        rw [Real.log_inv]; linarith only [hKr]
      exact h2.trans ((Real.exp_le_exp.mpr h3).trans_eq (Real.exp_log (inv_pos.mpr hratio_pos)))
    have hpow_V : (1 - r) ^ K * V τ ≤ ε ^ 2 / 8 := by
      have hV_nn : 0 ≤ V τ := integral_nonneg fun ω ↦ smoothLpPotential_nonneg hm1 hδ_pos _
      have hratio_id : ratio⁻¹ * (5 * (‖θ₀ - xStar‖ + M) ^ 2) = ε ^ 2 / 8 := by
        have hne : ‖θ₀ - xStar‖ + M ≠ 0 := by
          linarith only [norm_nonneg (θ₀ - xStar), hM_pos]
        dsimp [ratio]
        field_simp [hne, hε.ne']
        ring
      calc (1 - r) ^ K * V τ
          ≤ ratio⁻¹ * (5 * (‖θ₀ - xStar‖ + M) ^ 2) :=
            mul_le_mul h1r_pow hV_τ hV_nn (by positivity)
        _ = ε ^ 2 / 8 := hratio_id
    dsimp [T, F_fl] at hgeom ⊢
    linarith only [hgeom, hpow_V]
  have hT_ub : (T : ℝ) ≤ contractionSAConstant A₁ *
      (Real.log ((Fintype.card ι : ℝ) + 2) * L₁ * M ^ 2 * L₂) /
      ((1 - κ) * μ_c ^ 3 * ε ^ 2) + 1 := by
    have hK_lt : (K : ℝ) ≤ (1 / r) * Real.log ratio + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg (by positivity) (Real.log_nonneg hratio_ge1))).le
    exact sa_horizon_upper_bound hA₁ hε hM_ge_eps hM_ge1 hμ_pos hμ_le1 h1κ_pos
      hlogd_ge hL₁_ge1 hL₂_ge1 (by linarith only [hL_ge8]) hL_ub hτ_le_τp hτp_ge1 hτp_ub
      (norm_nonneg _) rfl hK_lt
  refine ⟨α, T, hα_pos, hT_ub, ?_⟩
  obtain ⟨H_T, hH_T⟩ := exists_markovianSAIterate_prefix_fn f α θ₀ T
  have hint_norm : Integrable
      (fun ω ↦ ‖markovianSAIterate f α θ₀ (fun t ↦ ζ t ω) T - xStar‖) μ := by
    have heq : (fun ω ↦ ‖markovianSAIterate f α θ₀ (fun t ↦ ζ t ω) T - xStar‖) =
        fun ω ↦ ‖H_T (fun i : Fin T ↦ ζ i.val ω) - xStar‖ := by
      ext ω; rw [hH_T]
    rw [heq]
    exact hchain.integrable_prefix T (fun hist ↦ ‖H_T hist - xStar‖)
  have hint_pot : Integrable
      (fun ω ↦ smoothLpPotential m δ (markovianSAIterate f α θ₀ (fun t ↦ ζ t ω) T - xStar)) μ := by
    have heq : (fun ω ↦ smoothLpPotential m δ
          (markovianSAIterate f α θ₀ (fun t ↦ ζ t ω) T - xStar)) =
        fun ω ↦ smoothLpPotential m δ (H_T (fun i : Fin T ↦ ζ i.val ω) - xStar) := by
      ext ω; rw [hH_T]
    rw [heq]
    exact hchain.integrable_prefix T (fun hist ↦ smoothLpPotential m δ (H_T hist - xStar))
  have hpt_amgm (ω : Ω) :
      (2 * ε) * ‖markovianSAIterate f α θ₀ (fun t ↦ ζ t ω) T - xStar‖ ≤
        2 * smoothLpPotential m δ
          (markovianSAIterate f α θ₀ (fun t ↦ ζ t ω) T - xStar) + ε ^ 2 := by
    set z := markovianSAIterate f α θ₀ (fun t ↦ ζ t ω) T - xStar
    have h1 : (2 * ε) * ‖z‖ ≤ ‖z‖ ^ 2 + ε ^ 2 := by nlinarith only [sq_nonneg (‖z‖ - ε)]
    have h2 : ‖z‖ ^ 2 ≤ 2 * smoothLpPotential m δ z := by
      linarith only [half_norm_sq_le_smoothLpPotential hm1 hδ_pos z]
    linarith only [h1, h2]
  have hint_amgm := integral_mono (hint_norm.const_mul (2 * ε))
    ((hint_pot.const_mul 2).add (integrable_const (ε ^ 2))) hpt_amgm
  dsimp only [Pi.add_apply] at hint_amgm
  rw [integral_const_mul, integral_add (f := fun ω ↦ 2 * smoothLpPotential m δ
      (markovianSAIterate f α θ₀ (fun t ↦ ζ t ω) T - xStar)) (g := fun _ ↦ ε ^ 2)
      (hint_pot.const_mul 2) (integrable_const (ε ^ 2)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hint_amgm
  change (2 * ε) * ∫ ω, ‖markovianSAIterate f α θ₀ (fun t ↦ ζ t ω) T - xStar‖ ∂μ ≤
    2 * V T + ε ^ 2 at hint_amgm
  have h2_le : (2 * ε) * ∫ ω, ‖markovianSAIterate f α θ₀ (fun t ↦ ζ t ω) T - xStar‖ ∂μ ≤
      2 * ε ^ 2 := by linarith only [hint_amgm, hV_T]
  nlinarith only [h2_le, hε]

/-- Corollary of `exists_stepsize_contraction_markovian_sa` when only an a priori norm bound
$\|x^\star\| \le R_\star$ is known: replaces $\|x^\star\|$ by $R_\star$ and
$\|\theta_0 - x^\star\|$ by $\|\theta_0\| + R_\star$ in the sample-complexity bound. -/
theorem exists_stepsize_contraction_markovian_sa_of_le
    {ι Z Ω : Type*} [Fintype ι] [Nonempty ι] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : (ι → ℝ) → (ι → ℝ)} {f : (ι → ℝ) → Z → (ι → ℝ)}
    {P_Z : Matrix Z Z ℝ} {ν : Z → ℝ} {ζ : ℕ → Ω → Z}
    {β A₁ B₁ C_mix κ RStar : ℝ} (θ₀ xStar : ι → ℝ)
    (hP_Z : IsStochasticMatrix P_Z) (hν_prob : IsProbDist ν)
    (hchain : IsFiniteMarkovChain P_Z μ ζ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hF_fix : F xStar = xStar)
    (hF_contr : ∀ x y : ι → ℝ, ‖F x - F y‖ ≤ β * ‖x - y‖)
    (hf_mean : ∀ x : ι → ℝ, (fun i ↦ ∑ z : Z, ν z * f x z i) = F x)
    (hA₁ : 0 ≤ A₁) (hf_lip : ∀ (x y : ι → ℝ) (z : Z), ‖f x z - f y z‖ ≤ A₁ * ‖x - y‖)
    (hB₁ : 0 ≤ B₁) (hf_zero : ∀ z : Z, ‖f 0 z‖ ≤ B₁)
    (hC_mix : 1 ≤ C_mix) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hmix : ∀ k : ℕ, P_Z.maxTvDist ν k ≤ C_mix * κ ^ k)
    (hxStar_le : ‖xStar‖ ≤ RStar)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (α : ℝ) (T : ℕ), 0 < α ∧
      (T : ℝ) ≤ contractionSAConstant A₁ *
        (Real.log ((Fintype.card ι : ℝ) + 2) *
          (Real.log C_mix +
            Real.log (max 2 (max ε (RStar + B₁ + 1) / (ε * (1 - β)))) + 1) *
          max ε (RStar + B₁ + 1) ^ 2 *
          (Real.log (max 2 ((‖θ₀‖ + RStar + max ε (RStar + B₁ + 1)) / ε)) + 1)) /
        ((1 - κ) * (1 - β) ^ 3 * ε ^ 2) + 1 ∧
      ∫ ω, ‖markovianSAIterate f α θ₀ (fun t ↦ ζ t ω) T - xStar‖ ∂μ ≤ ε := by
  obtain ⟨α, T, hα, hT, herr⟩ := exists_stepsize_contraction_markovian_sa θ₀ xStar
    hP_Z hν_prob hchain hβ₀ hβ₁ hF_fix hF_contr hf_mean hA₁ hf_lip hB₁ hf_zero
    hC_mix hκ₀ hκ₁ hmix hε
  refine ⟨α, T, hα, hT.trans ?_, herr⟩
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ₁
  have hM_le : max ε (‖xStar‖ + B₁ + 1) ≤ max ε (RStar + B₁ + 1) :=
    max_le_max_left ε (by linarith)
  have hM1_pos : 0 < max ε (‖xStar‖ + B₁ + 1) := lt_of_lt_of_le hε (le_max_left _ _)
  have hL1_le : Real.log (max 2 (max ε (‖xStar‖ + B₁ + 1) / (ε * (1 - β)))) ≤
      Real.log (max 2 (max ε (RStar + B₁ + 1) / (ε * (1 - β)))) :=
    Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_left 2 _))
      (max_le_max_left 2 (div_le_div_of_nonneg_right hM_le (by positivity)))
  have hinit_le : ‖θ₀ - xStar‖ + max ε (‖xStar‖ + B₁ + 1) ≤
      ‖θ₀‖ + RStar + max ε (RStar + B₁ + 1) := by
    have htri : ‖θ₀ - xStar‖ ≤ ‖θ₀‖ + ‖xStar‖ := norm_sub_le _ _
    linarith
  have hL2_le : Real.log (max 2 ((‖θ₀ - xStar‖ + max ε (‖xStar‖ + B₁ + 1)) / ε)) ≤
      Real.log (max 2 ((‖θ₀‖ + RStar + max ε (RStar + B₁ + 1)) / ε)) :=
    Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_left 2 _))
      (max_le_max_left 2 (div_le_div_of_nonneg_right hinit_le hε.le))
  have hlogd_nn : 0 ≤ Real.log ((Fintype.card ι : ℝ) + 2) :=
    Real.log_nonneg (by
      have : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.mpr Fintype.card_pos
      linarith)
  have hlogC_nn : 0 ≤ Real.log C_mix := Real.log_nonneg hC_mix
  have hlog1_nn : 0 ≤ Real.log (max 2 (max ε (‖xStar‖ + B₁ + 1) / (ε * (1 - β)))) :=
    Real.log_nonneg (le_trans (by norm_num) (le_max_left 2 _))
  have hlog2_nn : 0 ≤ Real.log (max 2 ((‖θ₀ - xStar‖ + max ε (‖xStar‖ + B₁ + 1)) / ε)) :=
    Real.log_nonneg (le_trans (by norm_num) (le_max_left 2 _))
  have hsq_le : max ε (‖xStar‖ + B₁ + 1) ^ 2 ≤ max ε (RStar + B₁ + 1) ^ 2 :=
    pow_le_pow_left₀ hM1_pos.le hM_le 2
  have h1_nn : 0 ≤ Real.log C_mix +
      Real.log (max 2 (max ε (‖xStar‖ + B₁ + 1) / (ε * (1 - β)))) + 1 :=
    add_nonneg (add_nonneg hlogC_nn hlog1_nn) zero_le_one
  have h1_nn' : 0 ≤ Real.log C_mix +
      Real.log (max 2 (max ε (RStar + B₁ + 1) / (ε * (1 - β)))) + 1 :=
    by linarith only [h1_nn, hL1_le]
  have h2_nn : 0 ≤ Real.log (max 2 ((‖θ₀ - xStar‖ + max ε (‖xStar‖ + B₁ + 1)) / ε)) + 1 :=
    add_nonneg hlog2_nn zero_le_one
  refine add_le_add_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (contractionSAConstant_pos A₁).le) (by positivity)) 1
  exact mul_le_mul
    (mul_le_mul
      (mul_le_mul_of_nonneg_left (by linarith only [hL1_le]) hlogd_nn)
      hsq_le (sq_nonneg _) (mul_nonneg hlogd_nn h1_nn'))
    (by linarith only [hL2_le]) h2_nn (mul_nonneg (mul_nonneg hlogd_nn h1_nn') (sq_nonneg _))

/-- Non-degenerate witness instantiating `exists_stepsize_contraction_markovian_sa` on
`Matrix.flipChainFinTwo` and a $(1/2)$-contractive affine operator on
$\mathbb{R}^{\mathrm{Fin}\,2}$:
all standing hypotheses hold jointly and yield $\mathbb{E}[\|\theta_T - 0\|_\infty] \le \varepsilon$
for every $\varepsilon > 0$. -/
theorem exists_contraction_markovian_sa_flipChain_witness {ε : ℝ} (hε : 0 < ε) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (ζ : ℕ → Ω → Fin 2)
      (α : ℝ) (T : ℕ),
      @IsProbabilityMeasure Ω mΩ μ ∧
      @IsFiniteMarkovChain Ω (Fin 2) mΩ Matrix.flipChainFinTwo μ ζ ∧
      0 < α ∧
      ∫ ω, ‖markovianSAIterate
        (fun (x : Fin 2 → ℝ) (z : Fin 2) (i : Fin 2) ↦
          (1 / 2 : ℝ) * x i + (if z = 0 then (1 : ℝ) else (-1 : ℝ)))
        α (fun _ ↦ (1 : ℝ)) (fun t ↦ ζ t ω) T - 0‖ ∂μ ≤ ε := by
  let P_Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.flipChainFinTwo
  let ν : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hP_Z : IsStochasticMatrix P_Z := Matrix.isStochasticMatrix_flipChainFinTwo
  have hν_prob : IsProbDist ν :=
    isProbDist_iff.mpr ⟨fun _ ↦ by norm_num [ν], by norm_num [ν, Fin.sum_univ_two]⟩
  have hν_stat : IsStationaryMeasure P_Z ν := by
    ext j; fin_cases j <;>
      norm_num [P_Z, ν, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.flipChainFinTwo_apply]
  have hPrim : P_Z.IsPrimitive :=
    ⟨hP_Z.nonneg, 1, zero_lt_one, fun i j ↦ by
      rw [pow_one]; simp only [P_Z, Matrix.flipChainFinTwo_apply]; split_ifs <;> norm_num⟩
  obtain ⟨C_mix, hC_mix, κ, ⟨hκ₀, hκ₁⟩, hmix⟩ :=
    hPrim.exists_one_le_geometric_maxTvDist hP_Z hν_stat hν_prob
  obtain ⟨Ω, mΩ, μ, ζ, hprob_μ, hchain, _⟩ := exists_isFiniteMarkovChain hP_Z hν_prob
  let f : (Fin 2 → ℝ) → Fin 2 → (Fin 2 → ℝ) := fun x z i ↦
    (1 / 2 : ℝ) * x i + (if z = 0 then (1 : ℝ) else (-1 : ℝ))
  let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i ↦ (1 / 2 : ℝ) * x i
  have hF_fix : F 0 = 0 := by ext i; simp [F]
  have hF_contr : ∀ x y : Fin 2 → ℝ, ‖F x - F y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    intro x y
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))).mpr fun i ↦ ?_
    simp only [Pi.sub_apply, F, Real.norm_eq_abs, ← mul_sub, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) i) (by norm_num)
  have hf_mean : ∀ x : Fin 2 → ℝ, (fun i ↦ ∑ z : Fin 2, ν z * f x z i) = F x := by
    intro x; ext i
    simp only [Fin.sum_univ_two, ν, f, F]; norm_num; ring
  have hf_lip : ∀ (x y : Fin 2 → ℝ) (z : Fin 2), ‖f x z - f y z‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    intro x y z
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))).mpr fun i ↦ ?_
    simp only [Pi.sub_apply, f, Real.norm_eq_abs]
    have hsub : ((1 / 2 : ℝ) * x i + if z = 0 then 1 else -1) -
        ((1 / 2 : ℝ) * y i + if z = 0 then 1 else -1) = (1 / 2 : ℝ) * (x i - y i) := by ring
    rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) i) (by norm_num)
  have hf_zero : ∀ z : Fin 2, ‖f 0 z‖ ≤ (1 : ℝ) := by
    intro z
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    simp only [f, Pi.zero_apply, mul_zero, zero_add, Real.norm_eq_abs]
    fin_cases z <;> norm_num
  obtain ⟨α, T, hα, _, herr⟩ := @exists_stepsize_contraction_markovian_sa
    (Fin 2) (Fin 2) Ω _ _ _ _ _ mΩ μ hprob_μ F f P_Z ν ζ (1 / 2) (1 / 2) 1 C_mix κ
    (fun _ ↦ (1 : ℝ)) 0 hP_Z hν_prob hchain (by norm_num) (by norm_num) hF_fix hF_contr
    hf_mean (by norm_num) hf_lip zero_le_one hf_zero hC_mix hκ₀ hκ₁ hmix ε hε
  exact ⟨Ω, mΩ, μ, ζ, α, T, hprob_μ, hchain, hα, herr⟩

end ContractionSampleComplexity

end ProbabilityTheory
