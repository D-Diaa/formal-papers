module

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.Analysis.MellinTransform.Strip
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import TauCeti.Analysis.Complex.VerticalStrip.Basic

/-!
# Exponential–Logarithmic Gamma Moments and Higher Derivatives of Gamma

This module defines the exponential–logarithmic Gamma moments
$\lambda_n = \int_0^\infty (\log u)^n e^{-u}\,du$, proves their integrability and
identification $\lambda_n = \Gamma^{(n)}(1)$ (along with the general integral formula for
$\Gamma^{(n)}(x)$ on $x > 0$ and $\Gamma^{(n)}(s)$ on $\mathrm{Re}(s) > 0$), establishes the
Leibniz recurrence expressing $\Gamma^{(n+1)}(x)$ in terms of $\Gamma^{(k)}(x)$ and
$\psi^{(n-k)}(x)$, evaluates $\psi^{(2)}(1) = -2\,\zeta(3)$, and computes closed forms for
$\lambda_0, \lambda_1, \lambda_2, \lambda_3$.

## Main declarations

* `Real.gammaLogMoment`, `Real.gammaLogMoment_def`: the moment
  $\lambda_n = \int_0^\infty (\log u)^n e^{-u}\,du$.
* `Real.integrableOn_rpow_mul_log_pow_mul_exp_neg_Ioi`,
  `Real.integrableOn_log_pow_mul_exp_neg_Ioi`: integrability on $(0, \infty)$ for all `x > 0`
  and `n : ℕ`.
* `Real.contDiffAt_Gamma`, `Complex.iteratedDeriv_Gamma_eq_integral`,
  `Real.iteratedDeriv_Gamma_eq_integral`, `Real.gammaLogMoment_eq_iteratedDeriv_Gamma`:
  smoothness on $(0, \infty)$ and identification of $\Gamma^{(n)}$ with logarithmic moments.
* `Real.iteratedDeriv_succ_Gamma_eq_sum`: general Leibniz recurrence on $(0, \infty)$ in terms
  of `Real.polygamma`.
* `Complex.polygamma_two_one`, `Real.polygamma_two_one`: tetragamma value $\psi^{(2)}(1)$.
* `Real.gammaLogMoment_zero`, `Real.gammaLogMoment_one`, `Real.gammaLogMoment_two`,
  `Real.gammaLogMoment_three`: closed-form evaluations of $\lambda_0, \lambda_1, \lambda_2,
  \lambda_3$.
* `Real.gammaLogMoment_pos_of_even`, `Real.gammaLogMoment_one_neg`,
  `Real.gammaLogMoment_three_neg`, `Real.gammaLogMoment_three_ne_neg_sq`: sign and sharpness
  witnesses.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped ContDiff Nat Topology

namespace Real

/-- The `n`-th exponential–logarithmic Gamma moment
`λ_n = ∫_{u > 0} (log u)^n * exp (-u) du`. -/
def gammaLogMoment (n : ℕ) : ℝ :=
  ∫ u in Set.Ioi 0, (Real.log u) ^ n * Real.exp (-u)

/-- Unfolding lemma for `Real.gammaLogMoment`. -/
theorem gammaLogMoment_def (n : ℕ) :
    gammaLogMoment n = ∫ u in Set.Ioi 0, (Real.log u) ^ n * Real.exp (-u) :=
  rfl

end Real

section MellinGammaHelpers

private lemma locallyIntegrableOn_ofReal_exp_neg :
    LocallyIntegrableOn (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) (Set.Ioi 0) :=
  (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousOn
    |>.locallyIntegrableOn measurableSet_Ioi

private lemma isBigO_ofReal_exp_neg_atTop (a : ℝ) :
    (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) =O[atTop] (· ^ (-a)) := by
  have h : (fun t : ℝ ↦ Real.exp (-t)) =O[atTop] (· ^ (-a)) := by
    have h0 := (isLittleO_exp_neg_mul_rpow_atTop zero_lt_one (-a)).isBigO
    refine h0.congr (fun _ ↦ by ring_nf) (fun _ ↦ rfl)
  rw [← isBigO_norm_left] at h ⊢
  simpa only [Complex.norm_real] using h

private lemma isBigO_ofReal_exp_neg_zero :
    (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) =O[𝓝[>] 0] (· ^ (-(0 : ℝ))) := by
  simp only [neg_zero, Real.rpow_zero]
  refine isBigO_const_of_tendsto (?_ : Tendsto _ _ (𝓝 (1 : ℂ))) one_ne_zero
  rw [show (1 : ℂ) = (Real.exp (-0) : ℂ) by simp]
  exact (Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp continuous_neg)).continuousWithinAt

private lemma gamma_eqOn_mellin_exp_neg (a : ℝ) :
    Set.EqOn Complex.Gamma (mellin fun t : ℝ ↦ (Real.exp (-t) : ℂ))
      (Complex.HadamardThreeLines.verticalStrip 0 a) := by
  intro s hs
  rw [Complex.Gamma_eq_integral hs.1]
  simp only [mellin, Complex.GammaIntegral, smul_eq_mul, mul_comm]

private lemma analyticOnNhd_Gamma_posRe :
    AnalyticOnNhd ℂ Complex.Gamma {z : ℂ | ∀ k : ℕ, z + k ≠ 0} := by
  refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_)
    Complex.isOpen_forall_add_natCast_ne_zero
  exact (Complex.differentiableAt_Gamma z fun k hk ↦
    hz k (by linear_combination hk)).differentiableWithinAt

private lemma summable_one_div_nat_add_one_three :
    Summable fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) + 1) ^ (3 : ℂ) := by
  have h := (summable_nat_add_iff 1).mpr
    (Complex.summable_one_div_nat_cpow.mpr (by norm_num : 1 < (3 : ℂ).re))
  refine h.congr fun n ↦ ?_
  push_cast; rfl

end MellinGammaHelpers

namespace Complex

/-- For every `n : ℕ` and every `s : ℂ` with `0 < s.re`, the `n`-th complex derivative of
`Complex.Gamma` satisfies `Γ^{(n)}(s) = ∫_{u > 0} u ^ (s - 1) * ((log u)^n * exp (-u)) du`. -/
theorem iteratedDeriv_Gamma_eq_integral (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    iteratedDeriv n Gamma s =
      ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * ((Real.log u : ℂ) ^ n * Real.exp (-u)) := by
  have hs_mem : s ∈ Complex.HadamardThreeLines.verticalStrip 0 (s.re + 1) := ⟨hs, by linarith⟩
  have heq := (gamma_eqOn_mellin_exp_neg (s.re + 1)).iteratedDeriv_of_isOpen
    (TauCeti.Complex.HadamardThreeLines.isOpen_verticalStrip 0 (s.re + 1)) n hs_mem
  rw [heq, iteratedDeriv_mellin_of_isBigO_rpow locallyIntegrableOn_ofReal_exp_neg
    (isBigO_ofReal_exp_neg_atTop (s.re + 1)) isBigO_ofReal_exp_neg_zero n hs_mem]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  simp only [smul_eq_mul, Complex.real_smul, Complex.ofReal_pow]

/-- Complex tetragamma value at `1`: `Complex.polygamma 2 1 = -2 * riemannZeta 3`. -/
theorem polygamma_two_one : polygamma 2 1 = -2 * riemannZeta 3 := by
  have hz : ∀ k : ℕ, (1 : ℂ) + k ≠ 0 := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hs := hasSum_polygamma (by norm_num : 1 ≤ 2) hz
  have hζ : HasSum (fun k : ℕ ↦ 1 / ((k : ℂ) + 1) ^ (3 : ℂ)) (riemannZeta 3) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num : 1 < (3 : ℂ).re)]
    exact summable_one_div_nat_add_one_three.hasSum
  refine hs.unique ((hζ.mul_left (-2 : ℂ)).congr_fun fun k ↦ ?_)
  rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  norm_num [add_comm]
  ring

end Complex

namespace Real

/-- For every `n : ℕ` and `x > 0`, `u ↦ u ^ (x - 1) * (log u) ^ n * exp (-u)` is integrable on
`(0, ∞)`. -/
theorem integrableOn_rpow_mul_log_pow_mul_exp_neg_Ioi (n : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u : ℝ ↦ u ^ (x - 1) * (Real.log u) ^ n * Real.exp (-u)) (Set.Ioi 0) := by
  have hx_mem : (x : ℂ) ∈ Complex.HadamardThreeLines.verticalStrip 0 (x + 1) :=
    ⟨by simpa using hx, by simp⟩
  have hmc := mellinConvergent_log_pow_smul_of_isBigO_rpow locallyIntegrableOn_ofReal_exp_neg
    (isBigO_ofReal_exp_neg_atTop (x + 1)) isBigO_ofReal_exp_neg_zero n hx_mem
  have hre : IntegrableOn
      (fun u : ℝ ↦ (((u : ℂ) ^ ((x : ℂ) - 1) • ((Real.log u) ^ n • (Real.exp (-u) : ℂ))).re))
      (Set.Ioi 0) :=
    Complex.reCLM.integrable_comp hmc
  refine hre.congr_fun (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
  have hcp : (u : ℂ) ^ ((x : ℂ) - 1) = ((u ^ (x - 1) : ℝ) : ℂ) := by
    rw [show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_cpow hu.le]
  dsimp only
  rw [smul_eq_mul, Complex.real_smul, hcp, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  ring

/-- For every `n : ℕ`, `u ↦ (log u) ^ n * exp (-u)` is integrable on `(0, ∞)`. -/
theorem integrableOn_log_pow_mul_exp_neg_Ioi (n : ℕ) :
    IntegrableOn (fun u : ℝ ↦ (Real.log u) ^ n * Real.exp (-u)) (Set.Ioi 0) := by
  simpa using integrableOn_rpow_mul_log_pow_mul_exp_neg_Ioi n zero_lt_one

private lemma analyticOnNhd_iteratedDeriv_Gamma (n : ℕ) :
    AnalyticOnNhd ℂ (iteratedDeriv n Complex.Gamma) {z : ℂ | ∀ k : ℕ, z + k ≠ 0} := by
  induction n with
  | zero => simpa using analyticOnNhd_Gamma_posRe
  | succ m ihm => simpa only [iteratedDeriv_succ] using ihm.deriv

/-- `Real.Gamma` is `C^∞` on `(0, ∞)` and `(iteratedDeriv n Real.Gamma x : ℂ)` equals
`iteratedDeriv n Complex.Gamma x`. -/
private theorem iteratedDeriv_Gamma_ofReal_and_contDiffAt (n : ℕ) :
    (∀ {x : ℝ}, 0 < x →
      Complex.ofReal (iteratedDeriv n Gamma x) = iteratedDeriv n Complex.Gamma x) ∧
      ∀ {x : ℝ}, 0 < x → ContDiffAt ℝ ∞ (iteratedDeriv n Gamma) x := by
  induction n with
  | zero =>
    have hbridge (x : ℝ) :
        Complex.ofReal (iteratedDeriv 0 Gamma x) = iteratedDeriv 0 Complex.Gamma x := by
      simp [Complex.Gamma_ofReal]
    refine ⟨fun {x} _ ↦ hbridge x, fun {x} hx ↦ ?_⟩
    have hx_mem : (x : ℂ) ∈ {z : ℂ | ∀ k : ℕ, z + k ≠ 0} := fun k hk ↦ by
      have hre := congrArg Complex.re hk
      simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hc : ContDiffAt ℝ ∞ (fun y : ℝ ↦ (iteratedDeriv 0 Complex.Gamma (y : ℂ)).re) x := by
      simpa using (analyticOnNhd_Gamma_posRe (x : ℂ) hx_mem).contDiffAt.real_of_complex
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hx] with y _
    change (iteratedDeriv 0 Complex.Gamma (y : ℂ)).re = iteratedDeriv 0 Gamma y
    rw [← hbridge y]; simp
  | succ n ih =>
    have hbridge {x : ℝ} (hx : 0 < x) :
        Complex.ofReal (iteratedDeriv (n + 1) Gamma x) =
          iteratedDeriv (n + 1) Complex.Gamma x := by
      have hx_mem : (x : ℂ) ∈ {z : ℂ | ∀ k : ℕ, z + k ≠ 0} := fun k hk ↦ by
        have hre := congrArg Complex.re hk
        simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hc :=
        ((analyticOnNhd_iteratedDeriv_Gamma n) (x : ℂ) hx_mem).differentiableAt.hasDerivAt
          |>.comp_ofReal
      have hr := ((ih.2 hx).differentiableAt (by simp)).hasDerivAt.ofReal_comp
      have hev : (fun y : ℝ ↦ Complex.ofReal (iteratedDeriv n Gamma y)) =ᶠ[𝓝 x]
          fun y : ℝ ↦ iteratedDeriv n Complex.Gamma (y : ℂ) := by
        filter_upwards [eventually_gt_nhds hx] with y hy
        exact ih.1 hy
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      exact (hr.congr_of_eventuallyEq hev.symm).unique hc
    refine ⟨@hbridge, fun {x} hx ↦ ?_⟩
    have hx_mem : (x : ℂ) ∈ {z : ℂ | ∀ k : ℕ, z + k ≠ 0} := fun k hk ↦ by
      have hre := congrArg Complex.re hk
      simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hc : ContDiffAt ℝ ∞
        (fun y : ℝ ↦ (iteratedDeriv (n + 1) Complex.Gamma (y : ℂ)).re) x :=
      ((analyticOnNhd_iteratedDeriv_Gamma (n + 1)) (x : ℂ) hx_mem).contDiffAt.real_of_complex
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hx] with y hy
    rw [← hbridge hy]; simp

/-- `Real.Gamma` is `C^∞` at every `x > 0`. -/
theorem contDiffAt_Gamma {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ ∞ Gamma x := by
  simpa using (iteratedDeriv_Gamma_ofReal_and_contDiffAt 0).2 hx

/-- For every `n : ℕ` and `x > 0`, `(iteratedDeriv n Real.Gamma x : ℂ)` equals
`iteratedDeriv n Complex.Gamma x`. -/
theorem ofReal_iteratedDeriv_Gamma (n : ℕ) {x : ℝ} (hx : 0 < x) :
    ((iteratedDeriv n Gamma x : ℝ) : ℂ) = iteratedDeriv n Complex.Gamma x :=
  (iteratedDeriv_Gamma_ofReal_and_contDiffAt n).1 hx

/-- For every `n : ℕ` and `x > 0`,
`Γ^{(n)}(x) = ∫_{u > 0} u ^ (x - 1) * (log u) ^ n * exp (-u) du`. -/
theorem iteratedDeriv_Gamma_eq_integral (n : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv n Gamma x =
      ∫ u in Set.Ioi 0, u ^ (x - 1) * (Real.log u) ^ n * Real.exp (-u) := by
  apply Complex.ofReal_injective
  rw [ofReal_iteratedDeriv_Gamma n hx,
    Complex.iteratedDeriv_Gamma_eq_integral n (by simpa using hx)]
  have hcp : ∀ u ∈ Set.Ioi (0 : ℝ),
      (u : ℂ) ^ ((x : ℂ) - 1) * ((Real.log u : ℂ) ^ n * Real.exp (-u)) =
        (((u ^ (x - 1) * (Real.log u) ^ n * Real.exp (-u) : ℝ)) : ℂ) := fun u hu ↦ by
    have hpow : (u : ℂ) ^ ((x : ℂ) - 1) = ((u ^ (x - 1) : ℝ) : ℂ) := by
      rw [show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_cpow (Set.mem_Ioi.mp hu).le]
    rw [hpow]; push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcp]
  exact (integral_ofReal (f := fun u : ℝ ↦ u ^ (x - 1) * (Real.log u) ^ n * Real.exp (-u)))

/-- **Mellin identification of exponential–logarithmic Gamma moments**: for every `n : ℕ`,
`λ_n = Γ^{(n)}(1)`. -/
theorem gammaLogMoment_eq_iteratedDeriv_Gamma (n : ℕ) :
    gammaLogMoment n = iteratedDeriv n Gamma 1 := by
  rw [iteratedDeriv_Gamma_eq_integral n zero_lt_one, gammaLogMoment_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  simp

/-- **Leibniz recurrence for iterated derivatives of `Real.Gamma`**: for every `n : ℕ` and `x > 0`,
`Γ^{(n+1)}(x) = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * Γ^{(k)}(x) * ψ^{(n - k)}(x)`. -/
theorem iteratedDeriv_succ_Gamma_eq_sum (n : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv (n + 1) Gamma x =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * iteratedDeriv k Gamma x * polygamma (n - k) x := by
  have hev : deriv Gamma =ᶠ[𝓝 x] fun y : ℝ ↦ Gamma y * polygamma 0 y := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    have hne : ∀ m : ℕ, y ≠ -m := fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hd : deriv Gamma y / Gamma y = digamma y := by
      rw [digamma_def, logDeriv_apply]
    rw [polygamma_zero, ← hd, mul_div_cancel₀ _ (Gamma_ne_zero hne)]
  have hcontΓ : ContDiffAt ℝ n Gamma x :=
    (contDiffAt_Gamma hx).of_le (by simp)
  have hcontψ : ContDiffAt ℝ n (polygamma 0) x :=
    (contDiffAt_polygamma 0 fun k hk ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]).of_le (by simp)
  rw [iteratedDeriv_succ', hev.iteratedDeriv_eq n, iteratedDeriv_fun_mul hcontΓ hcontψ]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hpoly : ∀ m : ℕ, ∀ y : ℝ, iteratedDeriv m (polygamma 0) y = polygamma m y := by
    intro m
    induction m with
    | zero => intro y; simp
    | succ m ihm =>
      intro y
      rw [iteratedDeriv_succ, funext ihm, polygamma_succ]
  rw [hpoly (n - k) x]

/-- Real tetragamma value at `1`: `Real.polygamma 2 1 = -2 * (riemannZeta 3).re`. -/
theorem polygamma_two_one : polygamma 2 1 = -2 * (riemannZeta 3).re := by
  apply Complex.ofReal_injective
  have hconj : Complex.polygamma 2 (1 : ℂ) = ((polygamma 2 1 : ℝ) : ℂ) := by
    simpa using (ofReal_polygamma_of_pos 2 zero_lt_one).symm
  have hre : (Complex.polygamma 2 (1 : ℂ)).im = 0 := by
    rw [hconj, Complex.ofReal_im]
  have hζim : (riemannZeta 3).im = 0 := by
    have heq := congrArg Complex.im Complex.polygamma_two_one
    rw [hre] at heq
    have : (-2 * riemannZeta 3).im = -2 * (riemannZeta 3).im := by simp
    linarith
  have hc : (polygamma 2 1 : ℂ) = Complex.polygamma 2 1 := by
    simpa using ofReal_polygamma_of_pos 2 zero_lt_one
  rw [hc, Complex.polygamma_two_one]
  apply Complex.ext <;> simp [hζim]

private theorem deriv_Gamma_one_eq_neg_gamma :
    deriv Gamma 1 = -eulerMascheroniConstant :=
  neg_eq_iff_eq_neg.mp eulerMascheroniConstant_eq_neg_deriv.symm

/-- Evaluation `λ_0 = 1`. -/
@[simp, grind =]
theorem gammaLogMoment_zero : gammaLogMoment 0 = 1 := by
  rw [gammaLogMoment_eq_iteratedDeriv_Gamma, iteratedDeriv_zero, Gamma_one]

/-- Evaluation `λ_1 = -γ`. -/
theorem gammaLogMoment_one : gammaLogMoment 1 = -eulerMascheroniConstant := by
  rw [gammaLogMoment_eq_iteratedDeriv_Gamma, iteratedDeriv_one, deriv_Gamma_one_eq_neg_gamma]

/-- Evaluation `λ_2 = γ² + π² / 6`. -/
theorem gammaLogMoment_two :
    gammaLogMoment 2 = eulerMascheroniConstant ^ 2 + Real.pi ^ 2 / 6 := by
  rw [gammaLogMoment_eq_iteratedDeriv_Gamma, iteratedDeriv_succ_Gamma_eq_sum 1 zero_lt_one]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, Nat.sub_self,
    iteratedDeriv_zero, Gamma_one, iteratedDeriv_one, polygamma_zero, digamma_one,
    polygamma_one_one, deriv_Gamma_one_eq_neg_gamma]
  ring

/-- Evaluation `λ_3 = -γ³ - π² * γ / 2 - 2 * (riemannZeta 3).re`. -/
theorem gammaLogMoment_three :
    gammaLogMoment 3 =
      -eulerMascheroniConstant ^ 3 - Real.pi ^ 2 * eulerMascheroniConstant / 2 -
        2 * (riemannZeta 3).re := by
  have hd1 : iteratedDeriv 1 Gamma 1 = -eulerMascheroniConstant := by
    rw [iteratedDeriv_one, deriv_Gamma_one_eq_neg_gamma]
  have hd2 : iteratedDeriv 2 Gamma 1 = eulerMascheroniConstant ^ 2 + Real.pi ^ 2 / 6 := by
    rw [← gammaLogMoment_eq_iteratedDeriv_Gamma, gammaLogMoment_two]
  rw [gammaLogMoment_eq_iteratedDeriv_Gamma, iteratedDeriv_succ_Gamma_eq_sum 2 zero_lt_one]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_zero_right, Nat.choose_succ_self_right, Nat.choose_self, Nat.cast_one,
    one_mul, Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 by rfl,
    iteratedDeriv_zero, Gamma_one, polygamma_zero, digamma_one, polygamma_one_one,
    polygamma_two_one]
  rw [hd1, hd2]
  push_cast
  ring

/-- Positivity witness: for every `k : ℕ`, `0 < λ_{2k}`. -/
theorem gammaLogMoment_pos_of_even (k : ℕ) : 0 < gammaLogMoment (2 * k) := by
  rw [gammaLogMoment_def]
  have hint := integrableOn_log_pow_mul_exp_neg_Ioi (2 * k)
  have hsub : Set.Ioc (2 : ℝ) 3 ⊆ Set.Ioi 0 := fun u (hu : u ∈ Set.Ioc 2 3) ↦
    Set.mem_Ioi.mpr (by linarith [Set.mem_Ioc.mp hu |>.1])
  have h_le : (∫ u in Set.Ioc 2 3, (Real.log u) ^ (2 * k) * Real.exp (-u)) ≤
      ∫ u in Set.Ioi 0, (Real.log u) ^ (2 * k) * Real.exp (-u) :=
    MeasureTheory.setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ by
        change 0 ≤ (Real.log u) ^ (2 * k) * Real.exp (-u)
        rw [pow_mul]
        exact mul_nonneg (pow_nonneg (sq_nonneg _) _) (Real.exp_nonneg _))
      hsub.eventuallySubset
  let c : ℝ := (Real.log 2) ^ (2 * k) * Real.exp (-3)
  have hc_pos : 0 < c := by
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [c]; positivity
  have h_ioc : c ≤ ∫ u in Set.Ioc 2 3, (Real.log u) ^ (2 * k) * Real.exp (-u) := by
    have hge := MeasureTheory.setIntegral_ge_of_const_le_real (c := c) measurableSet_Ioc
      measure_Ioc_lt_top.ne (fun u (hu : u ∈ Set.Ioc 2 3) ↦ by
        have h1 : (2 : ℝ) ≤ u := (Set.mem_Ioc.mp hu).1.le
        have h2 : u ≤ 3 := (Set.mem_Ioc.mp hu).2
        have hlog_le : Real.log 2 ≤ Real.log u := Real.log_le_log (by norm_num) h1
        have hexp_le : Real.exp (-3) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
        have hl0 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
        exact mul_le_mul (pow_le_pow_left₀ hl0 hlog_le _) hexp_le
          (Real.exp_nonneg _) (pow_nonneg (hl0.trans hlog_le) _))
      (hint.mono_set hsub)
    rwa [Real.volume_real_Ioc_of_le (by norm_num), show (3 : ℝ) - 2 = 1 by norm_num, mul_one] at hge
  exact hc_pos.trans_le (h_ioc.trans h_le)

/-- Sign witness: `λ_1 < 0`. -/
theorem gammaLogMoment_one_neg : gammaLogMoment 1 < 0 := by
  rw [gammaLogMoment_one]
  linarith [one_half_lt_eulerMascheroniConstant]

/-- Sign witness: `λ_3 < 0`. -/
theorem gammaLogMoment_three_neg : gammaLogMoment 3 < 0 := by
  have hζ_pos : 0 < (riemannZeta 3).re := by
    have hζ : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ (3 : ℕ)) (riemannZeta 3).re := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num : 1 < (3 : ℂ).re)]
      refine (Complex.hasSum_re summable_one_div_nat_add_one_three.hasSum).congr_fun fun k ↦ ?_
      have hc : (1 : ℂ) / ((k : ℂ) + 1) ^ (3 : ℂ) =
          (((1 : ℝ) / ((k : ℝ) + 1) ^ (3 : ℕ) : ℝ) : ℂ) := by
        rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; rfl
      rw [hc, Complex.ofReal_re]
    exact hasSum_lt (f := 0) (i := 0) (fun k ↦ by positivity) (by norm_num) hasSum_zero hζ
  rw [gammaLogMoment_three]
  have hγ := one_half_lt_eulerMascheroniConstant
  have hγ3 : 0 < eulerMascheroniConstant ^ 3 := pow_pos (by linarith) 3
  have hπ : 0 < Real.pi ^ 2 * eulerMascheroniConstant / 2 := by positivity [Real.pi_pos]
  linarith

/-- Sharpness witness refuting the quadratic typo `-γ² - π² γ / 2 - 2 ζ(3)` for `λ_3`. -/
theorem gammaLogMoment_three_ne_neg_sq :
    gammaLogMoment 3 ≠
      -eulerMascheroniConstant ^ 2 - Real.pi ^ 2 * eulerMascheroniConstant / 2 -
        2 * (riemannZeta 3).re := by
  rw [gammaLogMoment_three]
  intro h
  have hsq : eulerMascheroniConstant ^ 3 = eulerMascheroniConstant ^ 2 := by linarith
  have hγ0 : 0 < eulerMascheroniConstant := by linarith [one_half_lt_eulerMascheroniConstant]
  have hγ1 : eulerMascheroniConstant < 1 := by linarith [eulerMascheroniConstant_lt_two_thirds]
  have hfact : eulerMascheroniConstant ^ 2 * (eulerMascheroniConstant - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfact with h0 | h1
  · exact (pow_pos hγ0 2).ne' h0
  · linarith

end Real

end
