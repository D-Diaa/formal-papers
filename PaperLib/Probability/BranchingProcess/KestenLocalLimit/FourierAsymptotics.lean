module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.Complex.Sqrt

/-!
# Fourier Square-Root Singularity Transfer

Analytic and asymptotic tools supporting the proof of Stephenson's multitype local limit theorem in
`PaperLib.Probability.BranchingProcess.KestenLocalLimit`:

1. **Binomial series of $\sqrt{1 - u}$**: explicit coefficients `PaperLib.sqrtOneSubCoeff`,
   absolute summability on the closed unit disc, exact identity
   $\sum_{m=0}^\infty b_m u^m = \sqrt{1 - u}$ for $\|u\| \le 1$, and Stirling asymptotic
   $m^{3/2} (-b_m) \to \frac{1}{2\sqrt{\pi}}$.
2. **Square-root singularity transfer via twice-iterated Fourier integration by parts**:
   `PaperLib.tendsto_rpow_mul_coeff_of_sqrt_singularity` proves
   $m^{3/2} c_m \to \alpha / (2\sqrt{\pi})$ for any $\ell^1$ real power series
   $f(u) = \sum c_m u^m$ that continues analytically across every unit-circle point $u \ne 1$ and
   admits a square-root Puiseux expansion $f(u) = H(\sqrt{1 - u})$ near $u = 1$ with $H$ analytic
   at $0$ and $H'(0) = -\alpha$.

## Main declarations

- `PaperLib.sqrtOneSubCoeff`, `PaperLib.summable_norm_sqrtOneSubCoeff`,
  `PaperLib.hasSum_sqrtOneSubCoeff_mul_pow`, `PaperLib.tendsto_rpow_mul_neg_sqrtOneSubCoeff`.
- `PaperLib.tendsto_rpow_mul_coeff_of_sqrt_singularity`.

## Source correspondence

- Flajolet–Sedgewick (2009), *Analytic Combinatorics*, Cambridge University Press, Chapter VI:
  `PaperLib.tendsto_rpow_mul_coeff_of_sqrt_singularity`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Nat Real Topology

namespace PaperLib

/-! ### 1. Binomial series of `√(1 - u)` and Stirling asymptotic -/

section SqrtBinomial

private noncomputable def centralBinomDivFourPow (m : ℕ) : ℝ :=
  ((2 * m).choose m : ℝ) / (4 : ℝ) ^ m

private lemma centralBinomDivFourPow_zero : centralBinomDivFourPow 0 = 1 := by
  simp [centralBinomDivFourPow]

private lemma centralBinomDivFourPow_succ (m : ℕ) :
    centralBinomDivFourPow (m + 1) =
      centralBinomDivFourPow m * (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) := by
  unfold centralBinomDivFourPow
  have hfact1 : ((2 * m).choose m : ℝ) * ((m ! : ℝ) ^ 2) = ((2 * m)! : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    have hsub : 2 * m - m = m := by omega
    rw [hsub, mul_assoc] at h
    have hR : ((2 * m).choose m : ℝ) * ((m ! : ℝ) * (m ! : ℝ)) = ((2 * m)! : ℝ) := by
      exact_mod_cast h
    rwa [← sq] at hR
  have hfact2 : ((2 * (m + 1)).choose (m + 1) : ℝ) * (((m + 1)! : ℝ) ^ 2) =
      ((2 * (m + 1))! : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 2 * (m + 1) by omega)
    have hsub : 2 * (m + 1) - (m + 1) = m + 1 := by omega
    rw [hsub, mul_assoc] at h
    have hR : ((2 * (m + 1)).choose (m + 1) : ℝ) * (((m + 1)! : ℝ) * ((m + 1)! : ℝ)) =
        ((2 * (m + 1))! : ℝ) := by
      exact_mod_cast h
    rwa [← sq] at hR
  have hfac_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hfac1_ne : ((m + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
  have h2m_succ : (2 * (m + 1))! = (2 * m + 2) * (2 * m + 1) * (2 * m)! := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hm_succ : (m + 1)! = (m + 1) * m ! := Nat.factorial_succ m
  have hc1 : ((2 * m).choose m : ℝ) = ((2 * m)! : ℝ) / ((m ! : ℝ) ^ 2) :=
    (eq_div_iff (pow_ne_zero 2 hfac_ne)).mpr hfact1
  have hc2 : ((2 * (m + 1)).choose (m + 1) : ℝ) =
      ((2 * (m + 1))! : ℝ) / (((m + 1)! : ℝ) ^ 2) :=
    (eq_div_iff (pow_ne_zero 2 hfac1_ne)).mpr hfact2
  rw [hc1, hc2, h2m_succ, hm_succ, pow_succ]
  push_cast
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [hfac_ne, hm1, h4m]
  ring

private lemma centralBinomDivFourPow_nonneg (m : ℕ) : 0 ≤ centralBinomDivFourPow m := by
  unfold centralBinomDivFourPow; positivity

private lemma centralBinomDivFourPow_antitone (m : ℕ) :
    centralBinomDivFourPow (m + 1) ≤ centralBinomDivFourPow m := by
  rw [centralBinomDivFourPow_succ]
  have hnn := centralBinomDivFourPow_nonneg m
  have hden : (0 : ℝ) < 2 * (m : ℝ) + 2 := by positivity
  rw [div_le_iff₀ hden]
  nlinarith

private lemma centralBinomDivFourPow_mul_sqrt_eq_stirling (m : ℕ) (hm : m ≠ 0) :
    centralBinomDivFourPow m * Real.sqrt m =
      Stirling.stirlingSeq (2 * m) / (Stirling.stirlingSeq m) ^ 2 := by
  unfold centralBinomDivFourPow Stirling.stirlingSeq
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hfact : ((2 * m).choose m : ℝ) * ((m ! : ℝ) * (m ! : ℝ)) = ((2 * m)! : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    have hsub : 2 * m - m = m := by omega
    rw [hsub, mul_assoc] at h
    exact_mod_cast h
  have hfac_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hchoose : ((2 * m).choose m : ℝ) = ((2 * m)! : ℝ) / ((m ! : ℝ) ^ 2) := by
    rw [eq_div_iff (pow_ne_zero 2 hfac_ne), sq]; exact hfact
  rw [hchoose]
  have hsqrt4 : Real.sqrt (2 * ((2 * m : ℕ) : ℝ)) = 2 * Real.sqrt m := by
    push_cast
    rw [show (2 : ℝ) * (2 * (m : ℝ)) = 2 ^ 2 * (m : ℝ) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  have hsqrt2sq : (Real.sqrt (2 * (m : ℝ))) ^ 2 = 2 * (m : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hpow : (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m) =
      (4 : ℝ) ^ m * (((m : ℝ) / Real.exp 1) ^ m) ^ 2 := by
    push_cast
    rw [show (2 * (m : ℝ)) / Real.exp 1 = 2 * ((m : ℝ) / Real.exp 1) by ring, mul_pow,
      pow_mul, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
    ring
  have hden_sq : (Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) ^ 2 =
      (2 * (m : ℝ)) * (((m : ℝ) / Real.exp 1) ^ m) ^ 2 := by
    rw [mul_pow, hsqrt2sq]
  rw [hsqrt4, hpow, div_pow (m ! : ℝ), hden_sq]
  have hsm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
  have hexp : ((m : ℝ) / Real.exp 1) ^ m ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [hfac_ne, hsm, hexp, h4, hm_pos.ne']
  rw [Real.sq_sqrt hm_pos.le]

private lemma tendsto_centralBinomDivFourPow_mul_sqrt :
    Tendsto (fun m : ℕ ↦ centralBinomDivFourPow m * Real.sqrt m) atTop
      (𝓝 (1 / Real.sqrt Real.pi)) := by
  have h2m : Tendsto (fun m : ℕ ↦ Stirling.stirlingSeq (2 * m)) atTop
      (𝓝 (Real.sqrt Real.pi)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.comp
      (tendsto_atTop_atTop_of_monotone (fun a b h ↦ by omega) fun b ↦ ⟨b, by omega⟩)
  have hsq : Tendsto (fun m : ℕ ↦ (Stirling.stirlingSeq m) ^ 2) atTop
      (𝓝 (Real.sqrt Real.pi ^ 2)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.pow 2
  have hdiv : Tendsto (fun m : ℕ ↦ Stirling.stirlingSeq (2 * m) / (Stirling.stirlingSeq m) ^ 2)
      atTop (𝓝 (Real.sqrt Real.pi / Real.sqrt Real.pi ^ 2)) :=
    h2m.div hsq (by positivity)
  have hval : Real.sqrt Real.pi / Real.sqrt Real.pi ^ 2 = 1 / Real.sqrt Real.pi := by
    have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hsp]
  rw [hval] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with m hm
  exact (centralBinomDivFourPow_mul_sqrt_eq_stirling m hm).symm

private lemma tendsto_centralBinomDivFourPow_zero :
    Tendsto centralBinomDivFourPow atTop (𝓝 0) := by
  have hinv : Tendsto (fun m : ℕ ↦ (Real.sqrt m)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hmul := tendsto_centralBinomDivFourPow_mul_sqrt.mul hinv
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hs : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)).ne'
  field_simp [hs]

/-- Real Maclaurin coefficients $b_m = [u^m] \sqrt{1 - u}$: $b_0 = 1$ and
$b_{m+1} = -\bigl(\binom{2m}{m} 4^{-m} - \binom{2m+2}{m+1} 4^{-(m+1)}\bigr)$ for $m \in \mathbb{N}$.
-/
noncomputable def sqrtOneSubCoeff : ℕ → ℝ
  | 0 => 1
  | m + 1 => -(centralBinomDivFourPow m - centralBinomDivFourPow (m + 1))

theorem sqrtOneSubCoeff_zero : sqrtOneSubCoeff 0 = 1 := by
  simp [sqrtOneSubCoeff]

theorem sqrtOneSubCoeff_succ_nonpos (m : ℕ) : sqrtOneSubCoeff (m + 1) ≤ 0 := by
  simp only [sqrtOneSubCoeff, neg_nonpos, sub_nonneg]
  exact centralBinomDivFourPow_antitone m

private lemma neg_sqrtOneSubCoeff_succ_eq (m : ℕ) :
    -sqrtOneSubCoeff (m + 1) =
      centralBinomDivFourPow (m + 1) / (2 * (m : ℝ) + 1) := by
  simp only [sqrtOneSubCoeff, neg_neg]
  rw [centralBinomDivFourPow_succ m]
  have h1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

private lemma sqrtOneSubCoeff_succ_recurrence (m : ℕ) :
    2 * ((m : ℝ) + 1) * sqrtOneSubCoeff (m + 1) =
      (2 * (m : ℝ) - 1) * sqrtOneSubCoeff m := by
  cases m with
  | zero =>
    simp only [sqrtOneSubCoeff, Nat.cast_zero, zero_add, mul_one, mul_zero, zero_sub]
    rw [centralBinomDivFourPow_zero, centralBinomDivFourPow_succ 0, centralBinomDivFourPow_zero]
    norm_num
  | succ k =>
    have h1 := neg_sqrtOneSubCoeff_succ_eq (k + 1)
    have h2 := neg_sqrtOneSubCoeff_succ_eq k
    have hs := centralBinomDivFourPow_succ (k + 1)
    have hk1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have hk3 : (2 * ((k + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    have hk4 : (2 * ((k + 1 : ℕ) : ℝ) + 2) ≠ 0 := by positivity
    have hneg1 : sqrtOneSubCoeff (k + 2) =
        -(centralBinomDivFourPow (k + 2) / (2 * ((k + 1 : ℕ) : ℝ) + 1)) := by linarith
    have hneg2 : sqrtOneSubCoeff (k + 1) =
        -(centralBinomDivFourPow (k + 1) / (2 * (k : ℝ) + 1)) := by linarith
    rw [hneg1, hneg2, hs]
    push_cast
    field_simp [hk1, hk3, hk4]
    ring

private lemma sqrtOneSubCoeff_eq_multichoose (m : ℕ) :
    (sqrtOneSubCoeff m : ℂ) = Ring.multichoose (-(1 / 2 : ℂ)) m := by
  induction m with
  | zero => simp [sqrtOneSubCoeff_zero]
  | succ k ih =>
    have hrec := sqrtOneSubCoeff_succ_recurrence k
    have hrecC : (2 : ℂ) * ((k : ℂ) + 1) * (sqrtOneSubCoeff (k + 1) : ℂ) =
        (2 * (k : ℂ) - 1) * (sqrtOneSubCoeff k : ℂ) := by
      exact_mod_cast hrec
    have hfac_k : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hmc1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (-(1 / 2 : ℂ)) (k + 1)
    have hmc0 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (-(1 / 2 : ℂ)) k
    simp only [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      at hmc1 hmc0
    rw [← hmc0] at hmc1
    have hmc_step : ((k : ℂ) + 1) * Ring.multichoose (-(1 / 2 : ℂ)) (k + 1) =
        (-(1 / 2 : ℂ) + k) * Ring.multichoose (-(1 / 2 : ℂ)) k := by
      apply mul_left_cancel₀ hfac_k
      linear_combination hmc1
    rw [ih] at hrecC
    have h2 : (2 : ℂ) * ((k : ℂ) + 1) ≠ 0 := mul_ne_zero two_ne_zero hk1
    apply mul_left_cancel₀ h2
    linear_combination hrecC - 2 * hmc_step

/-- The Maclaurin coefficients of $\sqrt{1 - u}$ are absolutely summable:
$\sum_m |b_m| < \infty$. -/
theorem summable_norm_sqrtOneSubCoeff : Summable fun m : ℕ ↦ ‖sqrtOneSubCoeff m‖ := by
  have htail :
      HasSum (fun m : ℕ ↦ centralBinomDivFourPow m - centralBinomDivFourPow (m + 1)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg
      (fun m ↦ sub_nonneg.mpr (centralBinomDivFourPow_antitone m))]
    have hsum (N : ℕ) :
        ∑ m ∈ Finset.range N, (centralBinomDivFourPow m - centralBinomDivFourPow (m + 1)) =
          1 - centralBinomDivFourPow N := by
      induction N with
      | zero => simp [centralBinomDivFourPow_zero]
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    simp_rw [hsum]
    simpa using tendsto_const_nhds.sub tendsto_centralBinomDivFourPow_zero
  rw [← summable_nat_add_iff 1]
  refine htail.summable.congr fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonpos (sqrtOneSubCoeff_succ_nonpos m)]
  simp [sqrtOneSubCoeff]

/-- Exact binomial expansion $\sum_{m=0}^\infty b_m u^m = \sqrt{1 - u}$ throughout the closed
complex unit disc $\|u\| \le 1$. -/
theorem hasSum_sqrtOneSubCoeff_mul_pow {u : ℂ} (hu : ‖u‖ ≤ 1) :
    HasSum (fun m : ℕ ↦ (sqrtOneSubCoeff m : ℂ) * u ^ m) (Complex.sqrt (1 - u)) := by
  have hsum_all (z : ℂ) (hz : ‖z‖ ≤ 1) :
      Summable fun m : ℕ ↦ (sqrtOneSubCoeff m : ℂ) * z ^ m := by
    refine Summable.of_norm_bounded summable_norm_sqrtOneSubCoeff fun m ↦ ?_
    rw [norm_mul, Complex.norm_real, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
  let S : ℂ → ℂ := fun z ↦ ∑' m : ℕ, (sqrtOneSubCoeff m : ℂ) * z ^ m
  have hS_cont : ContinuousOn S (Metric.closedBall 0 1) := by
    refine continuousOn_tsum (u := fun m ↦ ‖sqrtOneSubCoeff m‖)
      (fun m ↦ (continuous_const.mul (continuous_pow m)).continuousOn)
      summable_norm_sqrtOneSubCoeff fun m z hz ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [norm_mul, Complex.norm_real, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
  have hS_open : EqOn S (fun z ↦ Complex.sqrt (1 - z)) (Metric.ball 0 1) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hmc := TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one
      (r := -(1 / 2 : ℂ)) hz
    have hts : S z = 1 / (1 - z) ^ (-(1 / 2 : ℂ)) := by
      dsimp only [S]
      simp_rw [sqrtOneSubCoeff_eq_multichoose]
      exact hmc.tsum_eq
    simp [hts, Complex.cpow_neg, Complex.sqrt, one_div]
  have hsqrt_cont : ContinuousOn (fun z : ℂ ↦ Complex.sqrt (1 - z)) (Metric.closedBall 0 1) := by
    intro z hz
    by_cases hz1 : z = 1
    · subst hz1
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨ε ^ 2, sq_pos_of_pos hε, fun w _ hw ↦ ?_⟩
      simp only [sub_self, Complex.sqrt_zero, dist_zero_right]
      rw [Complex.dist_eq] at hw
      have hsq : ‖Complex.sqrt (1 - w)‖ ^ 2 < ε ^ 2 := by
        rw [← norm_pow, Complex.sq_sqrt, norm_sub_rev]; exact hw
      nlinarith [norm_nonneg (Complex.sqrt (1 - w))]
    · have hslit : 1 - z ∈ Complex.slitPlane := by
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        rw [Complex.mem_slitPlane_iff]; left
        simp only [Complex.sub_re, Complex.one_re, sub_pos]
        by_contra hle; push Not at hle
        have hre : z.re = 1 := le_antisymm ((Complex.re_le_norm z).trans hz) hle
        have hnsq : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
          have := sq_le_sq' (by linarith [norm_nonneg z]) hz
          rw [Complex.sq_norm, Complex.normSq_apply] at this; linarith
        have him : z.im = 0 := by nlinarith [sq_nonneg z.im]
        exact hz1 (Complex.ext hre him)
      exact ((Complex.hasDerivAt_sqrt hslit).continuousAt.comp
        (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
  have hSu : S u = Complex.sqrt (1 - u) := by
    let seq : ℕ → ℂ := fun n ↦ Complex.ofReal ((n : ℝ) / ((n : ℝ) + 1)) * u
    have hseq_lt (n : ℕ) : ‖seq n‖ < 1 := by
      dsimp only [seq]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hlt : (n : ℝ) / ((n : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hu) hlt
    have hseq_lim : Tendsto seq atTop (𝓝[Metric.closedBall 0 1] u) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]; exact (hseq_lt n).le⟩
      have hr : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 + ((n : ℝ))⁻¹)⁻¹) atTop (𝓝 (1 + 0)⁻¹) :=
          (tendsto_const_nhds.add
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).inv₀ (by norm_num)
        rw [add_zero, inv_one] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        field_simp [hn0]
      have hmul := (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).mul
        (tendsto_const_nhds (x := u))
      simpa [seq, Function.comp_def] using hmul
    have h1 := (hS_cont u (by simpa using hu)).tendsto.comp hseq_lim
    have h2 := (hsqrt_cont u (by simpa using hu)).tendsto.comp hseq_lim
    have h1' : Tendsto (fun n ↦ Complex.sqrt (1 - seq n)) atTop (𝓝 (S u)) :=
      h1.congr fun n ↦ hS_open (by rw [Metric.mem_ball, dist_zero_right]; exact hseq_lt n)
    exact tendsto_nhds_unique h1' h2
  simpa [S, hSu] using (hsum_all u hu).hasSum

/-- Stirling asymptotic $m^{3/2} (-b_m) \to \frac{1}{2\sqrt{\pi}}$ for the Maclaurin coefficients
of $\sqrt{1 - u}$. -/
theorem tendsto_rpow_mul_neg_sqrtOneSubCoeff :
    Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (3 / 2 : ℝ) * (-sqrtOneSubCoeff m)) atTop
      (𝓝 (1 / (2 * Real.sqrt Real.pi))) := by
  have hratio : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / (2 * (m : ℝ) + 1)) atTop (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun m : ℕ ↦ (1 + (m : ℝ)⁻¹) / (2 + (m : ℝ)⁻¹)) atTop
        (𝓝 ((1 + 0) / (2 + 0))) :=
      (tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).div
        (tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
        (by norm_num)
    rw [add_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    push_cast; field_simp [hmR]
  have hcb_shift : Tendsto (fun m : ℕ ↦ centralBinomDivFourPow (m + 1) * Real.sqrt (m + 1)) atTop
      (𝓝 (1 / Real.sqrt Real.pi)) := by
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      tendsto_centralBinomDivFourPow_mul_sqrt.comp (tendsto_add_atTop_nat 1)
  have hprod := hratio.mul hcb_shift
  rw [show (1 / 2 : ℝ) * (1 / Real.sqrt Real.pi) = 1 / (2 * Real.sqrt Real.pi) by ring] at hprod
  rw [← tendsto_add_atTop_iff_nat 1]
  refine hprod.congr fun m ↦ ?_
  rw [neg_sqrtOneSubCoeff_succ_eq m]
  have hm1 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hrpow : ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) = ((m + 1 : ℕ) : ℝ) * Real.sqrt (m + 1) := by
    rw [show (3 / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) by norm_num, Real.rpow_add' hm1 (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow]
    push_cast; rfl
  rw [hrpow]
  ring

end SqrtBinomial

/-! ### 2. Square-root singularity transfer via twice-iterated Fourier integration by parts -/

section SingularityTransfer

private lemma norm_one_sub_exp_mul_I_ge {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    (2 / Real.pi) * |θ| ≤ ‖(1 : ℂ) - Complex.exp (θ * Complex.I)‖ := by
  have hnorm : ‖(1 : ℂ) - Complex.exp (θ * Complex.I)‖ = 2 * |Real.sin (θ / 2)| := by
    have hexp : (1 : ℂ) - Complex.exp (θ * Complex.I) =
        Complex.exp ((θ / 2 : ℝ) * Complex.I) *
          (Complex.exp ((-(θ / 2) : ℝ) * Complex.I) - Complex.exp ((θ / 2 : ℝ) * Complex.I)) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      · push_cast; rw [show (θ / 2 : ℂ) * Complex.I + -(θ / 2) * Complex.I = 0 by ring,
          Complex.exp_zero]
      · congr 1; push_cast; ring
    rw [hexp, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hsin : Complex.exp ((-(θ / 2) : ℝ) * Complex.I) - Complex.exp ((θ / 2 : ℝ) * Complex.I) =
        -2 * Complex.I * Complex.sin ((θ / 2 : ℝ) : ℂ) := by
      rw [Complex.sin]
      have hI2 : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
      push_cast
      field_simp [hI2]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hsin, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
      ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  have hhalf : |θ| / 2 ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
    ⟨by positivity, by linarith⟩
  have hsin_le := Real.mul_le_sin hhalf.1 hhalf.2
  have habs_sin : Real.sin (|θ| / 2) = |Real.sin (θ / 2)| := by
    rcases le_or_gt 0 θ with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [abs_of_nonneg h]))]
    · rw [abs_of_neg h, neg_div, Real.sin_neg, abs_of_nonpos (by
        have hpos : 0 ≤ Real.sin (-θ / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_neg h])
        rw [neg_div, Real.sin_neg] at hpos; linarith)]
  rw [← habs_sin]
  linarith

private lemma hasDerivAt_exp_const_mul_ofReal (c : ℂ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) (c * Complex.exp (c * (θ : ℂ))) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c θ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c
  simpa [mul_comm] using h1.cexp

private lemma integral_exp_sub_mul_I (n m : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (((n : ℂ) - (m : ℂ)) * (θ : ℂ) * Complex.I) =
      if n = m then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp only [sub_self, zero_mul, Complex.exp_zero, intervalIntegral.integral_const]
    rw [Complex.real_smul]
    push_cast; ring
  · set c : ℂ := ((n : ℂ) - (m : ℂ)) * Complex.I
    have hnmC : (n : ℂ) ≠ (m : ℂ) := by exact_mod_cast h
    have hc : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hnmC) Complex.I_ne_zero
    have hderiv (θ : ℝ) :
        HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp (c * (θ : ℂ))) θ := by
      have hd := (hasDerivAt_exp_const_mul_ofReal c θ).div_const c
      rwa [mul_div_cancel_left₀ _ hc] at hd
    have hfun : (fun θ : ℝ ↦ Complex.exp (((n : ℂ) - (m : ℂ)) * (θ : ℂ) * Complex.I)) =
        fun θ : ℝ ↦ Complex.exp (c * (θ : ℂ)) := by
      ext θ; congr 1; dsimp only [c]; ring
    rw [hfun, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hderiv θ)
      ((continuous_const.mul Complex.continuous_ofReal).cexp.intervalIntegrable _ _)]
    have heq : Complex.exp (c * (Real.pi : ℂ)) = Complex.exp (c * ((-Real.pi : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨(n : ℤ) - (m : ℤ), ?_⟩
      dsimp only [c]; push_cast; ring
    rw [heq, sub_self]

private lemma fourier_coeff_eq_of_summable {d : ℕ → ℝ} (hd : Summable fun m ↦ ‖d m‖) (m : ℕ) :
    (d m : ℂ) = (2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (-Real.pi)..Real.pi,
        (∑' n : ℕ, (d n : ℂ) * Complex.exp (θ * Complex.I) ^ n) *
          Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I) := by
  have hsum_term (θ : ℝ) :
      (∑' n : ℕ, (d n : ℂ) * Complex.exp (θ * Complex.I) ^ n) *
        Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I) =
      ∑' n : ℕ, (d n : ℂ) * Complex.exp (((n : ℂ) - (m : ℂ)) * (θ : ℂ) * Complex.I) := by
    rw [← tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    rw [mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 2; ring
  simp_rw [hsum_term]
  have hint_sum :
      ∫ θ in (-Real.pi)..Real.pi,
          ∑' n : ℕ, (d n : ℂ) * Complex.exp (((n : ℂ) - (m : ℂ)) * (θ : ℂ) * Complex.I) =
        ∑' n : ℕ, ∫ θ in (-Real.pi)..Real.pi,
          (d n : ℂ) * Complex.exp (((n : ℂ) - (m : ℂ)) * (θ : ℂ) * Complex.I) := by
    have hbd (n : ℕ) (θ : ℝ) :
        ‖(d n : ℂ) * Complex.exp (((n : ℂ) - (m : ℂ)) * (θ : ℂ) * Complex.I)‖ ≤ ‖d n‖ := by
      rw [norm_mul, Complex.norm_real]
      have h1 : ‖Complex.exp (((n : ℂ) - (m : ℂ)) * (θ : ℂ) * Complex.I)‖ = 1 := by
        have : ((n : ℂ) - (m : ℂ)) * (θ : ℂ) * Complex.I =
            ((((n : ℝ) - (m : ℝ)) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [h1, mul_one]
    have hI : HasSum (fun n : ℕ ↦ ∫ θ in (-Real.pi)..Real.pi,
        (d n : ℂ) * Complex.exp (((n : ℂ) - (m : ℂ)) * (θ : ℂ) * Complex.I))
        (∫ θ in (-Real.pi)..Real.pi,
          ∑' n : ℕ, (d n : ℂ) * Complex.exp (((n : ℂ) - (m : ℂ)) * (θ : ℂ) * Complex.I)) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (bound := fun n _ ↦ ‖d n‖) ?_ ?_ ?_ ?_ ?_
      · intro n
        exact (continuous_const.mul ((continuous_const.mul Complex.continuous_ofReal |>.mul
          continuous_const).cexp)).aestronglyMeasurable
      · intro n; exact ae_of_all _ fun θ _ ↦ hbd n θ
      · exact ae_of_all _ fun _ _ ↦ hd
      · exact intervalIntegrable_const
      · exact ae_of_all _ fun θ _ ↦ (Summable.of_norm_bounded hd fun n ↦ hbd n θ).hasSum
    exact hI.tsum_eq.symm
  rw [hint_sum]
  simp_rw [intervalIntegral.integral_const_mul, integral_exp_sub_mul_I, mul_ite, mul_zero]
  rw [tsum_eq_single m (fun n hn ↦ by simp [hn]), ite_eq_left rfl]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  field_simp [h2pi]

private lemma norm_fourier_le_of_c2_off_zero {g g' g'' : ℝ → ℂ}
    (hg_cont : ContinuousOn g (Set.Icc (-Real.pi) Real.pi))
    (hg'_cont_off : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, θ ≠ 0 →
      HasDerivAt g (g' θ) θ ∧ HasDerivAt g' (g'' θ) θ ∧ ContinuousAt g'' θ)
    (hg_per : g Real.pi = g (-Real.pi))
    (hg'_per : g' Real.pi = g' (-Real.pi))
    (hg'_lim : ∃ L : ℂ, Tendsto g' (𝓝[≠] 0) (𝓝 L))
    (hg''_bd : ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε < Real.pi →
      (∫ θ in (-Real.pi)..(-ε), ‖g'' θ‖) + (∫ θ in ε..Real.pi, ‖g'' θ‖) ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ, 0 < m →
      ‖∫ θ in (-Real.pi)..Real.pi, g θ * Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I)‖ ≤
        M / (m : ℝ) ^ 2 := by
  obtain ⟨L, hL⟩ := hg'_lim
  obtain ⟨C, hC_pos, hC⟩ := hg''_bd
  refine ⟨C, hC_pos.le, fun m hm ↦ ?_⟩
  set cm : ℂ := -(m : ℂ) * Complex.I
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have him_ne : cm ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hm_ne) Complex.I_ne_zero
  let e : ℝ → ℂ := fun θ ↦ Complex.exp (cm * (θ : ℂ))
  let E : ℝ → ℂ := fun θ ↦ e θ / cm
  have he_eq (θ : ℝ) : Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I) = e θ := by
    dsimp only [e, cm]; congr 1; ring
  simp_rw [he_eq]
  have hE_deriv (θ : ℝ) : HasDerivAt E (e θ) θ := by
    have hd := (hasDerivAt_exp_const_mul_ofReal cm θ).div_const cm
    rwa [mul_div_cancel_left₀ _ him_ne] at hd
  have he_per : e Real.pi = e (-Real.pi) := by
    dsimp [e, cm]
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-(m : ℤ), ?_⟩
    push_cast; ring
  have hE_per : E Real.pi = E (-Real.pi) := by simp [E, he_per]
  -- Integration by parts twice on `[a, b] ⊆ [-π, π] \ {0}`
  have hibp2 : ∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ Set.Icc (-Real.pi) Real.pi →
      (0 : ℝ) ∉ Set.Icc a b →
      ∫ θ in a..b, g θ * e θ =
        (g b * E b - g a * E a) -
        (g' b * E b - g' a * E a) / cm +
        (∫ θ in a..b, g'' θ * e θ) / cm ^ 2 := by
    intro a b hab hsub h0
    have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
    have h1 : ∫ θ in a..b, g θ * e θ =
        (g b * E b - g a * E a) - ∫ θ in a..b, g' θ * E θ := by
      refine intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun θ hθ ↦ (hg'_cont_off θ (hsub (huIcc ▸ hθ)) (fun hz ↦ h0 (hz ▸ (huIcc ▸ hθ)))).1)
        (fun θ _ ↦ hE_deriv θ) ?_ ?_
      · exact (ContinuousOn.intervalIntegrable fun θ hθ ↦
          (hg'_cont_off θ (hsub (huIcc ▸ hθ))
            (fun hz ↦ h0 (hz ▸ (huIcc ▸ hθ)))).2.1.continuousAt.continuousWithinAt)
      · exact ((continuous_const.mul Complex.continuous_ofReal).cexp).intervalIntegrable a b
    have h2 : ∫ θ in a..b, g' θ * e θ =
        (g' b * E b - g' a * E a) - ∫ θ in a..b, g'' θ * E θ := by
      refine intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun θ hθ ↦ (hg'_cont_off θ (hsub (huIcc ▸ hθ)) (fun hz ↦ h0 (hz ▸ (huIcc ▸ hθ)))).2.1)
        (fun θ _ ↦ hE_deriv θ) ?_ ?_
      · exact (ContinuousOn.intervalIntegrable fun θ hθ ↦
          (hg'_cont_off θ (hsub (huIcc ▸ hθ))
            (fun hz ↦ h0 (hz ▸ (huIcc ▸ hθ)))).2.2.continuousWithinAt)
      · exact ((continuous_const.mul Complex.continuous_ofReal).cexp).intervalIntegrable a b
    have hE_pull1 : ∫ θ in a..b, g' θ * E θ = (∫ θ in a..b, g' θ * e θ) / cm := by
      simp_rw [E, ← mul_div_assoc, intervalIntegral.integral_div]
    have hE_pull2 : ∫ θ in a..b, g'' θ * E θ = (∫ θ in a..b, g'' θ * e θ) / cm := by
      simp_rw [E, ← mul_div_assoc, intervalIntegral.integral_div]
    rw [h1, hE_pull1, h2, hE_pull2]
    field_simp [him_ne]
    ring
  let F_lhs : ℝ → ℂ := fun ε ↦
    (∫ θ in (-Real.pi)..(-ε), g θ * e θ) + (∫ θ in ε..Real.pi, g θ * e θ)
  let B_term : ℝ → ℂ := fun ε ↦
    (g (-ε) * E (-ε) - g ε * E ε) - (g' (-ε) * E (-ε) - g' ε * E ε) / cm
  have hnorm_le (ε : ℝ) (hε0 : 0 < ε) (hεpi : ε < Real.pi) :
      ‖F_lhs ε‖ ≤ ‖B_term ε‖ + C / (m : ℝ) ^ 2 := by
    have hL1 := hibp2 (-Real.pi) (-ε) (by linarith)
      (fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩) (fun h ↦ by linarith [h.2])
    have hR1 := hibp2 ε Real.pi (by linarith)
      (fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩) (fun h ↦ by linarith [h.1])
    have hsum_eq : F_lhs ε = B_term ε +
        ((∫ θ in (-Real.pi)..(-ε), g'' θ * e θ) + (∫ θ in ε..Real.pi, g'' θ * e θ)) /
          cm ^ 2 := by
      dsimp only [F_lhs, B_term]
      rw [hL1, hR1, hg_per, hg'_per, hE_per]
      ring
    rw [hsum_eq]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_div, norm_pow, show ‖cm‖ = (m : ℝ) by
      dsimp only [cm]; rw [norm_mul, norm_neg, Complex.norm_natCast, Complex.norm_I, mul_one]]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    refine (norm_add_le _ _).trans ((add_le_add ?_ ?_).trans (hC ε hε0 hεpi))
    · refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans_eq ?_
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [norm_mul]
      have h1 : ‖e θ‖ = 1 := by
        dsimp [e, cm]
        rw [show -(m : ℂ) * Complex.I * (θ : ℂ) = ((-(m : ℝ) * θ : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [h1, mul_one]
    · refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans_eq ?_
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [norm_mul]
      have h1 : ‖e θ‖ = 1 := by
        dsimp [e, cm]
        rw [show -(m : ℂ) * Complex.I * (θ : ℂ) = ((-(m : ℝ) * θ : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [h1, mul_one]
  -- Take `ε → 0⁺`
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hF_lim : Tendsto (fun ε ↦ ‖F_lhs ε‖) (𝓝[>] 0)
      (𝓝 ‖∫ θ in (-Real.pi)..Real.pi, g θ * e θ‖) := by
    have hge_cont : ContinuousOn (fun θ ↦ g θ * e θ) (Set.Icc (-Real.pi) Real.pi) :=
      hg_cont.mul ((continuous_const.mul Complex.continuous_ofReal).cexp.continuousOn)
    have hge_intOn : IntegrableOn (fun θ ↦ g θ * e θ) (Set.uIcc (-Real.pi) Real.pi) volume := by
      rw [Set.uIcc_of_le hpi_le]
      exact hge_cont.integrableOn_Icc
    have hge_int : IntervalIntegrable (fun θ ↦ g θ * e θ) volume (-Real.pi) Real.pi :=
      hge_cont.intervalIntegrable_of_Icc hpi_le
    have h1 : Tendsto (fun ε ↦ ∫ θ in (-Real.pi)..(-ε), g θ * e θ) (𝓝[>] 0)
        (𝓝 (∫ θ in (-Real.pi)..0, g θ * e θ)) := by
      have hprim : ContinuousOn (fun x ↦ ∫ θ in (-Real.pi)..x, g θ * e θ)
          (Set.Icc (-Real.pi) Real.pi) := by
        have h := intervalIntegral.continuousOn_primitive_interval hge_intOn
        rwa [Set.uIcc_of_le hpi_le] at h
      have h0 : ContinuousWithinAt (fun x ↦ ∫ θ in (-Real.pi)..x, g θ * e θ)
          (Set.Icc (-Real.pi) Real.pi) 0 := hprim 0 ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
      have hmap : Tendsto (fun ε : ℝ ↦ -ε) (𝓝[>] 0) (𝓝[Set.Icc (-Real.pi) Real.pi] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left
            nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
          exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
      exact h0.tendsto.comp hmap
    have h2 : Tendsto (fun ε ↦ ∫ θ in ε..Real.pi, g θ * e θ) (𝓝[>] 0)
        (𝓝 (∫ θ in (0 : ℝ)..Real.pi, g θ * e θ)) := by
      have hprim : ContinuousOn (fun x ↦ ∫ θ in x..Real.pi, g θ * e θ)
          (Set.Icc (-Real.pi) Real.pi) := by
        have hsym := intervalIntegral.continuousOn_primitive_interval
          (by rwa [Set.uIcc_comm] : IntegrableOn (fun θ ↦ g θ * e θ)
            (Set.uIcc Real.pi (-Real.pi)) volume)
        rw [Set.uIcc_of_ge hpi_le] at hsym
        refine hsym.neg.congr fun x _ ↦ ?_
        rw [intervalIntegral.integral_symm]; rfl
      have h0 : ContinuousWithinAt (fun x ↦ ∫ θ in x..Real.pi, g θ * e θ)
          (Set.Icc (-Real.pi) Real.pi) 0 := hprim 0 ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
      have hmap : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝[Set.Icc (-Real.pi) Real.pi] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
        exact ⟨by linarith [hε.1, Real.pi_pos], hε.2.le⟩
      exact h0.tendsto.comp hmap
    have hadd := (h1.add h2).norm
    have hsplit : (∫ θ in (-Real.pi)..0, g θ * e θ) + (∫ θ in (0 : ℝ)..Real.pi, g θ * e θ) =
        ∫ θ in (-Real.pi)..Real.pi, g θ * e θ :=
      intervalIntegral.integral_add_adjacent_intervals
        (hge_int.mono_set (Set.uIcc_subset_uIcc_left (by
          rw [Set.uIcc_of_le hpi_le]
          exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩)))
        (hge_int.mono_set (Set.uIcc_subset_uIcc_right (by
          rw [Set.uIcc_of_le hpi_le]
          exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩)))
    rwa [hsplit] at hadd
  have hB_lim : Tendsto (fun ε ↦ ‖B_term ε‖ + C / (m : ℝ) ^ 2) (𝓝[>] 0)
      (𝓝 (0 + C / (m : ℝ) ^ 2)) := by
    have hE_cont : Continuous E :=
      ((continuous_const.mul Complex.continuous_ofReal).cexp).div_const _
    have hg0_pos : Tendsto (fun ε ↦ g ε) (𝓝[>] 0) (𝓝 (g 0)) := by
      have h0 : ContinuousWithinAt g (Set.Icc (-Real.pi) Real.pi) 0 :=
        hg_cont 0 ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
      refine h0.tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds, ?_⟩)
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
      exact ⟨by linarith [hε.1, Real.pi_pos], hε.2.le⟩
    have hg0_neg : Tendsto (fun ε ↦ g (-ε)) (𝓝[>] 0) (𝓝 (g 0)) := by
      have h0 : ContinuousWithinAt g (Set.Icc (-Real.pi) Real.pi) 0 :=
        hg_cont 0 ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
      refine h0.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
      · simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
        exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
    have hE0_pos : Tendsto (fun ε ↦ E ε) (𝓝[>] 0) (𝓝 (E 0)) :=
      hE_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hE0_neg : Tendsto (fun ε ↦ E (-ε)) (𝓝[>] 0) (𝓝 (E 0)) := by
      simpa [Function.comp_def] using
        ((hE_cont.comp continuous_neg).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds
    have hg'0_pos : Tendsto (fun ε ↦ g' ε) (𝓝[>] 0) (𝓝 L) :=
      hL.mono_left (nhdsWithin_mono 0 fun x hx ↦ ne_of_gt hx)
    have hg'0_neg : Tendsto (fun ε ↦ g' (-ε)) (𝓝[>] 0) (𝓝 L) := by
      refine hL.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
      · simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact neg_ne_zero.mpr (ne_of_gt hε)
    have hB0 : Tendsto B_term (𝓝[>] 0) (𝓝 0) := by
      have h1 := ((hg0_neg.mul hE0_neg).sub (hg0_pos.mul hE0_pos)).sub
        (((hg'0_neg.mul hE0_neg).sub (hg'0_pos.mul hE0_pos)).div_const cm)
      simpa [B_term] using h1
    have hB0_norm : Tendsto (fun ε ↦ ‖B_term ε‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using hB0.norm
    exact hB0_norm.add tendsto_const_nhds
  rw [zero_add] at hB_lim
  exact le_of_tendsto_of_tendsto hF_lim hB_lim
    (Filter.mem_of_superset (Ioo_mem_nhdsGT Real.pi_pos) fun ε hε ↦ hnorm_le ε hε.1 hε.2)

/-- **Square-root singularity transfer theorem**: if a real $\ell^1$ power series
$f(u) = \sum_{m=0}^\infty c_m u^m$ extends holomorphically across every unit-circle point $u \ne 1$
and satisfies $f(u) = H(\sqrt{1 - u})$ on $\{|u| \le 1\}$ near $u = 1$ for a function $H$ analytic
at $0$ with $H(0) = f(1)$ and $H'(0) = -\alpha$, then
$m^{3/2} c_m \to \alpha / (2\sqrt{\pi})$ as $m \to \infty$. -/
theorem tendsto_rpow_mul_coeff_of_sqrt_singularity
    {c : ℕ → ℝ} (hc_sum : Summable fun m ↦ ‖c m‖) {α : ℝ}
    (haway : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, θ ≠ 0 →
      ∃ F : ℂ → ℂ, (∀ᶠ u in 𝓝 (Complex.exp (θ * Complex.I)), DifferentiableAt ℂ F u) ∧
        ∀ᶠ u in 𝓝 (Complex.exp (θ * Complex.I)), ‖u‖ ≤ 1 →
          F u = ∑' m : ℕ, (c m : ℂ) * u ^ m)
    (hnear : ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧
      H 0 = ∑' m : ℕ, (c m : ℂ) ∧ deriv H 0 = -(α : ℂ) ∧
      ∀ᶠ u in 𝓝 (1 : ℂ), ‖u‖ ≤ 1 →
        ∑' m : ℕ, (c m : ℂ) * u ^ m = H (Complex.sqrt (1 - u))) :
    Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (3 / 2 : ℝ) * c m) atTop
      (𝓝 (α / (2 * Real.sqrt Real.pi))) := by
  obtain ⟨H, hH_ana, hH0, hH', hH_eq⟩ := hnear
  let s1 : ℝ := ∑' m : ℕ, c m
  have hs1C : (s1 : ℂ) = ∑' m : ℕ, (c m : ℂ) := by
    simpa [s1] using Complex.ofRealCLM.map_tsum (Summable.of_norm hc_sum)
  let d : ℕ → ℝ := fun m ↦
    if m = 0 then c 0 - s1 + α else c m + α * sqrtOneSubCoeff m
  have hd_sum : Summable fun m ↦ ‖d m‖ := by
    rw [← summable_nat_add_iff 1]
    have hsum1 : Summable fun m : ℕ ↦ ‖c (m + 1)‖ := (summable_nat_add_iff 1).mpr hc_sum
    have hsum2 : Summable fun m : ℕ ↦ ‖α * sqrtOneSubCoeff (m + 1)‖ := by
      simp_rw [norm_mul]
      exact ((summable_nat_add_iff 1).mpr summable_norm_sqrtOneSubCoeff).mul_left ‖α‖
    refine (hsum1.add hsum2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    simp only [d, Nat.succ_ne_zero, ↓reduceIte]
    exact norm_add_le _ _
  let f : ℂ → ℂ := fun u ↦ ∑' m : ℕ, (c m : ℂ) * u ^ m
  let R : ℂ → ℂ := fun u ↦ f u - ((s1 : ℂ) - (α : ℂ) * Complex.sqrt (1 - u))
  have hR_series : ∀ u : ℂ, ‖u‖ ≤ 1 → R u = ∑' m : ℕ, (d m : ℂ) * u ^ m := by
    intro u hu
    have hcf : Summable fun m : ℕ ↦ (c m : ℂ) * u ^ m :=
      Summable.of_norm_bounded hc_sum fun m ↦ by
        rw [norm_mul, Complex.norm_real, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu)
    have hbf : Summable fun m : ℕ ↦ (α : ℂ) * ((sqrtOneSubCoeff m : ℂ) * u ^ m) :=
      ((hasSum_sqrtOneSubCoeff_mul_pow hu).summable).mul_left (α : ℂ)
    have hsqrt_eq : (α : ℂ) * Complex.sqrt (1 - u) =
        ∑' m : ℕ, (α : ℂ) * ((sqrtOneSubCoeff m : ℂ) * u ^ m) := by
      rw [tsum_mul_left, (hasSum_sqrtOneSubCoeff_mul_pow hu).tsum_eq]
    have hdf : Summable fun m : ℕ ↦ (d m : ℂ) * u ^ m :=
      Summable.of_norm_bounded hd_sum fun m ↦ by
        rw [norm_mul, Complex.norm_real, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu)
    rw [hdf.tsum_eq_zero_add]
    have hcf_split := hcf.tsum_eq_zero_add
    have hbf_split := hbf.tsum_eq_zero_add
    dsimp only [R, f]
    rw [hsqrt_eq, hcf_split, hbf_split]
    have htail_eq :
        (∑' m : ℕ, (d (m + 1) : ℂ) * u ^ (m + 1)) =
          (∑' m : ℕ, (c (m + 1) : ℂ) * u ^ (m + 1)) +
            ∑' m : ℕ, (α : ℂ) * ((sqrtOneSubCoeff (m + 1) : ℂ) * u ^ (m + 1)) := by
      rw [← ((summable_nat_add_iff 1).mpr hcf).tsum_add ((summable_nat_add_iff 1).mpr hbf)]
      refine tsum_congr fun m ↦ ?_
      simp only [d, Nat.succ_ne_zero, ↓reduceIte, Complex.ofReal_add, Complex.ofReal_mul]
      ring
    rw [htail_eq]
    simp only [d, ↓reduceIte, pow_zero, mul_one, sqrtOneSubCoeff_zero, Complex.ofReal_one,
      Complex.ofReal_add, Complex.ofReal_sub]
    ring
  let H₁ : ℂ → ℂ := dslope H 0
  let H₂ : ℂ → ℂ := dslope H₁ 0
  have hH₁_ana : AnalyticAt ℂ H₁ 0 := by
    obtain ⟨p, hp⟩ := hH_ana
    exact (hp.dslope_fslope).analyticAt
  have hH₂_ana : AnalyticAt ℂ H₂ 0 := by
    obtain ⟨p, hp⟩ := hH₁_ana
    exact (hp.dslope_fslope).analyticAt
  have hH_decomp (w : ℂ) : H w = (s1 : ℂ) - (α : ℂ) * w + w ^ 2 * H₂ w := by
    have h1 : H w = H 0 + w * H₁ w := by
      have := sub_smul_dslope H 0 w
      simp only [sub_zero, smul_eq_mul] at this
      linear_combination this.symm
    have h2 : H₁ w = H₁ 0 + w * H₂ w := by
      have := sub_smul_dslope H₁ 0 w
      simp only [sub_zero, smul_eq_mul] at this
      linear_combination this.symm
    have hH₁0 : H₁ 0 = -(α : ℂ) := by
      simp [H₁, dslope_same, hH']
    rw [h1, h2, hH0, ← hs1C, hH₁0]
    ring
  let g : ℝ → ℂ := fun θ ↦ R (Complex.exp (θ * Complex.I))
  let g' : ℝ → ℂ := deriv g
  let g'' : ℝ → ℂ := deriv g'
  have hg_per : g Real.pi = g (-Real.pi) := by
    simp only [g]
    congr 1
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨1, ?_⟩; push_cast; ring
  have hg_cont : ContinuousOn g (Set.Icc (-Real.pi) Real.pi) := by
    have hR_cont : ContinuousOn R (Metric.closedBall 0 1) := by
      have hser : ContinuousOn (fun u ↦ ∑' m : ℕ, (d m : ℂ) * u ^ m) (Metric.closedBall 0 1) := by
        refine continuousOn_tsum (u := fun m ↦ ‖d m‖)
          (fun m ↦ (continuous_const.mul (continuous_pow m)).continuousOn) hd_sum fun m u hu ↦ ?_
        rw [Metric.mem_closedBall, dist_zero_right] at hu
        rw [norm_mul, Complex.norm_real, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu)
      exact hser.congr fun u hu ↦ hR_series u (by simpa using hu)
    refine hR_cont.comp ((Complex.continuous_ofReal.mul continuous_const).cexp).continuousOn
      fun θ _ ↦ ?_
    simp [Metric.mem_closedBall, Complex.norm_exp_ofReal_mul_I]
  have hslit_off : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, θ ≠ 0 →
      (1 : ℂ) - Complex.exp (θ * Complex.I) ∈ Complex.slitPlane := by
    intro θ hθ hne
    rw [Complex.mem_slitPlane_iff]
    left
    have hre : ((1 : ℂ) - Complex.exp (θ * Complex.I)).re = 1 - Real.cos θ := by
      rw [Complex.sub_re, Complex.one_re, Complex.exp_mul_I, Complex.add_re,
        ← Complex.ofReal_cos, Complex.ofReal_re, ← Complex.ofReal_sin,
        Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
    rw [hre, sub_pos]
    have hcos_lt : Real.cos θ < 1 := by
      refine lt_of_le_of_ne (Real.cos_le_one θ) fun heq ↦ ?_
      have hsin0 : Real.sin (θ / 2) = 0 := by
        have := Real.cos_sq_add_sin_sq (θ / 2)
        have h2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
          have hc := Real.cos_two_mul (θ / 2)
          rw [show 2 * (θ / 2) = θ by ring] at hc
          nlinarith
        nlinarith
      have hpos_sin : ∀ x : ℝ, 0 < x → x ≤ Real.pi / 2 → 0 < Real.sin x := fun x hx1 hx2 ↦
        lt_of_lt_of_le (by positivity) (Real.mul_le_sin hx1.le hx2)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hpos_sin (-θ / 2) (by linarith) (by linarith [hθ.1])
        rw [neg_div, Real.sin_neg] at this; linarith
      · have := hpos_sin (θ / 2) (by linarith) (by linarith [hθ.2])
        linarith
    exact hcos_lt
  have hg_c2_off : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, θ ≠ 0 →
      HasDerivAt g (g' θ) θ ∧ HasDerivAt g' (g'' θ) θ ∧ ContinuousAt g'' θ := by
    intro θ hθ hne
    obtain ⟨F, hF_diff, hF_eq⟩ := haway θ hθ hne
    let u₀ := Complex.exp (θ * Complex.I)
    let ψ : ℂ → ℂ := fun u ↦ F u - ((s1 : ℂ) - (α : ℂ) * Complex.sqrt (1 - u))
    have hψ_diff : ∀ᶠ u in 𝓝 u₀, DifferentiableAt ℂ ψ u := by
      have hslit_nhds : ∀ᶠ u in 𝓝 u₀, 1 - u ∈ Complex.slitPlane :=
        (Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)).mem_nhds
          (hslit_off θ hθ hne)
      filter_upwards [hF_diff, hslit_nhds] with u huF huslit
      refine huF.sub ((differentiableAt_const _).sub ?_)
      exact (differentiableAt_const _).mul
        ((Complex.hasDerivAt_sqrt huslit).differentiableAt.comp u
          ((differentiableAt_const _).sub differentiableAt_id))
    have hψ_ana : AnalyticAt ℂ ψ u₀ :=
      Complex.analyticAt_iff_eventually_differentiableAt.mpr hψ_diff
    have hψ_contDiff : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ ψ (Complex.exp (t * Complex.I))) θ := by
      have h1 : ContDiffAt ℂ ⊤ ψ u₀ := hψ_ana.contDiffAt
      have h2 : ContDiffAt ℝ ⊤ ψ u₀ := h1.restrict_scalars ℝ
      have h3 : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ Complex.exp (t * Complex.I)) θ :=
        ((Complex.contDiff_exp : ContDiff ℂ ⊤ Complex.exp).restrict_scalars ℝ).contDiffAt.comp θ
          ((Complex.ofRealCLM.contDiff.contDiffAt).mul contDiffAt_const)
      exact h2.comp θ h3
    have hg_ev_eq : g =ᶠ[𝓝 θ] fun t : ℝ ↦ ψ (Complex.exp (t * Complex.I)) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ Complex.exp (t * Complex.I)) θ :=
        ((Complex.continuous_ofReal.mul continuous_const).cexp).continuousAt
      filter_upwards [hcont.preimage_mem_nhds hF_eq] with t ht
      dsimp only [g, R, ψ, f]
      rw [ht (by simp [Complex.norm_exp_ofReal_mul_I])]
    have hg_cd : ContDiffAt ℝ ⊤ g θ := hψ_contDiff.congr_of_eventuallyEq hg_ev_eq
    have hg'_cd : ContDiffAt ℝ ⊤ g' θ := hg_cd.derivWithin (m := ⊤) (by simp)
    have hg''_cd : ContDiffAt ℝ ⊤ g'' θ := hg'_cd.derivWithin (m := ⊤) (by simp)
    exact ⟨(hg_cd.differentiableAt (by simp)).hasDerivAt,
      (hg'_cd.differentiableAt (by simp)).hasDerivAt,
      hg''_cd.continuousAt⟩
  have hg'_per : g' Real.pi = g' (-Real.pi) := by
    have hshift : ∀ t : ℝ, g (t + 2 * Real.pi) = g t := by
      intro t; simp only [g]; congr 1
      rw [Complex.exp_eq_exp_iff_exists_int]; refine ⟨1, ?_⟩; push_cast; ring
    have h1 : HasDerivAt g (g' (-Real.pi)) (-Real.pi) :=
      (hg_c2_off (-Real.pi) ⟨le_rfl, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])).1
    have h2 : HasDerivAt (fun t : ℝ ↦ g (t + 2 * Real.pi)) (g' Real.pi) (-Real.pi) := by
      have hpi : HasDerivAt g (g' Real.pi) ((-Real.pi) + 2 * Real.pi) := by
        rw [show (-Real.pi) + 2 * Real.pi = Real.pi by ring]
        exact (hg_c2_off Real.pi ⟨by linarith [Real.pi_pos], le_rfl⟩ Real.pi_pos.ne').1
      have hcomp := hpi.scomp (-Real.pi) ((hasDerivAt_id' (-Real.pi)).add_const (2 * Real.pi))
      rw [one_smul] at hcomp
      exact hcomp
    have heq : (fun t : ℝ ↦ g (t + 2 * Real.pi)) = g := funext hshift
    rw [heq] at h2
    exact h2.unique h1
  obtain ⟨r₂, hr₂_pos, hH₂_ball⟩ : ∃ r₂ > 0, AnalyticOnNhd ℂ H₂ (Metric.ball 0 r₂) := by
    obtain ⟨r₂, hr₂, hsub⟩ := Metric.mem_nhds_iff.mp hH₂_ana.eventually_analyticAt
    exact ⟨r₂, hr₂, fun w hw ↦ hsub hw⟩
  have hH₂_deriv_bd : ∃ M₁ M₂ M₃ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ 0 ≤ M₃ ∧
      ∀ w ∈ Metric.closedBall (0 : ℂ) (r₂ / 2),
        ‖H₂ w‖ ≤ M₁ ∧ ‖deriv H₂ w‖ ≤ M₂ ∧ ‖deriv (deriv H₂) w‖ ≤ M₃ := by
    have hcb : IsCompact (Metric.closedBall (0 : ℂ) (r₂ / 2)) := isCompact_closedBall _ _
    have hsub : Metric.closedBall (0 : ℂ) (r₂ / 2) ⊆ Metric.ball (0 : ℂ) r₂ :=
      Metric.closedBall_subset_ball (by linarith)
    have hc0 : ContinuousOn H₂ (Metric.closedBall 0 (r₂ / 2)) :=
      hH₂_ball.continuousOn.mono hsub
    have hc1 : ContinuousOn (deriv H₂) (Metric.closedBall 0 (r₂ / 2)) :=
      (hH₂_ball.deriv).continuousOn.mono hsub
    have hc2 : ContinuousOn (deriv (deriv H₂)) (Metric.closedBall 0 (r₂ / 2)) :=
      ((hH₂_ball.deriv).deriv).continuousOn.mono hsub
    obtain ⟨M₁, hM₁⟩ := hcb.exists_bound_of_continuousOn hc0
    obtain ⟨M₂, hM₂⟩ := hcb.exists_bound_of_continuousOn hc1
    obtain ⟨M₃, hM₃⟩ := hcb.exists_bound_of_continuousOn hc2
    exact ⟨max M₁ 0, max M₂ 0, max M₃ 0, le_max_right _ _, le_max_right _ _, le_max_right _ _,
      fun w hw ↦ ⟨(hM₁ w hw).trans (le_max_left _ _), (hM₂ w hw).trans (le_max_left _ _),
        (hM₃ w hw).trans (le_max_left _ _)⟩⟩
  obtain ⟨M₁, M₂, M₃, hM₁_nn, hM₂_nn, hM₃_nn, hH₂_bd⟩ := hH₂_deriv_bd
  obtain ⟨δ, hδ_pos, hδ_pi, hδ_H, hδ_w⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < Real.pi ∧
      (∀ θ : ℝ, |θ| < δ → R (Complex.exp (θ * Complex.I)) =
        (1 - Complex.exp (θ * Complex.I)) * H₂ (Complex.sqrt (1 - Complex.exp (θ * Complex.I)))) ∧
      (∀ θ : ℝ, |θ| < δ → ‖Complex.sqrt (1 - Complex.exp (θ * Complex.I))‖ < r₂ / 2) := by
    have hcont_exp : ContinuousAt (fun θ : ℝ ↦ Complex.exp (θ * Complex.I)) 0 :=
      ((Complex.continuous_ofReal.mul continuous_const).cexp).continuousAt
    have h1 : ∀ᶠ θ : ℝ in 𝓝 0, R (Complex.exp (θ * Complex.I)) =
        (1 - Complex.exp (θ * Complex.I)) *
          H₂ (Complex.sqrt (1 - Complex.exp (θ * Complex.I))) := by
      have hmem : {u : ℂ | ‖u‖ ≤ 1 →
          ∑' m : ℕ, (c m : ℂ) * u ^ m = H (Complex.sqrt (1 - u))} ∈
            𝓝 (Complex.exp ((0 : ℝ) * Complex.I)) := by
        simpa using Filter.eventually_iff.mp hH_eq
      filter_upwards [hcont_exp.preimage_mem_nhds hmem] with θ hθ
      have hfeq := hθ (by simp [Complex.norm_exp_ofReal_mul_I])
      dsimp only [R, f]
      rw [hfeq, hH_decomp, Complex.sq_sqrt]
      ring
    have h2 : ∀ᶠ θ : ℝ in 𝓝 0, ‖Complex.sqrt (1 - Complex.exp (θ * Complex.I))‖ < r₂ / 2 := by
      have hcont_w :
          ContinuousAt (fun θ : ℝ ↦ ‖Complex.sqrt (1 - Complex.exp (θ * Complex.I))‖) 0 := by
        have hnorm_sq : ∀ θ : ℝ, ‖Complex.sqrt (1 - Complex.exp (θ * Complex.I))‖ =
            Real.sqrt ‖1 - Complex.exp (θ * Complex.I)‖ := fun θ ↦ by
          have := congrArg norm (Complex.sq_sqrt (1 - Complex.exp (θ * Complex.I)))
          rw [norm_pow] at this
          exact (Real.sqrt_eq_iff_eq_sq (norm_nonneg _) (norm_nonneg _)).mpr this.symm |>.symm
        simp_rw [hnorm_sq]
        exact (Real.continuous_sqrt.comp ((continuous_const.sub
          ((Complex.continuous_ofReal.mul continuous_const).cexp)).norm)).continuousAt
      exact hcont_w.eventually (gt_mem_nhds (by
        simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_self, Complex.sqrt_zero,
          norm_zero, Nat.ofNat_pos, div_pos_iff_of_pos_right]
        positivity))
    obtain ⟨δ', hδ'_pos, hδ'_sub⟩ := Metric.mem_nhds_iff.mp (h1.and h2)
    refine ⟨min δ' (Real.pi / 2), lt_min hδ'_pos (by positivity),
      lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos]), ?_, ?_⟩
    · intro θ hθ
      exact (hδ'_sub (by simpa [Real.dist_eq] using lt_of_lt_of_le hθ (min_le_left _ _))).1
    · intro θ hθ
      exact (hδ'_sub (by simpa [Real.dist_eq] using lt_of_lt_of_le hθ (min_le_left _ _))).2
  have hg'_near : ∀ θ : ℝ, 0 < |θ| → |θ| < δ →
      let u := Complex.exp (θ * Complex.I)
      let w := Complex.sqrt (1 - u)
      g' θ = Complex.I * u * (-H₂ w - (1 / 2 : ℂ) * w * deriv H₂ w) ∧
      g'' θ = -u * (-H₂ w - (1 / 2 : ℂ) * w * deriv H₂ w) -
        u ^ 2 * ((3 * deriv H₂ w + w * deriv (deriv H₂) w) / (4 * w)) := by
    intro θ hθ0 hθδ
    let u := Complex.exp (θ * Complex.I)
    let w := Complex.sqrt (1 - u)
    have hθ_ne : θ ≠ 0 := abs_pos.mp hθ0
    have hθ_Icc : θ ∈ Set.Icc (-Real.pi) Real.pi := by
      have := abs_le.mp (hθδ.le.trans hδ_pi.le); exact ⟨this.1, this.2⟩
    have hslit : 1 - u ∈ Complex.slitPlane := hslit_off θ hθ_Icc hθ_ne
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hsq := Complex.sq_sqrt (1 - u)
      rw [show Complex.sqrt (1 - u) = 0 from hw0, zero_pow two_ne_zero] at hsq
      exact Complex.slitPlane_ne_zero hslit hsq.symm
    have hw_ball : w ∈ Metric.ball (0 : ℂ) r₂ := by
      rw [Metric.mem_ball, dist_zero_right]; linarith [hδ_w θ hθδ]
    have hsqrt_deriv : ∀ t : ℝ, 0 < |t| → |t| < δ →
        HasDerivAt (fun s : ℝ ↦ Complex.sqrt (1 - Complex.exp (s * Complex.I)))
          (-Complex.I * Complex.exp (t * Complex.I) /
            (2 * Complex.sqrt (1 - Complex.exp (t * Complex.I)))) t := by
      intro t ht0 htδ
      have ht_Icc : t ∈ Set.Icc (-Real.pi) Real.pi := by
        have := abs_le.mp (htδ.le.trans hδ_pi.le); exact ⟨this.1, this.2⟩
      have hslit_t : 1 - Complex.exp (t * Complex.I) ∈ Complex.slitPlane :=
        hslit_off t ht_Icc (abs_pos.mp ht0)
      have hwt_ne : Complex.sqrt (1 - Complex.exp (t * Complex.I)) ≠ 0 := by
        intro h0
        have hsq := Complex.sq_sqrt (1 - Complex.exp (t * Complex.I))
        rw [h0, zero_pow two_ne_zero] at hsq
        exact Complex.slitPlane_ne_zero hslit_t hsq.symm
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 : ℂ) - Complex.exp (s * Complex.I))
          (-(Complex.I * Complex.exp (t * Complex.I))) t := by
        have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (s * Complex.I))
            (Complex.I * Complex.exp (t * Complex.I)) t := by
          simpa [mul_comm] using hasDerivAt_exp_const_mul_ofReal Complex.I t
        exact hexp.const_sub 1
      refine ((Complex.hasDerivAt_sqrt hslit_t).comp t h1).congr_deriv ?_
      have hcpow : (1 - Complex.exp (t * Complex.I)) ^ (-(2⁻¹ : ℂ)) =
          (Complex.sqrt (1 - Complex.exp (t * Complex.I)))⁻¹ := by
        rw [Complex.sqrt, Complex.cpow_neg]
      rw [show (-1 / 2 : ℂ) = -(2⁻¹ : ℂ) by ring, hcpow]
      field_simp [hwt_ne]
    have hg'_at : ∀ t : ℝ, 0 < |t| → |t| < δ →
        g' t = Complex.I * Complex.exp (t * Complex.I) *
          (-H₂ (Complex.sqrt (1 - Complex.exp (t * Complex.I))) -
            (1 / 2 : ℂ) * Complex.sqrt (1 - Complex.exp (t * Complex.I)) *
              deriv H₂ (Complex.sqrt (1 - Complex.exp (t * Complex.I)))) := by
      intro t ht0 htδ
      have hwt_ball : Complex.sqrt (1 - Complex.exp (t * Complex.I)) ∈ Metric.ball (0 : ℂ) r₂ := by
        rw [Metric.mem_ball, dist_zero_right]; linarith [hδ_w t htδ]
      have hwt_ne : Complex.sqrt (1 - Complex.exp (t * Complex.I)) ≠ 0 := by
        have ht_Icc : t ∈ Set.Icc (-Real.pi) Real.pi := by
          have := abs_le.mp (htδ.le.trans hδ_pi.le); exact ⟨this.1, this.2⟩
        intro h0
        have hsq := Complex.sq_sqrt (1 - Complex.exp (t * Complex.I))
        rw [h0, zero_pow two_ne_zero] at hsq
        exact Complex.slitPlane_ne_zero (hslit_off t ht_Icc (abs_pos.mp ht0)) hsq.symm
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 : ℂ) - Complex.exp (s * Complex.I))
          (-(Complex.I * Complex.exp (t * Complex.I))) t := by
        have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (s * Complex.I))
            (Complex.I * Complex.exp (t * Complex.I)) t := by
          simpa [mul_comm] using hasDerivAt_exp_const_mul_ofReal Complex.I t
        exact hexp.const_sub 1
      have h2 : HasDerivAt (fun s : ℝ ↦ H₂ (Complex.sqrt (1 - Complex.exp (s * Complex.I))))
          (deriv H₂ (Complex.sqrt (1 - Complex.exp (t * Complex.I))) *
            (-Complex.I * Complex.exp (t * Complex.I) /
              (2 * Complex.sqrt (1 - Complex.exp (t * Complex.I))))) t :=
        ((hH₂_ball _ hwt_ball).differentiableAt.hasDerivAt).comp t (hsqrt_deriv t ht0 htδ)
      have hprod := h1.mul h2
      have hev : g =ᶠ[𝓝 t] fun s : ℝ ↦
          (1 - Complex.exp (s * Complex.I)) *
            H₂ (Complex.sqrt (1 - Complex.exp (s * Complex.I))) := by
        have hopen : IsOpen {s : ℝ | |s| < δ} := isOpen_lt continuous_abs continuous_const
        filter_upwards [hopen.mem_nhds htδ] with s hs
        exact hδ_H s hs
      have hdg : HasDerivAt g _ t := hprod.congr_of_eventuallyEq hev
      rw [show g' t = deriv g t from rfl, hdg.deriv]
      set wt := Complex.sqrt (1 - Complex.exp (t * Complex.I))
      have hsq_eq : (1 - Complex.exp (t * Complex.I)) = wt ^ 2 := (Complex.sq_sqrt _).symm
      have hden : 2 * wt ≠ 0 := mul_ne_zero two_ne_zero hwt_ne
      apply mul_left_cancel₀ hden
      have hcancel : (1 - Complex.exp (t * Complex.I)) *
          (deriv H₂ wt * (-Complex.I * Complex.exp (t * Complex.I) / (2 * wt))) * (2 * wt) =
          wt ^ 2 * deriv H₂ wt * (-Complex.I * Complex.exp (t * Complex.I)) := by
        calc (1 - Complex.exp (t * Complex.I)) *
              (deriv H₂ wt * (-Complex.I * Complex.exp (t * Complex.I) / (2 * wt))) * (2 * wt)
            = (1 - Complex.exp (t * Complex.I)) * deriv H₂ wt *
                (-Complex.I * Complex.exp (t * Complex.I) / (2 * wt) * (2 * wt)) := by ring
          _ = wt ^ 2 * deriv H₂ wt * (-Complex.I * Complex.exp (t * Complex.I)) := by
                rw [div_mul_cancel₀ _ hden, hsq_eq]
      linear_combination hcancel
    refine ⟨hg'_at θ hθ0 hθδ, ?_⟩
    have hev' : g' =ᶠ[𝓝 θ] fun t : ℝ ↦
        Complex.I * Complex.exp (t * Complex.I) *
          (-H₂ (Complex.sqrt (1 - Complex.exp (t * Complex.I))) -
            (1 / 2 : ℂ) * Complex.sqrt (1 - Complex.exp (t * Complex.I)) *
              deriv H₂ (Complex.sqrt (1 - Complex.exp (t * Complex.I)))) := by
      have hopen : IsOpen {t : ℝ | 0 < |t| ∧ |t| < δ} :=
        (isOpen_lt continuous_const continuous_abs).inter
          (isOpen_lt continuous_abs continuous_const)
      filter_upwards [hopen.mem_nhds ⟨hθ0, hθδ⟩] with t ht
      exact hg'_at t ht.1 ht.2
    have hdu : HasDerivAt (fun t : ℝ ↦ Complex.I * Complex.exp (t * Complex.I)) (-u) θ := by
      have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (t * Complex.I)) (Complex.I * u) θ := by
        simpa [u, mul_comm] using hasDerivAt_exp_const_mul_ofReal Complex.I θ
      convert hexp.const_mul Complex.I using 1
      rw [← mul_assoc, Complex.I_mul_I]; ring
    have hdw := hsqrt_deriv θ hθ0 hθδ
    have hdH₂ : HasDerivAt (fun t : ℝ ↦ H₂ (Complex.sqrt (1 - Complex.exp (t * Complex.I))))
        (deriv H₂ w * (-Complex.I * u / (2 * w))) θ :=
      ((hH₂_ball w hw_ball).differentiableAt.hasDerivAt).comp θ hdw
    have hdH₂' : HasDerivAt (fun t : ℝ ↦ deriv H₂ (Complex.sqrt (1 - Complex.exp (t * Complex.I))))
        (deriv (deriv H₂) w * (-Complex.I * u / (2 * w))) θ := by
      have h1 : HasDerivAt (deriv H₂) (deriv (deriv H₂) w) w :=
        ((hH₂_ball.deriv) w hw_ball).differentiableAt.hasDerivAt
      exact h1.comp θ hdw
    have hdb : HasDerivAt (fun t : ℝ ↦
        -H₂ (Complex.sqrt (1 - Complex.exp (t * Complex.I))) -
          (1 / 2 : ℂ) * Complex.sqrt (1 - Complex.exp (t * Complex.I)) *
            deriv H₂ (Complex.sqrt (1 - Complex.exp (t * Complex.I))))
        (-(deriv H₂ w * (-Complex.I * u / (2 * w))) -
          ((1 / 2 : ℂ) * (-Complex.I * u / (2 * w)) * deriv H₂ w +
            (1 / 2 : ℂ) * w * (deriv (deriv H₂) w * (-Complex.I * u / (2 * w))))) θ := by
      refine hdH₂.neg.sub ?_
      have hmul := (hdw.const_mul (1 / 2 : ℂ)).mul hdH₂'
      convert hmul using 1
    have hd_all := (hdu.mul hdb).congr_of_eventuallyEq hev'
    rw [show g'' θ = deriv g' θ from rfl, hd_all.deriv]
    dsimp only [u, w] at hw_ne ⊢
    field_simp [hw_ne]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hg'_lim : ∃ L : ℂ, Tendsto g' (𝓝[≠] 0) (𝓝 L) := by
    refine ⟨-Complex.I * H₂ 0, ?_⟩
    have hcont_expr : ContinuousAt (fun θ : ℝ ↦
        Complex.I * Complex.exp (θ * Complex.I) *
          (-H₂ (Complex.sqrt (1 - Complex.exp (θ * Complex.I))) -
            (1 / 2 : ℂ) * Complex.sqrt (1 - Complex.exp (θ * Complex.I)) *
              deriv H₂ (Complex.sqrt (1 - Complex.exp (θ * Complex.I))))) 0 := by
      have hsqrt_cont :
          ContinuousAt (fun θ : ℝ ↦ Complex.sqrt (1 - Complex.exp (θ * Complex.I))) 0 := by
        rw [Metric.continuousAt_iff]
        intro ε hε
        have h1 : ContinuousAt (fun θ : ℝ ↦ ‖1 - Complex.exp (θ * Complex.I)‖) 0 :=
          ((continuous_const.sub
            ((Complex.continuous_ofReal.mul continuous_const).cexp)).norm).continuousAt
        have h1' : Tendsto (fun θ : ℝ ↦ ‖1 - Complex.exp (θ * Complex.I)‖) (𝓝 0) (𝓝 0) := by
          simpa using h1.tendsto
        obtain ⟨r, hr, hsub⟩ :=
          Metric.mem_nhds_iff.mp (h1'.eventually (gt_mem_nhds (sq_pos_of_pos hε)))
        refine ⟨r, hr, fun θ hθ ↦ ?_⟩
        simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_self, Complex.sqrt_zero,
          dist_zero_right]
        have hsq : ‖Complex.sqrt (1 - Complex.exp (θ * Complex.I))‖ ^ 2 < ε ^ 2 := by
          rw [← norm_pow, Complex.sq_sqrt]; exact hsub hθ
        nlinarith [norm_nonneg (Complex.sqrt (1 - Complex.exp (θ * Complex.I)))]
      have h0_ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r₂ := Metric.mem_ball_self hr₂_pos
      have hev0 : Complex.sqrt (1 - Complex.exp ((0 : ℝ) * Complex.I)) = 0 := by simp
      have hH2c : ContinuousAt H₂ (Complex.sqrt (1 - Complex.exp ((0 : ℝ) * Complex.I))) := by
        rw [hev0]; exact (hH₂_ball 0 h0_ball).continuousAt
      have hH2'c :
          ContinuousAt (deriv H₂) (Complex.sqrt (1 - Complex.exp ((0 : ℝ) * Complex.I))) := by
        rw [hev0]; exact ((hH₂_ball.deriv) 0 h0_ball).continuousAt
      refine (continuousAt_const.mul
        ((Complex.continuous_ofReal.mul continuous_const).cexp).continuousAt).mul ?_
      have hcomp1 : ContinuousAt (fun θ : ℝ ↦ H₂ (Complex.sqrt (1 - Complex.exp (θ * Complex.I))))
          0 := ContinuousAt.comp (g := H₂)
            (f := fun θ : ℝ ↦ Complex.sqrt (1 - Complex.exp (θ * Complex.I))) hH2c hsqrt_cont
      have hcomp2 : ContinuousAt
          (fun θ : ℝ ↦ deriv H₂ (Complex.sqrt (1 - Complex.exp (θ * Complex.I)))) 0 :=
        ContinuousAt.comp (g := deriv H₂)
          (f := fun θ : ℝ ↦ Complex.sqrt (1 - Complex.exp (θ * Complex.I))) hH2'c hsqrt_cont
      exact hcomp1.neg.sub ((continuousAt_const.mul hsqrt_cont).mul hcomp2)
    have hlim0 : Tendsto (fun θ : ℝ ↦
        Complex.I * Complex.exp (θ * Complex.I) *
          (-H₂ (Complex.sqrt (1 - Complex.exp (θ * Complex.I))) -
            (1 / 2 : ℂ) * Complex.sqrt (1 - Complex.exp (θ * Complex.I)) *
              deriv H₂ (Complex.sqrt (1 - Complex.exp (θ * Complex.I)))))
        (𝓝 0) (𝓝 (-Complex.I * H₂ 0)) := by
      convert hcont_expr.tendsto using 2
      simp
    refine (hlim0.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ_pos)] with θ hne hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hball
    exact (hg'_near θ (abs_pos.mpr hne) hball).1.symm
  have hg''_bd : ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε < Real.pi →
      (∫ θ in (-Real.pi)..(-ε), ‖g'' θ‖) + (∫ θ in ε..Real.pi, ‖g'' θ‖) ≤ C := by
    let δ₀ : ℝ := δ / 2
    have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
    have hδ₀_lt : δ₀ < δ := by dsimp only [δ₀]; linarith
    have hδ₀_pi : δ₀ < Real.pi := by linarith
    have hcomp_neg : ContinuousOn g'' (Set.Icc (-Real.pi) (-δ₀)) := fun θ hθ ↦
      (hg_c2_off θ ⟨hθ.1, by linarith [hθ.2]⟩ (by linarith [hθ.2])).2.2.continuousWithinAt
    have hcomp_pos : ContinuousOn g'' (Set.Icc δ₀ Real.pi) := fun θ hθ ↦
      (hg_c2_off θ ⟨by linarith [hθ.1], hθ.2⟩ (by linarith [hθ.1])).2.2.continuousWithinAt
    obtain ⟨K₁, hK₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcomp_neg
    obtain ⟨K₂, hK₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcomp_pos
    let K_out : ℝ := max (max K₁ K₂) 0
    have hK_out_nn : 0 ≤ K_out := le_max_right _ _
    let A₁ : ℝ := M₁ + (1 / 2) * (r₂ / 2) * M₂
    let A₂ : ℝ := (3 * M₂ + (r₂ / 2) * M₃) / (4 * Real.sqrt (2 / Real.pi))
    have hA₁_nn : 0 ≤ A₁ := by positivity
    have hA₂_nn : 0 ≤ A₂ := by positivity
    have hg''_near_le : ∀ θ : ℝ, 0 < |θ| → |θ| ≤ δ₀ →
        ‖g'' θ‖ ≤ A₁ + A₂ * |θ| ^ (-(1 / 2 : ℝ)) := by
      intro θ hθ0 hθδ₀
      have hθδ : |θ| < δ := lt_of_le_of_lt hθδ₀ hδ₀_lt
      have hθpi : |θ| ≤ Real.pi := hθδ₀.trans hδ₀_pi.le
      have hform := (hg'_near θ hθ0 hθδ).2
      set u := Complex.exp (θ * Complex.I)
      set w := Complex.sqrt (1 - u)
      have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
      have hw_mem : w ∈ Metric.closedBall (0 : ℂ) (r₂ / 2) := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact (hδ_w θ hθδ).le
      obtain ⟨hb1, hb2, hb3⟩ := hH₂_bd w hw_mem
      have hw_norm_le : ‖w‖ ≤ r₂ / 2 := (hδ_w θ hθδ).le
      have hw_norm_ge : Real.sqrt (2 / Real.pi) * Real.sqrt |θ| ≤ ‖w‖ := by
        have hsq : (Real.sqrt (2 / Real.pi) * Real.sqrt |θ|) ^ 2 ≤ ‖w‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (abs_nonneg _), ← norm_pow,
            Complex.sq_sqrt]
          exact norm_one_sub_exp_mul_I_ge hθpi
        nlinarith [norm_nonneg w, Real.sqrt_nonneg (2 / Real.pi), Real.sqrt_nonneg |θ|]
      have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hw_norm_ge
      rw [hform]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_neg, hu_norm, one_mul]
        refine (norm_sub_le _ _).trans (add_le_add (by simpa using hb1) ?_)
        rw [norm_mul, norm_mul, norm_div, norm_one, Complex.norm_ofNat]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hw_norm_le (by positivity)) hb2
          (norm_nonneg _) (by positivity)
      · rw [norm_mul, norm_pow, hu_norm, one_pow, one_mul, norm_div, norm_mul, Complex.norm_ofNat]
        have hnum : ‖3 * deriv H₂ w + w * deriv (deriv H₂) w‖ ≤ 3 * M₂ + (r₂ / 2) * M₃ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, Complex.norm_ofNat]; linarith
          · rw [norm_mul]; exact mul_le_mul hw_norm_le hb3 (norm_nonneg _) (by positivity)
        have hden : 0 < 4 * (Real.sqrt (2 / Real.pi) * Real.sqrt |θ|) := by positivity
        have hstep : ‖3 * deriv H₂ w + w * deriv (deriv H₂) w‖ / (4 * ‖w‖) ≤
            (3 * M₂ + (r₂ / 2) * M₃) / (4 * (Real.sqrt (2 / Real.pi) * Real.sqrt |θ|)) :=
          calc ‖3 * deriv H₂ w + w * deriv (deriv H₂) w‖ / (4 * ‖w‖)
              ≤ (3 * M₂ + (r₂ / 2) * M₃) / (4 * ‖w‖) :=
                div_le_div_of_nonneg_right hnum (by positivity)
            _ ≤ (3 * M₂ + (r₂ / 2) * M₃) / (4 * (Real.sqrt (2 / Real.pi) * Real.sqrt |θ|)) :=
                div_le_div_of_nonneg_left (by positivity) hden (by linarith [hw_norm_ge])
        refine hstep.trans_eq ?_
        rw [Real.rpow_neg (abs_nonneg _), ← Real.sqrt_eq_rpow]
        dsimp only [A₂]; ring
    have hint_rpow : ∀ ε : ℝ, 0 < ε → ε ≤ δ₀ →
        ∫ t in ε..δ₀, (A₁ + A₂ * t ^ (-(1 / 2 : ℝ))) ≤
          A₁ * δ₀ + 2 * A₂ * Real.sqrt δ₀ := by
      intro ε hε0 hεδ₀
      have hi1 : IntervalIntegrable (fun _ : ℝ ↦ A₁) volume ε δ₀ := intervalIntegrable_const
      have hi2 : IntervalIntegrable (fun t : ℝ ↦ A₂ * t ^ (-(1 / 2 : ℝ))) volume ε δ₀ :=
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul A₂
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
      have h1 : (δ₀ - ε) * A₁ ≤ A₁ * δ₀ := by nlinarith
      have h2 : A₂ * ((δ₀ ^ (-(1 / 2 : ℝ) + 1) - ε ^ (-(1 / 2 : ℝ) + 1)) /
          (-(1 / 2 : ℝ) + 1)) ≤ 2 * A₂ * Real.sqrt δ₀ := by
        rw [show -(1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow]
        have hε_nn : 0 ≤ ε ^ (1 / 2 : ℝ) := Real.rpow_nonneg hε0.le _
        have hdiv : (Real.sqrt δ₀ - ε ^ (1 / 2 : ℝ)) / (1 / 2 : ℝ) ≤ 2 * Real.sqrt δ₀ := by
          linarith
        nlinarith
      linarith
    let C : ℝ := 2 * (A₁ * δ₀ + 2 * A₂ * Real.sqrt δ₀) + 2 * K_out * Real.pi + 1
    refine ⟨C, by positivity, fun ε hε0 hεpi ↦ ?_⟩
    have hpos_part : ∫ θ in ε..Real.pi, ‖g'' θ‖ ≤
        (A₁ * δ₀ + 2 * A₂ * Real.sqrt δ₀) + K_out * Real.pi := by
      have hcont_g'' : ContinuousOn (fun θ ↦ ‖g'' θ‖) (Set.Icc ε Real.pi) :=
        fun θ hθ ↦ ((hg_c2_off θ ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
          (by linarith [hθ.1])).2.2.norm).continuousWithinAt
      by_cases hεδ : ε ≤ δ₀
      · have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
          (hcont_g''.mono (Set.Icc_subset_Icc_right hδ₀_pi.le) |>.intervalIntegrable_of_Icc hεδ)
          (hcont_g''.mono (Set.Icc_subset_Icc_left hεδ) |>.intervalIntegrable_of_Icc hδ₀_pi.le)
        rw [← hsplit]
        refine add_le_add ?_ ?_
        · refine (intervalIntegral.integral_mono_on hεδ
            (hcont_g''.mono (Set.Icc_subset_Icc_right hδ₀_pi.le) |>.intervalIntegrable_of_Icc hεδ)
            (intervalIntegrable_const.add
              ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul A₂))
            fun θ hθ ↦ ?_).trans (hint_rpow ε hε0 hεδ)
          have hθp : 0 < θ := lt_of_lt_of_le hε0 hθ.1
          simpa [abs_of_pos hθp] using hg''_near_le θ (by rw [abs_of_pos hθp]; exact hθp)
            (by rw [abs_of_pos hθp]; exact hθ.2)
        · refine (intervalIntegral.integral_mono_on hδ₀_pi.le
            (hcont_g''.mono (Set.Icc_subset_Icc_left hεδ) |>.intervalIntegrable_of_Icc hδ₀_pi.le)
            (intervalIntegrable_const (c := K_out)) fun θ hθ ↦ (hK₂ θ hθ).trans
              ((le_max_right K₁ K₂).trans (le_max_left _ 0))).trans ?_
          rw [intervalIntegral.integral_const, smul_eq_mul]
          nlinarith
      · push Not at hεδ
        have h1 : ∫ θ in ε..Real.pi, ‖g'' θ‖ ≤ K_out * Real.pi := by
          refine (intervalIntegral.integral_mono_on hεpi.le
            (hcont_g''.intervalIntegrable_of_Icc hεpi.le) (intervalIntegrable_const (c := K_out))
            fun θ hθ ↦ (hK₂ θ ⟨by linarith [hθ.1], hθ.2⟩).trans
              ((le_max_right K₁ K₂).trans (le_max_left _ 0))).trans ?_
          rw [intervalIntegral.integral_const, smul_eq_mul]
          nlinarith
        have : 0 ≤ A₁ * δ₀ + 2 * A₂ * Real.sqrt δ₀ := by positivity
        linarith
    have hneg_part : ∫ θ in (-Real.pi)..(-ε), ‖g'' θ‖ ≤
        (A₁ * δ₀ + 2 * A₂ * Real.sqrt δ₀) + K_out * Real.pi := by
      have hcont_g'' : ContinuousOn (fun θ ↦ ‖g'' θ‖) (Set.Icc (-Real.pi) (-ε)) :=
        fun θ hθ ↦ ((hg_c2_off θ ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
          (by linarith [hθ.2])).2.2.norm).continuousWithinAt
      by_cases hεδ : ε ≤ δ₀
      · have h1_le : -Real.pi ≤ -δ₀ := by linarith
        have h2_le : -δ₀ ≤ -ε := by linarith
        have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
          (hcont_g''.mono (Set.Icc_subset_Icc_right h2_le) |>.intervalIntegrable_of_Icc h1_le)
          (hcont_g''.mono (Set.Icc_subset_Icc_left h1_le) |>.intervalIntegrable_of_Icc h2_le)
        rw [← hsplit, add_comm]
        refine add_le_add ?_ ?_
        · have hsub_neg : ∫ θ in (-δ₀)..(-ε), ‖g'' θ‖ = ∫ t in ε..δ₀, ‖g'' (-t)‖ := by
            rw [← intervalIntegral.integral_comp_neg]
          rw [hsub_neg]
          refine (intervalIntegral.integral_mono_on hεδ
            (((hcont_g''.mono (Set.Icc_subset_Icc_left h1_le)).comp
              continuous_neg.continuousOn fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
              |>.intervalIntegrable_of_Icc hεδ)
            (intervalIntegrable_const.add
              ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul A₂))
            fun t ht ↦ ?_).trans (hint_rpow ε hε0 hεδ)
          have htp : 0 < t := lt_of_lt_of_le hε0 ht.1
          simpa [abs_neg, abs_of_pos htp] using hg''_near_le (-t)
            (by rw [abs_neg, abs_of_pos htp]; exact htp)
            (by rw [abs_neg, abs_of_pos htp]; exact ht.2)
        · refine (intervalIntegral.integral_mono_on h1_le
            (hcont_g''.mono (Set.Icc_subset_Icc_right h2_le) |>.intervalIntegrable_of_Icc h1_le)
            (intervalIntegrable_const (c := K_out)) fun θ hθ ↦ (hK₁ θ hθ).trans
              ((le_max_left K₁ K₂).trans (le_max_left _ 0))).trans ?_
          rw [intervalIntegral.integral_const, smul_eq_mul]
          nlinarith
      · push Not at hεδ
        have h1 : ∫ θ in (-Real.pi)..(-ε), ‖g'' θ‖ ≤ K_out * Real.pi := by
          refine (intervalIntegral.integral_mono_on (by linarith)
            (hcont_g''.intervalIntegrable_of_Icc (by linarith))
            (intervalIntegrable_const (c := K_out)) fun θ hθ ↦
            (hK₁ θ ⟨hθ.1, by linarith [hθ.2]⟩).trans
              ((le_max_left K₁ K₂).trans (le_max_left _ 0))).trans ?_
          rw [intervalIntegral.integral_const, smul_eq_mul]
          nlinarith
        have : 0 ≤ A₁ * δ₀ + 2 * A₂ * Real.sqrt δ₀ := by positivity
        linarith
    dsimp only [C]
    linarith
  obtain ⟨M, hM_nn, hM⟩ :=
    norm_fourier_le_of_c2_off_zero hg_cont hg_c2_off hg_per hg'_per hg'_lim hg''_bd
  have hd_zero : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (3 / 2 : ℝ) * d m) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun m : ℕ ↦ (M / (2 * Real.pi)) * (Real.sqrt m)⁻¹)
        atTop (𝓝 0) by
      simpa using (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (M / (2 * Real.pi)))
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hfc := fourier_coeff_eq_of_summable hd_sum m
    have hg_eq (θ : ℝ) : (∑' n : ℕ, (d n : ℂ) * Complex.exp (θ * Complex.I) ^ n) = g θ :=
      (hR_series (Complex.exp (θ * Complex.I)) (by simp [Complex.norm_exp_ofReal_mul_I])).symm
    simp_rw [hg_eq] at hfc
    have hdm_le : ‖d m‖ ≤ (M / (2 * Real.pi)) / (m : ℝ) ^ 2 := by
      have := congrArg norm hfc
      rw [Complex.norm_real, norm_mul, norm_inv,
        show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
          rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]] at this
      rw [this]
      calc (2 * Real.pi)⁻¹ * ‖∫ θ in (-Real.pi)..Real.pi,
              g θ * Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I)‖
          ≤ (2 * Real.pi)⁻¹ * (M / (m : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (hM m hm) (by positivity)
        _ = (M / (2 * Real.pi)) / (m : ℝ) ^ 2 := by ring
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hmR.le _)]
    calc (m : ℝ) ^ (3 / 2 : ℝ) * ‖d m‖
        ≤ (m : ℝ) ^ (3 / 2 : ℝ) * ((M / (2 * Real.pi)) / (m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hdm_le (Real.rpow_nonneg hmR.le _)
      _ = (M / (2 * Real.pi)) * (Real.sqrt m)⁻¹ := by
          have hrpow : (m : ℝ) ^ (3 / 2 : ℝ) = (m : ℝ) * Real.sqrt m := by
            rw [show (3 / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) by norm_num,
              Real.rpow_add' hmR.le (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]
          rw [hrpow]
          have hsm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hmR).ne'
          field_simp [hmR.ne', hsm]
          rw [Real.sq_sqrt hmR.le]
  have hmain : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (3 / 2 : ℝ) * (α * (-sqrtOneSubCoeff m))) atTop
      (𝓝 (α / (2 * Real.sqrt Real.pi))) := by
    have h := tendsto_rpow_mul_neg_sqrtOneSubCoeff.const_mul α
    rw [mul_one_div] at h
    refine h.congr fun m ↦ by ring
  have hsum_lim := hd_zero.add hmain
  rw [zero_add] at hsum_lim
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  simp only [d, hm.ne', ↓reduceIte]
  ring

end SingularityTransfer

end PaperLib
