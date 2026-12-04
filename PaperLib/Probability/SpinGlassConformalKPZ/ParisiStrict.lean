module

public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiControl

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Strict Convexity of the Parisi Functional and Minimizer Stability

Proves uniform asymptotic bounds on `deriv (parisiDyadicBackward β ζ n m)`, Gaussian product
measure shift / second-moment / maximal inequalities, Auffinger–Chen strict convexity of
`parisiFunctional β h` for `0 < pSpinCovSeries β 1`, existence and uniqueness (under standard
Lean axioms) of the Parisi minimizer, and weak-$*$ stability of the minimizer under weight
perturbations.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section DyadicAsymptoticBounds

private lemma parisiTerminal_ge_abs (x : ℝ) : |x| ≤ parisiTerminal x := by
  rw [parisiTerminal_def]
  have hle : Real.exp |x| ≤ 2 * Real.cosh x := by
    rw [Real.cosh_eq]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
    · rw [abs_of_nonpos hx]; linarith [Real.exp_pos x]
  have hlog := Real.log_le_log (Real.exp_pos |x|) hle
  rwa [Real.log_exp] at hlog

private lemma parisiStepOp_ge_abs {α v : ℝ} (hα : 0 ≤ α) (hv : 0 ≤ v) {f : ℝ → ℝ}
    (hf : ∀ a b, |f a - f b| ≤ |a - b|) (habs : ∀ y, |y| ≤ f y) (x : ℝ) :
    |x| ≤ parisiStepOp α v f x := by
  have hge := parisiStepOp_ge_shift_expect hα hv hf x 0
  have hint_id : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) := by
    have hm := memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)
    exact hm.integrable le_rfl
  have hz0 : ∫ z : ℝ, z ∂(gaussianReal 0 1) = 0 := integral_id_gaussianReal
  have hint_lin (c : ℝ) : Integrable (fun z : ℝ ↦ c * (x + z * Real.sqrt v))
      (gaussianReal 0 1) :=
    ((integrable_const x).add (hint_id.mul_const (Real.sqrt v))).const_mul c
  have hint_f : Integrable (fun z : ℝ ↦ f (x + z * Real.sqrt v)) (gaussianReal 0 1) := by
    have hc : Continuous f := continuous_iff_continuousAt.mpr fun t ↦
      Metric.continuousAt_iff.mpr fun ε hε ↦
        ⟨ε, hε, fun s hs ↦ (hf s t).trans_lt (by simpa [Real.dist_eq] using hs)⟩
    refine ((integrable_const (|f x|)).add
      ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul (Real.sqrt v))).mono'
      (hc.comp (continuous_const.add (continuous_id.mul continuous_const))).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    have hd := hf (x + z * Real.sqrt v) x
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)] at hd
    change |f (x + z * Real.sqrt v)| ≤ |f x| + Real.sqrt v * |z|
    linarith [abs_sub_abs_le_abs_sub (f (x + z * Real.sqrt v)) (f x)]
  have hpos : x ≤ ∫ z : ℝ, f (x + z * Real.sqrt v) ∂(gaussianReal 0 1) := by
    have hl : ∫ z : ℝ, 1 * (x + z * Real.sqrt v) ∂(gaussianReal 0 1) = x := by
      simp_rw [one_mul]
      rw [integral_add (integrable_const x) (hint_id.mul_const _), integral_const, probReal_univ,
        one_smul, integral_mul_const, hz0, zero_mul, add_zero]
    nth_rw 1 [← hl]
    exact integral_mono (hint_lin 1) hint_f fun z ↦ by
      rw [one_mul]; exact (le_abs_self _).trans (habs _)
  have hneg : -x ≤ ∫ z : ℝ, f (x + z * Real.sqrt v) ∂(gaussianReal 0 1) := by
    have hl : ∫ z : ℝ, (-1) * (x + z * Real.sqrt v) ∂(gaussianReal 0 1) = -x := by
      rw [integral_const_mul, integral_add (integrable_const x) (hint_id.mul_const _),
        integral_const, probReal_univ, one_smul, integral_mul_const, hz0, zero_mul, add_zero]
      ring
    nth_rw 1 [← hl]
    exact integral_mono (hint_lin (-1)) hint_f fun z ↦ by
      rw [neg_one_mul]; exact (neg_le_abs _).trans (habs _)
  have h0 : ∫ z : ℝ, f (x + z * Real.sqrt v) ∂(gaussianReal 0 1) ≤ parisiStepOp α v f x := by
    simpa only [mul_zero, add_zero, sq, zero_mul, sub_zero] using hge
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma parisiDyadicBackward_ge_abs {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n m : ℕ) (x : ℝ) :
    |x| ≤ parisiDyadicBackward β ζ n m x := by
  induction m generalizing x with
  | zero => simp only [parisiDyadicBackward_zero]; exact parisiTerminal_ge_abs x
  | succ m ih =>
    by_cases hlt : m < 2 ^ n
    · rw [parisiDyadicBackward_succ_lt β ζ n m hlt]
      set r : ℕ := 2 ^ n - 1 - m
      have hq0 : 0 ≤ (r : ℝ) / (2 : ℝ) ^ n := by positivity
      have hqle : (r : ℝ) / (2 : ℝ) ^ n ≤ ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
        gcongr; exact_mod_cast Nat.le_succ r
      have hq1 : ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast (by omega : r + 1 ≤ 2 ^ n)
      have hv : 0 ≤ pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n) :=
        sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hβ ⟨hq0, hqle.trans hq1⟩
          ⟨hq0.trans hqle, hq1⟩ hqle)
      exact parisiStepOp_ge_abs (parisiCDF_nonnegGen ζ _) hv
        (parisiDyadicBackward_lipschitz_one β ζ n m) ih x
    · rw [parisiDyadicBackward_succ_of_not_lt β ζ n m hlt]; exact ih x

lemma parisiDyadicBackward_le_terminal_add {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n m : ℕ) (hm : m ≤ 2 ^ n) (x : ℝ) :
    parisiDyadicBackward β ζ n m x ≤ parisiTerminal x + (1 / 2 : ℝ) *
      (pSpinCovDeriv β 1 - pSpinCovDeriv β (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n)) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have hlt : m < 2 ^ n := Nat.lt_of_succ_le hm
    rw [parisiDyadicBackward_succ_lt β ζ n m hlt]
    set r : ℕ := 2 ^ n - 1 - m
    have hr1 : r + 1 = 2 ^ n - m := by omega
    have hr0 : 2 ^ n - (m + 1) = r := by omega
    have hq0 : 0 ≤ (r : ℝ) / (2 : ℝ) ^ n := by positivity
    have hqle : (r : ℝ) / (2 : ℝ) ^ n ≤ ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
      gcongr; exact_mod_cast Nat.le_succ r
    have hq1 : ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast (by omega : r + 1 ≤ 2 ^ n)
    set v : ℝ := pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
      pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n)
    have hv : 0 ≤ v := sub_nonneg.mpr
      (monotoneOn_pSpinCovDeriv hβ ⟨hq0, hqle.trans hq1⟩ ⟨hq0.trans hqle, hq1⟩ hqle)
    have hvV : v ≤ pSpinCovDeriv β 1 := by
      have h0le : 0 ≤ pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n) := by
        simpa using monotoneOn_pSpinCovDeriv hβ ⟨le_rfl, zero_le_one⟩
          ⟨hq0, hqle.trans hq1⟩ hq0
      have h1le := monotoneOn_pSpinCovDeriv hβ ⟨hq0.trans hqle, hq1⟩
        ⟨zero_le_one, le_rfl⟩ hq1
      linarith
    set C : ℝ := (1 / 2 : ℝ) *
      (pSpinCovDeriv β 1 - pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n))
    have hstep1 := parisiStepOp_alpha_mono (parisiCDF_nonnegGen ζ ((r : ℝ) / (2 : ℝ) ^ n))
      (parisiCDF_le_oneGen ζ ((r : ℝ) / (2 : ℝ) ^ n)) le_rfl
      hv hvV (parisiDyadicBackward_lipschitz_one β ζ n m) x
    have hstep2 : parisiStepOp 1 v (parisiDyadicBackward β ζ n m) x ≤
        parisiStepOp 1 v (fun y ↦ parisiTerminal y + C) x := by
      refine parisiStepOp_mono zero_le_one (parisiDyadicBackward_lipschitz_one β ζ n m)
        (fun a b ↦ by simpa [add_sub_add_right_eq_sub] using abs_parisiTerminal_sub_le a b)
        (fun y ↦ ?_) x
      have hy := ih (Nat.le_of_lt hlt) y
      rw [← hr1] at hy
      exact hy
    rw [parisiStepOp_one_terminal_add hv C x] at hstep2
    rw [hr0]
    calc parisiStepOp (parisiCDF ζ ((r : ℝ) / (2 : ℝ) ^ n)) v
          (parisiDyadicBackward β ζ n m) x
        ≤ parisiTerminal x + (C + v / 2) := hstep1.trans hstep2
      _ = _ := by dsimp only [C, v]; ring

lemma parisiDyadicBackward_le_abs_add {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n m : ℕ) (hm : m ≤ 2 ^ n) (x : ℝ) :
    parisiDyadicBackward β ζ n m x ≤
      |x| + Real.log 2 + (1 / 2 : ℝ) * pSpinCovDeriv β 1 := by
  have h1 := parisiDyadicBackward_le_terminal_add hβ ζ n m hm x
  have hT : parisiTerminal x ≤ |x| + Real.log 2 := by
    have hsub := (le_abs_self _).trans (abs_parisiTerminal_sub_le x 0)
    rw [sub_zero] at hsub
    have h0 : parisiTerminal 0 = Real.log 2 := by simp [parisiTerminal_def]
    linarith
  have h0le : 0 ≤ pSpinCovDeriv β (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) := by
    have hq0 : 0 ≤ ((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n := by positivity
    have hq1 : ((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast Nat.sub_le (2 ^ n) m
    simpa using monotoneOn_pSpinCovDeriv hβ ⟨le_rfl, zero_le_one⟩ ⟨hq0, hq1⟩ hq0
  linarith

private lemma deriv_parisiDyadicBackward_mono {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n m : ℕ) (hm : m ≤ 2 ^ n) :
    Monotone (deriv (parisiDyadicBackward β ζ n m)) := by
  have hfb := hasParisiBounds_parisiDyadicBackward hβ ζ n m hm
  have hc2 : ContDiff ℝ 2 (deriv (parisiDyadicBackward β ζ n m)) :=
    ((contDiff_succ_iff_deriv (n := 2)).mp hfb.contDiff).2.2
  exact monotone_of_deriv_nonneg (hc2.differentiable (by decide)) hfb.deriv2_nonneg

lemma deriv_parisiDyadicBackward_ge_one_sub_div {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (ζ : ParisiMeasure) (n m : ℕ) (hm : m ≤ 2 ^ n)
    {x : ℝ} (hx : 0 < x) :
    1 - (Real.log 2 + (1 / 2 : ℝ) * pSpinCovDeriv β 1) / x ≤
      deriv (parisiDyadicBackward β ζ n m) x := by
  set g := parisiDyadicBackward β ζ n m
  have hfb := hasParisiBounds_parisiDyadicBackward hβ ζ n m hm
  have hmono := deriv_parisiDyadicBackward_mono hβ ζ n m hm
  have hdg : ∀ t ∈ Set.uIcc 0 x, HasDerivAt g (deriv g t) t := fun t _ ↦
    (hfb.contDiff.differentiable (by decide) t).hasDerivAt
  have hcont : Continuous (deriv g) :=
    ((contDiff_succ_iff_deriv (n := 2)).mp hfb.contDiff).2.2.continuous
  have hint : IntervalIntegrable (fun t ↦ 1 - deriv g t) volume 0 x :=
    (continuous_const.sub hcont).intervalIntegrable 0 x
  have hle_int : ∫ _ in (0 : ℝ)..x, (1 - deriv g x) ≤ ∫ t in (0 : ℝ)..x, (1 - deriv g t) := by
    refine intervalIntegral.integral_mono_on hx.le intervalIntegrable_const hint fun t ht ↦ ?_
    linarith [hmono ht.2]
  have heval1 : ∫ _ in (0 : ℝ)..x, (1 - deriv g x) = (1 - deriv g x) * x := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  have heval2 : ∫ t in (0 : ℝ)..x, (1 - deriv g t) = x - (g x - g 0) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable 0 x),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hdg (hcont.intervalIntegrable 0 x)]
  have hgx : x ≤ g x := (le_abs_self x).trans (parisiDyadicBackward_ge_abs hβ ζ n m x)
  have hg0 : g 0 ≤ Real.log 2 + (1 / 2 : ℝ) * pSpinCovDeriv β 1 := by
    simpa [abs_zero] using parisiDyadicBackward_le_abs_add hβ ζ n m hm 0
  have hmul : (1 - deriv g x) * x ≤ Real.log 2 + (1 / 2 : ℝ) * pSpinCovDeriv β 1 := by
    linarith
  have hdiv : 1 - deriv g x ≤ (Real.log 2 + (1 / 2 : ℝ) * pSpinCovDeriv β 1) / x :=
    (le_div_iff₀ hx).mpr hmul
  linarith

lemma deriv_parisiDyadicBackward_le_neg_one_add_div {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (ζ : ParisiMeasure) (n m : ℕ) (hm : m ≤ 2 ^ n)
    {x : ℝ} (hx : x < 0) :
    deriv (parisiDyadicBackward β ζ n m) x ≤
      -1 + (Real.log 2 + (1 / 2 : ℝ) * pSpinCovDeriv β 1) / (-x) := by
  set g := parisiDyadicBackward β ζ n m
  have hfb := hasParisiBounds_parisiDyadicBackward hβ ζ n m hm
  have hmono := deriv_parisiDyadicBackward_mono hβ ζ n m hm
  have hdg : ∀ t ∈ Set.uIcc x 0, HasDerivAt g (deriv g t) t := fun t _ ↦
    (hfb.contDiff.differentiable (by decide) t).hasDerivAt
  have hcont : Continuous (deriv g) :=
    ((contDiff_succ_iff_deriv (n := 2)).mp hfb.contDiff).2.2.continuous
  have hint : IntervalIntegrable (fun t ↦ deriv g t + 1) volume x 0 :=
    (hcont.add continuous_const).intervalIntegrable x 0
  have hle_int : ∫ _ in x..(0 : ℝ), (deriv g x + 1) ≤ ∫ t in x..(0 : ℝ), (deriv g t + 1) := by
    refine intervalIntegral.integral_mono_on hx.le intervalIntegrable_const hint fun t ht ↦ ?_
    linarith [hmono ht.1]
  have heval1 : ∫ _ in x..(0 : ℝ), (deriv g x + 1) = (deriv g x + 1) * (-x) := by
    rw [intervalIntegral.integral_const, zero_sub, smul_eq_mul]; ring
  have heval2 : ∫ t in x..(0 : ℝ), (deriv g t + 1) = (g 0 - g x) + (-x) := by
    rw [intervalIntegral.integral_add (hcont.intervalIntegrable x 0) intervalIntegrable_const,
      intervalIntegral.integral_const, zero_sub, smul_eq_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hdg (hcont.intervalIntegrable x 0)]
    ring
  have hgx : -x ≤ g x := (neg_le_abs x).trans (parisiDyadicBackward_ge_abs hβ ζ n m x)
  have hg0 : g 0 ≤ Real.log 2 + (1 / 2 : ℝ) * pSpinCovDeriv β 1 := by
    simpa [abs_zero] using parisiDyadicBackward_le_abs_add hβ ζ n m hm 0
  have hmul : (deriv g x + 1) * (-x) ≤ Real.log 2 + (1 / 2 : ℝ) * pSpinCovDeriv β 1 := by
    linarith
  have hnx : 0 < -x := neg_pos.mpr hx
  have hdiv : deriv g x + 1 ≤ (Real.log 2 + (1 / 2 : ℝ) * pSpinCovDeriv β 1) / (-x) :=
    (le_div_iff₀ hnx).mpr hmul
  linarith

end DyadicAsymptoticBounds

section TerminalStrictConvexity

lemma parisiTerminal_convex_gap_lower {R a b x₀ x₁ : ℝ} (hR : 0 ≤ R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hx₀ : |x₀| ≤ R) (hx₁ : |x₁| ≤ R) :
    (1 / 2 : ℝ) * a * b * (1 / Real.cosh R ^ 2) * (x₀ - x₁) ^ 2 ≤
      a * parisiTerminal x₀ + b * parisiTerminal x₁ - parisiTerminal (a * x₀ + b * x₁) := by
  let c : ℝ := 1 / Real.cosh R ^ 2
  let φ : ℝ → ℝ := fun t ↦ parisiTerminal t - (1 / 2 : ℝ) * c * t ^ 2
  let φ' : ℝ → ℝ := fun t ↦ Real.tanh t - c * t
  let φ'' : ℝ → ℝ := fun t ↦ 1 - Real.tanh t ^ 2 - c
  have hφ_cont : ContinuousOn φ (Set.Icc (-R) R) := by
    refine Continuous.continuousOn ?_
    exact (hasParisiBounds_parisiTerminal.contDiff.continuous).sub
      (continuous_const.mul (continuous_pow 2))
  have hφ_d1 : ∀ t ∈ interior (Set.Icc (-R) R), HasDerivWithinAt φ (φ' t)
      (interior (Set.Icc (-R) R)) t := fun t _ ↦ by
    have hd1 := hasDerivAt_parisiTerminal t
    have hd2 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * c * s ^ 2) (c * t) t := by
      have h := ((hasDerivAt_id t).pow 2).const_mul ((1 / 2 : ℝ) * c)
      exact h.congr_deriv (by simp only [id_eq]; ring)
    exact (hd1.sub hd2).hasDerivWithinAt
  have hφ_d2 : ∀ t ∈ interior (Set.Icc (-R) R), HasDerivWithinAt φ' (φ'' t)
      (interior (Set.Icc (-R) R)) t := fun t _ ↦ by
    have htanh_d : HasDerivAt Real.tanh (1 - Real.tanh t ^ 2) t := by
      have hdiv : HasDerivAt (fun y ↦ Real.sinh y / Real.cosh y) (1 - Real.tanh t ^ 2) t := by
        convert (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t)
          (Real.cosh_pos t).ne' using 1
        rw [Real.tanh_eq_sinh_div_cosh, div_pow, eq_div_iff (pow_ne_zero 2 (Real.cosh_pos t).ne')]
        have hcs : Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t = 1 := by
          simpa [sq] using Real.cosh_sq_sub_sinh_sq t
        rw [sub_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero 2 (Real.cosh_pos t).ne')]
        linarith [Real.cosh_sq_sub_sinh_sq t, hcs]
      exact hdiv.congr_of_eventuallyEq (Eventually.of_forall Real.tanh_eq_sinh_div_cosh)
    have hlin_d : HasDerivAt (fun s ↦ c * s) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    exact (htanh_d.sub hlin_d).hasDerivWithinAt
  have hφ_nn : ∀ t ∈ interior (Set.Icc (-R) R), 0 ≤ φ'' t := fun t ht ↦ by
    have htI := interior_subset ht
    have htab : |t| ≤ R := abs_le.mpr htI
    have hsech : 1 - Real.tanh t ^ 2 = 1 / Real.cosh t ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_pow]
      field_simp [(Real.cosh_pos t).ne']
      linarith [Real.cosh_sq_sub_sinh_sq t]
    have hcosh_le : Real.cosh t ≤ Real.cosh R := by
      rw [← Real.cosh_abs t, Real.cosh_eq, Real.cosh_eq]
      have hexp1 : 0 ≤ Real.exp R - Real.exp |t| := sub_nonneg.mpr (Real.exp_le_exp.mpr htab)
      have hexp2 : 0 ≤ 1 - Real.exp (-(R + |t|)) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg t]))
      have hid : Real.exp R + Real.exp (-R) - (Real.exp |t| + Real.exp (-|t|)) =
          (Real.exp R - Real.exp |t|) * (1 - Real.exp (-(R + |t|))) := by
        rw [mul_sub, mul_one, sub_mul, ← Real.exp_add, ← Real.exp_add]
        have h1 : R + -(R + |t|) = -|t| := by ring
        have h2 : |t| + -(R + |t|) = -R := by ring
        rw [h1, h2]; ring
      have hdiff : 0 ≤ Real.exp R + Real.exp (-R) - (Real.exp |t| + Real.exp (-|t|)) := by
        rw [hid]; exact mul_nonneg hexp1 hexp2
      linarith
    have hsq_le : Real.cosh t ^ 2 ≤ Real.cosh R ^ 2 := by
      nlinarith [Real.cosh_pos t, Real.cosh_pos R]
    have hc_le : c ≤ 1 / Real.cosh t ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos (Real.cosh_pos t)) hsq_le
    dsimp only [φ'']
    linarith
  have hconv : ConvexOn ℝ (Set.Icc (-R) R) φ :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc (-R) R) hφ_cont hφ_d1 hφ_d2 hφ_nn
  have hgap := hconv.2 (abs_le.mp hx₀) (abs_le.mp hx₁) ha hb hab
  simp only [smul_eq_mul, φ] at hgap
  have hquad : a * ((1 / 2 : ℝ) * c * x₀ ^ 2) + b * ((1 / 2 : ℝ) * c * x₁ ^ 2) -
      (1 / 2 : ℝ) * c * (a * x₀ + b * x₁) ^ 2 =
      (1 / 2 : ℝ) * a * b * c * (x₀ - x₁) ^ 2 := by
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]; ring
  dsimp only [c] at hquad
  linarith

end TerminalStrictConvexity

section PathDriftAndGaussianPi

lemma parisiCtrlPathState_add_drift {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n : ℕ) {U : (k : ℕ) → (Fin k → ℝ) → ℝ}
    (hUb : ∀ k z, |U k z| ≤ 1) :
    ∀ (m r : ℕ), r + m ≤ 2 ^ n → ∀ (z : Fin r → ℝ) (x : ℝ) (w : Fin m → ℝ),
      |parisiCtrlPathState β ζ n U m r z x w -
          (x + ∑ i : Fin m, w i * Real.sqrt (pSpinCovDeriv β (((r + i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β (((r + i : ℕ) : ℝ) / (2 : ℝ) ^ n)))| ≤
        pSpinCovDeriv β (((r + m : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n) := by
  intro m
  induction m with
  | zero =>
    intro r _ z x w
    simp [parisiCtrlPathState_zero]
  | succ m ih =>
    intro r hrm z x w
    let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
    let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    let α : ℝ := parisiCDF ζ qR
    let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
    have hq0 : 0 ≤ qR := by positivity
    have hqle : qR ≤ qNext := by dsimp only [qR, qNext]; gcongr; exact_mod_cast Nat.le_succ r
    have hq1 : qNext ≤ 1 := by
      dsimp only [qNext]; rw [div_le_one (by positivity)]; exact_mod_cast (by omega : r + 1 ≤ 2 ^ n)
    have hv0 : 0 ≤ v := sub_nonneg.mpr
      (monotoneOn_pSpinCovDeriv hβ ⟨hq0, hqle.trans hq1⟩ ⟨hq0.trans hqle, hq1⟩ hqle)
    have hα0 : 0 ≤ α := parisiCDF_nonnegGen ζ qR
    have hα1 : α ≤ 1 := parisiCDF_le_oneGen ζ qR
    let x' : ℝ := x + w 0 * Real.sqrt v + α * v * U r z
    have hrec := ih (r + 1) (by omega) (Fin.snoc z (w 0)) x' (Fin.tail w)
    have hUbd : |α * v * U r z| ≤ v := by
      rw [abs_mul, abs_mul, abs_of_nonneg hα0, abs_of_nonneg hv0]
      calc α * v * |U r z| ≤ 1 * v * 1 := by gcongr; exact hUb r z
        _ = v := by ring
    have hsum :
        (∑ i : Fin (m + 1), w i * Real.sqrt (pSpinCovDeriv β (((r + i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          pSpinCovDeriv β (((r + i : ℕ) : ℝ) / (2 : ℝ) ^ n))) =
        w 0 * Real.sqrt v +
          ∑ i : Fin m, Fin.tail w i *
            Real.sqrt (pSpinCovDeriv β (((r + 1 + i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β (((r + 1 + i : ℕ) : ℝ) / (2 : ℝ) ^ n)) := by
      rw [Fin.sum_univ_succ]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hidx2 : r + (i.succ : ℕ) = r + 1 + (i : ℕ) := by
        rw [Fin.val_succ]; omega
      simp only [Fin.tail, hidx2]
    have hcast : (((r + 1 + m : ℕ) : ℝ) / (2 : ℝ) ^ n) =
        (((r + (m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n) := by
      congr 2; omega
    rw [hcast] at hrec
    change |parisiCtrlPathState β ζ n U m (r + 1) (Fin.snoc z (w 0)) x' (Fin.tail w) - _| ≤ _
    rw [hsum]
    have htri := abs_add_le
      (parisiCtrlPathState β ζ n U m (r + 1) (Fin.snoc z (w 0)) x' (Fin.tail w) -
        (x' + ∑ i : Fin m, Fin.tail w i *
          Real.sqrt (pSpinCovDeriv β (((r + 1 + i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β (((r + 1 + i : ℕ) : ℝ) / (2 : ℝ) ^ n))))
      (α * v * U r z)
    have hid : parisiCtrlPathState β ζ n U m (r + 1) (Fin.snoc z (w 0)) x' (Fin.tail w) -
          (x + (w 0 * Real.sqrt v + ∑ i : Fin m, Fin.tail w i *
            Real.sqrt (pSpinCovDeriv β (((r + 1 + i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β (((r + 1 + i : ℕ) : ℝ) / (2 : ℝ) ^ n)))) =
        (parisiCtrlPathState β ζ n U m (r + 1) (Fin.snoc z (w 0)) x' (Fin.tail w) -
          (x' + ∑ i : Fin m, Fin.tail w i *
            Real.sqrt (pSpinCovDeriv β (((r + 1 + i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β (((r + 1 + i : ℕ) : ℝ) / (2 : ℝ) ^ n)))) +
          α * v * U r z := by
      dsimp only [x']; ring
    rw [hid]
    dsimp only [v, qNext, qR] at hUbd
    linarith

private lemma integral_gaussianReal_quad (a b c : ℝ) :
    ∫ w₀ : ℝ, (a + b * w₀ + c * w₀ ^ 2) ∂gaussianReal 0 1 = a + c := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hw1 : Integrable (fun w₀ : ℝ ↦ w₀) γ :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl
  have hw2 : Integrable (fun w₀ : ℝ ↦ w₀ ^ 2) γ :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).integrable_sq
  have hEw1 : ∫ w₀ : ℝ, w₀ ∂γ = 0 := integral_id_gaussianReal
  have hEw2 : ∫ w₀ : ℝ, w₀ ^ 2 ∂γ = 1 := by
    have hv := variance_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
    rw [variance_eq_integral (by fun_prop)] at hv
    simp only [id_eq] at hv
    rw [integral_id_gaussianReal] at hv
    have hv' : ∫ ω : ℝ, ω ^ 2 ∂γ = 1 := by simpa using hv
    exact hv'
  rw [integral_add (f := fun w₀ ↦ a + b * w₀) (g := fun w₀ ↦ c * w₀ ^ 2)
      ((integrable_const a).add (hw1.const_mul b)) (hw2.const_mul c),
    integral_add (f := fun _ ↦ a) (g := fun w₀ ↦ b * w₀)
      (integrable_const a) (hw1.const_mul b),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul, hEw1, hEw2]
  ring

lemma integral_pi_linear_sqGen (m : ℕ) (a : ℝ) (c : Fin m → ℝ) :
    ∫ w : Fin m → ℝ, (a + ∑ i : Fin m, c i * w i) ^ 2
      ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) =
      a ^ 2 + ∑ i : Fin m, (c i) ^ 2 := by
  let γ : Measure ℝ := gaussianReal 0 1
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    have hint_coord : ∀ i : Fin (m + 1),
        Integrable (fun w : Fin (m + 1) → ℝ ↦ |w i| ^ 2)
          (Measure.pi fun _ : Fin (m + 1) ↦ γ) := fun i ↦ by
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin (m + 1) ↦ γ) i
      have hm2 := (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).comp_measurePreserving hmp
      simpa [Real.norm_eq_abs] using hm2.integrable_sq
    have hint_all : Integrable (fun w : Fin (m + 1) → ℝ ↦ (a + ∑ i, c i * w i) ^ 2)
        (Measure.pi fun _ : Fin (m + 1) ↦ γ) := by
      have hbd : ∀ w : Fin (m + 1) → ℝ,
          (a + ∑ i, c i * w i) ^ 2 ≤
            2 * a ^ 2 + 2 * (m + 1 : ℝ) * ∑ i, (c i) ^ 2 * |w i| ^ 2 := fun w ↦ by
        have h1 : (a + ∑ i, c i * w i) ^ 2 ≤ 2 * a ^ 2 + 2 * (∑ i, c i * w i) ^ 2 := by
          nlinarith [sq_nonneg (a - ∑ i, c i * w i)]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (m + 1)))
          (fun _ ↦ (1 : ℝ)) (fun i ↦ c i * w i)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] at hcs
        have hsq : ∑ i : Fin (m + 1), (c i * w i) ^ 2 = ∑ i, (c i) ^ 2 * |w i| ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [mul_pow, sq_abs]
        have h2 : 2 * (∑ i, c i * w i) ^ 2 ≤ 2 * ((m + 1 : ℝ) * ∑ i, (c i) ^ 2 * |w i| ^ 2) := by
          rw [← hsq]; exact mul_le_mul_of_nonneg_left hcs (by norm_num)
        linarith
      have hsum_int : Integrable (fun w : Fin (m + 1) → ℝ ↦
          ∑ i : Fin (m + 1), (c i) ^ 2 * |w i| ^ 2) (Measure.pi fun _ : Fin (m + 1) ↦ γ) := by
        have hfun : (fun w : Fin (m + 1) → ℝ ↦ ∑ i : Fin (m + 1), (c i) ^ 2 * |w i| ^ 2) =
            ∑ i : Fin (m + 1), fun w ↦ (c i) ^ 2 * |w i| ^ 2 := by ext w; simp
        rw [hfun]
        exact Finset.sum_induction (p := fun f ↦ Integrable f _) _
          (fun _ _ hf hg ↦ hf.add hg) (integrable_zero _ _ _)
          fun i _ ↦ (hint_coord i).const_mul _
      have hdom : Integrable (fun w : Fin (m + 1) → ℝ ↦
          2 * a ^ 2 + 2 * (m + 1 : ℝ) * ∑ i, (c i) ^ 2 * |w i| ^ 2)
          (Measure.pi fun _ : Fin (m + 1) ↦ γ) :=
        (integrable_const _).add (hsum_int.const_mul _)
      refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun w ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hbd w
    have hint_prod := TauCeti.integrable_pi_succ (fun _ : Fin (m + 1) ↦ γ) hint_all
    rw [TauCeti.integral_pi_succ (fun _ : Fin (m + 1) ↦ γ)
      (fun w : Fin (m + 1) → ℝ ↦ (a + ∑ i, c i * w i) ^ 2), integral_prod _ hint_prod]
    have hcons : ∀ w₀ : ℝ, ∀ wTail : Fin m → ℝ,
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm (w₀, wTail) =
          Fin.cons w₀ wTail := fun w₀ wTail ↦
      MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons w₀ wTail
    have hinner : ∀ w₀ : ℝ,
        (∫ wTail : Fin m → ℝ,
          (a + ∑ i, c i * ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
            (w₀, wTail)) i) ^ 2 ∂(Measure.pi fun _ : Fin m ↦ γ)) =
          (a + c 0 * w₀) ^ 2 + ∑ i : Fin m, (c i.succ) ^ 2 := by
      intro w₀
      have heq : (fun wTail : Fin m → ℝ ↦
          (a + ∑ i, c i * ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
            (w₀, wTail)) i) ^ 2) =
          fun wTail : Fin m → ℝ ↦
            ((a + c 0 * w₀) + ∑ i : Fin m, c i.succ * wTail i) ^ 2 := by
        ext wTail
        rw [hcons w₀ wTail, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, add_assoc]
      rw [heq]
      exact ih (a + c 0 * w₀) (fun i ↦ c i.succ)
    simp_rw [hinner]
    have hint_w : Integrable (fun w₀ : ℝ ↦ (a + c 0 * w₀) ^ 2) γ := by
      have hm2 := memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)
      have hlin := ((memLp_const a (μ := γ) (p := 2)).add (hm2.const_mul (c 0))).integrable_sq
      simpa [Real.norm_eq_abs] using hlin
    rw [integral_add hint_w (integrable_const _), integral_const, probReal_univ, one_smul]
    have hexp : (fun w₀ : ℝ ↦ (a + c 0 * w₀) ^ 2) =
        fun w₀ : ℝ ↦ a ^ 2 + (2 * a * c 0) * w₀ + (c 0) ^ 2 * w₀ ^ 2 := by
      ext w₀; ring
    rw [hexp, integral_gaussianReal_quad, Fin.sum_univ_succ]
    ring

lemma doob_maximal_pi_gaussian (m : ℕ) (B : ℝ) (hB : 0 < B) :
    ∀ (a : ℝ) (c : Fin m → ℝ),
      B ^ 2 * ∫ w : Fin m → ℝ,
        (if ∃ j : Fin (m + 1), B ≤ |a + ∑ i : Fin m, if (i : ℕ) < j then c i * w i else 0|
          then (1 : ℝ) else 0)
        ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) ≤
      a ^ 2 + ∑ i : Fin m, (c i) ^ 2 := by
  let γ : Measure ℝ := gaussianReal 0 1
  induction m with
  | zero =>
    intro a c
    have hconst : (fun w : Fin 0 → ℝ ↦
        if ∃ j : Fin 1, B ≤ |a + ∑ i : Fin 0, if (i : ℕ) < j then c i * w i else 0|
          then (1 : ℝ) else 0) = fun _ ↦ if B ≤ |a| then (1 : ℝ) else 0 := by
      ext w; simp
    rw [hconst, integral_const, probReal_univ, one_smul]
    split_ifs with h
    · have hsq : B ^ 2 ≤ a ^ 2 := by nlinarith [abs_nonneg a, sq_abs a]
      simpa using hsq
    · simp only [mul_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      exact sq_nonneg a
  | succ m ih =>
    intro a c
    let μm : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ γ
    let I : (Fin (m + 1) → ℝ) → ℝ := fun w ↦
      if ∃ j : Fin (m + 2),
          B ≤ |a + ∑ i : Fin (m + 1), if (i : ℕ) < j then c i * w i else 0|
        then (1 : ℝ) else 0
    by_cases ha : B ≤ |a|
    · have hI1 : (fun w : Fin (m + 1) → ℝ ↦
          if ∃ j : Fin (m + 2),
              B ≤ |a + ∑ i : Fin (m + 1), if (i : ℕ) < j then c i * w i else 0|
            then (1 : ℝ) else 0) = fun _ ↦ (1 : ℝ) := by
        ext w
        exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨0, by simpa using ha⟩)
      rw [hI1, integral_const, probReal_univ, one_smul, mul_one]
      have hsq : B ^ 2 ≤ a ^ 2 := by nlinarith [abs_nonneg a, sq_abs a]
      have hsum_nn : 0 ≤ ∑ i : Fin (m + 1), (c i) ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      linarith
    · have hI_meas : Measurable I := by
        refine Measurable.ite ?_ measurable_const measurable_const
        have hset : {w : Fin (m + 1) → ℝ | ∃ j : Fin (m + 2),
            B ≤ |a + ∑ i : Fin (m + 1), if (i : ℕ) < j then c i * w i else 0|} =
            ⋃ j : Fin (m + 2), {w | B ≤ |a + ∑ i : Fin (m + 1),
              if (i : ℕ) < j then c i * w i else 0|} := by
          ext w; simp
        rw [hset]
        refine MeasurableSet.iUnion fun j ↦ ?_
        refine measurableSet_le measurable_const ?_
        refine Continuous.measurable ?_
        have hsum_cont : Continuous (fun w : Fin (m + 1) → ℝ ↦
            ∑ i : Fin (m + 1), if (i : ℕ) < j then c i * w i else 0) := by
          have heq : (fun w : Fin (m + 1) → ℝ ↦
              ∑ i : Fin (m + 1), if (i : ℕ) < j then c i * w i else 0) =
              ∑ i : Fin (m + 1), fun w ↦ if (i : ℕ) < j then c i * w i else 0 := by
            ext w; simp
          rw [heq]
          exact Finset.sum_induction _ (fun f ↦ Continuous f) (fun _ _ hf hg ↦ hf.add hg)
            continuous_const fun i _ ↦ by
              by_cases hij : (i : ℕ) < j
              · have hf : (fun w : Fin (m + 1) → ℝ ↦ if (i : ℕ) < j then c i * w i else 0) =
                    fun w ↦ c i * w i := by
                  ext w; exact ite_eq_left_iff.mpr fun h ↦ (h hij).elim
                rw [hf]
                exact continuous_const.mul (continuous_apply i)
              · have hf : (fun w : Fin (m + 1) → ℝ ↦ if (i : ℕ) < j then c i * w i else 0) =
                    fun _ ↦ 0 := by
                  ext w; exact ite_eq_right_iff.mpr fun h ↦ (hij h).elim
                rw [hf]
                exact continuous_const
        exact (continuous_const.add hsum_cont).abs
      have hintI : Integrable I (Measure.pi fun _ : Fin (m + 1) ↦ γ) := by
        refine (integrable_const (1 : ℝ)).mono' hI_meas.aestronglyMeasurable
          (ae_of_all _ fun w ↦ ?_)
        dsimp only [I]; split_ifs <;> simp
      have hint_prod := TauCeti.integrable_pi_succ (fun _ : Fin (m + 1) ↦ γ) hintI
      rw [TauCeti.integral_pi_succ (fun _ : Fin (m + 1) ↦ γ) I, integral_prod _ hint_prod]
      have hcons : ∀ w₀ : ℝ, ∀ wTail : Fin m → ℝ,
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm (w₀, wTail) =
            Fin.cons w₀ wTail := fun w₀ wTail ↦
        MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons w₀ wTail
      have hsplit : ∀ w₀ : ℝ, ∀ wTail : Fin m → ℝ,
          I ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm (w₀, wTail)) =
            if ∃ j : Fin (m + 1),
                B ≤ |(a + c 0 * w₀) + ∑ i : Fin m, if (i : ℕ) < j then
                  c i.succ * wTail i else 0|
              then (1 : ℝ) else 0 := fun w₀ wTail ↦ by
        rw [hcons w₀ wTail]
        dsimp only [I]
        congr 1; apply propext
        constructor
        · rintro ⟨j, hj⟩
          refine Fin.cases (fun hj0 ↦ ?_) (fun j' hj' ↦ ?_) j hj
          · exfalso
            have hj0' : B ≤ |a| := by simpa using hj0
            exact ha hj0'
          · refine ⟨j', ?_⟩
            rw [Fin.sum_univ_succ] at hj'
            have h0 : ((0 : Fin (m + 1)) : ℕ) < ((j'.succ : Fin (m + 2)) : ℕ) :=
              Nat.zero_lt_succ _
            have hs : ∀ i : Fin m,
                ((i.succ : Fin (m + 1)) : ℕ) < ((j'.succ : Fin (m + 2)) : ℕ) ↔
                  (i : ℕ) < (j' : ℕ) := fun i ↦ Nat.succ_lt_succ_iff
            simp only [h0, hs, ↓reduceIte, Fin.cons_zero, Fin.cons_succ] at hj'
            simpa [add_assoc] using hj'
        · rintro ⟨j', hj'⟩
          refine ⟨j'.succ, ?_⟩
          rw [Fin.sum_univ_succ]
          have h0 : ((0 : Fin (m + 1)) : ℕ) < ((j'.succ : Fin (m + 2)) : ℕ) :=
            Nat.zero_lt_succ _
          have hs : ∀ i : Fin m,
              ((i.succ : Fin (m + 1)) : ℕ) < ((j'.succ : Fin (m + 2)) : ℕ) ↔
                (i : ℕ) < (j' : ℕ) := fun i ↦ Nat.succ_lt_succ_iff
          simp only [h0, hs, ↓reduceIte, Fin.cons_zero, Fin.cons_succ]
          simpa [add_assoc] using hj'
      have hstep : ∀ w₀ : ℝ,
          B ^ 2 * ∫ wTail : Fin m → ℝ,
            I ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm (w₀, wTail))
            ∂μm ≤ (a + c 0 * w₀) ^ 2 + ∑ i : Fin m, (c i.succ) ^ 2 := fun w₀ ↦ by
        simp_rw [hsplit w₀]
        exact ih (a + c 0 * w₀) (fun i ↦ c i.succ)
      have hint_w : Integrable (fun w₀ : ℝ ↦ (a + c 0 * w₀) ^ 2) γ := by
        have hm2 := memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)
        simpa [Real.norm_eq_abs] using
          ((memLp_const a (μ := γ) (p := 2)).add (hm2.const_mul (c 0))).integrable_sq
      have hint_lhs : Integrable (fun w₀ : ℝ ↦
          B ^ 2 * ∫ wTail : Fin m → ℝ,
            I ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm (w₀, wTail))
            ∂μm) γ :=
        (hint_prod.integral_prod_left).const_mul (B ^ 2)
      have hint_rhs : Integrable (fun w₀ : ℝ ↦
          (a + c 0 * w₀) ^ 2 + ∑ i : Fin m, (c i.succ) ^ 2) γ :=
        hint_w.add (integrable_const _)
      rw [← integral_const_mul]
      have hmono := integral_mono hint_lhs hint_rhs hstep
      have hEw : ∫ w₀ : ℝ, ((a + c 0 * w₀) ^ 2 + ∑ i : Fin m, (c i.succ) ^ 2) ∂γ =
          a ^ 2 + ∑ i : Fin (m + 1), (c i) ^ 2 := by
        have h1d : ∫ w₀ : ℝ, (a + c 0 * w₀) ^ 2 ∂γ = a ^ 2 + (c 0) ^ 2 := by
          have hexp : (fun w₀ : ℝ ↦ (a + c 0 * w₀) ^ 2) =
              fun w₀ : ℝ ↦ a ^ 2 + (2 * a * c 0) * w₀ + (c 0) ^ 2 * w₀ ^ 2 := by
            ext w₀; ring
          rw [hexp, integral_gaussianReal_quad]
        rw [integral_add hint_w (integrable_const _), integral_const, probReal_univ, one_smul,
          h1d, Fin.sum_univ_succ]
        ring
      linarith

private lemma integrable_pi_exp_mul (m : ℕ) (c : Fin m → ℝ) :
    Integrable (fun w : Fin m → ℝ ↦ Real.exp (∑ i : Fin m, c i * w i))
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
  let γ : Measure ℝ := gaussianReal 0 1
  induction m with
  | zero => simp
  | succ m ih =>
    let μm : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ γ
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (m + 1) ↦ γ) (γ.prod μm) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ γ) 0
    have hint_prod : Integrable (fun p : ℝ × (Fin m → ℝ) ↦
        Real.exp (c 0 * p.1) * Real.exp (∑ i : Fin m, c i.succ * p.2 i)) (γ.prod μm) := by
      rw [integrable_prod_iff (by fun_prop)]
      refine ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
      · dsimp only
        exact (ih fun i ↦ c i.succ).const_mul (Real.exp (c 0 * x))
      · have heq : (fun x : ℝ ↦
            ∫ y : Fin m → ℝ, ‖Real.exp (c 0 * x) * Real.exp (∑ i : Fin m, c i.succ * y i)‖ ∂μm) =
            fun x : ℝ ↦ Real.exp (c 0 * x) * ∫ y : Fin m → ℝ, Real.exp (∑ i : Fin m, c i.succ * y i)
              ∂μm := by
          ext x
          have hpos : ∀ y : Fin m → ℝ,
              ‖Real.exp (c 0 * x) * Real.exp (∑ i : Fin m, c i.succ * y i)‖ =
                Real.exp (c 0 * x) * Real.exp (∑ i : Fin m, c i.succ * y i) := fun y ↦
            Real.norm_of_nonneg (by positivity)
          simp_rw [hpos, integral_const_mul]
        rw [heq]
        exact (integrable_exp_mul_gaussianReal (c 0)).mul_const _
    have hcomp := (hmp.integrable_comp_emb e.measurableEmbedding).mpr hint_prod
    have heq : (fun p : ℝ × (Fin m → ℝ) ↦
        Real.exp (c 0 * p.1) * Real.exp (∑ i : Fin m, c i.succ * p.2 i)) ∘ e =
        fun w : Fin (m + 1) → ℝ ↦ Real.exp (∑ i : Fin (m + 1), c i * w i) := by
      ext w
      dsimp only [Function.comp_apply, e, MeasurableEquiv.piFinSuccAbove_apply]
      rw [← Real.exp_add, Fin.sum_univ_succ]
      rfl
    simpa [heq] using hcomp

lemma integral_pi_exp_mul (m : ℕ) (c : Fin m → ℝ) :
    ∫ w : Fin m → ℝ, Real.exp (∑ i : Fin m, c i * w i)
      ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) =
      Real.exp ((1 / 2 : ℝ) * ∑ i : Fin m, (c i) ^ 2) := by
  let γ : Measure ℝ := gaussianReal 0 1
  induction m with
  | zero => simp
  | succ m ih =>
    have hint : Integrable (fun w : Fin (m + 1) → ℝ ↦ Real.exp (∑ i, c i * w i))
        (Measure.pi fun _ : Fin (m + 1) ↦ γ) :=
      integrable_pi_exp_mul (m + 1) c
    have hint_prod := TauCeti.integrable_pi_succ (fun _ : Fin (m + 1) ↦ γ) hint
    rw [TauCeti.integral_pi_succ (fun _ : Fin (m + 1) ↦ γ)
      (fun w : Fin (m + 1) → ℝ ↦ Real.exp (∑ i, c i * w i)), integral_prod _ hint_prod]
    have hcons : ∀ w₀ : ℝ, ∀ wTail : Fin m → ℝ,
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm (w₀, wTail) =
          Fin.cons w₀ wTail := fun w₀ wTail ↦
      MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons w₀ wTail
    have hinner : ∀ w₀ : ℝ,
        (∫ wTail : Fin m → ℝ,
          Real.exp (∑ i, c i * ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
            (w₀, wTail)) i) ∂(Measure.pi fun _ : Fin m ↦ γ)) =
          Real.exp (c 0 * w₀) * Real.exp ((1 / 2 : ℝ) * ∑ i : Fin m, (c i.succ) ^ 2) := by
      intro w₀
      have heq : (fun wTail : Fin m → ℝ ↦
          Real.exp (∑ i, c i * ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
            (w₀, wTail)) i)) =
          fun wTail : Fin m → ℝ ↦
            Real.exp (c 0 * w₀) * Real.exp (∑ i : Fin m, c i.succ * wTail i) := by
        ext wTail
        rw [hcons w₀ wTail, Fin.sum_univ_succ, Real.exp_add]
        simp
      rw [heq, integral_const_mul, ih (fun i ↦ c i.succ)]
    simp_rw [hinner]
    rw [integral_mul_const]
    have hmgf : ∫ w₀ : ℝ, Real.exp (c 0 * w₀) ∂γ = Real.exp ((c 0) ^ 2 / 2) := by
      simpa [mgf] using congr_fun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (c 0)
    rw [hmgf, ← Real.exp_add, Fin.sum_univ_succ]
    congr 1; ring

lemma integral_pi_shift_eq (m : ℕ) (s : Fin m → ℝ) {f : (Fin m → ℝ) → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hf_bd : ∀ w, |f w| ≤ M) :
    ∫ w : Fin m → ℝ, f (w + s) ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) =
      ∫ w : Fin m → ℝ,
        f w * Real.exp (∑ i : Fin m, s i * w i - (1 / 2 : ℝ) * ∑ i : Fin m, (s i) ^ 2)
        ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
  let γ : Measure ℝ := gaussianReal 0 1
  induction m with
  | zero =>
    have h0 : ∀ w : Fin 0 → ℝ, w + s = w := fun w ↦ Subsingleton.elim _ _
    simp [h0]
  | succ m ih =>
    let μm : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ γ
    let g : (Fin (m + 1) → ℝ) → ℝ := fun w ↦ f (w + s)
    let h : (Fin (m + 1) → ℝ) → ℝ := fun w ↦
      f w * Real.exp (∑ i : Fin (m + 1), s i * w i -
        (1 / 2 : ℝ) * ∑ i : Fin (m + 1), (s i) ^ 2)
    have hint_g : Integrable g (Measure.pi fun _ : Fin (m + 1) ↦ γ) := by
      refine (integrable_const M).mono'
        (hf_meas.comp (measurable_id.add_const s)).aestronglyMeasurable
        (ae_of_all _ fun w ↦ by simpa [Real.norm_eq_abs] using hf_bd (w + s))
    have hint_exp : Integrable (fun w : Fin (m + 1) → ℝ ↦
        Real.exp (∑ i : Fin (m + 1), s i * w i)) (Measure.pi fun _ : Fin (m + 1) ↦ γ) :=
      integrable_pi_exp_mul (m + 1) s
    have hint_h : Integrable h (Measure.pi fun _ : Fin (m + 1) ↦ γ) := by
      refine (hint_exp.const_mul (M * Real.exp (-((1 / 2 : ℝ) * ∑ i, (s i) ^ 2)))).mono'
        (hf_meas.mul (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), sub_eq_add_neg, Real.exp_add]
      calc |f w| * (Real.exp (∑ i, s i * w i) * Real.exp (-((1 / 2 : ℝ) * ∑ i, (s i) ^ 2)))
          ≤ M * (Real.exp (∑ i, s i * w i) * Real.exp (-((1 / 2 : ℝ) * ∑ i, (s i) ^ 2))) := by
            gcongr; exact hf_bd w
        _ = M * Real.exp (-((1 / 2 : ℝ) * ∑ i, (s i) ^ 2)) * Real.exp (∑ i, s i * w i) := by ring
    have hint_gp := TauCeti.integrable_pi_succ (fun _ : Fin (m + 1) ↦ γ) hint_g
    have hint_hp := TauCeti.integrable_pi_succ (fun _ : Fin (m + 1) ↦ γ) hint_h
    rw [TauCeti.integral_pi_succ (fun _ : Fin (m + 1) ↦ γ) g, integral_prod _ hint_gp,
      TauCeti.integral_pi_succ (fun _ : Fin (m + 1) ↦ γ) h, integral_prod _ hint_hp]
    have hcons : ∀ w₀ : ℝ, ∀ wTail : Fin m → ℝ,
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm (w₀, wTail) =
          Fin.cons w₀ wTail := fun w₀ wTail ↦
      MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons w₀ wTail
    have hinner_g : ∀ w₀ : ℝ,
        (∫ wTail : Fin m → ℝ, g ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
          (w₀, wTail)) ∂(Measure.pi fun _ : Fin m ↦ γ)) =
          ∫ wTail : Fin m → ℝ,
            f (Fin.cons (w₀ + s 0) wTail) *
              Real.exp (∑ i : Fin m, s i.succ * wTail i -
                (1 / 2 : ℝ) * ∑ i : Fin m, (s i.succ) ^ 2) ∂(Measure.pi fun _ : Fin m ↦ γ) :=
        fun w₀ ↦ by
      have heq : (fun wTail : Fin m → ℝ ↦
          g ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm (w₀, wTail))) =
          fun wTail : Fin m → ℝ ↦ f (Fin.cons (w₀ + s 0) (wTail + fun i ↦ s i.succ)) := by
        ext wTail; rw [hcons w₀ wTail]; dsimp only [g]; congr 1
        ext i; refine Fin.cases (by simp) (fun j ↦ by simp) i
      rw [heq]
      have hfm : Measurable (fun wTail : Fin m → ℝ ↦ f (Fin.cons (w₀ + s 0) wTail)) :=
        hf_meas.comp (measurable_pi_iff.mpr fun i ↦ Fin.cases measurable_const
          (fun j ↦ measurable_pi_apply j) i)
      exact ih (fun i ↦ s i.succ) hfm (fun wTail ↦ hf_bd _)
    simp_rw [hinner_g]
    have heq_fubini :
        (∫ w₀ : ℝ, ∫ wTail : Fin m → ℝ,
          f (Fin.cons (w₀ + s 0) wTail) *
            Real.exp (∑ i : Fin m, s i.succ * wTail i -
              (1 / 2 : ℝ) * ∑ i : Fin m, (s i.succ) ^ 2) ∂μm ∂γ) =
        ∫ wTail : Fin m → ℝ, ∫ w₀ : ℝ,
          f (Fin.cons (w₀ + s 0) wTail) *
            Real.exp (∑ i : Fin m, s i.succ * wTail i -
              (1 / 2 : ℝ) * ∑ i : Fin m, (s i.succ) ^ 2) ∂γ ∂μm := by
      let K : ℝ × (Fin m → ℝ) → ℝ := fun p ↦
        f (Fin.cons (p.1 + s 0) p.2) *
          Real.exp (∑ i : Fin m, s i.succ * p.2 i - (1 / 2 : ℝ) * ∑ i : Fin m, (s i.succ) ^ 2)
      have hint_K : Integrable K (γ.prod μm) := by
        have hK_meas : Measurable K := by
          refine (hf_meas.comp (measurable_pi_iff.mpr fun i ↦ Fin.cases
            (measurable_fst.add_const _) (fun j ↦ (measurable_pi_apply j).comp measurable_snd)
            i)).mul ?_
          exact Continuous.measurable (by fun_prop)
        have hE_int : Integrable (fun wTail : Fin m → ℝ ↦
            Real.exp (∑ i : Fin m, s i.succ * wTail i)) μm :=
          integrable_pi_exp_mul m (fun i ↦ s i.succ)
        have hdom : Integrable (fun p : ℝ × (Fin m → ℝ) ↦
            max M 0 * Real.exp (-((1 / 2 : ℝ) * ∑ i : Fin m, (s i.succ) ^ 2)) *
              Real.exp (∑ i : Fin m, s i.succ * p.2 i)) (γ.prod μm) := by
          rw [integrable_prod_iff (by fun_prop)]
          refine ⟨ae_of_all _ fun _ ↦ hE_int.const_mul _, ?_⟩
          dsimp only
          exact integrable_const (μ := γ) _
        refine hdom.mono' hK_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), sub_eq_add_neg, Real.exp_add]
        calc |f (Fin.cons (p.1 + s 0) p.2)| *
              (Real.exp (∑ i : Fin m, s i.succ * p.2 i) *
                Real.exp (-((1 / 2 : ℝ) * ∑ i : Fin m, (s i.succ) ^ 2)))
            ≤ max M 0 * (Real.exp (∑ i : Fin m, s i.succ * p.2 i) *
                Real.exp (-((1 / 2 : ℝ) * ∑ i : Fin m, (s i.succ) ^ 2))) := by
              gcongr; exact (hf_bd _).trans (le_max_left M 0)
          _ = _ := by ring
      rw [← integral_prod K hint_K, integral_prod_symm K hint_K]
    rw [heq_fubini]
    have hrhs_swap :
        (∫ w₀ : ℝ, ∫ wTail : Fin m → ℝ,
          h ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm (w₀, wTail))
          ∂μm ∂γ) =
        ∫ wTail : Fin m → ℝ, ∫ w₀ : ℝ,
          h ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm (w₀, wTail))
          ∂γ ∂μm := by
      rw [← integral_prod _ hint_hp, integral_prod_symm _ hint_hp]
    rw [hrhs_swap]
    refine integral_congr_ae (ae_of_all _ fun wTail ↦ ?_)
    dsimp only
    have h1d := integral_gaussianReal_eq_integral_shift (-s 0)
      (F := fun x : ℝ ↦ f (Fin.cons (x + s 0) wTail) *
        Real.exp (∑ i : Fin m, s i.succ * wTail i - (1 / 2 : ℝ) * ∑ i : Fin m, (s i.succ) ^ 2))
    rw [h1d]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [hcons y wTail]
    dsimp only [h]
    have hadd : y + -s 0 + s 0 = y := by ring
    rw [hadd, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← mul_assoc, mul_comm (Real.exp (-(-s 0 * y) - (-s 0) ^ 2 / 2)) (f _), mul_assoc,
      ← Real.exp_add]
    congr 2
    rw [Fin.sum_univ_succ]
    ring

lemma measureReal_pi_shift_le (m : ℕ) (s : Fin m → ℝ) {S : Set (Fin m → ℝ)} (hS : MeasurableSet S)
    {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).real {w | w + s ∈ S} ≤
      Real.sqrt ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).real S + δ) *
        Real.exp ((1 / 2 : ℝ) * ∑ i : Fin m, (s i) ^ 2) := by
  let μ : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  let f : (Fin m → ℝ) → ℝ := Set.indicator S (fun _ ↦ (1 : ℝ))
  have hf_meas : Measurable f := measurable_const.indicator hS
  have hf_bd : ∀ w, |f w| ≤ 1 := fun w ↦ by
    dsimp only [f, Set.indicator]; split_ifs <;> norm_num
  have hshift_ind : ∀ w : Fin m → ℝ,
      f (w + s) = Set.indicator {w | w + s ∈ S} (fun _ ↦ (1 : ℝ)) w := fun w ↦ by
    simp [f, Set.indicator]
  have hSm : MeasurableSet {w : Fin m → ℝ | w + s ∈ S} :=
    measurableSet_preimage (measurable_id.add_const s) hS
  have hm_eq : μ.real {w | w + s ∈ S} = ∫ w : Fin m → ℝ, f (w + s) ∂μ := by
    simp_rw [hshift_ind]
    rw [integral_indicator hSm, setIntegral_const, smul_eq_mul, mul_one]
  have hmS_eq : μ.real S = ∫ w : Fin m → ℝ, f w ∂μ := by
    rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]
  rw [hm_eq, integral_pi_shift_eq m s hf_meas hf_bd]
  let E : (Fin m → ℝ) → ℝ := fun w ↦
    Real.exp (∑ i : Fin m, s i * w i - (1 / 2 : ℝ) * ∑ i : Fin m, (s i) ^ 2)
  have h2 : ∀ w : Fin m → ℝ, ∑ i : Fin m, (2 * s i) * w i = 2 * ∑ i : Fin m, s i * w i := by
    intro w; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hE2 : ∫ w : Fin m → ℝ, (E w) ^ 2 ∂μ = Real.exp (∑ i : Fin m, (s i) ^ 2) := by
    have hrewrite : (fun w : Fin m → ℝ ↦ (E w) ^ 2) = fun w ↦
        Real.exp (-∑ i : Fin m, (s i) ^ 2) * Real.exp (∑ i : Fin m, (2 * s i) * w i) := by
      ext w
      dsimp only [E]
      rw [← Real.exp_nat_mul, ← Real.exp_add, h2 w]
      congr 1
      ring
    rw [hrewrite, integral_const_mul, integral_pi_exp_mul m (fun i ↦ 2 * s i)]
    rw [← Real.exp_add]
    congr 1
    have hsq : ∑ i : Fin m, (2 * s i) ^ 2 = 4 * ∑ i : Fin m, (s i) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsq]; ring
  let p : ℝ := μ.real S + δ
  have hp : 0 < p := add_pos_of_nonneg_of_pos MeasureTheory.measureReal_nonneg hδ
  let C : ℝ := Real.exp ((1 / 2 : ℝ) * ∑ i : Fin m, (s i) ^ 2)
  have hC : 0 < C := Real.exp_pos _
  let t : ℝ := C / Real.sqrt p
  have ht : 0 < t := div_pos hC (Real.sqrt_pos.mpr hp)
  have hpt : ∀ w : Fin m → ℝ,
      f w * E w ≤ (t / 2) * f w + (1 / (2 * t)) * (E w) ^ 2 := fun w ↦ by
    dsimp only [f, Set.indicator]
    split_ifs
    · rw [one_mul, mul_one]
      have hsub : 0 ≤ (t / 2 + (1 / (2 * t)) * (E w) ^ 2 - E w) * (2 * t) := by
        have hid : (t / 2 + (1 / (2 * t)) * (E w) ^ 2 - E w) * (2 * t) = (t - E w) ^ 2 := by
          field_simp [ht.ne']; ring
        linarith [sq_nonneg (t - E w)]
      linarith [nonneg_of_mul_nonneg_left hsub (by positivity : 0 < 2 * t)]
    · rw [zero_mul, mul_zero, zero_add]
      exact mul_nonneg (by positivity) (sq_nonneg _)
  have hintL : Integrable (fun w ↦ f w * E w) μ := by
    have h1 : Integrable (fun w ↦ Real.exp (∑ i, s i * w i)) μ :=
      integrable_pi_exp_mul m s
    refine (h1.const_mul (Real.exp (-((1 / 2 : ℝ) * ∑ i, (s i) ^ 2)))).mono'
      (hf_meas.mul (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      sub_eq_add_neg, Real.exp_add, mul_comm (Real.exp (∑ i, s i * w i))]
    calc |f w| * (Real.exp (-((1 / 2 : ℝ) * ∑ i, (s i) ^ 2)) * Real.exp (∑ i, s i * w i))
        ≤ 1 * (Real.exp (-((1 / 2 : ℝ) * ∑ i, (s i) ^ 2)) * Real.exp (∑ i, s i * w i)) := by
          gcongr; exact hf_bd w
      _ = _ := by ring
  have hintE2 : Integrable (fun w ↦ (E w) ^ 2) μ := by
    have hrewrite : (fun w : Fin m → ℝ ↦ (E w) ^ 2) = fun w ↦
        Real.exp (-∑ i : Fin m, (s i) ^ 2) * Real.exp (∑ i : Fin m, (2 * s i) * w i) := by
      ext w; dsimp only [E]; rw [← Real.exp_nat_mul, ← Real.exp_add, h2 w]
      congr 1; ring
    rw [hrewrite]
    exact (integrable_pi_exp_mul m (fun i ↦ 2 * s i)).const_mul _
  have hint_f : Integrable f μ := (integrable_const (1 : ℝ)).indicator hS
  have hintR : Integrable (fun w ↦ (t / 2) * f w + (1 / (2 * t)) * (E w) ^ 2) μ :=
    (hint_f.const_mul _).add (hintE2.const_mul _)
  have hmono := integral_mono hintL hintR hpt
  rw [integral_add (hint_f.const_mul _) (hintE2.const_mul _), integral_const_mul,
    integral_const_mul, ← hmS_eq, hE2] at hmono
  have hC2 : Real.exp (∑ i : Fin m, (s i) ^ 2) = C ^ 2 := by
    dsimp only [C]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hid : (t / 2) * p + (1 / (2 * t)) * C ^ 2 = Real.sqrt p * C := by
    dsimp only [t]
    have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp.le
    field_simp [(Real.sqrt_pos.mpr hp).ne', hC.ne']
    nlinarith [hsq]
  have hle_p : μ.real S ≤ p := by dsimp only [p]; linarith
  have hfinal : (t / 2) * μ.real S + (1 / (2 * t)) * Real.exp (∑ i : Fin m, (s i) ^ 2) ≤
      Real.sqrt p * C := by
    rw [hC2, ← hid]
    gcongr
  exact hmono.trans hfinal

end PathDriftAndGaussianPi

section StrictConvexity

lemma pSpinCovSecondDeriv_pos_of_covSeries_pos {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (hpos : 0 < pSpinCovSeries β 1) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    0 < pSpinCovSecondDeriv β q := by
  have hne : ∃ k : ℕ, β (k + 2) ≠ 0 := by
    by_contra h
    push Not at h
    have hz : pSpinCovSeries β 1 = 0 := by
      rw [pSpinCovSeries_one]; simp [h]
    linarith
  obtain ⟨k, hk⟩ := hne
  rw [pSpinCovSecondDeriv_def]
  have hs := hβ.summable_covSecondDeriv (abs_le.mpr ⟨by linarith, hq1⟩)
  have hterm : 0 < ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (β (k + 2)) ^ 2 * q ^ k := by
    have h1 : 0 < (β (k + 2)) ^ 2 := sq_pos_of_ne_zero hk
    positivity
  have hge := Summable.le_tsum hs k (fun m _ ↦ by positivity)
  linarith

end StrictConvexity

end ProbabilityTheory
