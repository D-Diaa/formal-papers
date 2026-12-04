module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Analytic Sharpness Core for Open-Strip Mellin Transforms

Pure real/complex analytic construction showing that on the unshrunk open strip `I = (0, 1)`, a
smooth function `sharpKernel : ℝ → ℂ` whose every `σ`-weighted twist
`u ↦ exp (σ * u) * sharpKernel u` (`σ ∈ (0, 1)`) has rapid Schwartz decay can still have Mellin
integrals `∫ u, exp ((σ + i N) * u) * sharpKernel u` blowing up as `σ → 0⁺` for arbitrarily large
`N`.

## Main declarations

* `SchwartzBruhat.logisticWeight`, `SchwartzBruhat.periodicFactor`, `SchwartzBruhat.sharpKernel`:
  smooth logistic envelope `(1 + exp u)⁻¹`, `2π`-periodic factor
  `exp (-1 - u * I) / (1 - exp (-1 - u * I))`, and their product.
* `SchwartzBruhat.contDiff_logisticWeight`, `SchwartzBruhat.contDiff_periodicFactor`,
  `SchwartzBruhat.periodic_periodicFactor`,
  `SchwartzBruhat.exists_bound_iteratedDeriv_periodicFactor`,
  `SchwartzBruhat.contDiff_sharpKernel`.
* `SchwartzBruhat.exp_mul_logisticWeight_rapidDecay`,
  `SchwartzBruhat.exp_mul_sharpKernel_rapidDecay`: rapid decay of all derivatives of
  `σ`-exponentially twisted kernels on `σ ∈ (0, 1)`.
* `SchwartzBruhat.integrable_cexp_mul_sharpKernel`,
  `SchwartzBruhat.norm_integral_cexp_mul_sharpKernel_ge`,
  `SchwartzBruhat.exists_sharpKernel_violation`: integrability, quantitative lower bound at
  `s = σ + i N`, and violation of any `C / ‖s‖` decay bound on `(0, 1)`.

## Source correspondence

Self-contained analytic counterexample kernel supporting open-strip Mellin transform sharpness in
`PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat`.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory Set Filter Topology

namespace SchwartzBruhat

/-! ### Definitions and Basic Evaluation Lemmas -/

/-- Smooth logistic envelope `u ↦ (1 + Real.exp u)⁻¹` on `ℝ`. -/
noncomputable def logisticWeight (u : ℝ) : ℝ := (1 + Real.exp u)⁻¹

/-- Smooth `2π`-periodic complex geometric series sum
`u ↦ exp (-1 - u * I) / (1 - exp (-1 - u * I))` on `ℝ`. -/
noncomputable def periodicFactor (u : ℝ) : ℂ :=
  Complex.exp (-1 - (u : ℂ) * Complex.I) / (1 - Complex.exp (-1 - (u : ℂ) * Complex.I))

/-- Sharpness counterexample kernel `(logisticWeight u : ℂ) * periodicFactor u` on `ℝ`. -/
noncomputable def sharpKernel (u : ℝ) : ℂ := (logisticWeight u : ℂ) * periodicFactor u

/-- Definitional expansion of `logisticWeight`. -/
lemma logisticWeight_def (u : ℝ) : logisticWeight u = (1 + Real.exp u)⁻¹ := rfl

/-- Definitional expansion of `periodicFactor`. -/
lemma periodicFactor_def (u : ℝ) :
    periodicFactor u =
      Complex.exp (-1 - (u : ℂ) * Complex.I) / (1 - Complex.exp (-1 - (u : ℂ) * Complex.I)) := rfl

/-- Definitional expansion of `sharpKernel`. -/
lemma sharpKernel_def (u : ℝ) : sharpKernel u = (logisticWeight u : ℂ) * periodicFactor u := rfl

/-- Value of `logisticWeight` at `0`. -/
@[simp] lemma logisticWeight_zero : logisticWeight 0 = (2 : ℝ)⁻¹ := by
  simp [logisticWeight_def]; norm_num

/-- `logisticWeight` is strictly positive everywhere on `ℝ`. -/
lemma logisticWeight_pos (u : ℝ) : 0 < logisticWeight u := by rw [logisticWeight_def]; positivity

/-- `logisticWeight` is bounded above by `1`. -/
lemma logisticWeight_le_one (u : ℝ) : logisticWeight u ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [Real.exp_pos u])

/-- `Real.exp u * logisticWeight u` is bounded above by `1`. -/
lemma exp_mul_logisticWeight_le_one (u : ℝ) : Real.exp u * logisticWeight u ≤ 1 := by
  rw [logisticWeight_def, ← div_eq_mul_inv, div_le_one (by positivity)]; linarith

private lemma norm_cexp_neg_one_sub_mul_I_lt_one (u : ℝ) :
    ‖Complex.exp (-1 - (u : ℂ) * Complex.I)‖ < 1 := by
  rw [Complex.norm_exp, show (-1 - (u : ℂ) * Complex.I).re = -1 by simp]
  exact Real.exp_lt_one_iff.mpr (by norm_num)

private lemma one_sub_cexp_ne_zero (u : ℝ) :
    1 - Complex.exp (-1 - (u : ℂ) * Complex.I) ≠ 0 := fun h ↦ by
  have hlt := norm_cexp_neg_one_sub_mul_I_lt_one u
  rw [(sub_eq_zero.mp h).symm, norm_one] at hlt; exact lt_irrefl 1 hlt

/-! ### Smoothness, Periodicity, and Uniform Derivative Bounds -/

/-- `logisticWeight` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_logisticWeight : ContDiff ℝ ∞ logisticWeight :=
  (contDiff_const.add Real.contDiff_exp).inv fun _ ↦ ne_of_gt (by positivity)

private lemma contDiff_cexp_neg_one_sub_mul_I :
    ContDiff ℝ ∞ (fun u : ℝ ↦ Complex.exp (-1 - (u : ℂ) * Complex.I)) :=
  ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp
    (contDiff_const.sub (Complex.ofRealCLM.contDiff.mul contDiff_const))

/-- `periodicFactor` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_periodicFactor : ContDiff ℝ ∞ periodicFactor := by
  rw [show periodicFactor = fun u : ℝ ↦ Complex.exp (-1 - (u : ℂ) * Complex.I) *
      (1 - Complex.exp (-1 - (u : ℂ) * Complex.I))⁻¹ from
    funext fun u ↦ by rw [periodicFactor_def, div_eq_mul_inv]]
  exact contDiff_cexp_neg_one_sub_mul_I.mul
    ((contDiff_const.sub contDiff_cexp_neg_one_sub_mul_I).inv one_sub_cexp_ne_zero)

/-- `periodicFactor` is `2π`-periodic. -/
theorem periodic_periodicFactor : Function.Periodic periodicFactor (2 * Real.pi) := fun u ↦ by
  have hexp : Complex.exp (-1 - ((u + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-1 - (u : ℂ) * Complex.I) := by
    rw [show (-1 - ((u + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        (-1 - (u : ℂ) * Complex.I) + (-(2 * Real.pi * Complex.I)) by push_cast; ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
  simp only [periodicFactor_def, hexp]

/-- Every derivative of `periodicFactor` is uniformly bounded on `ℝ`. -/
theorem exists_bound_iteratedDeriv_periodicFactor (n : ℕ) :
    ∃ C : ℝ, ∀ u : ℝ, ‖iteratedDeriv n periodicFactor u‖ ≤ C := by
  have hper : Function.Periodic (iteratedDeriv n periodicFactor) (2 * Real.pi) := fun u ↦ by
    have hsh := congrFun (iteratedDeriv_comp_add_const n periodicFactor (2 * Real.pi)) u
    simpa [funext periodic_periodicFactor] using hsh.symm
  obtain ⟨u₀, _, hu₀⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
    (contDiff_periodicFactor.continuous_iteratedDeriv n (by simp)).norm.continuousOn
  refine ⟨‖iteratedDeriv n periodicFactor u₀‖, fun u ↦ ?_⟩
  obtain ⟨v, hv, heq⟩ := hper.exists_mem_Ico₀ (by positivity) u
  rw [heq]; exact hu₀ (Set.Ico_subset_Icc_self hv)

/-- `sharpKernel` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_sharpKernel : ContDiff ℝ ∞ sharpKernel :=
  (Complex.ofRealCLM.contDiff.comp contDiff_logisticWeight).mul contDiff_periodicFactor

/-! ### Rapid Decay of Exponentially Weighted Logistic and Sharp Kernels -/

private lemma exp_mul_logisticWeight_le_exp_neg_abs (σ x : ℝ) :
    Real.exp (σ * x) * logisticWeight x ≤ Real.exp (-(min σ (1 - σ)) * |x|) := by
  rw [logisticWeight_def, ← div_eq_mul_inv]
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    have h1 : Real.exp (σ * x) / (1 + Real.exp x) ≤ Real.exp (-(1 - σ) * x) :=
      (div_le_div_of_nonneg_left (Real.exp_nonneg _) (Real.exp_pos x) (by linarith)).trans_eq
        (by rw [← Real.exp_sub]; congr 1; ring)
    exact h1.trans (Real.exp_le_exp.mpr (by nlinarith [min_le_right σ (1 - σ)]))
  · push Not at hx; rw [abs_of_neg hx]
    exact (div_le_self (Real.exp_nonneg _) (by linarith [Real.exp_pos x])).trans
      (Real.exp_le_exp.mpr (by nlinarith [min_le_left σ (1 - σ)]))

private lemma one_add_abs_pow_mul_exp_neg_le (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, (1 + |x|) ^ k * Real.exp (-c * |x|) ≤ C := by
  refine ⟨Real.exp c * ((k.factorial : ℝ) / c ^ k), by positivity, fun x ↦ ?_⟩
  have hpow := Real.pow_div_factorial_le_exp (c * (1 + |x|)) (by positivity) k
  have hmul : (1 + |x|) ^ k ≤ ((k.factorial : ℝ) / c ^ k) * Real.exp (c * (1 + |x|)) := by
    rw [mul_pow] at hpow
    have h1 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp hpow
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hc k)]; linarith
  calc (1 + |x|) ^ k * Real.exp (-c * |x|)
      ≤ ((k.factorial : ℝ) / c ^ k) * Real.exp (c * (1 + |x|)) * Real.exp (-c * |x|) :=
        mul_le_mul_of_nonneg_right hmul (Real.exp_nonneg _)
    _ = Real.exp c * ((k.factorial : ℝ) / c ^ k) := by
        rw [mul_assoc, ← Real.exp_add, show c * (1 + |x|) + -c * |x| = c by ring, mul_comm]

private noncomputable def logisticBasis (σ : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  Real.exp ((σ + (j : ℝ)) * x) * (logisticWeight x) ^ (j + 1)

private lemma hasDerivAt_logisticWeight (x : ℝ) :
    HasDerivAt logisticWeight (-Real.exp x * (logisticWeight x) ^ 2) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp t) (Real.exp x) x := by
    simpa only [zero_add] using (hasDerivAt_const x (1 : ℝ)).fun_add (Real.hasDerivAt_exp x)
  have hne : 1 + Real.exp x ≠ 0 := ne_of_gt (by positivity)
  have heq : -Real.exp x / (1 + Real.exp x) ^ 2 = -Real.exp x * (logisticWeight x) ^ 2 := by
    rw [logisticWeight_def]; field_simp
  rw [← heq]; exact h1.inv hne

private lemma hasDerivAt_logisticBasis (σ : ℝ) (j : ℕ) (x : ℝ) :
    HasDerivAt (logisticBasis σ j)
      ((σ + (j : ℝ)) * logisticBasis σ j x - ((j + 1 : ℕ) : ℝ) * logisticBasis σ (j + 1) x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp ((σ + (j : ℝ)) * t))
      ((σ + (j : ℝ)) * Real.exp ((σ + (j : ℝ)) * x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul (σ + (j : ℝ))).exp
  have h2 : HasDerivAt (fun t : ℝ ↦ (logisticWeight t) ^ (j + 1))
      (((j + 1 : ℕ) : ℝ) * (logisticWeight x) ^ j * (-Real.exp x * (logisticWeight x) ^ 2)) x := by
    simpa only [Nat.add_sub_cancel] using (hasDerivAt_logisticWeight x).fun_pow (j + 1)
  have hmul : HasDerivAt (logisticBasis σ j)
      ((σ + (j : ℝ)) * Real.exp ((σ + (j : ℝ)) * x) * (logisticWeight x) ^ (j + 1) +
        Real.exp ((σ + (j : ℝ)) * x) * (((j + 1 : ℕ) : ℝ) * (logisticWeight x) ^ j *
          (-Real.exp x * (logisticWeight x) ^ 2))) x := h1.fun_mul h2
  convert hmul using 1
  simp only [logisticBasis, Nat.cast_add, Nat.cast_one]
  rw [show Real.exp ((σ + ((j : ℝ) + 1)) * x) = Real.exp ((σ + (j : ℝ)) * x) * Real.exp x by
    rw [← Real.exp_add]; congr 1; ring]; ring

private lemma logisticBasis_le_zero (σ : ℝ) (j : ℕ) (x : ℝ) :
    logisticBasis σ j x ≤ Real.exp (σ * x) * logisticWeight x := by
  have hsplit : logisticBasis σ j x =
      (Real.exp (σ * x) * logisticWeight x) * (Real.exp x * logisticWeight x) ^ j := by
    simp only [logisticBasis]; rw [mul_pow, ← Real.exp_nat_mul, pow_succ']
    rw [show Real.exp ((σ + (j : ℝ)) * x) = Real.exp (σ * x) * Real.exp ((j : ℝ) * x) by
      rw [← Real.exp_add]; congr 1; ring]; ring
  rw [hsplit]
  have hnn : 0 ≤ Real.exp x * logisticWeight x :=
    mul_nonneg (Real.exp_nonneg _) (le_of_lt (logisticWeight_pos x))
  simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ hnn (exp_mul_logisticWeight_le_one x))
    (mul_nonneg (Real.exp_nonneg _) (le_of_lt (logisticWeight_pos x)))

private lemma iteratedDeriv_logisticBasis_eq_sum (σ : ℝ) (n : ℕ) :
    ∃ c : Fin (n + 1) → ℝ, ∀ x : ℝ,
      iteratedDeriv n (fun t : ℝ ↦ Real.exp (σ * t) * logisticWeight t) x =
        ∑ j : Fin (n + 1), c j * logisticBasis σ j.1 x := by
  induction n with
  | zero => exact ⟨fun _ ↦ 1, fun x ↦ by simp [logisticBasis]⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    let c' : Fin (n + 2) → ℝ := fun k ↦
      (if hk : k.1 < n + 1 then c ⟨k.1, hk⟩ * (σ + (k.1 : ℝ)) else 0) -
      (if hk0 : 0 < k.1 then c ⟨k.1 - 1, by omega⟩ * (k.1 : ℝ) else 0)
    refine ⟨c', fun x ↦ ?_⟩
    rw [iteratedDeriv_succ, funext hc]
    have hd := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      (hasDerivAt_logisticBasis σ j.1 x).const_mul (c j)
    rw [hd.deriv]; simp only [mul_sub, Finset.sum_sub_distrib, c', sub_mul]
    congr 1
    · symm; rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false,
        zero_mul, add_zero]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · symm; rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add,
        Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For every `σ ∈ (0, 1)` and `k, n : ℕ`, the `n`-th derivative of
`x ↦ Real.exp (σ * x) * logisticWeight x` decays faster than `(1 + |x|)⁻ᵏ`. -/
theorem exp_mul_logisticWeight_rapidDecay {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (k n : ℕ) :
    ∃ C : ℝ, ∀ u : ℝ,
      (1 + |u|) ^ k *
        ‖iteratedDeriv n (fun x : ℝ ↦ Real.exp (σ * x) * logisticWeight x) u‖ ≤ C := by
  obtain ⟨c, hc⟩ := iteratedDeriv_logisticBasis_eq_sum σ n
  obtain ⟨B, _, hB⟩ := one_add_abs_pow_mul_exp_neg_le k (lt_min hσ.1 (sub_pos.mpr hσ.2))
  refine ⟨(∑ j : Fin (n + 1), |c j|) * B, fun u ↦ ?_⟩
  have hnorm : ‖iteratedDeriv n (fun x : ℝ ↦ Real.exp (σ * x) * logisticWeight x) u‖ ≤
      (∑ j : Fin (n + 1), |c j|) * Real.exp (-(min σ (1 - σ)) * |u|) := by
    rw [hc u]
    calc ‖∑ j : Fin (n + 1), c j * logisticBasis σ j.1 u‖
        ≤ ∑ j : Fin (n + 1), ‖c j * logisticBasis σ j.1 u‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin (n + 1), |c j| * Real.exp (-(min σ (1 - σ)) * |u|) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hnn : 0 ≤ logisticBasis σ j.1 u :=
            mul_nonneg (Real.exp_nonneg _) (pow_nonneg (le_of_lt (logisticWeight_pos u)) _)
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_left
            ((logisticBasis_le_zero σ j.1 u).trans (exp_mul_logisticWeight_le_exp_neg_abs σ u))
            (abs_nonneg _)
      _ = (∑ j : Fin (n + 1), |c j|) * Real.exp (-(min σ (1 - σ)) * |u|) := by rw [← Finset.sum_mul]
  calc (1 + |u|) ^ k * ‖iteratedDeriv n (fun x : ℝ ↦ Real.exp (σ * x) * logisticWeight x) u‖
      ≤ (1 + |u|) ^ k * ((∑ j : Fin (n + 1), |c j|) * Real.exp (-(min σ (1 - σ)) * |u|)) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = (∑ j : Fin (n + 1), |c j|) * ((1 + |u|) ^ k * Real.exp (-(min σ (1 - σ)) * |u|)) := by ring
    _ ≤ (∑ j : Fin (n + 1), |c j|) * B :=
        mul_le_mul_of_nonneg_left (hB u) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

private lemma iteratedDeriv_ofReal_comp (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ (f t : ℂ)) x = ((iteratedDeriv n f x : ℝ) : ℂ) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, funext ih]
    by_cases hd : DifferentiableAt ℝ (iteratedDeriv n f) x
    · exact hd.hasDerivAt.ofReal_comp.deriv
    · have hd' : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ ((iteratedDeriv n f t : ℝ) : ℂ)) x :=
        fun h ↦ hd (Complex.reCLM.differentiableAt.comp x h)
      rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd',
        Complex.ofReal_zero]

/-- For every `σ ∈ (0, 1)` and `k, n : ℕ`, the `n`-th derivative of
`x ↦ (Real.exp (σ * x) : ℂ) * sharpKernel x` decays faster than `(1 + |x|)⁻ᵏ`. -/
theorem exp_mul_sharpKernel_rapidDecay {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (k n : ℕ) :
    ∃ C : ℝ, ∀ u : ℝ,
      (1 + |u|) ^ k *
        ‖iteratedDeriv n (fun x : ℝ ↦ (Real.exp (σ * x) : ℂ) * sharpKernel x) u‖ ≤ C := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (σ * x) * logisticWeight x
  have hg_c : ContDiff ℝ ∞ (fun x : ℝ ↦ (g x : ℂ)) := Complex.ofRealCLM.contDiff.comp
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul contDiff_logisticWeight)
  rw [show (fun x : ℝ ↦ (Real.exp (σ * x) : ℂ) * sharpKernel x) =
      fun x : ℝ ↦ (g x : ℂ) * periodicFactor x from
    funext fun x ↦ by simp [g, sharpKernel_def, mul_assoc]]
  have hA_ex : ∀ i : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ u : ℝ, (1 + |u|) ^ k * ‖iteratedDeriv i g u‖ ≤ A :=
    fun i ↦ let ⟨A, hA⟩ := exp_mul_logisticWeight_rapidDecay hσ k i
      ⟨max A 0, le_max_right _ _, fun u ↦ (hA u).trans (le_max_left _ _)⟩
  have hB_ex : ∀ i : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, ‖iteratedDeriv i periodicFactor u‖ ≤ B :=
    fun i ↦ let ⟨B, hB⟩ := exists_bound_iteratedDeriv_periodicFactor i
      ⟨max B 0, le_max_right _ _, fun u ↦ (hB u).trans (le_max_left _ _)⟩
  choose A hA_nn hA using hA_ex
  choose B _ hB using hB_ex
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A i * B (n - i), fun u ↦ ?_⟩
  rw [iteratedDeriv_fun_mul (hg_c.of_le (by simp)).contDiffAt
    (contDiff_periodicFactor.of_le (by simp)).contDiffAt]
  calc (1 + |u|) ^ k *
        ‖∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) * iteratedDeriv i (fun x : ℝ ↦ (g x : ℂ)) u *
          iteratedDeriv (n - i) periodicFactor u‖
      ≤ ∑ i ∈ Finset.range (n + 1), (1 + |u|) ^ k *
          ‖(n.choose i : ℂ) * iteratedDeriv i (fun x : ℝ ↦ (g x : ℂ)) u *
            iteratedDeriv (n - i) periodicFactor u‖ := by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A i * B (n - i) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_natCast, iteratedDeriv_ofReal_comp, Complex.norm_real]
        have hch : (0 : ℝ) ≤ (n.choose i : ℝ) := Nat.cast_nonneg _
        calc (1 + |u|) ^ k * ((n.choose i : ℝ) * ‖iteratedDeriv i g u‖ *
              ‖iteratedDeriv (n - i) periodicFactor u‖)
            = (n.choose i : ℝ) * ((1 + |u|) ^ k * ‖iteratedDeriv i g u‖) *
                ‖iteratedDeriv (n - i) periodicFactor u‖ := by ring
          _ ≤ (n.choose i : ℝ) * A i * B (n - i) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hA i u) hch) (hB (n - i) u)
                (norm_nonneg _) (mul_nonneg hch (hA_nn i))

/-! ### Integrability, Series Decomposition, and Mellin Lower Bound -/

private lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : ℝ ↦ Real.exp (-c * |u|)) volume := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨(integrableOn_exp_mul_Iic hc 0).congr_fun
      (fun u hu ↦ by rw [abs_of_nonpos hu, neg_mul, mul_neg, neg_neg]) measurableSet_Iic,
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun
      (fun u hu ↦ by rw [abs_of_pos hu]) measurableSet_Ioi⟩

private noncomputable def weightedLogistic (σ u : ℝ) : ℝ :=
  Real.exp (σ * u) * logisticWeight u

private noncomputable def weightedLogisticDeriv (σ u : ℝ) : ℝ :=
  Real.exp (σ * u) * (σ - (1 - σ) * Real.exp u) * (logisticWeight u) ^ 2

private lemma continuous_weightedLogistic (σ : ℝ) : Continuous (weightedLogistic σ) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    contDiff_logisticWeight.continuous

private lemma continuous_weightedLogisticDeriv (σ : ℝ) : Continuous (weightedLogisticDeriv σ) :=
  ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (continuous_const.sub (continuous_const.mul Real.continuous_exp))).mul
    (contDiff_logisticWeight.continuous.pow 2)

private lemma weightedLogistic_nonneg (σ u : ℝ) : 0 ≤ weightedLogistic σ u :=
  mul_nonneg (Real.exp_nonneg _) (le_of_lt (logisticWeight_pos u))

private lemma integrable_weightedLogistic {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (weightedLogistic σ) volume :=
  (integrable_exp_neg_mul_abs (lt_min hσ.1 (sub_pos.mpr hσ.2))).mono'
    (continuous_weightedLogistic σ).aestronglyMeasurable (Eventually.of_forall fun u ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (weightedLogistic_nonneg σ u)]
      exact exp_mul_logisticWeight_le_exp_neg_abs σ u)

/-- For every `σ ∈ (0, 1)` and `y : ℝ`, the Mellin integrand
`u ↦ exp ((σ + i y) * u) * sharpKernel u` is Lebesgue integrable on `ℝ`. -/
theorem integrable_cexp_mul_sharpKernel {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (y : ℝ) :
    Integrable
      (fun u : ℝ ↦ Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (u : ℂ)) * sharpKernel u)
      volume := by
  obtain ⟨B, hB⟩ := exists_bound_iteratedDeriv_periodicFactor 0
  have hcont : Continuous (fun u : ℝ ↦
      Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (u : ℂ)) * sharpKernel u) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      contDiff_sharpKernel.continuous
  refine ((integrable_weightedLogistic hσ).const_mul (max B 0)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
  have hnorm_e : ‖Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (u : ℂ))‖ = Real.exp (σ * u) := by
    rw [Complex.norm_exp]; congr 1; simp [mul_comm]
  have hper : ‖periodicFactor u‖ ≤ max B 0 :=
    (by simpa only [iteratedDeriv_zero] using hB u : ‖periodicFactor u‖ ≤ B).trans (le_max_left _ _)
  rw [sharpKernel_def, norm_mul, norm_mul, hnorm_e, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (le_of_lt (logisticWeight_pos u)), ← mul_assoc, mul_comm (max B 0)]
  exact mul_le_mul_of_nonneg_left hper (weightedLogistic_nonneg σ u)

private lemma periodicFactor_eq_tsum (u : ℝ) :
    periodicFactor u =
      ∑' n : ℕ, Complex.exp (-((n + 1 : ℕ) : ℂ) - ((n + 1 : ℕ) : ℂ) * (u : ℂ) * Complex.I) := by
  let z : ℂ := Complex.exp (-1 - (u : ℂ) * Complex.I)
  have hmul : HasSum (fun n : ℕ ↦ z * z ^ n) (z * (1 - z)⁻¹) :=
    (hasSum_geometric_of_norm_lt_one (norm_cexp_neg_one_sub_mul_I_lt_one u)).mul_left z
  have hterm : ∀ n : ℕ,
      z * z ^ n = Complex.exp (-((n + 1 : ℕ) : ℂ) - ((n + 1 : ℕ) : ℂ) * (u : ℂ) * Complex.I) :=
    fun n ↦ by
      rw [← pow_succ']; change Complex.exp (-1 - (u : ℂ) * Complex.I) ^ (n + 1) = _
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [hterm] at hmul; rw [periodicFactor_def, div_eq_mul_inv]; exact hmul.tsum_eq.symm

private lemma integral_weightedLogistic_ge {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) :
    (2 * σ)⁻¹ ≤ ∫ u : ℝ, weightedLogistic σ u := by
  have hint := integrable_weightedLogistic hσ
  have hsplit := setIntegral_le_integral (s := Set.Iic 0) hint
    (Eventually.of_forall (weightedLogistic_nonneg σ))
  have hlow : ∫ u : ℝ in Set.Iic 0, (2 : ℝ)⁻¹ * Real.exp (σ * u) ≤
      ∫ u : ℝ in Set.Iic 0, weightedLogistic σ u :=
    setIntegral_mono_on ((integrableOn_exp_mul_Iic hσ.1 0).const_mul (2 : ℝ)⁻¹)
      hint.integrableOn measurableSet_Iic fun u hu ↦ by
        rw [weightedLogistic, mul_comm]
        exact mul_le_mul_of_nonneg_left
          (inv_anti₀ (by positivity) (by linarith [Real.exp_le_one_iff.mpr hu])) (Real.exp_nonneg _)
  have hval : ∫ u : ℝ in Set.Iic 0, (2 : ℝ)⁻¹ * Real.exp (σ * u) = (2 * σ)⁻¹ := by
    rw [integral_const_mul, integral_exp_mul_Iic hσ.1 0, mul_zero, Real.exp_zero, one_div,
      mul_inv_rev, mul_comm]
  linarith

private lemma hasDerivAt_weightedLogistic (σ u : ℝ) :
    HasDerivAt (weightedLogistic σ) (weightedLogisticDeriv σ u) u := by
  have h0 := hasDerivAt_logisticBasis σ 0 u
  rw [show logisticBasis σ 0 = weightedLogistic σ from
    funext fun t ↦ by simp [logisticBasis, weightedLogistic]] at h0
  convert h0 using 1
  simp only [logisticBasis, weightedLogistic, weightedLogisticDeriv, Nat.cast_zero, add_zero,
    Nat.cast_one, one_mul, zero_add]
  rw [show Real.exp ((σ + 1) * u) = Real.exp (σ * u) * Real.exp u by
    rw [← Real.exp_add]; congr 1; ring, logisticWeight_def, inv_pow]
  have hne : 1 + Real.exp u ≠ 0 := ne_of_gt (by positivity)
  field_simp; ring

private lemma integrable_weightedLogisticDeriv {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (weightedLogisticDeriv σ) volume := by
  refine ((integrable_exp_neg_mul_abs (lt_min hσ.1 (sub_pos.mpr hσ.2))).const_mul 2).mono'
    (continuous_weightedLogisticDeriv σ).aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
  have h1 : weightedLogisticDeriv σ u = weightedLogistic σ u *
      (σ * logisticWeight u - (1 - σ) * (Real.exp u * logisticWeight u)) := by
    simp only [weightedLogistic, weightedLogisticDeriv]; ring
  rw [h1, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (weightedLogistic_nonneg σ u)]
  have hσ_le : |σ * logisticWeight u| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hσ.1.le (le_of_lt (logisticWeight_pos u)))]
    exact (mul_le_mul_of_nonneg_left (logisticWeight_le_one u) hσ.1.le).trans (by linarith [hσ.2])
  have h1σ_le : |(1 - σ) * (Real.exp u * logisticWeight u)| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg (by linarith [hσ.2])
      (mul_nonneg (Real.exp_nonneg _) (le_of_lt (logisticWeight_pos u))))]
    exact (mul_le_mul_of_nonneg_left (exp_mul_logisticWeight_le_one u) (by linarith [hσ.2])).trans
      (by linarith [hσ.1])
  rw [mul_comm (2 : ℝ)]
  exact mul_le_mul (exp_mul_logisticWeight_le_exp_neg_abs σ u)
    ((abs_sub _ _).trans (by linarith)) (abs_nonneg _) (Real.exp_nonneg _)

private lemma integral_abs_weightedLogisticDeriv_le_two {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ u : ℝ, |weightedLogisticDeriv σ u| ≤ 2 := by
  let u₀ : ℝ := Real.log (σ / (1 - σ))
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ.2
  have hexp_u₀ : Real.exp u₀ = σ / (1 - σ) := Real.exp_log (div_pos hσ.1 h1σ)
  have hint := integrable_weightedLogisticDeriv hσ
  have htend : ∀ {l : Filter ℝ}, Tendsto (fun u : ℝ ↦ |u|) l atTop →
      Tendsto (weightedLogistic σ) l (𝓝 0) := fun hl ↦
    squeeze_zero (weightedLogistic_nonneg σ) (exp_mul_logisticWeight_le_exp_neg_abs σ)
      (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (lt_min hσ.1 h1σ)) hl))
  have hsplit : ∫ u : ℝ, |weightedLogisticDeriv σ u| =
      (∫ u : ℝ in Set.Iic u₀, |weightedLogisticDeriv σ u|) +
        ∫ u : ℝ in Set.Ioi u₀, |weightedLogisticDeriv σ u| := by
    rw [← Set.compl_Iic, integral_add_compl measurableSet_Iic hint.abs]
  have hleft : ∫ u : ℝ in Set.Iic u₀, |weightedLogisticDeriv σ u| =
      ∫ u : ℝ in Set.Iic u₀, weightedLogisticDeriv σ u :=
    setIntegral_congr_fun measurableSet_Iic fun u hu ↦ by
      have h1 := mul_le_mul_of_nonneg_left (hexp_u₀ ▸ Real.exp_le_exp.mpr hu) h1σ.le
      rw [mul_div_cancel₀ _ (ne_of_gt h1σ)] at h1
      exact abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (by linarith)) (sq_nonneg _))
  have hright : ∫ u : ℝ in Set.Ioi u₀, |weightedLogisticDeriv σ u| =
      -∫ u : ℝ in Set.Ioi u₀, weightedLogisticDeriv σ u := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have h1 := mul_le_mul_of_nonneg_left (hexp_u₀ ▸ Real.exp_le_exp.mpr hu.le) h1σ.le
    rw [mul_div_cancel₀ _ (ne_of_gt h1σ)] at h1
    exact abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by linarith)) (sq_nonneg _))
  have hfl : ∫ u : ℝ in Set.Iic u₀, weightedLogisticDeriv σ u = weightedLogistic σ u₀ := by
    simpa using integral_Iic_of_hasDerivAt_of_tendsto' (a := u₀)
      (fun u _ ↦ hasDerivAt_weightedLogistic σ u) hint.integrableOn
      (htend tendsto_abs_atBot_atTop)
  have hfr : ∫ u : ℝ in Set.Ioi u₀, weightedLogisticDeriv σ u = -weightedLogistic σ u₀ := by
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto' (a := u₀)
      (fun u _ ↦ hasDerivAt_weightedLogistic σ u) hint.integrableOn
      (htend tendsto_abs_atTop_atTop)
  have hgu₀ : weightedLogistic σ u₀ ≤ 1 := (exp_mul_logisticWeight_le_exp_neg_abs σ u₀).trans
    (Real.exp_le_one_iff.mpr (by nlinarith [le_min hσ.1.le h1σ.le, abs_nonneg u₀]))
  rw [hsplit, hleft, hright, hfl, hfr, neg_neg]; linarith

private lemma norm_integral_oscillatory_le_two {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1)
    {k : ℤ} (hk : k ≠ 0) :
    ‖∫ u : ℝ, (weightedLogistic σ u : ℂ) * Complex.exp ((k : ℂ) * (u : ℂ) * Complex.I)‖ ≤ 2 := by
  let c : ℂ := (k : ℂ) * Complex.I
  have hv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))
      (c * Complex.exp (c * (x : ℂ))) x := fun x ↦ by
    simpa [mul_comm] using (by simpa using Complex.ofRealCLM.hasDerivAt.const_mul c :
      HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x).cexp
  have hnorm_osc : ∀ x : ℝ, ‖Complex.exp (c * (x : ℂ))‖ = 1 := fun x ↦ by
    rw [Complex.norm_exp, show (c * (x : ℂ)).re = 0 by simp [c], Real.exp_zero]
  have hosc_c : Continuous (fun x : ℝ ↦ Complex.exp (c * (x : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hint_g :
      Integrable (fun x : ℝ ↦ (weightedLogistic σ x : ℂ) * Complex.exp (c * (x : ℂ))) volume :=
    (integrable_weightedLogistic hσ).mono'
      ((Complex.continuous_ofReal.comp (continuous_weightedLogistic σ)).mul
        hosc_c).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
          rw [norm_mul, hnorm_osc, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (weightedLogistic_nonneg σ x)])
  have hint_g' :
      Integrable (fun x : ℝ ↦ (weightedLogisticDeriv σ x : ℂ) * Complex.exp (c * (x : ℂ))) volume :=
    (integrable_weightedLogisticDeriv hσ).norm.mono'
      ((Complex.continuous_ofReal.comp (continuous_weightedLogisticDeriv σ)).mul
        hosc_c).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
          rw [norm_mul, hnorm_osc, mul_one, Complex.norm_real])
  have hint_gv' : Integrable
      (fun x : ℝ ↦ (weightedLogistic σ x : ℂ) * (c * Complex.exp (c * (x : ℂ)))) volume := by
    rw [show (fun x : ℝ ↦ (weightedLogistic σ x : ℂ) * (c * Complex.exp (c * (x : ℂ)))) =
        fun x : ℝ ↦ c * ((weightedLogistic σ x : ℂ) * Complex.exp (c * (x : ℂ))) from
      funext fun x ↦ by ring]
    exact hint_g.const_mul c
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ ↦ (hasDerivAt_weightedLogistic σ x).ofReal_comp) (fun x _ ↦ hv x)
    hint_gv' hint_g' hint_g
  have hcmul : ∫ x : ℝ, (weightedLogistic σ x : ℂ) * (c * Complex.exp (c * (x : ℂ))) =
      c * ∫ x : ℝ, (weightedLogistic σ x : ℂ) * Complex.exp (c * (x : ℂ)) := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  have hc_ge : (1 : ℝ) ≤ ‖c‖ := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hk
  rw [show (fun u : ℝ ↦ (weightedLogistic σ u : ℂ) * Complex.exp ((k : ℂ) * (u : ℂ) * Complex.I)) =
      fun u : ℝ ↦ (weightedLogistic σ u : ℂ) * Complex.exp (c * (u : ℂ)) from
    funext fun u ↦ by congr 2; simp only [c]; ring]
  calc ‖∫ u : ℝ, (weightedLogistic σ u : ℂ) * Complex.exp (c * (u : ℂ))‖
      ≤ ‖c‖ * ‖∫ u : ℝ, (weightedLogistic σ u : ℂ) * Complex.exp (c * (u : ℂ))‖ :=
        le_mul_of_one_le_left (norm_nonneg _) hc_ge
    _ = ‖∫ u : ℝ, (weightedLogisticDeriv σ u : ℂ) * Complex.exp (c * (u : ℂ))‖ := by
        rw [← norm_mul, ← hcmul, hibp, norm_neg]
    _ ≤ ∫ u : ℝ, ‖(weightedLogisticDeriv σ u : ℂ) * Complex.exp (c * (u : ℂ))‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ u : ℝ, |weightedLogisticDeriv σ u| := by
        congr 1; funext u; rw [norm_mul, hnorm_osc, mul_one, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ 2 := integral_abs_weightedLogisticDeriv_le_two hσ

private lemma summable_and_tsum_exp_neg_nat_succ :
    Summable (fun n : ℕ ↦ Real.exp (-((n + 1 : ℕ) : ℝ))) ∧
      (∑' n : ℕ, Real.exp (-((n + 1 : ℕ) : ℝ))) = (Real.exp 1 - 1)⁻¹ := by
  have hr_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  rw [show (fun n : ℕ ↦ Real.exp (-((n + 1 : ℕ) : ℝ))) =
      fun n : ℕ ↦ Real.exp (-1) * (Real.exp (-1)) ^ n from funext fun n ↦ by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring]
  refine ⟨(summable_geometric_of_lt_one (Real.exp_nonneg _) hr_lt).mul_left _, ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _) hr_lt, Real.exp_neg]
  have he : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
  have he1 : Real.exp 1 - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one))
  field_simp

/-- Quantitative lower bound for the Mellin integral of `sharpKernel` at `s = σ + i N`
for every integer `N ≥ 1` and `σ ∈ (0, 1)`. -/
theorem norm_integral_cexp_mul_sharpKernel_ge {N : ℕ} (hN : 1 ≤ N)
    {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) :
    Real.exp (-(N : ℝ)) / (2 * σ) - 2 / (Real.exp 1 - 1) ≤
      ‖∫ u : ℝ,
        Complex.exp (((σ : ℂ) + (N : ℂ) * Complex.I) * (u : ℂ)) * sharpKernel u‖ := by
  let F : ℕ → ℝ → ℂ := fun n u ↦ Complex.exp (-((n + 1 : ℕ) : ℂ)) * ((weightedLogistic σ u : ℂ) *
    Complex.exp ((((N : ℤ) - ((n + 1 : ℕ) : ℤ) : ℤ) : ℂ) * (u : ℂ) * Complex.I))
  have hdecomp : ∀ u : ℝ,
      Complex.exp (((σ : ℂ) + (N : ℂ) * Complex.I) * (u : ℂ)) * sharpKernel u =
        ∑' n : ℕ, F n u := fun u ↦ by
    rw [sharpKernel_def, periodicFactor_eq_tsum, ← mul_assoc, ← tsum_mul_left]
    congr 1; funext n; simp only [F, weightedLogistic, Complex.ofReal_mul, Complex.ofReal_exp]
    have hexp : Complex.exp (((σ : ℂ) + (N : ℂ) * Complex.I) * (u : ℂ)) *
        Complex.exp (-((n + 1 : ℕ) : ℂ) - ((n + 1 : ℕ) : ℂ) * (u : ℂ) * Complex.I) =
        Complex.exp (-((n + 1 : ℕ) : ℂ)) * Complex.exp ((σ : ℂ) * (u : ℂ)) *
          Complex.exp ((((N : ℤ) - ((n + 1 : ℕ) : ℤ) : ℤ) : ℂ) * (u : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination (logisticWeight u : ℂ) * hexp
  have hnorm_F : ∀ n u, ‖F n u‖ = Real.exp (-((n + 1 : ℕ) : ℝ)) * weightedLogistic σ u :=
    fun n u ↦ by
      simp only [F, norm_mul, Complex.norm_exp, Complex.norm_real]
      rw [show (-((n + 1 : ℕ) : ℂ)).re = -((n + 1 : ℕ) : ℝ) by simp,
        show ((((N : ℤ) - ((n + 1 : ℕ) : ℤ) : ℤ) : ℂ) * (u : ℂ) * Complex.I).re = 0 by simp,
        Real.exp_zero, mul_one, Real.norm_eq_abs, abs_of_nonneg (weightedLogistic_nonneg σ u)]
  have hF_int : ∀ n : ℕ, Integrable (F n) volume := fun n ↦
    ((integrable_weightedLogistic hσ).const_mul _).mono'
      (continuous_const.mul ((Complex.continuous_ofReal.comp
        (continuous_weightedLogistic σ)).mul (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul
            continuous_const)))).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ le_of_eq (hnorm_F n u))
  obtain ⟨hsum_exp, htsum_exp⟩ := summable_and_tsum_exp_neg_nat_succ
  have hF_sum_norm : Summable (fun n : ℕ ↦ ∫ u : ℝ, ‖F n u‖) := by
    rw [show (fun n : ℕ ↦ ∫ u : ℝ, ‖F n u‖) =
        fun n : ℕ ↦ Real.exp (-((n + 1 : ℕ) : ℝ)) * ∫ u : ℝ, weightedLogistic σ u from
      funext fun n ↦ by simp_rw [hnorm_F n]; exact integral_const_mul _ _]
    exact hsum_exp.mul_right _
  have htsum_eq :
      (∫ u : ℝ, Complex.exp (((σ : ℂ) + (N : ℂ) * Complex.I) * (u : ℂ)) * sharpKernel u) =
        ∑' n : ℕ, ∫ u : ℝ, F n u := by
    simp_rw [hdecomp]; exact (integral_tsum_of_summable_integral_norm hF_int hF_sum_norm).symm
  have hF_sum : Summable (fun n : ℕ ↦ ∫ u : ℝ, F n u) :=
    hF_sum_norm.of_norm_bounded fun _ ↦ norm_integral_le_integral_norm _
  have hmain_ge : Real.exp (-(N : ℝ)) / (2 * σ) ≤ ‖∫ u : ℝ, F (N - 1) u‖ := by
    have hterm_eq : ∫ u : ℝ, F (N - 1) u =
        Complex.exp (-(N : ℂ)) * ((∫ u : ℝ, weightedLogistic σ u : ℝ) : ℂ) := by
      simp only [F, Nat.sub_add_cancel hN, sub_self, Int.cast_zero, zero_mul, Complex.exp_zero,
        mul_one]
      rw [integral_const_mul]; congr 1; exact integral_ofReal (𝕜 := ℂ) (f := weightedLogistic σ)
    rw [hterm_eq, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      show (-(N : ℂ)).re = -(N : ℝ) by simp,
      abs_of_nonneg (integral_nonneg (weightedLogistic_nonneg σ)), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (integral_weightedLogistic_ge hσ) (Real.exp_nonneg _)
  let rem : ℕ → ℂ := fun n ↦ if n = N - 1 then 0 else ∫ u : ℝ, F n u
  have hrem_bound : ∀ n : ℕ, ‖rem n‖ ≤ 2 * Real.exp (-((n + 1 : ℕ) : ℝ)) := fun n ↦ by
    by_cases hn : n = N - 1
    · simp only [rem, hn, ↓reduceIte, norm_zero]; positivity
    · simp only [rem, hn, ↓reduceIte]
      have hk : (N : ℤ) - ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
      rw [show ∫ u : ℝ, F n u = Complex.exp (-((n + 1 : ℕ) : ℂ)) *
            ∫ u : ℝ, (weightedLogistic σ u : ℂ) *
              Complex.exp ((((N : ℤ) - ((n + 1 : ℕ) : ℤ) : ℤ) : ℂ) * (u : ℂ) * Complex.I) from
          integral_const_mul _ _,
        norm_mul, Complex.norm_exp, show (-((n + 1 : ℕ) : ℂ)).re = -((n + 1 : ℕ) : ℝ) by simp,
        mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_integral_oscillatory_le_two hσ hk) (Real.exp_nonneg _)
  have hrem_sum_le : ‖∑' n : ℕ, rem n‖ ≤ 2 / (Real.exp 1 - 1) := by
    have hrem_norm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      hrem_bound (hsum_exp.mul_left 2)
    calc ‖∑' n : ℕ, rem n‖ ≤ ∑' n : ℕ, ‖rem n‖ := norm_tsum_le_tsum_norm hrem_norm_sum
      _ ≤ ∑' n : ℕ, 2 * Real.exp (-((n + 1 : ℕ) : ℝ)) :=
          hrem_norm_sum.tsum_le_tsum hrem_bound (hsum_exp.mul_left 2)
      _ = 2 / (Real.exp 1 - 1) := by rw [tsum_mul_left, htsum_exp, div_eq_mul_inv]
  rw [htsum_eq, hF_sum.tsum_eq_add_tsum_ite (N - 1)]
  have htri := norm_add_le ((∫ u : ℝ, F (N - 1) u) + ∑' n : ℕ, rem n) (-(∑' n : ℕ, rem n))
  rw [add_neg_cancel_right, norm_neg] at htri; linarith

/-- For every `C > 0` and `M₀ > 0`, the Mellin integral of `sharpKernel` violates the decay bound
`C / ‖s‖` at some point `s = σ + i N` (`1 ≤ N`, `σ ∈ (0, 1)`) with `M₀ ≤ ‖s‖`. -/
theorem exists_sharpKernel_violation {C M₀ : ℝ} (hC : 0 < C) (hM₀ : 0 < M₀) :
    ∃ (N : ℕ) (σ : ℝ), 1 ≤ N ∧ σ ∈ Set.Ioo (0 : ℝ) 1 ∧
      M₀ ≤ ‖(σ : ℂ) + (N : ℂ) * Complex.I‖ ∧
      C / ‖(σ : ℂ) + (N : ℂ) * Complex.I‖ <
        ‖∫ u : ℝ,
          Complex.exp (((σ : ℂ) + (N : ℂ) * Complex.I) * (u : ℂ)) * sharpKernel u‖ := by
  let N : ℕ := max 1 (Nat.ceil M₀)
  have hN : 1 ≤ N := le_max_left _ _
  have hNM₀ : M₀ ≤ (N : ℝ) := (Nat.le_ceil M₀).trans (Nat.cast_le.mpr (le_max_right _ _))
  let K : ℝ := C / M₀ + 2 / (Real.exp 1 - 1) + 1
  have he1 : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  have hK : 0 < K := by positivity
  let σ : ℝ := min (2⁻¹ : ℝ) (Real.exp (-(N : ℝ)) / (2 * K))
  have hσ_mem : σ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num)⟩
  have hM₀_le : M₀ ≤ ‖(σ : ℂ) + (N : ℂ) * Complex.I‖ := by
    have him : ((σ : ℂ) + (N : ℂ) * Complex.I).im = (N : ℝ) := by simp
    exact hNM₀.trans <| (by rw [him, abs_of_nonneg (Nat.cast_nonneg N)] :
      (N : ℝ) = |((σ : ℂ) + (N : ℂ) * Complex.I).im|).trans_le (Complex.abs_im_le_norm _)
  have hfrac_le : C / ‖(σ : ℂ) + (N : ℂ) * Complex.I‖ ≤ C / M₀ :=
    div_le_div_of_nonneg_left hC.le hM₀ hM₀_le
  have hK_le : K ≤ Real.exp (-(N : ℝ)) / (2 * σ) := by
    have h : 2 * K * σ ≤ Real.exp (-(N : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left (min_le_right _ _ : σ ≤ Real.exp (-(N : ℝ)) / (2 * K))
        (show 0 ≤ 2 * K by positivity)
      rwa [mul_div_cancel₀ _ (show 2 * K ≠ 0 by positivity)] at h1
    rw [le_div_iff₀ (show 0 < 2 * σ by linarith [hσ_mem.1])]
    linarith
  have hlow := norm_integral_cexp_mul_sharpKernel_ge hN hσ_mem
  exact ⟨N, σ, hN, hσ_mem, hM₀_le, by linarith⟩

end SchwartzBruhat
