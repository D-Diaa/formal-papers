module

public import PaperLib.Optimization.Stochastic.ScenarioTheory.Exchangeability
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Beta Density Moments and Bernstein–Hausdorff Tail Identification

Bernstein–Hausdorff moment tail identification showing that a `[0, 1]`-valued random variable
matching the `Beta(d, K - d + 1)` survival moments `(K.choose d) / ((K + m).choose d)` for all
`m : ℕ` has exact tail probability `∑ i ∈ Finset.range d, C(K, i) * ε ^ i * (1 - ε) ^ (K - i)`.

## Main definitions

- `PaperLib.ScenarioTheory.betaDensity`: Beta density on `[0, 1]`.

## Main results

- `PaperLib.ScenarioTheory.betaDensity_integral_pow`,
  `PaperLib.ScenarioTheory.betaDensity_integral_zero_to`: Beta density moments and exact CDF
  binomial identity.
- `PaperLib.ScenarioTheory.measureReal_lt_eq_sum_choose_of_forall_integral_one_sub_pow`,
  `PaperLib.ScenarioTheory.measureReal_lt_eq_sum_choose_of_isLocalRule`: Bernstein–Hausdorff
  moment tail identification and scenario-theoretic exact binomial tail formula.

## References

- M. C. Campi and S. Garatti, *The Exact Feasibility of Randomized Solutions of Uncertain Convex
  Programs*, SIAM Journal on Optimization (2008), DOI `10.1137/07069821x`.
-/

public section

namespace PaperLib.ScenarioTheory

open scoped Topology
open MeasureTheory

section BetaMomentTail

/-- Beta$(d, K - d + 1)$ density on $[0, 1]$ for $t = 1 - \varepsilon$:
`betaDensity K d t = d * (K.choose d) * t ^ (K - d) * (1 - t) ^ (d - 1)`. -/
def betaDensity (K d : ℕ) (t : ℝ) : ℝ :=
  (d : ℝ) * (K.choose d : ℝ) * t ^ (K - d) * (1 - t) ^ (d - 1)

lemma betaDensity_def (K d : ℕ) (t : ℝ) :
    betaDensity K d t = (d : ℝ) * (K.choose d : ℝ) * t ^ (K - d) * (1 - t) ^ (d - 1) := by rfl

@[simp, grind =]
lemma betaDensity_apply (K d : ℕ) (t : ℝ) :
    betaDensity K d t = (d : ℝ) * (K.choose d : ℝ) * t ^ (K - d) * (1 - t) ^ (d - 1) := by rfl

private lemma continuous_betaDensity (K d : ℕ) : Continuous (betaDensity K d) := by
  unfold betaDensity; fun_prop

private lemma betaDensity_nonneg {K d : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ betaDensity K d t := by
  have ht0 : 0 ≤ t := ht.1; have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  rw [betaDensity_apply]; positivity

private lemma beta_integral_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b =
      ((Nat.factorial a * Nat.factorial b : ℕ) : ℝ) / ((Nat.factorial (a + b + 1) : ℕ) : ℝ) := by
  have ha_pos : (0 : ℝ) < (Nat.factorial a : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos a)
  induction b with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero a), sub_zero,
      Nat.factorial_zero, Nat.add_zero]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  | succ b ih =>
    let F : ℝ → ℝ := fun t ↦ t ^ (a + 1) * (1 - t) ^ (b + 1)
    let f₁ : ℝ → ℝ := fun t ↦ (a + b + 2 : ℝ) * (t ^ a * (1 - t) ^ (b + 1))
    let f₂ : ℝ → ℝ := fun t ↦ (b + 1 : ℝ) * (t ^ a * (1 - t) ^ b)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (f₁ t - f₂ t) t := fun t _ ↦ by
      have ht1 : HasDerivAt (fun x : ℝ ↦ x ^ (a + 1)) (((a + 1 : ℕ) : ℝ) * t ^ a) t := by
        simpa using hasDerivAt_pow (a + 1) t
      have ht2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (b + 1))
          (((b + 1 : ℕ) : ℝ) * (1 - t) ^ b * (-1)) t :=
        (hasDerivAt_pow (b + 1) (1 - t)).comp t
          (by simpa using (hasDerivAt_id t).const_sub (1 : ℝ))
      convert ht1.mul ht2 using 1; simp only [f₁, f₂]; push_cast; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Continuous.sub (by fun_prop) (by fun_prop)).continuousOn).intervalIntegrable
    rw [show F 0 = 0 from by simp [F], show F 1 = 0 from by simp [F], sub_zero,
      intervalIntegral.integral_sub ((by fun_prop : Continuous f₁).intervalIntegrable _ _)
        ((by fun_prop : Continuous f₂).intervalIntegrable _ _)] at hftc
    have h1 : ∫ t in (0 : ℝ)..1, f₁ t =
        (a + b + 2 : ℝ) * ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ (b + 1) := by
      simp [f₁, intervalIntegral.integral_const_mul]
    have h2 : ∫ t in (0 : ℝ)..1, f₂ t = (b + 1 : ℝ) * ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b := by
      simp [f₂, intervalIntegral.integral_const_mul]
    rw [h1, h2, ih] at hftc
    have hab2_pos : (0 : ℝ) < (a + b + 2 : ℝ) := by positivity
    have hfact_pos : (0 : ℝ) < (Nat.factorial (a + b + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfact_succ : (Nat.factorial (a + (b + 1) + 1) : ℝ) =
        (a + b + 2 : ℝ) * (Nat.factorial (a + b + 1) : ℝ) := by
      rw [show a + (b + 1) + 1 = (a + b + 1) + 1 from by omega, Nat.factorial_succ, Nat.cast_mul]
      push_cast; ring
    have hb_succ : (Nat.factorial (b + 1) : ℝ) = (b + 1 : ℝ) * (Nat.factorial b : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    simp only [Nat.cast_mul] at hftc ⊢; rw [hfact_succ, hb_succ]; field_simp at hftc ⊢; linarith

/-- Moment identity for `betaDensity K d`: for `1 ≤ d ≤ K` and every `m : ℕ`,
`∫ t in Icc (0 : ℝ) 1, betaDensity K d t * t ^ m = (K.choose d : ℝ) / ((K + m).choose d : ℝ)`. -/
theorem betaDensity_integral_pow {K d : ℕ} (hd1 : 1 ≤ d) (hdK : d ≤ K) (m : ℕ) :
    ∫ t in Set.Icc (0 : ℝ) 1, betaDensity K d t * t ^ m =
      (K.choose d : ℝ) / ((K + m).choose d : ℝ) := by
  have heq_set : ∫ t in Set.Icc (0 : ℝ) 1, betaDensity K d t * t ^ m =
      ∫ t in (0 : ℝ)..1, (d : ℝ) * (K.choose d : ℝ) * (t ^ (K - d + m) * (1 - t) ^ (d - 1)) := by
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp only [betaDensity_apply, pow_add]; ring
  rw [heq_set, intervalIntegral.integral_const_mul,
    beta_integral_pow_mul_one_sub_pow (K - d + m) (d - 1)]
  have hfact_d : (d : ℝ) * (Nat.factorial (d - 1) : ℝ) = (Nat.factorial d : ℝ) := by
    exact_mod_cast Nat.mul_factorial_pred (Nat.pos_iff_ne_zero.mp hd1)
  have hchoose_fact : ((K + m).choose d : ℝ) *
      ((Nat.factorial d : ℝ) * (Nat.factorial (K + m - d) : ℝ)) =
      (Nat.factorial (K + m) : ℝ) := by
    rw [← mul_assoc]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial
      (hdK.trans (Nat.le_add_right K m))
  rw [show (K - d + m) + (d - 1) + 1 = K + m from by omega, ← hchoose_fact,
    show K + m - d = K - d + m from by omega]
  push_cast
  have hchoose_pos : (0 : ℝ) < ((K + m).choose d : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (hdK.trans (Nat.le_add_right K m)))
  have hd_pos : (0 : ℝ) < (Nat.factorial d : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hk_pos : (0 : ℝ) < (Nat.factorial (K - d + m) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  calc _ = (K.choose d : ℝ) * (Nat.factorial d : ℝ) * (Nat.factorial (K - d + m) : ℝ) /
          (((K + m).choose d : ℝ) * (Nat.factorial d : ℝ) * (Nat.factorial (K - d + m) : ℝ)) := by
          rw [← hfact_d]; ring
    _ = (K.choose d : ℝ) / ((K + m).choose d : ℝ) := by field_simp

/-- Exact CDF identity linking the Beta$(d, K - d + 1)$ integral on $[0, x]$ to the binomial tail
sum: for `d ≤ K` and every `x : ℝ`, `∫ t in (0 : ℝ)..x, betaDensity K d t` equals
`∑ i ∈ Finset.range d, (K.choose i : ℝ) * (1 - x) ^ i * x ^ (K - i)`. -/
theorem betaDensity_integral_zero_to {K d : ℕ} (hdK : d ≤ K) (x : ℝ) :
    ∫ t in (0 : ℝ)..x, betaDensity K d t =
      ∑ i ∈ Finset.range d, (K.choose i : ℝ) * (1 - x) ^ i * x ^ (K - i) := by
  let term : ℕ → ℝ → ℝ := fun i t ↦ (K.choose i : ℝ) * (1 - t) ^ i * t ^ (K - i)
  have hF0 : (∑ i ∈ Finset.range d, term i 0) = 0 := Finset.sum_eq_zero fun i hi ↦ by
    have hi_lt : i < K := (Finset.mem_range.mp hi).trans_le hdK
    simp [term, zero_pow (show K - i ≠ 0 by omega)]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun s ↦ ∑ i ∈ Finset.range d, term i s) (betaDensity K d t) t := fun t _ ↦ by
    let dterm : ℕ → ℝ → ℝ := fun i s ↦
      ((i + 1 : ℕ) : ℝ) * (K.choose (i + 1) : ℝ) * (1 - s) ^ i * s ^ (K - i - 1) -
        (i : ℝ) * (K.choose i : ℝ) * (1 - s) ^ (i - 1) * s ^ (K - i)
    have hterm : ∀ i ∈ Finset.range d, HasDerivAt (term i) (dterm i t) t := fun i _ ↦ by
      have hpow : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ i) ((i : ℝ) * (1 - t) ^ (i - 1) * (-1)) t :=
        (hasDerivAt_pow i (1 - t)).comp t
          (by simpa using (hasDerivAt_id t).const_sub (1 : ℝ))
      have h1 : HasDerivAt (fun s : ℝ ↦ (K.choose i : ℝ) * (1 - s) ^ i)
          (-(K.choose i : ℝ) * (i : ℝ) * (1 - t) ^ (i - 1)) t := by
        convert hpow.const_mul (K.choose i : ℝ) using 1
        ring
      convert h1.mul (hasDerivAt_pow (K - i) t) using 1
      have hchoose : (K.choose i : ℝ) * ((K - i : ℕ) : ℝ) =
          ((i + 1 : ℕ) : ℝ) * (K.choose (i + 1) : ℝ) := by
        exact_mod_cast (show K.choose i * (K - i) = (i + 1) * K.choose (i + 1) by
          rw [mul_comm (i + 1), Nat.choose_succ_right_eq])
      dsimp only [dterm]
      rw [show (K.choose i : ℝ) * (1 - t) ^ i * (((K - i : ℕ) : ℝ) * t ^ (K - i - 1)) =
          ((i + 1 : ℕ) : ℝ) * (K.choose (i + 1) : ℝ) * (1 - t) ^ i * t ^ (K - i - 1) from by
        calc _ = ((K.choose i : ℝ) * ((K - i : ℕ) : ℝ)) * (1 - t) ^ i * t ^ (K - i - 1) := by ring
          _ = _ := by rw [hchoose]]
      ring
    let A : ℕ → ℝ := fun i ↦ (i : ℝ) * (K.choose i : ℝ) * (1 - t) ^ (i - 1) * t ^ (K - i)
    have htele : ∑ i ∈ Finset.range d, dterm i t = betaDensity K d t := by
      simp_rw [show ∀ i : ℕ, dterm i t = A (i + 1) - A i from fun i ↦ by
        simp only [dterm, A, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [show K - i - 1 = K - (i + 1) from by omega]]
      rw [Finset.sum_range_sub A d, show A 0 = 0 from by simp [A], sub_zero]
      simp [A, betaDensity_apply]; ring
    rw [← htele]; exact HasDerivAt.fun_sum hterm
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuous_betaDensity K d).continuousOn.intervalIntegrable
  rwa [hF0, sub_zero] at hftc

private lemma integrable_continuousMap_one_sub {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {V : Ω → ℝ}
    (hV_meas : Measurable V) (hV_mem : ∀ ω, V ω ∈ Set.Icc (0 : ℝ) 1) (f : C(unitInterval, ℝ)) :
    Integrable
      (fun ω ↦ f ⟨1 - V ω, ⟨sub_nonneg.mpr (hV_mem ω).2, sub_le_self 1 (hV_mem ω).1⟩⟩) μ :=
  Integrable.of_bound ((map_continuous f).measurable.comp
    ((measurable_const.sub hV_meas).subtype_mk)).aestronglyMeasurable
    ‖f‖ (ae_of_all _ fun _ ↦ f.norm_coe_le_norm _)

private lemma integral_comp_one_sub_eq_beta_of_continuous {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {V : Ω → ℝ}
    (hV_meas : Measurable V) (hV_mem : ∀ ω, V ω ∈ Set.Icc (0 : ℝ) 1)
    {K d : ℕ} (hd1 : 1 ≤ d) (hdK : d ≤ K)
    (hmom : ∀ m : ℕ, ∫ ω, (1 - V ω) ^ m ∂μ = (K.choose d : ℝ) / ((K + m).choose d : ℝ))
    (f : C(unitInterval, ℝ)) :
    ∫ ω, f ⟨1 - V ω, ⟨sub_nonneg.mpr (hV_mem ω).2, sub_le_self 1 (hV_mem ω).1⟩⟩ ∂μ =
      ∫ t in Set.Icc (0 : ℝ) 1, f (Set.projIcc 0 1 zero_le_one t) * betaDensity K d t := by
  have hT_mem : ∀ ω, 1 - V ω ∈ Set.Icc (0 : ℝ) 1 := fun ω ↦
    ⟨sub_nonneg.mpr (hV_mem ω).2, sub_le_self 1 (hV_mem ω).1⟩
  have hintL : ∀ p : Polynomial ℝ, Integrable (fun ω ↦ p.eval (1 - V ω)) μ := fun p ↦
    integrable_continuousMap_one_sub μ hV_meas hV_mem (p.toContinuousMapOn unitInterval)
  have hintR : ∀ p : Polynomial ℝ,
      IntegrableOn (fun t ↦ p.eval t * betaDensity K d t) (Set.Icc (0 : ℝ) 1) := fun p ↦
    ((p.continuous.mul (continuous_betaDensity K d)).continuousOn).integrableOn_Icc
  have hpoly : ∀ p : Polynomial ℝ,
      ∫ ω, p.eval (1 - V ω) ∂μ = ∫ t in Set.Icc (0 : ℝ) 1, p.eval t * betaDensity K d t := by
    intro p; induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval_add, add_mul]
      rw [integral_add (hintL p) (hintL q), integral_add (hintR p) (hintR q), hp, hq]
    | monomial m a =>
      rw [show (fun ω ↦ (Polynomial.monomial m a).eval (1 - V ω)) = fun ω ↦ a * (1 - V ω) ^ m
          from by ext ω; simp [Polynomial.eval_monomial],
        show (fun t : ℝ ↦ (Polynomial.monomial m a).eval t * betaDensity K d t) =
          fun t ↦ a * (betaDensity K d t * t ^ m) from by
          ext t; simp [Polynomial.eval_monomial]; ring,
        integral_const_mul, integral_const_mul, hmom m, betaDensity_integral_pow hd1 hdK m]
  let Ppoly : ℕ → Polynomial ℝ := fun n ↦
    ∑ k : Fin (n + 1), Polynomial.C (f (bernstein.z k)) * bernsteinPolynomial ℝ n k.1
  have hPpoly_eval : ∀ n (u : unitInterval),
      (Ppoly n).eval (u : ℝ) = bernsteinApproximation n f u := fun n u ↦ by
    rw [bernsteinApproximation.apply]
    simp only [Ppoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      bernstein_apply, bernsteinPolynomial, Polynomial.eval_natCast, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have happrox_eq : ∀ n : ℕ,
      ∫ ω, bernsteinApproximation n f ⟨1 - V ω, hT_mem ω⟩ ∂μ =
        ∫ t in Set.Icc (0 : ℝ) 1,
          bernsteinApproximation n f (Set.projIcc 0 1 zero_le_one t) * betaDensity K d t :=
    fun n ↦ by
      have hL : (fun ω ↦ bernsteinApproximation n f ⟨1 - V ω, hT_mem ω⟩) =
          fun ω ↦ (Ppoly n).eval (1 - V ω) := by
        ext ω; exact (hPpoly_eval n ⟨1 - V ω, hT_mem ω⟩).symm
      have hR : ∫ t in Set.Icc (0 : ℝ) 1,
            bernsteinApproximation n f (Set.projIcc 0 1 zero_le_one t) * betaDensity K d t =
          ∫ t in Set.Icc (0 : ℝ) 1, (Ppoly n).eval t * betaDensity K d t :=
        setIntegral_congr_fun measurableSet_Icc fun t ht ↦ by
          rw [Set.projIcc_of_mem zero_le_one ht, ← hPpoly_eval n ⟨t, ht⟩]
      rw [hL, hR]; exact hpoly (Ppoly n)
  have hmass_beta : ∫ t in Set.Icc (0 : ℝ) 1, betaDensity K d t = 1 := by
    have h0 := betaDensity_integral_pow hd1 hdK 0
    simp only [pow_zero, mul_one, Nat.add_zero] at h0
    rwa [div_self (Nat.cast_pos.mpr (Nat.choose_pos hdK)).ne'] at h0
  have hint_fL := integrable_continuousMap_one_sub μ hV_meas hV_mem f
  have hint_fR : IntegrableOn
      (fun t ↦ f (Set.projIcc 0 1 zero_le_one t) * betaDensity K d t) (Set.Icc (0 : ℝ) 1) :=
    (((map_continuous f).comp continuous_projIcc).mul
      (continuous_betaDensity K d)).continuousOn.integrableOn_Icc
  have hbeta_int : IntegrableOn (betaDensity K d) (Set.Icc (0 : ℝ) 1) :=
    (continuous_betaDensity K d).continuousOn.integrableOn_Icc
  refine eq_of_abs_sub_le_all fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.mp
    (ContinuousMap.tendsto_iff_tendstoUniformly.mp (bernsteinApproximation_uniform f))
    (ε / 3) (by positivity)).exists
  have hn' : ∀ u : unitInterval, |f u - bernsteinApproximation n f u| < ε / 3 := fun u ↦ by
    simpa [Real.dist_eq] using hn u
  have hdiffL : |∫ ω, bernsteinApproximation n f ⟨1 - V ω, hT_mem ω⟩ ∂μ -
      ∫ ω, f ⟨1 - V ω, hT_mem ω⟩ ∂μ| ≤ ε / 3 := by
    rw [← integral_sub (integrable_continuousMap_one_sub μ hV_meas hV_mem _) hint_fL]
    calc _ ≤ ∫ ω, |bernsteinApproximation n f ⟨1 - V ω, hT_mem ω⟩ - f ⟨1 - V ω, hT_mem ω⟩| ∂μ :=
            abs_integral_le_integral_abs
      _ ≤ ∫ _ω : Ω, ε / 3 ∂μ := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          (integrable_const _) (ae_of_all _ fun ω ↦ by
            change |bernsteinApproximation n f ⟨1 - V ω, hT_mem ω⟩ - f ⟨1 - V ω, hT_mem ω⟩| ≤ _
            rw [abs_sub_comm]; exact (hn' ⟨1 - V ω, hT_mem ω⟩).le)
      _ = ε / 3 := by simp
  have hint_bR : IntegrableOn (fun t ↦ bernsteinApproximation n f (Set.projIcc 0 1 zero_le_one t) *
      betaDensity K d t) (Set.Icc (0 : ℝ) 1) :=
    (((map_continuous (bernsteinApproximation n f)).comp continuous_projIcc).mul
      (continuous_betaDensity K d)).continuousOn.integrableOn_Icc
  have hsub_R : (∫ t in Set.Icc (0 : ℝ) 1,
        bernsteinApproximation n f (Set.projIcc 0 1 zero_le_one t) * betaDensity K d t) -
      (∫ t in Set.Icc (0 : ℝ) 1,
        f (Set.projIcc 0 1 zero_le_one t) * betaDensity K d t) =
      ∫ t in Set.Icc (0 : ℝ) 1, (bernsteinApproximation n f (Set.projIcc 0 1 zero_le_one t) -
        f (Set.projIcc 0 1 zero_le_one t)) * betaDensity K d t := by
    rw [← integral_sub hint_bR.integrable hint_fR.integrable]
    exact setIntegral_congr_fun measurableSet_Icc fun t _ ↦ (sub_mul _ _ _).symm
  have hdiffR : |(∫ t in Set.Icc (0 : ℝ) 1,
        bernsteinApproximation n f (Set.projIcc 0 1 zero_le_one t) * betaDensity K d t) -
      (∫ t in Set.Icc (0 : ℝ) 1,
        f (Set.projIcc 0 1 zero_le_one t) * betaDensity K d t)| ≤ ε / 3 := by
    calc _ = |∫ t in Set.Icc (0 : ℝ) 1,
          (bernsteinApproximation n f (Set.projIcc 0 1 zero_le_one t) -
            f (Set.projIcc 0 1 zero_le_one t)) * betaDensity K d t| := congrArg abs hsub_R
      _ ≤ ∫ t in Set.Icc (0 : ℝ) 1,
          |(bernsteinApproximation n f (Set.projIcc 0 1 zero_le_one t) -
            f (Set.projIcc 0 1 zero_le_one t)) * betaDensity K d t| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ t in Set.Icc (0 : ℝ) 1, (ε / 3) * betaDensity K d t := by
          refine setIntegral_mono_on (((hint_bR.sub hint_fR).congr_fun (fun t _ ↦
            (sub_mul _ _ _).symm) measurableSet_Icc)).abs
            (hbeta_int.const_mul _) measurableSet_Icc fun t ht ↦ ?_
          rw [abs_mul, abs_of_nonneg (betaDensity_nonneg ht), abs_sub_comm]
          exact mul_le_mul_of_nonneg_right (hn' (Set.projIcc 0 1 zero_le_one t)).le
            (betaDensity_nonneg ht)
      _ = ε / 3 := by rw [integral_const_mul, hmass_beta, mul_one]
  calc |∫ ω, f ⟨1 - V ω, hT_mem ω⟩ ∂μ -
        ∫ t in Set.Icc (0 : ℝ) 1, f (Set.projIcc 0 1 zero_le_one t) * betaDensity K d t|
      ≤ |∫ ω, f ⟨1 - V ω, hT_mem ω⟩ ∂μ -
          ∫ ω, bernsteinApproximation n f ⟨1 - V ω, hT_mem ω⟩ ∂μ| +
        |(∫ ω, bernsteinApproximation n f ⟨1 - V ω, hT_mem ω⟩ ∂μ) -
          (∫ t in Set.Icc (0 : ℝ) 1, f (Set.projIcc 0 1 zero_le_one t) * betaDensity K d t)| :=
          abs_sub_le _ _ _
    _ = |∫ ω, bernsteinApproximation n f ⟨1 - V ω, hT_mem ω⟩ ∂μ -
          ∫ ω, f ⟨1 - V ω, hT_mem ω⟩ ∂μ| +
        |(∫ t in Set.Icc (0 : ℝ) 1,
            bernsteinApproximation n f (Set.projIcc 0 1 zero_le_one t) * betaDensity K d t) -
          (∫ t in Set.Icc (0 : ℝ) 1,
            f (Set.projIcc 0 1 zero_le_one t) * betaDensity K d t)| := by
          rw [abs_sub_comm (∫ ω, f ⟨1 - V ω, hT_mem ω⟩ ∂μ), happrox_eq n]
    _ ≤ ε / 3 + ε / 3 := add_le_add hdiffL hdiffR
    _ ≤ ε := by linarith

private noncomputable def rampFun (a b t : ℝ) : ℝ := max 0 (min 1 ((b - t) / (b - a)))

private lemma rampFun_nonneg (a b t : ℝ) : 0 ≤ rampFun a b t := le_max_left 0 _

private lemma rampFun_le_one (a b t : ℝ) : rampFun a b t ≤ 1 := max_le zero_le_one (min_le_left 1 _)

private lemma continuous_rampFun (a b : ℝ) : Continuous (rampFun a b) := by unfold rampFun; fun_prop

private lemma rampFun_eq_one_of_le {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : rampFun a b t = 1 := by
  rw [rampFun, min_eq_left ((one_le_div (sub_pos.mpr hab)).mpr (by linarith)),
    max_eq_right zero_le_one]

private lemma rampFun_eq_zero_of_le {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : rampFun a b t = 0 := by
  have hdiv : (b - t) / (b - a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hab).le
  simp [rampFun, min_eq_right (hdiv.trans zero_le_one), max_eq_left hdiv]

private lemma tendsto_integral_ramp_beta {K d : ℕ} (a_seq b_seq : ℕ → ℝ) (target : ℝ → ℝ)
    (hlim : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Filter.Tendsto (fun n ↦ rampFun (a_seq n) (b_seq n) t * betaDensity K d t) Filter.atTop
        (𝓝 (target t * betaDensity K d t))) :
    Filter.Tendsto (fun n : ℕ ↦ ∫ t in Set.Icc (0 : ℝ) 1,
        rampFun (a_seq n) (b_seq n) (Set.projIcc 0 1 zero_le_one t : ℝ) * betaDensity K d t)
      Filter.atTop (𝓝 (∫ t in Set.Icc (0 : ℝ) 1, target t * betaDensity K d t)) := by
  refine tendsto_integral_of_dominated_convergence (fun t ↦ |betaDensity K d t|)
    (fun n ↦ (((continuous_rampFun _ _).comp (continuous_subtype_val.comp continuous_projIcc)).mul
      (continuous_betaDensity K d)).aestronglyMeasurable)
    (continuous_betaDensity K d).abs.continuousOn.integrableOn_Icc (fun n ↦ ae_of_all _ fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rampFun_nonneg _ _ _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (rampFun_le_one _ _ _))
    (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ by
      simpa [Set.projIcc_of_mem zero_le_one ht] using hlim t ht)

private lemma setIntegral_Icc_indicator_eq {K d : ℕ} {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {s : Set ℝ}
    (hs : MeasurableSet s) (hae : (Set.Icc (0 : ℝ) 1 ∩ s : Set ℝ) =ᵐ[volume] Set.Ioc 0 x₀) :
    ∫ t in Set.Icc (0 : ℝ) 1, s.indicator (fun _ ↦ (1 : ℝ)) t * betaDensity K d t =
      ∫ t in (0 : ℝ)..x₀, betaDensity K d t := by
  have hind : (fun t ↦ s.indicator (fun _ ↦ (1 : ℝ)) t * betaDensity K d t) =
      s.indicator (betaDensity K d) := by ext t; by_cases ht : t ∈ s <;> simp [ht]
  rw [hind, setIntegral_indicator hs, setIntegral_congr_set hae,
    ← intervalIntegral.integral_of_le hx₀]

private lemma measureReal_lt_ge_beta_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {V : Ω → ℝ} (hV_meas : Measurable V)
    (hV_mem : ∀ ω, V ω ∈ Set.Icc (0 : ℝ) 1) {K d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ K)
    (hmom : ∀ m : ℕ, ∫ ω, (1 - V ω) ^ m ∂μ = (K.choose d : ℝ) / ((K + m).choose d : ℝ))
    {x₀ : ℝ} (hx₀_pos : 0 < x₀) (hx₀_le : x₀ ≤ 1) :
    ∫ t in (0 : ℝ)..x₀, betaDensity K d t ≤ μ.real {ω | 1 - V ω < x₀} := by
  have hT_mem : ∀ ω, 1 - V ω ∈ Set.Icc (0 : ℝ) 1 := fun ω ↦
    ⟨sub_nonneg.mpr (hV_mem ω).2, sub_le_self 1 (hV_mem ω).1⟩
  have hlt_meas : MeasurableSet {ω | 1 - V ω < x₀} :=
    (measurable_const.sub hV_meas) measurableSet_Iio
  have hind_omega : (fun ω : Ω ↦ (Set.Iio x₀).indicator (fun _ ↦ (1 : ℝ)) (1 - V ω)) =
      {ω | 1 - V ω < x₀}.indicator (fun _ ↦ (1 : ℝ)) := by ext ω; simp [Set.indicator]
  let a_seq : ℕ → ℝ := fun n ↦ x₀ - x₀ / ((n : ℝ) + 2)
  let F_seq : ℕ → C(unitInterval, ℝ) := fun n ↦
    ⟨fun u ↦ rampFun (a_seq n) x₀ u.1, (continuous_rampFun _ _).comp continuous_subtype_val⟩
  have hle_seq : ∀ n : ℕ, ∫ t in Set.Icc (0 : ℝ) 1,
      rampFun (a_seq n) x₀ (Set.projIcc 0 1 zero_le_one t : ℝ) * betaDensity K d t ≤
      μ.real {ω | 1 - V ω < x₀} := fun n ↦ by
    change ∫ t in Set.Icc (0 : ℝ) 1, F_seq n (Set.projIcc 0 1 zero_le_one t) *
      betaDensity K d t ≤ μ.real {ω | 1 - V ω < x₀}
    rw [← integral_comp_one_sub_eq_beta_of_continuous μ hV_meas hV_mem hd1 hd hmom (F_seq n)]
    calc ∫ ω, F_seq n ⟨1 - V ω, hT_mem ω⟩ ∂μ
        ≤ ∫ ω, (Set.Iio x₀).indicator (fun _ ↦ (1 : ℝ)) (1 - V ω) ∂μ :=
          integral_mono (integrable_continuousMap_one_sub μ hV_meas hV_mem (F_seq n))
            (by rw [hind_omega]; exact (integrable_const (1 : ℝ)).indicator hlt_meas) fun ω ↦ by
              by_cases hlt : 1 - V ω < x₀
              · rw [Set.indicator_of_mem hlt]; exact rampFun_le_one _ _ _
              · push Not at hlt; rw [Set.indicator_of_notMem (not_lt.mpr hlt)]
                exact (rampFun_eq_zero_of_le (by
                  dsimp [a_seq]; linarith [show 0 < x₀ / ((n : ℝ) + 2) by positivity]) hlt).le
      _ = μ.real {ω | 1 - V ω < x₀} := by
          rw [hind_omega, integral_indicator hlt_meas, setIntegral_const, smul_eq_mul, mul_one]
  have htend := tendsto_integral_ramp_beta (K := K) (d := d) a_seq (fun _ ↦ x₀)
    ((Set.Iio x₀).indicator fun _ ↦ (1 : ℝ)) fun t _ ↦ by
    by_cases hlt : t < x₀
    · rw [Set.indicator_of_mem hlt, one_mul]
      have hlim : Filter.Tendsto (fun n : ℕ ↦ x₀ / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hlim.eventually_le_const (sub_pos.mpr hlt)] with n hn
      have hab : a_seq n < x₀ := by
        dsimp [a_seq]; linarith [show 0 < x₀ / ((n : ℝ) + 2) by positivity]
      rw [rampFun_eq_one_of_le hab (by dsimp [a_seq]; linarith), one_mul]
    · push Not at hlt; rw [Set.indicator_of_notMem (not_lt.mpr hlt), zero_mul]
      simp_rw [show ∀ n : ℕ, rampFun (a_seq n) x₀ t * betaDensity K d t = 0 from fun n ↦ by
        have hab : a_seq n < x₀ := by
          dsimp [a_seq]; linarith [show 0 < x₀ / ((n : ℝ) + 2) by positivity]
        rw [rampFun_eq_zero_of_le hab hlt, zero_mul]]
      exact tendsto_const_nhds
  rw [setIntegral_Icc_indicator_eq hx₀_pos.le measurableSet_Iio (by
    rw [show Set.Icc (0 : ℝ) 1 ∩ Set.Iio x₀ = Set.Ico 0 x₀ by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iio, Set.mem_Ico]
      exact ⟨fun ⟨⟨h0, _⟩, hx⟩ ↦ ⟨h0, hx⟩, fun ⟨h0, hx⟩ ↦ ⟨⟨h0, hx.le.trans hx₀_le⟩, hx⟩⟩]
    exact Ico_ae_eq_Ioc)] at htend
  exact le_of_tendsto htend (Filter.Eventually.of_forall hle_seq)

private lemma measureReal_lt_le_beta_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {V : Ω → ℝ} (hV_meas : Measurable V)
    (hV_mem : ∀ ω, V ω ∈ Set.Icc (0 : ℝ) 1) {K d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ K)
    (hmom : ∀ m : ℕ, ∫ ω, (1 - V ω) ^ m ∂μ = (K.choose d : ℝ) / ((K + m).choose d : ℝ))
    {x₀ : ℝ} (hx₀_pos : 0 < x₀) (hx₀_le : x₀ ≤ 1) :
    μ.real {ω | 1 - V ω < x₀} ≤ ∫ t in (0 : ℝ)..x₀, betaDensity K d t := by
  rcases eq_or_lt_of_le hx₀_le with rfl | _hx₀_lt
  · have hmass : ∫ t in (0 : ℝ)..1, betaDensity K d t = 1 := by
      rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioc_ae_eq_Icc]
      have h0 := betaDensity_integral_pow hd1 hd 0
      simp only [pow_zero, mul_one, Nat.add_zero] at h0
      rwa [div_self (Nat.cast_pos.mpr (Nat.choose_pos hd)).ne'] at h0
    rw [hmass]
    exact le_trans (measureReal_mono (Set.subset_univ _) (measure_ne_top μ _))
      (by simp [Measure.real])
  · have hT_mem : ∀ ω, 1 - V ω ∈ Set.Icc (0 : ℝ) 1 := fun ω ↦
      ⟨sub_nonneg.mpr (hV_mem ω).2, sub_le_self 1 (hV_mem ω).1⟩
    have hlt_meas : MeasurableSet {ω | 1 - V ω < x₀} :=
      (measurable_const.sub hV_meas) measurableSet_Iio
    have hind_omega : (fun ω : Ω ↦ (Set.Iio x₀).indicator (fun _ ↦ (1 : ℝ)) (1 - V ω)) =
        {ω | 1 - V ω < x₀}.indicator (fun _ ↦ (1 : ℝ)) := by ext ω; simp [Set.indicator]
    let b_seq : ℕ → ℝ := fun n ↦ x₀ + 1 / ((n : ℝ) + 1)
    let H_seq : ℕ → C(unitInterval, ℝ) := fun n ↦
      ⟨fun u ↦ rampFun x₀ (b_seq n) u.1, (continuous_rampFun _ _).comp continuous_subtype_val⟩
    have hge_seq : ∀ n : ℕ, μ.real {ω | 1 - V ω < x₀} ≤ ∫ t in Set.Icc (0 : ℝ) 1,
        rampFun x₀ (b_seq n) (Set.projIcc 0 1 zero_le_one t : ℝ) * betaDensity K d t := fun n ↦ by
      change μ.real {ω | 1 - V ω < x₀} ≤ ∫ t in Set.Icc (0 : ℝ) 1,
        H_seq n (Set.projIcc 0 1 zero_le_one t) * betaDensity K d t
      rw [← integral_comp_one_sub_eq_beta_of_continuous μ hV_meas hV_mem hd1 hd hmom (H_seq n)]
      calc μ.real {ω | 1 - V ω < x₀}
          = ∫ ω, (Set.Iio x₀).indicator (fun _ ↦ (1 : ℝ)) (1 - V ω) ∂μ := by
            rw [hind_omega, integral_indicator hlt_meas, setIntegral_const, smul_eq_mul, mul_one]
        _ ≤ ∫ ω, H_seq n ⟨1 - V ω, hT_mem ω⟩ ∂μ :=
            integral_mono (by rw [hind_omega]; exact (integrable_const (1 : ℝ)).indicator hlt_meas)
              (integrable_continuousMap_one_sub μ hV_meas hV_mem (H_seq n)) fun ω ↦ by
                by_cases hlt : 1 - V ω < x₀
                · rw [Set.indicator_of_mem hlt]
                  exact (rampFun_eq_one_of_le (lt_add_of_pos_right x₀ (by positivity)) hlt.le).ge
                · rw [Set.indicator_of_notMem hlt]; exact rampFun_nonneg _ _ _
    have htend := tendsto_integral_ramp_beta (K := K) (d := d) (fun _ ↦ x₀) b_seq
      ((Set.Iic x₀).indicator fun _ ↦ (1 : ℝ)) fun t _ ↦ by
      by_cases hle : t ≤ x₀
      · rw [Set.indicator_of_mem hle, one_mul]
        simp_rw [show ∀ n : ℕ, rampFun x₀ (b_seq n) t * betaDensity K d t = betaDensity K d t
          from fun n ↦ by
            rw [rampFun_eq_one_of_le (lt_add_of_pos_right x₀ (by positivity)) hle, one_mul]]
        exact tendsto_const_nhds
      · push Not at hle; rw [Set.indicator_of_notMem (not_le.mpr hle), zero_mul]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const
          (sub_pos.mpr hle))] with n hn
        rw [rampFun_eq_zero_of_le (lt_add_of_pos_right x₀ (by positivity)) (by linarith), zero_mul]
    rw [setIntegral_Icc_indicator_eq hx₀_pos.le measurableSet_Iic (by
      rw [show Set.Icc (0 : ℝ) 1 ∩ Set.Iic x₀ = Set.Icc 0 x₀ by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
        exact ⟨fun ⟨⟨h0, _⟩, hx⟩ ↦ ⟨h0, hx⟩, fun ⟨h0, hx⟩ ↦ ⟨⟨h0, hx.trans hx₀_le⟩, hx⟩⟩]
      exact Ioc_ae_eq_Icc.symm)] at htend
    exact ge_of_tendsto htend (Filter.Eventually.of_forall hge_seq)

/-- **Bernstein / Hausdorff Moment Tail Identification**: on any probability space `(Ω, μ)`, if
`V : Ω → ℝ` is measurable with values in `[0, 1]` and its survival moments match
`∫ ω, (1 - V ω) ^ m ∂μ = (K.choose d : ℝ) / ((K + m).choose d : ℝ)` for every `m : ℕ` (with
`d ≤ K`), then for every `ε ∈ Set.Icc (0 : ℝ) 1`,
`μ.real {ω | ε < V ω} = ∑ i ∈ Finset.range d, (K.choose i : ℝ) * ε ^ i * (1 - ε) ^ (K - i)`. -/
theorem measureReal_lt_eq_sum_choose_of_forall_integral_one_sub_pow
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {V : Ω → ℝ} (hV_meas : Measurable V) (hV_mem : ∀ ω, V ω ∈ Set.Icc (0 : ℝ) 1)
    {K d : ℕ} (hd : d ≤ K)
    (hmom : ∀ m : ℕ, ∫ ω, (1 - V ω) ^ m ∂μ = (K.choose d : ℝ) / ((K + m).choose d : ℝ))
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | ε < V ω} =
      ∑ i ∈ Finset.range d, (K.choose i : ℝ) * ε ^ i * (1 - ε) ^ (K - i) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · have hV_int : Integrable V μ := Integrable.of_bound hV_meas.aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hV_mem ω).1]; exact (hV_mem ω).2)
    have hV_zero_int : ∫ ω, V ω ∂μ = 0 := by
      have hm1 : ∫ ω, 1 - V ω ∂μ = 1 := by simpa using hmom 1
      have hsub := integral_sub (integrable_const (1 : ℝ)) hV_int
      have h1 : ∫ _ω : Ω, (1 : ℝ) ∂μ = 1 := by simp
      linarith
    have hnull : μ {ω | ε < V ω} = 0 := measure_mono_null
      (fun ω (hω : ε < V ω) ↦ by change V ω ≠ 0; linarith [hε.1])
      ((integral_eq_zero_iff_of_nonneg (fun ω ↦ (hV_mem ω).1) hV_int).mp hV_zero_int)
    simp [Measure.real, hnull]
  · rcases eq_or_lt_of_le hε.2 with rfl | hε_lt
    · have hemp : {ω | (1 : ℝ) < V ω} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact (hV_mem ω).2
      rw [hemp, measureReal_empty]; symm
      exact Finset.sum_eq_zero fun i hi ↦ by
        have hi_lt : i < K := (Finset.mem_range.mp hi).trans_le hd
        simp [sub_self, zero_pow (show K - i ≠ 0 by omega)]
    · set x₀ : ℝ := 1 - ε
      have hx₀_pos : 0 < x₀ := sub_pos.mpr hε_lt
      have hx₀_le : x₀ ≤ 1 := sub_le_self 1 hε.1
      have hV_lt_iff : {ω | ε < V ω} = {ω | 1 - V ω < x₀} := by
        ext ω; simp only [Set.mem_ofPred_eq, x₀]; constructor <;> intro h <;> linarith
      have hlower := measureReal_lt_ge_beta_integral μ hV_meas hV_mem hd1 hd hmom hx₀_pos hx₀_le
      have hupper := measureReal_lt_le_beta_integral μ hV_meas hV_mem hd1 hd hmom hx₀_pos hx₀_le
      rw [hV_lt_iff, le_antisymm hupper hlower, betaDensity_integral_zero_to hd x₀]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [x₀]

/-- **Exact binomial tail formula for local permutation-invariant selection rules**: combining
`integral_one_sub_pow_eq_of_isLocalRule` and
`measureReal_lt_eq_sum_choose_of_forall_integral_one_sub_pow`, if `sel` has a.s. unique minimal
compression set of cardinality `d ≤ K` at every horizon `K + m`, then for every `ε ∈ [0, 1]`,
`P^K {δ | ε < V δ} = ∑ i ∈ Finset.range d, (K.choose i : ℝ) * ε ^ i * (1 - ε) ^ (K - i)`. -/
theorem measureReal_lt_eq_sum_choose_of_isLocalRule {Δ E : Type*} [MeasurableSpace Δ]
    (P : Measure Δ) [IsProbabilityMeasure P] {C : Δ → Set E}
    {sel : ∀ l : ℕ, (Fin l → Δ) → E} (hfeas : IsFeasibleRule C sel)
    (hperm : IsPermutationInvariant sel) (hloc : IsLocalRule C sel)
    (K d : ℕ) (hd : d ≤ K)
    (hmeas : MeasurableSet {p : (Fin K → Δ) × Δ | sel K p.1 ∈ C p.2})
    (huniq : ∀ m : ℕ,
      ∀ᵐ ω : Fin (K + m) → Δ ∂(Measure.pi fun _ : Fin (K + m) ↦ P),
        ∃ S : Finset (Fin (K + m)), IsCompressionSet sel ω S ∧ S.card = d ∧
          ∀ I : Finset (Fin (K + m)), IsCompressionSet sel ω I → S ⊆ I)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    (Measure.pi fun _ : Fin K ↦ P).real {δ : Fin K → Δ | ε < P.real {ω | sel K δ ∉ C ω}} =
      ∑ i ∈ Finset.range d, (K.choose i : ℝ) * ε ^ i * (1 - ε) ^ (K - i) := by
  let V : (Fin K → Δ) → ℝ := fun δ ↦ P.real {ω | sel K δ ∉ C ω}
  have hV_meas : Measurable V := (measurable_measure_prodMk_left hmeas.compl).ennreal_toReal
  have hV_mem : ∀ δ : Fin K → Δ, V δ ∈ Set.Icc (0 : ℝ) 1 := fun δ ↦
    ⟨measureReal_nonneg, le_trans (measureReal_mono (μ := P) (Set.subset_univ _)
      (measure_ne_top P _)) (by simp [Measure.real])⟩
  exact measureReal_lt_eq_sum_choose_of_forall_integral_one_sub_pow (Measure.pi fun _ : Fin K ↦ P)
    hV_meas hV_mem hd
    (fun m ↦ integral_one_sub_pow_eq_of_isLocalRule P hfeas hperm hloc K m d hd hmeas (huniq m))
    hε

/-- **Uniform `[0, 1]` sanity witness for the Beta moment tail theorem (`K = 1, d = 1`)**:
under the Lebesgue probability measure `Measure.comap Subtype.val volume` on `[0, 1]`, the
identity variable `V = Subtype.val` has moments `1 / (m + 1) = (1.choose 1) / ((1 + m).choose 1)`
and tail `1 - ε = ∑ i ∈ Finset.range 1, (1.choose i) * ε ^ i * (1 - ε) ^ (1 - i)`. -/
private theorem uniform_unitInterval_beta_tail_witness {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    let μ : Measure unitInterval := Measure.comap Subtype.val volume
    μ.real {u : unitInterval | ε < (u : ℝ)} =
      ∑ i ∈ Finset.range 1, (Nat.choose 1 i : ℝ) * ε ^ i * (1 - ε) ^ (1 - i) := by
  intro μ
  have hprob : IsProbabilityMeasure μ := by
    constructor
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
      Set.image_univ, Subtype.range_coe, Real.volume_Icc]
    norm_num
  have hmom : ∀ m : ℕ, ∫ u : unitInterval, (1 - (u : ℝ)) ^ m ∂μ =
      (Nat.choose 1 1 : ℝ) / (Nat.choose (1 + m) 1 : ℝ) := fun m ↦ by
    rw [integral_subtype_comap measurableSet_Icc (fun t : ℝ ↦ (1 - t) ^ m)]
    have hcomp : ∫ t in Set.Icc (0 : ℝ) 1, (1 - t) ^ m =
        ∫ t in (0 : ℝ)..1, t ^ 0 * (1 - t) ^ m := by
      rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le zero_le_one]
      simp
    rw [hcomp, beta_integral_pow_mul_one_sub_pow 0 m]
    simp only [Nat.factorial_zero, one_mul, Nat.zero_add, Nat.choose_self, Nat.cast_one,
      Nat.choose_one_right]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_comm 1 m]
    have hm_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    field_simp
  exact measureReal_lt_eq_sum_choose_of_forall_integral_one_sub_pow μ
    continuous_subtype_val.measurable (fun u ↦ u.2) (by omega) hmom hε

end BetaMomentTail

end PaperLib.ScenarioTheory
