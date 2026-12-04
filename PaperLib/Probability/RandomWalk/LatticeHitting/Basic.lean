module

public import PaperLib.Probability.RandomWalk.LatticeWalk.HeatKernel
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Continuous-Time Simple Random Walk Hitting Times on `ℤ^d`

We define the discrete-time first-hitting and cumulative hitting probabilities of the origin
for `latticeWalk d` on `Fin d → ℤ` and its continuous-time Poisson-subordinated counterpart
`hittingTimeZeroProb d r t u` (where edges have conductance `r`, total jump rate `2 * d * r`).
Using the Markov property of `latticeWalk d` and the Beta–Erlang convolution identity for
Poisson jump counts, we establish the two-sided occupation-time renewal bounds relating
`hittingTimeZeroProb` to time integrals of the continuous-time heat kernel `contSrw` and
`contSrw1D`.

## Main declarations

* `ProbabilityTheory.discreteFirstHitZeroProb`, `ProbabilityTheory.discreteHittingZeroProb`:
  discrete-time probability of hitting `0` at step `k` (respectively, by step `n`) for
  `latticeWalk d`, with `discreteHittingZeroProb_eq_sum_firstHit` and the discrete first-entrance
  renewal identity `latticeWalk_pow_real_zero_eq_sum_firstHit`.
* `ProbabilityTheory.hittingTimeZeroProb`: Poisson-subordinated continuous-time hitting
  probability of `0` by time `t` for the simple symmetric random walk on `Fin d → ℤ` with edge
  conductance `r`, together with `hittingTimeZeroProb_nonneg`, `hittingTimeZeroProb_le_one`,
  `hittingTimeZeroProb_zero_state`, `hittingTimeZeroProb_neg`, `hittingTimeZeroProb_scale`,
  `hittingTimeZeroProb_eq_erlang_tsum`, and `hittingTimeZeroProb_mono_time`.
* `ProbabilityTheory.integral_contSrw_le_hittingTimeZeroProb_mul_diag`,
  `ProbabilityTheory.hittingTimeZeroProb_mul_diag_le_integral_contSrw_two_mul`,
  `ProbabilityTheory.integral_prod_contSrw1D_le_hittingTimeZeroProb_mul_diag`,
  `ProbabilityTheory.hittingTimeZeroProb_mul_diag_le_integral_prod_contSrw1D_two_mul`:
  two-sided continuous-time first-entrance occupation-time bounds comparing `hittingTimeZeroProb`
  with diagonal and off-diagonal integrals of `contSrw` and `contSrw1D`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set TauCeti.Probability PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal Finset Nat Real

namespace ProbabilityTheory

/-! ### 1. Poisson and Erlang Calculus Helpers -/

section PoissonErlangHelpers

private lemma hasSum_poissonWeight (lam : ℝ) :
    HasSum (fun n : ℕ ↦ Real.exp (-lam) * (lam ^ n / (n ! : ℝ))) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp lam).mul_left (Real.exp (-lam))
  simpa only [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] using h

private lemma integral_erlang_eq_tsum_tail (k : ℕ) (lam : ℝ) :
    (∫ τ in (0 : ℝ)..lam, Real.exp (-τ) * (τ ^ k / (k ! : ℝ))) =
      ∑' n : ℕ, Real.exp (-lam) * (lam ^ (n + k + 1) / ((n + k + 1)! : ℝ)) := by
  have hterm (x : ℝ) (j : ℕ) :
      HasDerivAt (fun t : ℝ ↦ Real.exp (-t) * (t ^ j / (j ! : ℝ)))
        (if j = 0 then -Real.exp (-x)
          else Real.exp (-x) * (x ^ (j - 1) / ((j - 1)! : ℝ)) -
            Real.exp (-x) * (x ^ j / (j ! : ℝ))) x := by
    cases j with
    | zero =>
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, ↓reduceIte]
      simpa using (hasDerivAt_id x).neg.exp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
        simpa using (hasDerivAt_id x).neg.exp
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ (m + 1) / ((m + 1)! : ℝ))
          (x ^ m / (m ! : ℝ)) x := by
        have hp := (hasDerivAt_pow (m + 1) x).div_const (((m + 1)! : ℕ) : ℝ)
        refine hp.congr_deriv ?_
        rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
        have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        field_simp
      exact (h1.mul h2).congr_deriv (by ring)
  let F : ℝ → ℝ := fun x ↦
    1 - ∑ j ∈ Finset.range (k + 1), Real.exp (-x) * (x ^ j / (j ! : ℝ))
  have hF0 : F 0 = 0 := by
    simp only [F, neg_zero, Real.exp_zero, one_mul, Finset.sum_range_succ']
    simp
  have hderiv (x : ℝ) : HasDerivAt F (Real.exp (-x) * (x ^ k / (k ! : ℝ))) x := by
    have hsum : HasDerivAt
        (fun t : ℝ ↦ ∑ j ∈ Finset.range (k + 1), Real.exp (-t) * (t ^ j / (j ! : ℝ)))
        (-Real.exp (-x) * (x ^ k / (k ! : ℝ))) x := by
      refine (HasDerivAt.fun_sum fun j _ ↦ hterm x j).congr_deriv ?_
      clear F hF0
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; ring
    exact (hsum.const_sub (1 : ℝ)).congr_deriv (by ring)
  have hint :
      ∫ τ in (0 : ℝ)..lam, Real.exp (-τ) * (τ ^ k / (k ! : ℝ)) = F lam - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
      ((by fun_prop : Continuous fun τ : ℝ ↦
        Real.exp (-τ) * (τ ^ k / (k ! : ℝ))).intervalIntegrable 0 lam)
  rw [hint, hF0, sub_zero]
  have hsplit := (hasSum_poissonWeight lam).summable.sum_add_tsum_nat_add (k + 1)
  rw [(hasSum_poissonWeight lam).tsum_eq] at hsplit
  have hshift :
      (∑' n : ℕ, Real.exp (-lam) * (lam ^ (n + (k + 1)) / ((n + (k + 1))! : ℝ))) =
        ∑' n : ℕ, Real.exp (-lam) * (lam ^ (n + k + 1) / ((n + k + 1)! : ℝ)) := by
    refine tsum_congr fun n ↦ ?_; simp only [Nat.add_assoc]
  linarith [hsplit, hshift]

private lemma integral_pow_mul_sub_pow (a b : ℕ) (s : ℝ) :
    ∫ τ in (0 : ℝ)..s, τ ^ a * (s - τ) ^ b =
      ((a ! : ℝ) * (b ! : ℝ) / ((a + b + 1)! : ℝ)) * s ^ (a + b + 1) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [integral_pow, zero_pow (Nat.succ_ne_zero a), sub_zero, Nat.factorial_succ, Nat.cast_mul]
    have ha : (a ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have ha1 : ((a : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp
  | succ b ih =>
    let u : ℝ → ℝ := fun τ ↦ (s - τ) ^ (b + 1)
    let u' : ℝ → ℝ := fun τ ↦ -((b + 1 : ℝ) * (s - τ) ^ b)
    let v : ℝ → ℝ := fun τ ↦ τ ^ (a + 1) / (a + 1 : ℝ)
    let v' : ℝ → ℝ := fun τ ↦ τ ^ a
    have hu : ∀ τ ∈ Set.uIcc (0 : ℝ) s, HasDerivAt u (u' τ) τ := fun τ _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ s - x) (-1) τ := by
        simpa using (hasDerivAt_id τ).const_sub s
      have h2 := h1.pow (b + 1)
      refine h2.congr_deriv ?_; dsimp [u']; push_cast; ring
    have hv : ∀ τ ∈ Set.uIcc (0 : ℝ) s, HasDerivAt v (v' τ) τ := fun τ _ ↦ by
      have h := (hasDerivAt_pow (a + 1) τ).div_const ((a : ℝ) + 1)
      refine h.congr_deriv ?_; dsimp [v']
      have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      ((by fun_prop : Continuous u').intervalIntegrable 0 s)
      ((by fun_prop : Continuous v').intervalIntegrable 0 s)
    have hbdry : u s * v s - u 0 * v 0 = 0 := by
      simp [u, v, zero_pow (Nat.succ_ne_zero _)]
    have hcomm :
        (∫ τ in (0 : ℝ)..s, τ ^ a * (s - τ) ^ (b + 1)) =
          ∫ τ in (0 : ℝ)..s, u τ * v' τ :=
      intervalIntegral.integral_congr fun τ _ ↦ mul_comm _ _
    rw [hcomm, hparts, hbdry, zero_sub]
    have hrew :
        (∫ τ in (0 : ℝ)..s, u' τ * v τ) =
          -((b + 1 : ℝ) / (a + 1 : ℝ)) *
            ∫ τ in (0 : ℝ)..s, τ ^ (a + 1) * (s - τ) ^ b := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      dsimp [u', v]; ring
    rw [hrew, neg_mul, neg_neg, ih (a + 1)]
    have hpow : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
    rw [hpow, Nat.factorial_succ a, Nat.factorial_succ b, Nat.cast_mul, Nat.cast_mul]
    have ha1 : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac : ((a + (b + 1) + 1)! : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast; field_simp

private lemma poissonWeight_add_eq_integral_erlang (lam : ℝ) (k j : ℕ) (s : ℝ) :
    Real.exp (-(lam * s)) * ((lam * s) ^ (k + 1 + j) / ((k + 1 + j)! : ℝ)) =
      ∫ τ in (0 : ℝ)..s,
        (lam * Real.exp (-(lam * τ)) * ((lam * τ) ^ k / (k ! : ℝ))) *
          (Real.exp (-(lam * (s - τ))) * ((lam * (s - τ)) ^ j / (j ! : ℝ))) := by
  have hcongr :
      (∫ τ in (0 : ℝ)..s,
          (lam * Real.exp (-(lam * τ)) * ((lam * τ) ^ k / (k ! : ℝ))) *
            (Real.exp (-(lam * (s - τ))) * ((lam * (s - τ)) ^ j / (j ! : ℝ)))) =
        (lam ^ (k + 1 + j) * Real.exp (-(lam * s)) / ((k ! : ℝ) * (j ! : ℝ))) *
          ∫ τ in (0 : ℝ)..s, τ ^ k * (s - τ) ^ j := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    have hexp : Real.exp (-(lam * τ)) * Real.exp (-(lam * (s - τ))) = Real.exp (-(lam * s)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hlam_pow : lam * lam ^ k * lam ^ j = lam ^ (k + 1 + j) := by
      rw [← pow_succ', ← pow_add]
    rw [mul_pow, mul_pow]
    calc (lam * Real.exp (-(lam * τ)) * (lam ^ k * τ ^ k / (k ! : ℝ))) *
            (Real.exp (-(lam * (s - τ))) * (lam ^ j * (s - τ) ^ j / (j ! : ℝ)))
        = (lam * lam ^ k * lam ^ j) * (Real.exp (-(lam * τ)) * Real.exp (-(lam * (s - τ)))) /
            ((k ! : ℝ) * (j ! : ℝ)) * (τ ^ k * (s - τ) ^ j) := by ring
      _ = _ := by rw [hexp, hlam_pow]
  rw [hcongr, integral_pow_mul_sub_pow k j s, show k + j + 1 = k + 1 + j by omega]
  have hk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hj : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hkj : ((k + 1 + j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [mul_pow]; field_simp

private lemma integral_poissonWeight_add_eq_iterated {lam T : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T)
    (k j : ℕ) :
    (∫ s in (0 : ℝ)..T,
        Real.exp (-(lam * s)) * ((lam * s) ^ (k + 1 + j) / ((k + 1 + j)! : ℝ))) =
      ∫ τ in (0 : ℝ)..T,
        (lam * Real.exp (-(lam * τ)) * ((lam * τ) ^ k / (k ! : ℝ))) *
          ∫ v in (0 : ℝ)..(T - τ),
            Real.exp (-(lam * v)) * ((lam * v) ^ j / (j ! : ℝ)) := by
  let g : ℝ → ℝ := fun τ ↦ lam * Real.exp (-(lam * τ)) * ((lam * τ) ^ k / (k ! : ℝ))
  let q : ℝ → ℝ := fun v ↦ Real.exp (-(lam * v)) * ((lam * v) ^ j / (j ! : ℝ))
  have hg_nn : ∀ τ, 0 ≤ τ → 0 ≤ g τ := fun τ hτ ↦ by dsimp [g]; positivity
  have hq_nn : ∀ v, 0 ≤ v → 0 ≤ q v := fun v hv ↦ by dsimp [q]; positivity
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hq_cont : Continuous q := by dsimp [q]; fun_prop
  have hlhs_nn : 0 ≤ ∫ s in (0 : ℝ)..T,
      Real.exp (-(lam * s)) * ((lam * s) ^ (k + 1 + j) / ((k + 1 + j)! : ℝ)) :=
    intervalIntegral.integral_nonneg hT fun s hs ↦ by have := hs.1; positivity
  have hrhs_nn : 0 ≤ ∫ τ in (0 : ℝ)..T, g τ * ∫ v in (0 : ℝ)..(T - τ), q v :=
    intervalIntegral.integral_nonneg hT fun τ hτ ↦ mul_nonneg (hg_nn τ hτ.1)
      (intervalIntegral.integral_nonneg (sub_nonneg.mpr hτ.2) fun v hv ↦ hq_nn v hv.1)
  refine (ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn).mp ?_
  have hlhs_int : IntegrableOn (fun s ↦
      Real.exp (-(lam * s)) * ((lam * s) ^ (k + 1 + j) / ((k + 1 + j)! : ℝ))) (Ioc 0 T) :=
    (by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hrhs_cont : Continuous fun τ : ℝ ↦ g τ * ∫ v in (0 : ℝ)..(T - τ), q v := by
    refine hg_cont.mul ?_
    have hprim : Continuous fun y : ℝ ↦ ∫ v in (0 : ℝ)..y, q v :=
      intervalIntegral.continuous_primitive (fun a b ↦ hq_cont.intervalIntegrable a b) 0
    exact hprim.comp (continuous_const.sub continuous_id)
  have hrhs_int : IntegrableOn (fun τ ↦ g τ * ∫ v in (0 : ℝ)..(T - τ), q v) (Ioc 0 T) :=
    hrhs_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
    ofReal_integral_eq_lintegral_ofReal hlhs_int
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by have := hs.1.le; positivity),
    ofReal_integral_eq_lintegral_ofReal hrhs_int
      (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ mul_nonneg (hg_nn τ hτ.1.le)
        (intervalIntegral.integral_nonneg (sub_nonneg.mpr hτ.2) fun v hv ↦ hq_nn v hv.1))]
  let F : ℝ → ℝ → ℝ≥0∞ := fun s τ ↦
    if τ ≤ s then ENNReal.ofReal (g τ * q (s - τ)) else 0
  have hF_meas : Measurable (Function.uncurry F) := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_le measurable_snd measurable_fst
    · exact ENNReal.measurable_ofReal.comp
        ((hg_cont.measurable.comp measurable_snd).mul
          (hq_cont.measurable.comp (measurable_fst.sub measurable_snd)))
  have hlhs_eq :
      (∫⁻ s in Ioc 0 T,
          ENNReal.ofReal (Real.exp (-(lam * s)) *
            ((lam * s) ^ (k + 1 + j) / ((k + 1 + j)! : ℝ)))) =
        ∫⁻ s in Ioc 0 T, ∫⁻ τ in Ioc 0 T, F s τ := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hprod_cont : Continuous fun τ : ℝ ↦ g τ * q (s - τ) :=
      hg_cont.mul (hq_cont.comp (continuous_const.sub continuous_id))
    rw [poissonWeight_add_eq_integral_erlang lam k j s,
      intervalIntegral.integral_of_le hs.1.le,
      ofReal_integral_eq_lintegral_ofReal
        (hprod_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦
          mul_nonneg (hg_nn τ hτ.1.le) (hq_nn (s - τ) (sub_nonneg.mpr hτ.2)))]
    have hsplit :
        (∫⁻ τ in Ioc 0 T, F s τ) =
          (∫⁻ τ in Ioc 0 s, F s τ) + (∫⁻ τ in Ioc s T, F s τ) := by
      rw [← lintegral_union measurableSet_Ioc (Set.disjoint_left.mpr
            fun _ (h1 : _ ∈ Ioc _ _) (h2 : _ ∈ Ioc _ _) ↦ not_lt.mpr h1.2 h2.1),
        Set.Ioc_union_Ioc_eq_Ioc hs.1.le hs.2]
    have hzero : ∫⁻ τ in Ioc s T, F s τ = 0 := by
      refine (setLIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_).trans lintegral_zero
      simp [F, not_le.mpr hτ.1]
    rw [hsplit, hzero, add_zero]
    exact (setLIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ by
      simp [F, hτ.2]).symm
  have hrhs_eq :
      (∫⁻ τ in Ioc 0 T, ∫⁻ s in Ioc 0 T, F s τ) =
        ∫⁻ τ in Ioc 0 T, ENNReal.ofReal (g τ * ∫ v in (0 : ℝ)..(T - τ), q v) := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
    have hsplit :
        (∫⁻ s in Ioc 0 T, F s τ) =
          (∫⁻ s in Ioc 0 τ, F s τ) + (∫⁻ s in Ioc τ T, F s τ) := by
      rw [← lintegral_union measurableSet_Ioc (Set.disjoint_left.mpr
            fun _ (h1 : _ ∈ Ioc _ _) (h2 : _ ∈ Ioc _ _) ↦ not_lt.mpr h1.2 h2.1),
        Set.Ioc_union_Ioc_eq_Ioc hτ.1.le hτ.2]
    have hzero : ∫⁻ s in Ioc 0 τ, F s τ = 0 := by
      have hle : ∫⁻ s in Ioc 0 τ, F s τ = ∫⁻ s in Ioo 0 τ, F s τ :=
        MeasureTheory.setLIntegral_congr Ioo_ae_eq_Ioc.symm
      rw [hle]
      refine (setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_).trans lintegral_zero
      simp [F, not_le.mpr hs.2]
    rw [hsplit, hzero, zero_add]
    have hmain : ∫⁻ s in Ioc τ T, F s τ =
        ENNReal.ofReal (g τ) * ∫⁻ s in Ioc τ T, ENNReal.ofReal (q (s - τ)) := by
      have hm : Measurable fun s : ℝ ↦ ENNReal.ofReal (q (s - τ)) :=
        ENNReal.measurable_ofReal.comp
          (hq_cont.measurable.comp (measurable_id.sub measurable_const))
      calc ∫⁻ s in Ioc τ T, F s τ
          = ∫⁻ s in Ioc τ T, ENNReal.ofReal (g τ) * ENNReal.ofReal (q (s - τ)) :=
            setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
              simp [F, hs.1.le, ENNReal.ofReal_mul (hg_nn τ hτ.1.le)]
        _ = ENNReal.ofReal (g τ) * ∫⁻ s in Ioc τ T, ENNReal.ofReal (q (s - τ)) :=
            lintegral_const_mul _ hm
    have hshift :
        ∫⁻ s in Ioc τ T, ENNReal.ofReal (q (s - τ)) =
          ∫⁻ v in Ioc 0 (T - τ), ENNReal.ofReal (q v) := by
      let ψ : ℝ → ℝ≥0∞ :=
        fun v ↦ if 0 < v ∧ v ≤ T - τ then ENNReal.ofReal (q v) else 0
      have h1 : (∫⁻ s : ℝ, ψ (s + -τ)) = ∫⁻ v : ℝ, ψ v :=
        lintegral_add_right_eq_self ψ (-τ)
      have hlhs_ind :
          (∫⁻ s in Ioc τ T, ENNReal.ofReal (q (s - τ))) = ∫⁻ s : ℝ, ψ (s + -τ) := by
        rw [← lintegral_indicator measurableSet_Ioc]
        refine lintegral_congr fun s ↦ ?_
        simp only [Set.indicator, Set.mem_Ioc, ψ]
        by_cases h : τ < s ∧ s ≤ T
        · have h' : 0 < s + -τ ∧ s + -τ ≤ T - τ :=
            ⟨by linarith [h.1], by linarith [h.2]⟩
          simp [h, h', sub_eq_add_neg]
        · have h' : ¬ (0 < s + -τ ∧ s + -τ ≤ T - τ) :=
            fun hc ↦ h ⟨by linarith [hc.1], by linarith [hc.2]⟩
          simp [h]
      have hrhs_ind :
          (∫⁻ v in Ioc 0 (T - τ), ENNReal.ofReal (q v)) = ∫⁻ v : ℝ, ψ v := by
        rw [← lintegral_indicator measurableSet_Ioc]
        refine lintegral_congr fun v ↦ ?_
        simp only [Set.indicator, Set.mem_Ioc, ψ]
      rw [hlhs_ind, h1, hrhs_ind]
    have hq_int :
        ∫⁻ v in Ioc 0 (T - τ), ENNReal.ofReal (q v) =
          ENNReal.ofReal (∫ v in (0 : ℝ)..(T - τ), q v) := by
      rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hτ.2),
        ofReal_integral_eq_lintegral_ofReal
          (hq_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ hq_nn v hv.1.le)]
    rw [hmain, hshift, hq_int, ← ENNReal.ofReal_mul (hg_nn τ hτ.1.le)]
  rw [hlhs_eq, ← hrhs_eq]
  exact lintegral_lintegral_swap hF_meas.aemeasurable

private lemma integral_poissonWeight_add_le_mul {lam T : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T)
    (k j : ℕ) :
    (∫ s in (0 : ℝ)..T,
        Real.exp (-(lam * s)) * ((lam * s) ^ (k + 1 + j) / ((k + 1 + j)! : ℝ))) ≤
      (∫ τ in (0 : ℝ)..(lam * T), Real.exp (-τ) * (τ ^ k / (k ! : ℝ))) *
        ∫ v in (0 : ℝ)..T, Real.exp (-(lam * v)) * ((lam * v) ^ j / (j ! : ℝ)) := by
  rw [integral_poissonWeight_add_eq_iterated hlam hT k j]
  let g : ℝ → ℝ := fun τ ↦ lam * Real.exp (-(lam * τ)) * ((lam * τ) ^ k / (k ! : ℝ))
  let q : ℝ → ℝ := fun v ↦ Real.exp (-(lam * v)) * ((lam * v) ^ j / (j ! : ℝ))
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hq_cont : Continuous q := by dsimp [q]; fun_prop
  have hmono : ∀ τ ∈ Set.Icc (0 : ℝ) T,
      g τ * (∫ v in (0 : ℝ)..(T - τ), q v) ≤ g τ * ∫ v in (0 : ℝ)..T, q v :=
    fun τ hτ ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (by dsimp [g]; have := hτ.1; positivity)
    rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hτ.2),
      intervalIntegral.integral_of_le hT]
    exact setIntegral_mono_set
      (hq_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ by
        dsimp [q]; have := hv.1.le; positivity)
      (Eventually.of_forall fun v hv ↦ ⟨hv.1, hv.2.trans (sub_le_self T hτ.1)⟩)
  have hprim : Continuous fun y : ℝ ↦ ∫ v in (0 : ℝ)..y, q v :=
    intervalIntegral.continuous_primitive (fun a b ↦ hq_cont.intervalIntegrable a b) 0
  have hint_lhs : IntervalIntegrable
      (fun τ ↦ g τ * ∫ v in (0 : ℝ)..(T - τ), q v) volume 0 T :=
    (hg_cont.mul (hprim.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 T
  have hint_rhs : IntervalIntegrable (fun τ ↦ g τ * ∫ v in (0 : ℝ)..T, q v) volume 0 T :=
    (hg_cont.mul continuous_const).intervalIntegrable 0 T
  have hle := intervalIntegral.integral_mono_on hT hint_lhs hint_rhs hmono
  refine hle.trans_eq ?_
  rw [intervalIntegral.integral_mul_const]
  congr 1
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ Real.exp (-u) * (u ^ k / (k ! : ℝ))) (a := 0) (b := T) (c := lam) hlam.ne'
  rw [mul_zero, smul_eq_mul] at hcomp
  have hrew : (∫ τ in (0 : ℝ)..T, g τ) =
      lam * ∫ τ in (0 : ℝ)..T, Real.exp (-(lam * τ)) * ((lam * τ) ^ k / (k ! : ℝ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ by dsimp [g]; ring
  rw [hrew, hcomp, mul_inv_cancel_left₀ hlam.ne']

private lemma mul_le_integral_poissonWeight_add_two_mul {lam T : ℝ} (hlam : 0 < lam)
    (hT : 0 ≤ T) (k j : ℕ) :
    (∫ τ in (0 : ℝ)..(lam * T), Real.exp (-τ) * (τ ^ k / (k ! : ℝ))) *
        (∫ v in (0 : ℝ)..T, Real.exp (-(lam * v)) * ((lam * v) ^ j / (j ! : ℝ))) ≤
      ∫ s in (0 : ℝ)..(2 * T),
        Real.exp (-(lam * s)) * ((lam * s) ^ (k + 1 + j) / ((k + 1 + j)! : ℝ)) := by
  rw [integral_poissonWeight_add_eq_iterated hlam (by linarith) k j]
  let g : ℝ → ℝ := fun τ ↦ lam * Real.exp (-(lam * τ)) * ((lam * τ) ^ k / (k ! : ℝ))
  let q : ℝ → ℝ := fun v ↦ Real.exp (-(lam * v)) * ((lam * v) ^ j / (j ! : ℝ))
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hq_cont : Continuous q := by dsimp [q]; fun_prop
  have hprim : Continuous fun y : ℝ ↦ ∫ v in (0 : ℝ)..y, q v :=
    intervalIntegral.continuous_primitive (fun a b ↦ hq_cont.intervalIntegrable a b) 0
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ Real.exp (-u) * (u ^ k / (k ! : ℝ))) (a := 0) (b := T) (c := lam) hlam.ne'
  rw [mul_zero, smul_eq_mul] at hcomp
  have hg_int :
      (∫ τ in (0 : ℝ)..(lam * T), Real.exp (-τ) * (τ ^ k / (k ! : ℝ))) =
        ∫ τ in (0 : ℝ)..T, g τ := by
    have hrew : (∫ τ in (0 : ℝ)..T, g τ) =
        lam * ∫ τ in (0 : ℝ)..T, Real.exp (-(lam * τ)) * ((lam * τ) ^ k / (k ! : ℝ)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ ↦ by dsimp [g]; ring
    rw [hrew, hcomp, mul_inv_cancel_left₀ hlam.ne']
  rw [hg_int, ← intervalIntegral.integral_mul_const]
  have hstep1 :
      (∫ τ in (0 : ℝ)..T, g τ * ∫ v in (0 : ℝ)..T, q v) ≤
        ∫ τ in (0 : ℝ)..T, g τ * ∫ v in (0 : ℝ)..(2 * T - τ), q v := by
    have hint_lhs : IntervalIntegrable (fun τ ↦ g τ * ∫ v in (0 : ℝ)..T, q v) volume 0 T :=
      (hg_cont.mul continuous_const).intervalIntegrable 0 T
    have hint_rhs : IntervalIntegrable
        (fun τ ↦ g τ * ∫ v in (0 : ℝ)..(2 * T - τ), q v) volume 0 T :=
      (hg_cont.mul (hprim.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 T
    refine intervalIntegral.integral_mono_on hT hint_lhs hint_rhs fun τ hτ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (by dsimp [g]; have := hτ.1; positivity)
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le (by linarith [hτ.2])]
    exact setIntegral_mono_set
      (hq_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ by
        dsimp [q]; have := hv.1.le; positivity)
      (Eventually.of_forall fun v hv ↦ ⟨hv.1, hv.2.trans (by linarith [hτ.2])⟩)
  refine hstep1.trans ?_
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le (by linarith)]
  have hprod_cont : Continuous fun τ : ℝ ↦ g τ * ∫ v in (0 : ℝ)..(2 * T - τ), q v :=
    hg_cont.mul (hprim.comp (continuous_const.sub continuous_id))
  exact setIntegral_mono_set
    (hprod_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦
      mul_nonneg (by dsimp [g]; have := hτ.1.le; positivity)
        (intervalIntegral.integral_nonneg (sub_nonneg.mpr hτ.2) fun v hv ↦ by
          dsimp [q]; have := hv.1; positivity))
    (Eventually.of_forall fun τ hτ ↦ ⟨hτ.1, by linarith [hτ.2]⟩)

end PoissonErlangHelpers

/-! ### 2. Discrete-Time First-Entrance and Hitting Probabilities -/

section DiscreteHitting

/-- Discrete-time probability that `latticeWalk d` started at `u : Fin d → ℤ` hits the origin
`0` for the first time at step `k`. For `d = 0`, `Fin 0 → ℤ` has only `0`, so the probability is
`1` at `k = 0` and `0` otherwise. -/
def discreteFirstHitZeroProb (d : ℕ) (k : ℕ) (u : Fin d → ℤ) : ℝ :=
  if h : d = 0 then (if k = 0 then 1 else 0)
  else
    have : NeZero d := ⟨h⟩
    (markovChainLaw (Measure.dirac u) (latticeWalk d)).real
      {w : ℕ → Fin d → ℤ | w k = 0 ∧ ∀ j < k, w j ≠ 0}

/-- Definitional expansion of `discreteFirstHitZeroProb`. -/
theorem discreteFirstHitZeroProb_def (d : ℕ) (k : ℕ) (u : Fin d → ℤ) :
    discreteFirstHitZeroProb d k u =
      if h : d = 0 then (if k = 0 then 1 else 0)
      else
        have : NeZero d := ⟨h⟩
        (markovChainLaw (Measure.dirac u) (latticeWalk d)).real
          {w : ℕ → Fin d → ℤ | w k = 0 ∧ ∀ j < k, w j ≠ 0} := rfl

/-- Discrete-time probability that `latticeWalk d` started at `u : Fin d → ℤ` visits the origin
`0` within the first `n` steps (including time `0`). -/
def discreteHittingZeroProb (d : ℕ) (n : ℕ) (u : Fin d → ℤ) : ℝ :=
  if h : d = 0 then 1
  else
    have : NeZero d := ⟨h⟩
    (markovChainLaw (Measure.dirac u) (latticeWalk d)).real
      {w : ℕ → Fin d → ℤ | ∃ k ≤ n, w k = 0}

/-- Definitional expansion of `discreteHittingZeroProb`. -/
theorem discreteHittingZeroProb_def (d : ℕ) (n : ℕ) (u : Fin d → ℤ) :
    discreteHittingZeroProb d n u =
      if h : d = 0 then 1
      else
        have : NeZero d := ⟨h⟩
        (markovChainLaw (Measure.dirac u) (latticeWalk d)).real
          {w : ℕ → Fin d → ℤ | ∃ k ≤ n, w k = 0} := rfl

private lemma measurableSet_firstHitZero (d k : ℕ) :
    MeasurableSet {w : ℕ → Fin d → ℤ | w k = 0 ∧ ∀ j < k, w j ≠ 0} := by
  have heq : {w : ℕ → Fin d → ℤ | w k = 0 ∧ ∀ j < k, w j ≠ 0} =
      ((fun w : ℕ → Fin d → ℤ ↦ w k) ⁻¹' {0}) ∩
        ⋂ j : Fin k, (fun w : ℕ → Fin d → ℤ ↦ w j.1) ⁻¹' ({0}ᶜ) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_iInter, Set.mem_compl_iff]
    exact ⟨fun ⟨hk, hlt⟩ ↦ ⟨hk, fun j ↦ hlt j.1 j.2⟩,
      fun ⟨hk, hlt⟩ ↦ ⟨hk, fun j hj ↦ hlt ⟨j, hj⟩⟩⟩
  rw [heq]
  exact ((measurableSet_singleton (0 : Fin d → ℤ)).preimage (measurable_pi_apply k)).inter
    (MeasurableSet.iInter fun j ↦
      (measurableSet_singleton (0 : Fin d → ℤ)).compl.preimage (measurable_pi_apply j.1))

private lemma measurableSet_hitZeroBy (d n : ℕ) :
    MeasurableSet {w : ℕ → Fin d → ℤ | ∃ k ≤ n, w k = 0} := by
  have heq : {w : ℕ → Fin d → ℤ | ∃ k ≤ n, w k = 0} =
      ⋃ k ∈ Finset.range (n + 1), (fun w : ℕ → Fin d → ℤ ↦ w k) ⁻¹' {0} := by
    ext w; simp
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun k _ ↦
    (measurableSet_singleton (0 : Fin d → ℤ)).preimage (measurable_pi_apply k)

private lemma hitZeroBy_eq_biUnion_firstHit (d n : ℕ) :
    {w : ℕ → Fin d → ℤ | ∃ k ≤ n, w k = 0} =
      ⋃ k ∈ Finset.range (n + 1),
        {w : ℕ → Fin d → ℤ | w k = 0 ∧ ∀ j < k, w j ≠ 0} := by
  classical
  ext w; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨k, hkn, hwk⟩
    have hex : ∃ m, w m = 0 := ⟨k, hwk⟩
    exact ⟨Nat.find hex, (Nat.find_min' hex hwk).trans hkn, Nat.find_spec hex,
      fun j hj ↦ Nat.find_min hex hj⟩
  · rintro ⟨k, hkn, hwk, -⟩; exact ⟨k, hkn, hwk⟩

private lemma pairwiseDisjoint_firstHit (d : ℕ) (S : Set ℕ) :
    S.PairwiseDisjoint
      (fun k ↦ {w : ℕ → Fin d → ℤ | w k = 0 ∧ ∀ j < k, w j ≠ 0}) := by
  intro a _ b _ hab
  refine Set.disjoint_left.mpr fun w ha hb ↦ ?_
  rcases lt_or_gt_of_ne hab with h | h
  · exact hb.2 a h ha.1
  · exact ha.2 b h hb.1

/-- Nonnegativity of `discreteFirstHitZeroProb`. -/
theorem discreteFirstHitZeroProb_nonneg (d k : ℕ) (u : Fin d → ℤ) :
    0 ≤ discreteFirstHitZeroProb d k u := by
  rw [discreteFirstHitZeroProb_def]
  by_cases hd : d = 0
  · simp [hd]; split_ifs <;> norm_num
  · simp [hd, measureReal_nonneg]

/-- Upper bound `discreteFirstHitZeroProb d k u ≤ 1`. -/
theorem discreteFirstHitZeroProb_le_one (d k : ℕ) (u : Fin d → ℤ) :
    discreteFirstHitZeroProb d k u ≤ 1 := by
  rw [discreteFirstHitZeroProb_def]
  by_cases hd : d = 0
  · simp [hd]; split_ifs <;> norm_num
  · have : NeZero d := ⟨hd⟩
    simp only [hd, dite_false, measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- At step `k = 0`, `discreteFirstHitZeroProb d 0 u` is `1` if `u = 0` and `0` otherwise. -/
@[simp, grind =]
theorem discreteFirstHitZeroProb_zero_step (d : ℕ) (u : Fin d → ℤ) :
    discreteFirstHitZeroProb d 0 u = if u = 0 then 1 else 0 := by
  rw [discreteFirstHitZeroProb_def]
  by_cases hd : d = 0
  · subst hd
    have hu : u = 0 := funext fun i ↦ Fin.elim0 i
    simp [hu]
  · have : NeZero d := ⟨hd⟩
    simp only [hd, dite_false]
    have hset : {w : ℕ → Fin d → ℤ | w 0 = 0 ∧ ∀ j < 0, w j ≠ 0} =
        (fun w : ℕ → Fin d → ℤ ↦ w 0) ⁻¹' {0} := by
      ext w; simp
    rw [hset, measureReal_def,
      ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 0),
      markovChainLaw_map_eval_zero, Measure.dirac_apply' _ (measurableSet_singleton 0)]
    by_cases hu : u = 0 <;> simp [hu]

/-- Starting at the origin `0`, no positive step can be the first visit to `0`. -/
@[simp, grind =]
theorem discreteFirstHitZeroProb_succ_zero (d k : ℕ) :
    discreteFirstHitZeroProb d (k + 1) 0 = 0 := by
  rw [discreteFirstHitZeroProb_def]
  by_cases hd : d = 0
  · simp [hd]
  · have : NeZero d := ⟨hd⟩
    simp only [hd, dite_false, measureReal_def]
    have hzero : markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d)
        {w : ℕ → Fin d → ℤ | w (k + 1) = 0 ∧ ∀ j < k + 1, w j ≠ 0} = 0 := by
      refine le_antisymm ?_ bot_le
      calc markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d)
              {w : ℕ → Fin d → ℤ | w (k + 1) = 0 ∧ ∀ j < k + 1, w j ≠ 0}
          ≤ markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d)
              ((fun w : ℕ → Fin d → ℤ ↦ w 0) ⁻¹' ({0}ᶜ)) :=
            measure_mono fun w hw ↦ hw.2 0 (Nat.zero_lt_succ k)
        _ = 0 := by
            rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 0).compl,
              markovChainLaw_map_eval_zero,
              Measure.dirac_apply' _ (measurableSet_singleton 0).compl]
            simp
    rw [hzero, ENNReal.toReal_zero]

/-- Cumulative discrete hitting probability equals the sum of first-hitting probabilities up to
step `n`. -/
theorem discreteHittingZeroProb_eq_sum_firstHit (d n : ℕ) (u : Fin d → ℤ) :
    discreteHittingZeroProb d n u =
      ∑ k ∈ Finset.range (n + 1), discreteFirstHitZeroProb d k u := by
  rw [discreteHittingZeroProb_def]
  by_cases hd : d = 0
  · simp [discreteFirstHitZeroProb_def, hd]
  · have : NeZero d := ⟨hd⟩
    simp_rw [discreteFirstHitZeroProb_def, hd, dite_false]
    rw [hitZeroBy_eq_biUnion_firstHit d n,
      measureReal_biUnion_finset (pairwiseDisjoint_firstHit d _)
        fun k _ ↦ measurableSet_firstHitZero d k]

/-- Nonnegativity of `discreteHittingZeroProb`. -/
theorem discreteHittingZeroProb_nonneg (d n : ℕ) (u : Fin d → ℤ) :
    0 ≤ discreteHittingZeroProb d n u := by
  rw [discreteHittingZeroProb_eq_sum_firstHit]
  exact Finset.sum_nonneg fun k _ ↦ discreteFirstHitZeroProb_nonneg d k u

/-- Upper bound `discreteHittingZeroProb d n u ≤ 1`. -/
theorem discreteHittingZeroProb_le_one (d n : ℕ) (u : Fin d → ℤ) :
    discreteHittingZeroProb d n u ≤ 1 := by
  rw [discreteHittingZeroProb_def]
  by_cases hd : d = 0
  · simp [hd]
  · have : NeZero d := ⟨hd⟩
    simp only [hd, dite_false, measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- At step `n = 0`, `discreteHittingZeroProb d 0 u` is `1` if `u = 0` and `0` otherwise. -/
@[simp, grind =]
theorem discreteHittingZeroProb_zero_step (d : ℕ) (u : Fin d → ℤ) :
    discreteHittingZeroProb d 0 u = if u = 0 then 1 else 0 := by
  rw [discreteHittingZeroProb_eq_sum_firstHit, Finset.sum_range_one,
    discreteFirstHitZeroProb_zero_step]

/-- Starting at the origin `0`, `discreteHittingZeroProb d n 0 = 1`. -/
@[simp, grind =]
theorem discreteHittingZeroProb_zero_state (d n : ℕ) :
    discreteHittingZeroProb d n 0 = 1 := by
  rw [discreteHittingZeroProb_eq_sum_firstHit, Finset.sum_range_succ']
  simp

/-- Monotonicity of `discreteHittingZeroProb` in the step horizon `n`. -/
theorem discreteHittingZeroProb_mono (d : ℕ) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    (u : Fin d → ℤ) :
    discreteHittingZeroProb d n₁ u ≤ discreteHittingZeroProb d n₂ u := by
  rw [discreteHittingZeroProb_eq_sum_firstHit, discreteHittingZeroProb_eq_sum_firstHit]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h))
    fun k _ _ ↦ discreteFirstHitZeroProb_nonneg d k u

/-- Spatial negation symmetry of `discreteFirstHitZeroProb`. -/
@[simp, grind =]
theorem discreteFirstHitZeroProb_neg (d k : ℕ) (u : Fin d → ℤ) :
    discreteFirstHitZeroProb d k (-u) = discreteFirstHitZeroProb d k u := by
  rw [discreteFirstHitZeroProb_def, discreteFirstHitZeroProb_def]
  by_cases hd : d = 0
  · simp [hd]
  · have : NeZero d := ⟨hd⟩
    simp only [hd, dite_false]
    have hmap : (markovChainLaw (Measure.dirac u) (latticeWalk d)).map
        (fun w n ↦ -w n) = markovChainLaw (Measure.dirac (-u)) (latticeWalk d) := by
      have htrans (s : Fin d → ℤ) : (latticeWalk d s).map Neg.neg = latticeWalk d (-s) := by
        calc (latticeWalk d s).map Neg.neg
            = (latticeStepMeasure d).map (fun z ↦ -(s + z)) := by
              rw [latticeWalk_apply, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
              rfl
          _ = ((latticeStepMeasure d).map Neg.neg).map (fun z ↦ -s + z) := by
              rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
              congr 1; funext z; simp [add_comm]
          _ = latticeWalk d (-s) := by
              rw [latticeStepMeasure_map_neg d, ← latticeWalk_apply]
      have hdirac : (Measure.dirac u).map (Neg.neg : (Fin d → ℤ) → Fin d → ℤ) =
          Measure.dirac (-u) := Measure.map_dirac' Measurable.of_discrete u
      rw [← hdirac]
      exact Measure.markovChainLaw_map_comp (Measure.dirac u) (latticeWalk d) (latticeWalk d)
        Measurable.of_discrete htrans
    have hmeas_neg : Measurable (fun (w : ℕ → Fin d → ℤ) (n : ℕ) ↦ -w n) :=
      measurable_pi_iff.mpr fun n ↦ measurable_neg.comp (measurable_pi_apply n)
    rw [measureReal_def, measureReal_def, ← hmap,
      Measure.map_apply hmeas_neg (measurableSet_firstHitZero d k)]
    congr 2; ext w; simp

/-- Spatial negation symmetry of `discreteHittingZeroProb`. -/
@[simp, grind =]
theorem discreteHittingZeroProb_neg (d n : ℕ) (u : Fin d → ℤ) :
    discreteHittingZeroProb d n (-u) = discreteHittingZeroProb d n u := by
  simp only [discreteHittingZeroProb_eq_sum_firstHit, discreteFirstHitZeroProb_neg]

/-- Discrete-time first-entrance renewal decomposition for `latticeWalk d` (`[NeZero d]`):
for every `m : ℕ` and `u : Fin d → ℤ`, `((latticeWalk d ^ m) 0).real {u}` equals
`∑ k ≤ m, discreteFirstHitZeroProb d k u * ((latticeWalk d ^ (m - k)) 0).real {0}`. -/
theorem latticeWalk_pow_real_zero_eq_sum_firstHit (d : ℕ) [NeZero d] (m : ℕ)
    (u : Fin d → ℤ) :
    ((latticeWalk d ^ m) 0).real {u} =
      ∑ k ∈ Finset.range (m + 1),
        discreteFirstHitZeroProb d k u * ((latticeWalk d ^ (m - k)) 0).real {0} := by
  classical
  have hd : d ≠ 0 := NeZero.ne d
  let P := markovChainLaw (Measure.dirac u) (latticeWalk d)
  have hlhs : ((latticeWalk d ^ m) 0).real {u} = P.real {w : ℕ → Fin d → ℤ | w m = 0} := by
    rw [measureReal_def, measureReal_def, latticeWalk_pow_symm d m 0 u]
    have hev := Measure.markovChainLaw_setOf_apply_eq_comp (Measure.dirac u) (latticeWalk d) m
      (0 : Fin d → ℤ)
    rw [Measure.dirac_bind (Kernel.measurable _)] at hev
    rw [← hev]
  let E : ℕ → Set (ℕ → Fin d → ℤ) := fun k ↦
    {w : ℕ → Fin d → ℤ | w k = 0 ∧ ∀ j < k, w j ≠ 0}
  have hunion : {w : ℕ → Fin d → ℤ | w m = 0} =
      ⋃ k ∈ Finset.range (m + 1), (E k ∩ {w : ℕ → Fin d → ℤ | w m = 0}) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff,
      Set.mem_inter_iff, E]
    constructor
    · intro hwm
      have hex : ∃ k, w k = 0 := ⟨m, hwm⟩
      exact ⟨Nat.find hex, Nat.find_min' hex hwm, ⟨Nat.find_spec hex,
        fun j hj ↦ Nat.find_min hex hj⟩, hwm⟩
    · rintro ⟨_, _, _, hwm⟩; exact hwm
  have hdisj : (Finset.range (m + 1) : Set ℕ).PairwiseDisjoint
      (fun k ↦ E k ∩ {w : ℕ → Fin d → ℤ | w m = 0}) :=
    (pairwiseDisjoint_firstHit d _).mono fun _ ↦ Set.inter_subset_left
  have hmeas_E (k : ℕ) : MeasurableSet (E k ∩ {w : ℕ → Fin d → ℤ | w m = 0}) :=
    (measurableSet_firstHitZero d k).inter
      ((measurableSet_singleton (0 : Fin d → ℤ)).preimage (measurable_pi_apply m))
  rw [hlhs, hunion, measureReal_biUnion_finset hdisj fun k _ ↦ hmeas_E k]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  let A : Set (Fin (k + 1) → Fin d → ℤ) :=
    {v | v (Fin.last k) = 0 ∧ ∀ j : Fin (k + 1), j.1 < k → v j ≠ 0}
  have hA : MeasurableSet A := by
    have hA_eq : A = ((fun v : Fin (k + 1) → Fin d → ℤ ↦ v (Fin.last k)) ⁻¹' {0}) ∩
        ⋂ j : Fin k,
          (fun v : Fin (k + 1) → Fin d → ℤ ↦ v j.castSucc) ⁻¹' ({0}ᶜ) := by
      ext v
      simp only [A, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff, Set.mem_iInter, Set.mem_compl_iff]
      refine ⟨fun ⟨hl, hlt⟩ ↦ ⟨hl, fun j ↦ hlt j.castSucc j.2⟩,
        fun ⟨hl, hlt⟩ ↦ ⟨hl, fun j hj ↦ ?_⟩⟩
      exact hlt ⟨j.1, hj⟩
    rw [hA_eq]
    exact ((measurableSet_singleton 0).preimage (measurable_pi_apply _)).inter
      (MeasurableSet.iInter fun j ↦ (measurableSet_singleton 0).compl.preimage
        (measurable_pi_apply _))
  have hE_pre : E k = (fun w (i : Fin (k + 1)) ↦ w i.1) ⁻¹' A := by
    ext w; simp only [E, A, Set.mem_ofPred_eq, Set.mem_preimage, Fin.val_last]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun j hj ↦ h2 j.1 hj⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun j hj ↦ h2 ⟨j, by omega⟩ hj⟩⟩
  have hshift := Measure.markovChainLaw_restrict_map_shift_iterate (Measure.dirac u)
    (latticeWalk d) k hA
  rw [← hE_pre] at hshift
  have hmap_dirac : ((P.restrict (E k)).map fun w ↦ w k) = P (E k) • Measure.dirac 0 := by
    have hae : (fun w : ℕ → Fin d → ℤ ↦ w k) =ᵐ[P.restrict (E k)] fun _ ↦ 0 :=
      ae_restrict_of_forall_mem (measurableSet_firstHitZero d k) fun w hw ↦ hw.1
    rw [Measure.map_congr hae, Measure.map_const, Measure.restrict_apply_univ]
  have hmarkov_smul :
      markovChainLaw (P (E k) • Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d) =
        P (E k) • markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d) := by
    rw [Measure.markovChainLaw_eq_comp, Measure.markovChainLaw_eq_comp]
    exact Measure.bind_smul _ _ (Kernel.measurable _).aemeasurable
  have heval := congrArg (fun μ : Measure (ℕ → Fin d → ℤ) ↦ μ {w | w (m - k) = 0})
    (hshift.trans (by rw [hmap_dirac, hmarkov_smul]))
  have hB : MeasurableSet {w : ℕ → Fin d → ℤ | w (m - k) = 0} :=
    (measurableSet_singleton 0).preimage (measurable_pi_apply (m - k))
  rw [Measure.map_apply (measurable_shift_iterate k) hB, Measure.restrict_apply
      (hB.preimage (measurable_shift_iterate k)), smul_apply, smul_eq_mul] at heval
  have hpre_eq : ((shift (Fin d → ℤ))^[k] ⁻¹' {w | w (m - k) = 0}) ∩ E k =
      E k ∩ {w | w m = 0} := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, shift_iterate_apply]
    rw [show m - k + k = m by omega, and_comm]
  rw [hpre_eq] at heval
  have h0m : markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d)
      {w | w (m - k) = 0} = (latticeWalk d ^ (m - k)) 0 {0} := by
    rw [Measure.markovChainLaw_setOf_apply_eq_comp, Measure.dirac_bind (Kernel.measurable _)]
  rw [h0m] at heval
  dsimp only [P]
  simp only [measureReal_def, heval, ENNReal.toReal_mul, discreteFirstHitZeroProb_def, hd,
    dite_false]
  rfl

end DiscreteHitting

/-! ### 3. Continuous-Time Hitting Probability and Occupation-Time Renewal Bounds -/

section ContinuousHitting

/-- Probability that the continuous-time simple symmetric random walk on `Fin d → ℤ` with edge
conductance `r` (total jump rate `2 * d * r`), started at `u`, hits the origin `0` by time `t`,
defined via Poisson subordination of `latticeWalk d`. For `t < 0` it is `0`; for `t ≥ 0` and
`r ≤ 0` the jump rate is `0`. -/
def hittingTimeZeroProb (d : ℕ) (r : ℝ) (t : ℝ) (u : Fin d → ℤ) : ℝ :=
  if t < 0 then 0
  else
    let lam : ℝ := max (2 * (d : ℝ) * r * t) 0
    ∑' n : ℕ, Real.exp (-lam) * (lam ^ n / (n ! : ℝ)) * discreteHittingZeroProb d n u

/-- Definitional expansion of `hittingTimeZeroProb`. -/
theorem hittingTimeZeroProb_def (d : ℕ) (r : ℝ) (t : ℝ) (u : Fin d → ℤ) :
    hittingTimeZeroProb d r t u =
      if t < 0 then 0
      else
        let lam : ℝ := max (2 * (d : ℝ) * r * t) 0
        ∑' n : ℕ, Real.exp (-lam) * (lam ^ n / (n ! : ℝ)) *
          discreteHittingZeroProb d n u := rfl

private lemma summable_poisson_discreteHitting (d : ℕ) (lam : ℝ) (u : Fin d → ℤ) :
    Summable fun n : ℕ ↦
      Real.exp (-lam) * (lam ^ n / (n ! : ℝ)) * discreteHittingZeroProb d n u := by
  by_cases hlam : 0 ≤ lam
  · exact (hasSum_poissonWeight lam).summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (by positivity) (discreteHittingZeroProb_nonneg d n u))
      (fun n ↦ mul_le_of_le_one_right (by positivity) (discreteHittingZeroProb_le_one d n u))
  · refine ((hasSum_poissonWeight |lam|).summable.mul_left
        (Real.exp (|lam| - lam))).of_norm_bounded fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_pow,
      Nat.abs_cast, abs_of_nonneg (discreteHittingZeroProb_nonneg d n u)]
    have hexp : Real.exp (|lam| - lam) * Real.exp (-|lam|) = Real.exp (-lam) := by
      rw [← Real.exp_add]; congr 1; ring
    refine (mul_le_of_le_one_right (by positivity)
        (discreteHittingZeroProb_le_one d n u)).trans_eq ?_
    calc Real.exp (-lam) * (|lam| ^ n / (n ! : ℝ))
        = (Real.exp (|lam| - lam) * Real.exp (-|lam|)) * (|lam| ^ n / (n ! : ℝ)) := by rw [hexp]
      _ = Real.exp (|lam| - lam) * (Real.exp (-|lam|) * (|lam| ^ n / (n ! : ℝ))) := by ring

/-- For `t < 0`, `hittingTimeZeroProb d r t u = 0`. -/
@[simp, grind =]
theorem hittingTimeZeroProb_of_neg (d : ℕ) (r : ℝ) {t : ℝ} (ht : t < 0) (u : Fin d → ℤ) :
    hittingTimeZeroProb d r t u = 0 := by
  simp [hittingTimeZeroProb_def, ht]

/-- At time `t = 0`, `hittingTimeZeroProb d r 0 u` is `1` if `u = 0` and `0` otherwise. -/
@[simp, grind =]
theorem hittingTimeZeroProb_zero_time (d : ℕ) (r : ℝ) (u : Fin d → ℤ) :
    hittingTimeZeroProb d r 0 u = if u = 0 then 1 else 0 := by
  rw [hittingTimeZeroProb_def]
  simp only [lt_self_iff_false, ↓reduceIte, mul_zero, max_self, neg_zero, Real.exp_zero, one_mul]
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

/-- Starting at the origin `0` with `0 ≤ t`, `hittingTimeZeroProb d r t 0 = 1`. -/
@[simp, grind =]
theorem hittingTimeZeroProb_zero_state (d : ℕ) (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    hittingTimeZeroProb d r t 0 = 1 := by
  rw [hittingTimeZeroProb_def]
  simp only [not_lt.mpr ht, ↓reduceIte, discreteHittingZeroProb_zero_state, mul_one]
  exact (hasSum_poissonWeight _).tsum_eq

/-- Nonnegativity of `hittingTimeZeroProb`. -/
theorem hittingTimeZeroProb_nonneg (d : ℕ) (r t : ℝ) (u : Fin d → ℤ) :
    0 ≤ hittingTimeZeroProb d r t u := by
  rw [hittingTimeZeroProb_def]
  split_ifs with ht
  · exact le_rfl
  · refine tsum_nonneg fun n ↦ mul_nonneg ?_ (discreteHittingZeroProb_nonneg d n u)
    have hlam : 0 ≤ max (2 * (d : ℝ) * r * t) 0 := le_max_right _ _
    positivity

/-- Upper bound `hittingTimeZeroProb d r t u ≤ 1`. -/
theorem hittingTimeZeroProb_le_one (d : ℕ) (r t : ℝ) (u : Fin d → ℤ) :
    hittingTimeZeroProb d r t u ≤ 1 := by
  rw [hittingTimeZeroProb_def]
  split_ifs with ht
  · exact zero_le_one
  · set lam : ℝ := max (2 * (d : ℝ) * r * t) 0
    have hlam : 0 ≤ lam := le_max_right _ _
    rw [← (hasSum_poissonWeight lam).tsum_eq]
    exact (summable_poisson_discreteHitting d lam u).tsum_le_tsum
      (fun n ↦ mul_le_of_le_one_right (by positivity) (discreteHittingZeroProb_le_one d n u))
      (hasSum_poissonWeight lam).summable

/-- Spatial negation symmetry of `hittingTimeZeroProb`. -/
@[simp, grind =]
theorem hittingTimeZeroProb_neg (d : ℕ) (r t : ℝ) (u : Fin d → ℤ) :
    hittingTimeZeroProb d r t (-u) = hittingTimeZeroProb d r t u := by
  rw [hittingTimeZeroProb_def, hittingTimeZeroProb_def]
  split_ifs with ht
  · rfl
  · exact tsum_congr fun n ↦ by rw [discreteHittingZeroProb_neg]

/-- Conductance time-rescaling identity: for `0 < r`,
`hittingTimeZeroProb d r t u = hittingTimeZeroProb d 1 (r * t) u`. -/
theorem hittingTimeZeroProb_scale (d : ℕ) {r : ℝ} (hr : 0 < r) (t : ℝ) (u : Fin d → ℤ) :
    hittingTimeZeroProb d r t u = hittingTimeZeroProb d 1 (r * t) u := by
  rw [hittingTimeZeroProb_def, hittingTimeZeroProb_def]
  by_cases ht : t < 0
  · simp [ht, mul_neg_of_pos_of_neg hr ht]
  · have hrt : ¬ r * t < 0 := not_lt.mpr (mul_nonneg hr.le (not_lt.mp ht))
    simp [ht, hrt, mul_one, mul_assoc]

private lemma summable_firstHit_mul_erlang (d : ℕ) {lam : ℝ} (hlam : 0 ≤ lam)
    (u : Fin d → ℤ) :
    Summable fun k : ℕ ↦ discreteFirstHitZeroProb d (k + 1) u *
      ∫ τ in (0 : ℝ)..lam, Real.exp (-τ) * (τ ^ k / (k ! : ℝ)) := by
  have hterm_nn (k : ℕ) :
      0 ≤ discreteFirstHitZeroProb d (k + 1) u *
        ∫ τ in (0 : ℝ)..lam, Real.exp (-τ) * (τ ^ k / (k ! : ℝ)) :=
    mul_nonneg (discreteFirstHitZeroProb_nonneg d (k + 1) u)
      (intervalIntegral.integral_nonneg hlam fun τ hτ ↦ by have := hτ.1; positivity)
  have hf_summable : Summable fun k : ℕ ↦ discreteFirstHitZeroProb d (k + 1) u := by
    refine summable_of_sum_range_le (fun k ↦ discreteFirstHitZeroProb_nonneg d (k + 1) u)
      (c := 1) fun N ↦ ?_
    calc ∑ k ∈ Finset.range N, discreteFirstHitZeroProb d (k + 1) u
        ≤ ∑ k ∈ Finset.range (N + 1), discreteFirstHitZeroProb d k u := by
          rw [Finset.sum_range_succ']; linarith [discreteFirstHitZeroProb_nonneg d 0 u]
      _ = discreteHittingZeroProb d N u := (discreteHittingZeroProb_eq_sum_firstHit d N u).symm
      _ ≤ 1 := discreteHittingZeroProb_le_one d N u
  refine hf_summable.of_nonneg_of_le hterm_nn fun k ↦ ?_
  refine mul_le_of_le_one_right (discreteFirstHitZeroProb_nonneg d (k + 1) u) ?_
  rw [integral_erlang_eq_tsum_tail k lam]
  have htail := (hasSum_poissonWeight lam).summable.sum_add_tsum_nat_add (k + 1)
  rw [(hasSum_poissonWeight lam).tsum_eq] at htail
  have hpart_nn : 0 ≤ ∑ j ∈ Finset.range (k + 1),
      Real.exp (-lam) * (lam ^ j / (j ! : ℝ)) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hshift :
      (∑' n : ℕ, Real.exp (-lam) * (lam ^ (n + k + 1) / ((n + k + 1)! : ℝ))) =
        ∑' n : ℕ, Real.exp (-lam) * (lam ^ (n + (k + 1)) / ((n + (k + 1))! : ℝ)) :=
    tsum_congr fun n ↦ by simp only [Nat.add_assoc]
  linarith [htail, hpart_nn, hshift]

/-- Erlang-integral decomposition of `hittingTimeZeroProb` for `0 ≤ r` and `0 ≤ t`:
`hittingTimeZeroProb d r t u` equals
`discreteFirstHitZeroProb d 0 u + ∑' k, discreteFirstHitZeroProb d (k + 1) u *
∫ τ in 0..(2*d*r*t), exp (-τ) * τ^k / k!`. -/
theorem hittingTimeZeroProb_eq_erlang_tsum (d : ℕ) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (u : Fin d → ℤ) :
    hittingTimeZeroProb d r t u =
      discreteFirstHitZeroProb d 0 u +
        ∑' k : ℕ, discreteFirstHitZeroProb d (k + 1) u *
          ∫ τ in (0 : ℝ)..(2 * (d : ℝ) * r * t),
            Real.exp (-τ) * (τ ^ k / (k ! : ℝ)) := by
  set lam : ℝ := 2 * (d : ℝ) * r * t
  have hlam : 0 ≤ lam := by positivity
  have hlhs_nn : 0 ≤ hittingTimeZeroProb d r t u := hittingTimeZeroProb_nonneg d r t u
  have hterm_nn (k : ℕ) :
      0 ≤ discreteFirstHitZeroProb d (k + 1) u *
        ∫ τ in (0 : ℝ)..lam, Real.exp (-τ) * (τ ^ k / (k ! : ℝ)) :=
    mul_nonneg (discreteFirstHitZeroProb_nonneg d (k + 1) u)
      (intervalIntegral.integral_nonneg hlam fun τ hτ ↦ by have := hτ.1; positivity)
  have hrhs_nn : 0 ≤ discreteFirstHitZeroProb d 0 u +
      ∑' k : ℕ, discreteFirstHitZeroProb d (k + 1) u *
        ∫ τ in (0 : ℝ)..lam, Real.exp (-τ) * (τ ^ k / (k ! : ℝ)) :=
    add_nonneg (discreteFirstHitZeroProb_nonneg d 0 u) (tsum_nonneg hterm_nn)
  refine (ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn).mp ?_
  let q : ℕ → ℝ := fun n ↦ Real.exp (-lam) * (lam ^ n / (n ! : ℝ))
  have hq_nn (n : ℕ) : 0 ≤ q n := by dsimp [q]; positivity
  have hq_sum : ∑' n : ℕ, ENNReal.ofReal (q n) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hq_nn (hasSum_poissonWeight lam).summable,
      (hasSum_poissonWeight lam).tsum_eq, ENNReal.ofReal_one]
  let f : ℕ → ℝ := fun k ↦ discreteFirstHitZeroProb d k u
  have hf_nn (k : ℕ) : 0 ≤ f k := discreteFirstHitZeroProb_nonneg d k u
  have hdouble :
      ENNReal.ofReal (hittingTimeZeroProb d r t u) =
        ∑' k : ℕ, ENNReal.ofReal (f k) * ∑' m : ℕ, ENNReal.ofReal (q (m + k)) := by
    rw [hittingTimeZeroProb_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr ht)),
      max_eq_left hlam,
      ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ mul_nonneg (hq_nn n) (discreteHittingZeroProb_nonneg d n u))
        (summable_poisson_discreteHitting d lam u)]
    have hrew (n : ℕ) :
        ENNReal.ofReal (q n * discreteHittingZeroProb d n u) =
          ∑' k : ℕ, if k ≤ n then ENNReal.ofReal (q n) * ENNReal.ofReal (f k) else 0 := by
      rw [discreteHittingZeroProb_eq_sum_firstHit, ENNReal.ofReal_mul (hq_nn n),
        ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hf_nn k, Finset.mul_sum]
      have htsum :
          (∑' k : ℕ, if k ≤ n then ENNReal.ofReal (q n) * ENNReal.ofReal (f k) else 0) =
            ∑ k ∈ Finset.range (n + 1), ENNReal.ofReal (q n) * ENNReal.ofReal (f k) := by
        refine (tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ ?_).trans ?_
        · simp [Nat.lt_succ_iff.not.mp (Finset.mem_range.not.mp hk)]
        · exact Finset.sum_congr rfl fun k hk ↦ by
            simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)]
      exact htsum.symm
    simp_rw [hrew]
    rw [tsum_comm]
    refine tsum_congr fun k ↦ ?_
    rw [← ENNReal.tsum_mul_left]
    rw [← (add_left_injective k).tsum_eq (f := fun n ↦
      if k ≤ n then ENNReal.ofReal (q n) * ENNReal.ofReal (f k) else 0)]
    · refine tsum_congr fun m ↦ ?_
      simp [Nat.le_add_left k m, mul_comm]
    · intro n hn
      by_cases hkn : k ≤ n
      · exact ⟨n - k, by dsimp only; omega⟩
      · simp [Function.mem_support, hkn] at hn
  have htsum_tail_eq (k : ℕ) :
      ENNReal.ofReal (∫ τ in (0 : ℝ)..lam, Real.exp (-τ) * (τ ^ k / (k ! : ℝ))) =
        ∑' m : ℕ, ENNReal.ofReal (q (m + (k + 1))) := by
    rw [integral_erlang_eq_tsum_tail k lam, ENNReal.ofReal_tsum_of_nonneg
      (fun m ↦ hq_nn (m + k + 1))
      ((hasSum_poissonWeight lam).summable.comp_injective fun a b hab ↦ by omega)]
    exact tsum_congr fun m ↦ by simp only [q, Nat.add_assoc]
  have hsummable := summable_firstHit_mul_erlang d hlam u
  rw [hdouble, tsum_eq_zero_add' CompleteLattice.summable,
    ENNReal.ofReal_add (hf_nn 0) (tsum_nonneg hterm_nn),
    ENNReal.ofReal_tsum_of_nonneg hterm_nn hsummable]
  congr 1
  · simp only [add_zero, hq_sum, mul_one]
  · refine tsum_congr fun k ↦ ?_
    rw [ENNReal.ofReal_mul (hf_nn (k + 1)), htsum_tail_eq k]

/-- Monotonicity of `hittingTimeZeroProb d r t u` in the time horizon `t` for `0 ≤ r`. -/
theorem hittingTimeZeroProb_mono_time (d : ℕ) {r t₁ t₂ : ℝ} (hr : 0 ≤ r)
    (h : t₁ ≤ t₂) (u : Fin d → ℤ) :
    hittingTimeZeroProb d r t₁ u ≤ hittingTimeZeroProb d r t₂ u := by
  by_cases ht1 : t₁ < 0
  · rw [hittingTimeZeroProb_of_neg d r ht1]; exact hittingTimeZeroProb_nonneg d r t₂ u
  · push Not at ht1
    have ht2 : 0 ≤ t₂ := ht1.trans h
    rw [hittingTimeZeroProb_eq_erlang_tsum d hr ht1 u,
      hittingTimeZeroProb_eq_erlang_tsum d hr ht2 u]
    refine add_le_add le_rfl ?_
    have hlam_le : 2 * (d : ℝ) * r * t₁ ≤ 2 * (d : ℝ) * r * t₂ :=
      mul_le_mul_of_nonneg_left h (by positivity)
    have hterm_le (k : ℕ) :
        discreteFirstHitZeroProb d (k + 1) u *
            (∫ τ in (0 : ℝ)..(2 * (d : ℝ) * r * t₁),
              Real.exp (-τ) * (τ ^ k / (k ! : ℝ))) ≤
          discreteFirstHitZeroProb d (k + 1) u *
            ∫ τ in (0 : ℝ)..(2 * (d : ℝ) * r * t₂),
              Real.exp (-τ) * (τ ^ k / (k ! : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (discreteFirstHitZeroProb_nonneg d (k + 1) u)
      rw [intervalIntegral.integral_of_le (by positivity),
        intervalIntegral.integral_of_le (by positivity)]
      exact setIntegral_mono_set
        ((by fun_prop : Continuous fun τ : ℝ ↦
            Real.exp (-τ) * (τ ^ k / (k ! : ℝ))).continuousOn.integrableOn_Icc.mono_set
          Ioc_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ by have := hτ.1.le; positivity)
        (Eventually.of_forall fun τ hτ ↦ ⟨hτ.1, hτ.2.trans hlam_le⟩)
    exact (summable_firstHit_mul_erlang d (by positivity) u).tsum_le_tsum hterm_le
      (summable_firstHit_mul_erlang d (by positivity) u)

private lemma lintegral_ofReal_contSrw_Ioc (d : ℕ) [NeZero d] {lam T : ℝ} (hlam : 0 < lam)
    (hT : 0 ≤ T) (u : Fin d → ℤ) :
    ENNReal.ofReal (∫ s in (0 : ℝ)..T, contSrw d (lam * s) u) =
      ∑' m : ℕ,
        ENNReal.ofReal (∫ s in (0 : ℝ)..T,
            Real.exp (-(lam * s)) * ((lam * s) ^ m / (m ! : ℝ))) *
          ENNReal.ofReal (((latticeWalk d ^ m) 0).real {u}) := by
  have hcont : Continuous fun s : ℝ ↦ contSrw d (lam * s) u :=
    (continuous_contSrw d u).comp (continuous_const.mul continuous_id)
  have hint : IntegrableOn (fun s : ℝ ↦ contSrw d (lam * s) u) (Ioc 0 T) :=
    hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [intervalIntegral.integral_of_le hT,
    ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
        contSrw_nonneg (mul_nonneg hlam.le hs.1.le) u)]
  have hpoint : ∀ s ∈ Ioc (0 : ℝ) T, ENNReal.ofReal (contSrw d (lam * s) u) =
      ∑' m : ℕ, ENNReal.ofReal
        (Real.exp (-(lam * s)) * ((lam * s) ^ m / (m ! : ℝ)) *
          ((latticeWalk d ^ m) 0).real {u}) := fun s hs ↦ by
    have hs0 : 0 ≤ s := hs.1.le
    rw [contSrw_eq_tsum_latticeWalk d (lam * s) u]
    exact ENNReal.ofReal_tsum_of_nonneg
      (fun m ↦ mul_nonneg (by positivity) measureReal_nonneg)
      (hasSum_contSrw_latticeWalk d (lam * s) u).summable
  rw [setLIntegral_congr_fun measurableSet_Ioc hpoint,
    lintegral_tsum fun m ↦ (by fun_prop : Measurable _).aemeasurable]
  refine tsum_congr fun m ↦ ?_
  have hcongr : ∀ s ∈ Ioc (0 : ℝ) T,
      ENNReal.ofReal (Real.exp (-(lam * s)) * ((lam * s) ^ m / (m ! : ℝ)) *
          ((latticeWalk d ^ m) 0).real {u}) =
        ENNReal.ofReal (Real.exp (-(lam * s)) * ((lam * s) ^ m / (m ! : ℝ))) *
          ENNReal.ofReal (((latticeWalk d ^ m) 0).real {u}) := fun s hs ↦ by
    have hs0 : 0 ≤ s := hs.1.le; exact ENNReal.ofReal_mul (by positivity)
  rw [setLIntegral_congr_fun measurableSet_Ioc hcongr,
    lintegral_mul_const _ (by fun_prop),
    ← ofReal_integral_eq_lintegral_ofReal
      ((by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by have := hs.1.le; positivity),
    ← intervalIntegral.integral_of_le hT]

private lemma lintegral_ofReal_contSrw_eq_double_sum (d : ℕ) [NeZero d] {lam T : ℝ}
    (hlam : 0 < lam) (hT : 0 ≤ T) {u : Fin d → ℤ} (hu : u ≠ 0) :
    ENNReal.ofReal (∫ s in (0 : ℝ)..T, contSrw d (lam * s) u) =
      ∑' k : ℕ, ∑' j : ℕ,
        ENNReal.ofReal (discreteFirstHitZeroProb d (k + 1) u) *
          ENNReal.ofReal (((latticeWalk d ^ j) 0).real {0}) *
          ENNReal.ofReal (∫ s in (0 : ℝ)..T,
            Real.exp (-(lam * s)) * ((lam * s) ^ (k + 1 + j) / ((k + 1 + j)! : ℝ))) := by
  let I : ℕ → ℝ≥0∞ := fun m ↦
    ENNReal.ofReal (∫ s in (0 : ℝ)..T, Real.exp (-(lam * s)) * ((lam * s) ^ m / (m ! : ℝ)))
  let f : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (discreteFirstHitZeroProb d k u)
  let p : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (((latticeWalk d ^ j) 0).real {0})
  have hf0 : f 0 = 0 := by simp [f, hu]
  rw [lintegral_ofReal_contSrw_Ioc d hlam hT u]
  have hterm (m : ℕ) :
      I m * ENNReal.ofReal (((latticeWalk d ^ m) 0).real {u}) =
        ∑' k : ℕ, if k + 1 ≤ m then f (k + 1) * p (m - (k + 1)) * I m else 0 := by
    rw [latticeWalk_pow_real_zero_eq_sum_firstHit d m u,
      ENNReal.ofReal_sum_of_nonneg fun k _ ↦
        mul_nonneg (discreteFirstHitZeroProb_nonneg d k u) measureReal_nonneg,
      Finset.mul_sum, Finset.sum_range_succ']
    have h0 : I m * ENNReal.ofReal (discreteFirstHitZeroProb d 0 u *
        ((latticeWalk d ^ (m - 0)) 0).real {0}) = 0 := by
      simp [hu]
    rw [h0, add_zero]
    have htsum :
        (∑' k : ℕ, if k + 1 ≤ m then f (k + 1) * p (m - (k + 1)) * I m else 0) =
          ∑ k ∈ Finset.range m, I m * ENNReal.ofReal (discreteFirstHitZeroProb d (k + 1) u *
            ((latticeWalk d ^ (m - (k + 1))) 0).real {0}) := by
      refine (tsum_eq_sum (s := Finset.range m) fun k hk ↦ ?_).trans ?_
      · simp [Nat.lt_iff_add_one_le.not.mp (Finset.mem_range.not.mp hk)]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k + 1 ≤ m := Finset.mem_range.mp hk
        simp only [hkm, ↓reduceIte,
          ENNReal.ofReal_mul (discreteFirstHitZeroProb_nonneg d (k + 1) u), f, p]
        ring
    exact htsum.symm
  change (∑' m : ℕ, I m * ENNReal.ofReal (((latticeWalk d ^ m) 0).real {u})) = _
  simp_rw [hterm]
  rw [tsum_comm]
  refine tsum_congr fun k ↦ ?_
  rw [← (add_right_injective (k + 1)).tsum_eq
    (f := fun m ↦ if k + 1 ≤ m then f (k + 1) * p (m - (k + 1)) * I m else 0)]
  · refine tsum_congr fun j ↦ ?_
    simp only [Nat.le_add_right (k + 1) j, ↓reduceIte, Nat.add_sub_cancel_left]
    rfl
  · intro m hm
    by_cases hkm : k + 1 ≤ m
    · exact ⟨m - (k + 1), by dsimp only; omega⟩
    · simp only [Function.mem_support, hkm, ↓reduceIte, ne_eq, not_true_eq_false] at hm

private lemma ofReal_hittingTimeZeroProb_eq_tsum_erlang (d : ℕ) {r T : ℝ}
    (hr : 0 < r) (hT : 0 ≤ T) {u : Fin d → ℤ} (hu : u ≠ 0) :
    ENNReal.ofReal (hittingTimeZeroProb d r T u) =
      ∑' k : ℕ, ENNReal.ofReal (discreteFirstHitZeroProb d (k + 1) u) *
        ENNReal.ofReal (∫ τ in (0 : ℝ)..((2 * (d : ℝ) * r) * T),
          Real.exp (-τ) * (τ ^ k / (k ! : ℝ))) := by
  rw [hittingTimeZeroProb_eq_erlang_tsum d hr.le hT u, discreteFirstHitZeroProb_zero_step,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hu), zero_add]
  have hlam : 0 ≤ 2 * (d : ℝ) * r * T := by positivity
  have hterm_nn (k : ℕ) :
      0 ≤ discreteFirstHitZeroProb d (k + 1) u *
        ∫ τ in (0 : ℝ)..(2 * (d : ℝ) * r * T), Real.exp (-τ) * (τ ^ k / (k ! : ℝ)) :=
    mul_nonneg (discreteFirstHitZeroProb_nonneg d (k + 1) u)
      (intervalIntegral.integral_nonneg hlam fun τ hτ ↦ by have := hτ.1; positivity)
  rw [ENNReal.ofReal_tsum_of_nonneg hterm_nn (summable_firstHit_mul_erlang d hlam u)]
  refine tsum_congr fun k ↦ ?_
  rw [ENNReal.ofReal_mul (discreteFirstHitZeroProb_nonneg d (k + 1) u), mul_assoc]

/-- **Continuous-time first-entrance lower bound**: for `[NeZero d]`, `0 < r`, `0 ≤ T`, and any
`u : Fin d → ℤ`, the expected occupation time of `0` from `u` over `[0, T]` is at most
`hittingTimeZeroProb d r T u` times the diagonal occupation time over `[0, T]`. -/
theorem integral_contSrw_le_hittingTimeZeroProb_mul_diag {d : ℕ} [NeZero d]
    {r T : ℝ} (hr : 0 < r) (hT : 0 ≤ T) (u : Fin d → ℤ) :
    (∫ s in (0 : ℝ)..T, contSrw d (2 * (d : ℝ) * r * s) u) ≤
      hittingTimeZeroProb d r T u *
        ∫ s in (0 : ℝ)..T, contSrw d (2 * (d : ℝ) * r * s) 0 := by
  by_cases hu : u = 0
  · subst hu; rw [hittingTimeZeroProb_zero_state d r hT, one_mul]
  · set lam : ℝ := 2 * (d : ℝ) * r
    have hlam : 0 < lam := by
      have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d); positivity
    have hdiag_nn : 0 ≤ ∫ s in (0 : ℝ)..T, contSrw d (lam * s) 0 :=
      intervalIntegral.integral_nonneg hT fun s hs ↦ contSrw_nonneg (mul_nonneg hlam.le hs.1) 0
    have hrhs_nn : 0 ≤ hittingTimeZeroProb d r T u *
        ∫ s in (0 : ℝ)..T, contSrw d (lam * s) 0 :=
      mul_nonneg (hittingTimeZeroProb_nonneg d r T u) hdiag_nn
    refine (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp ?_
    rw [lintegral_ofReal_contSrw_eq_double_sum d hlam hT hu,
      ENNReal.ofReal_mul (hittingTimeZeroProb_nonneg d r T u),
      lintegral_ofReal_contSrw_Ioc d hlam hT 0,
      ofReal_hittingTimeZeroProb_eq_tsum_erlang d hr hT hu,
      ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun k ↦ ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun j ↦ ?_
    have hineq := ENNReal.ofReal_le_ofReal (integral_poissonWeight_add_le_mul hlam hT k j)
    have hτ_nn : 0 ≤ ∫ τ in (0 : ℝ)..(lam * T), Real.exp (-τ) * (τ ^ k / (k ! : ℝ)) :=
      intervalIntegral.integral_nonneg (mul_nonneg hlam.le hT) fun τ hτ ↦ by
        have := hτ.1; positivity
    rw [ENNReal.ofReal_mul hτ_nn] at hineq
    calc ENNReal.ofReal (discreteFirstHitZeroProb d (k + 1) u) *
            ENNReal.ofReal (((latticeWalk d ^ j) 0).real {0}) *
            ENNReal.ofReal (∫ s in (0 : ℝ)..T,
              Real.exp (-(lam * s)) * ((lam * s) ^ (k + 1 + j) / ((k + 1 + j)! : ℝ)))
        ≤ ENNReal.ofReal (discreteFirstHitZeroProb d (k + 1) u) *
            ENNReal.ofReal (((latticeWalk d ^ j) 0).real {0}) *
            (ENNReal.ofReal (∫ τ in (0 : ℝ)..(lam * T),
                Real.exp (-τ) * (τ ^ k / (k ! : ℝ))) *
              ENNReal.ofReal (∫ v in (0 : ℝ)..T,
                Real.exp (-(lam * v)) * ((lam * v) ^ j / (j ! : ℝ)))) := by gcongr
      _ = ENNReal.ofReal (discreteFirstHitZeroProb d (k + 1) u) *
            ENNReal.ofReal (∫ τ in (0 : ℝ)..(lam * T),
              Real.exp (-τ) * (τ ^ k / (k ! : ℝ))) *
            (ENNReal.ofReal (∫ s in (0 : ℝ)..T,
              Real.exp (-(lam * s)) * ((lam * s) ^ j / (j ! : ℝ))) *
              ENNReal.ofReal (((latticeWalk d ^ j) 0).real {0})) := by ring

/-- **Continuous-time first-entrance upper bound**: for `[NeZero d]`, `0 < r`, `0 ≤ T`, and any
`u : Fin d → ℤ`, `hittingTimeZeroProb d r T u` times the diagonal occupation time over `[0, T]`
is at most the occupation time of `0` from `u` over `[0, 2 * T]`. -/
theorem hittingTimeZeroProb_mul_diag_le_integral_contSrw_two_mul {d : ℕ} [NeZero d]
    {r T : ℝ} (hr : 0 < r) (hT : 0 ≤ T) (u : Fin d → ℤ) :
    hittingTimeZeroProb d r T u *
        (∫ s in (0 : ℝ)..T, contSrw d (2 * (d : ℝ) * r * s) 0) ≤
      ∫ s in (0 : ℝ)..(2 * T), contSrw d (2 * (d : ℝ) * r * s) u := by
  set lam : ℝ := 2 * (d : ℝ) * r
  have hlam : 0 < lam := by
    have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d); positivity
  by_cases hu : u = 0
  · subst hu
    have hcont : Continuous fun s : ℝ ↦ contSrw d (lam * s) 0 :=
      (continuous_contSrw d 0).comp (continuous_const.mul continuous_id)
    rw [hittingTimeZeroProb_zero_state d r hT, one_mul, intervalIntegral.integral_of_le hT,
      intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_mono_set
      (hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
        contSrw_nonneg (mul_nonneg hlam.le hs.1.le) 0)
      (Eventually.of_forall fun s hs ↦ ⟨hs.1, by linarith [hs.2]⟩)
  · have hrhs_nn : 0 ≤ ∫ s in (0 : ℝ)..(2 * T), contSrw d (lam * s) u :=
      intervalIntegral.integral_nonneg (by linarith) fun s hs ↦
        contSrw_nonneg (mul_nonneg hlam.le hs.1) u
    refine (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp ?_
    rw [lintegral_ofReal_contSrw_eq_double_sum d hlam (by linarith) hu,
      ENNReal.ofReal_mul (hittingTimeZeroProb_nonneg d r T u),
      lintegral_ofReal_contSrw_Ioc d hlam hT 0,
      ofReal_hittingTimeZeroProb_eq_tsum_erlang d hr hT hu,
      ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun k ↦ ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun j ↦ ?_
    have hineq :=
      ENNReal.ofReal_le_ofReal (mul_le_integral_poissonWeight_add_two_mul hlam hT k j)
    have hτ_nn : 0 ≤ ∫ τ in (0 : ℝ)..(lam * T), Real.exp (-τ) * (τ ^ k / (k ! : ℝ)) :=
      intervalIntegral.integral_nonneg (mul_nonneg hlam.le hT) fun τ hτ ↦ by
        have := hτ.1; positivity
    rw [ENNReal.ofReal_mul hτ_nn] at hineq
    calc ENNReal.ofReal (discreteFirstHitZeroProb d (k + 1) u) *
            ENNReal.ofReal (∫ τ in (0 : ℝ)..(lam * T),
              Real.exp (-τ) * (τ ^ k / (k ! : ℝ))) *
            (ENNReal.ofReal (∫ s in (0 : ℝ)..T,
              Real.exp (-(lam * s)) * ((lam * s) ^ j / (j ! : ℝ))) *
              ENNReal.ofReal (((latticeWalk d ^ j) 0).real {0}))
        = ENNReal.ofReal (discreteFirstHitZeroProb d (k + 1) u) *
            ENNReal.ofReal (((latticeWalk d ^ j) 0).real {0}) *
            (ENNReal.ofReal (∫ τ in (0 : ℝ)..(lam * T),
                Real.exp (-τ) * (τ ^ k / (k ! : ℝ))) *
              ENNReal.ofReal (∫ v in (0 : ℝ)..T,
                Real.exp (-(lam * v)) * ((lam * v) ^ j / (j ! : ℝ)))) := by ring
      _ ≤ ENNReal.ofReal (discreteFirstHitZeroProb d (k + 1) u) *
            ENNReal.ofReal (((latticeWalk d ^ j) 0).real {0}) *
            ENNReal.ofReal (∫ s in (0 : ℝ)..(2 * T),
              Real.exp (-(lam * s)) * ((lam * s) ^ (k + 1 + j) / ((k + 1 + j)! : ℝ))) := by
          gcongr

private lemma contSrw_two_mul_eq_prod (d : ℕ) [NeZero d] (r s : ℝ) (x : Fin d → ℤ) :
    contSrw d (2 * (d : ℝ) * r * s) x = ∏ i : Fin d, contSrw1D (2 * r * s) (x i) := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [contSrw_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 1; field_simp

/-- Coordinate-product form of the lower-bound occupation-time renewal inequality:
`∫ s in 0..T, ∏ i, contSrw1D (2 * r * s) (u i) ≤
hittingTimeZeroProb d r T u * ∫ s in 0..T, ∏ i, contSrw1D (2 * r * s) 0`. -/
theorem integral_prod_contSrw1D_le_hittingTimeZeroProb_mul_diag {d : ℕ} [NeZero d]
    {r T : ℝ} (hr : 0 < r) (hT : 0 ≤ T) (u : Fin d → ℤ) :
    (∫ s in (0 : ℝ)..T, ∏ i : Fin d, contSrw1D (2 * r * s) (u i)) ≤
      hittingTimeZeroProb d r T u *
        ∫ s in (0 : ℝ)..T, ∏ _i : Fin d, contSrw1D (2 * r * s) 0 := by
  simpa only [contSrw_two_mul_eq_prod d r, Pi.zero_apply] using
    integral_contSrw_le_hittingTimeZeroProb_mul_diag hr hT u

/-- Coordinate-product form of the upper-bound occupation-time renewal inequality:
`hittingTimeZeroProb d r T u * ∫ s in 0..T, ∏ i, contSrw1D (2 * r * s) 0 ≤
∫ s in 0..(2 * T), ∏ i, contSrw1D (2 * r * s) (u i)`. -/
theorem hittingTimeZeroProb_mul_diag_le_integral_prod_contSrw1D_two_mul {d : ℕ} [NeZero d]
    {r T : ℝ} (hr : 0 < r) (hT : 0 ≤ T) (u : Fin d → ℤ) :
    hittingTimeZeroProb d r T u *
        (∫ s in (0 : ℝ)..T, ∏ _i : Fin d, contSrw1D (2 * r * s) 0) ≤
      ∫ s in (0 : ℝ)..(2 * T), ∏ i : Fin d, contSrw1D (2 * r * s) (u i) := by
  simpa only [contSrw_two_mul_eq_prod d r, Pi.zero_apply] using
    hittingTimeZeroProb_mul_diag_le_integral_contSrw_two_mul hr hT u

end ContinuousHitting

/-! ### 4. Concrete Non-Vacuity Witnesses -/

/-- Concrete witness at time `0` and origin `0`: `hittingTimeZeroProb 1 1 0 0 = 1`. -/
theorem hittingTimeZeroProb_one_zero_time_zero :
    hittingTimeZeroProb 1 1 0 (0 : Fin 1 → ℤ) = 1 := by simp

/-- Concrete witness at time `0` away from origin: `hittingTimeZeroProb 1 1 0 (fun _ ↦ 1) = 0`. -/
theorem hittingTimeZeroProb_one_zero_time_one :
    hittingTimeZeroProb 1 1 0 (fun _ : Fin 1 ↦ (1 : ℤ)) = 0 := by
  rw [hittingTimeZeroProb_zero_time]
  have hne : (fun _ : Fin 1 ↦ (1 : ℤ)) ≠ 0 := fun h ↦ by
    have := congrFun h 0; simp at this
  simp [hne]

/-- Concrete positive-time witness away from the origin:
`0 < hittingTimeZeroProb 1 1 1 (fun _ ↦ 1)`. -/
theorem hittingTimeZeroProb_one_pos_time_one_pos :
    0 < hittingTimeZeroProb 1 1 1 (fun _ : Fin 1 ↦ (1 : ℤ)) := by
  have h := integral_prod_contSrw1D_le_hittingTimeZeroProb_mul_diag (d := 1) (r := 1) (T := 1)
    zero_lt_one zero_le_one (fun _ : Fin 1 ↦ (1 : ℤ))
  have hlhs_pos : 0 < ∫ s in (0 : ℝ)..1, ∏ i : Fin 1, contSrw1D (2 * 1 * s) 1 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hcont : Continuous fun s : ℝ ↦ ∏ _i : Fin 1, contSrw1D (2 * 1 * s) 1 := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
      exact (continuous_contSrw1D 1).comp (continuous_const.mul continuous_id)
    have hsub_pos :
        0 < ∫ s in Set.Ioc (1 / 2 : ℝ) 1, ∏ _i : Fin 1, contSrw1D (2 * 1 * s) 1 := by
      refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ ?_).mpr ?_
      · exact ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
          exact contSrw1D_nonneg (by linarith [hs.1]) 1
      · exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      · have hsup : Set.Ioc (1 / 2 : ℝ) 1 ⊆
            Function.support (fun s : ℝ ↦ ∏ _i : Fin 1, contSrw1D (2 * 1 * s) 1) ∩
              Set.Ioc (1 / 2 : ℝ) 1 := fun s hs ↦
          ⟨by simp only [Function.mem_support, Finset.prod_const, Finset.card_univ,
                Fintype.card_fin, pow_one]
              exact (contSrw1D_pos (by linarith [hs.1]) 1).ne', hs⟩
        refine lt_of_lt_of_le ?_ (measure_mono hsup)
        rw [Real.volume_Ioc]
        norm_num
    refine hsub_pos.trans_le (setIntegral_mono_set
      (hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
        exact contSrw1D_nonneg (by linarith [hs.1]) 1)
      (Eventually.of_forall fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩))
  have hdiag_nn : 0 ≤ ∫ s in (0 : ℝ)..1, ∏ _i : Fin 1, contSrw1D (2 * 1 * s) 0 :=
    intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
      Finset.prod_nonneg fun _ _ ↦ contSrw1D_nonneg (by linarith [hs.1]) 0
  by_contra hle
  push Not at hle
  have hzero : hittingTimeZeroProb 1 1 1 (fun _ : Fin 1 ↦ (1 : ℤ)) = 0 :=
    le_antisymm hle (hittingTimeZeroProb_nonneg 1 1 1 _)
  rw [hzero, zero_mul] at h
  linarith

end ProbabilityTheory
