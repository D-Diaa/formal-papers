/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.DelayDifferential.RapidOscillation

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# $3$-Periodic Trapezoid Witness for Delay Differential Equations

Explicit $3$-periodic trapezoid solution $\check{x}_2$, sign-changing coefficient $\check{c}_2$,
and delay $\check{\tau}_2$ showing that the rapid-oscillation threshold $\ell < 2$ and
$\ell < \Lambda(s)$ cannot be relaxed even under uniform two-step lag and $L^1$ mass bounds.

## Main declarations

* `ODE.trapezoidPeriodicSol`, `ODE.trapezoidPeriodicSol_def`, `ODE.trapezoidPeriodicSol_apply`
* `ODE.trapezoidPeriodicCoeff`, `ODE.trapezoidPeriodicCoeff_def`,
  `ODE.trapezoidPeriodicCoeff_apply`, `ODE.abs_trapezoidPeriodicCoeff_le_one`,
  `ODE.locallyIntegrableOn_trapezoidPeriodicCoeff`
* `ODE.trapezoidPeriodicDelay`, `ODE.trapezoidPeriodicDelay_def`,
  `ODE.trapezoidPeriodicDelay_apply`, `ODE.monotone_trapezoidPeriodicDelay`,
  `ODE.tauMin_trapezoidPeriodicDelay`, `ODE.isAdmissibleDelay_trapezoidPeriodicDelay`,
  `ODE.hasDelayThreshold_trapezoidPeriodicDelay`, `ODE.sSup_integral_trapezoidPeriodicDelay`,
  `ODE.trapezoidPeriodicDelay_uniform_bounds`
* `ODE.isLinearDelaySolOn_trapezoidPeriodicSol`, `ODE.isRapidlyOscillating_trapezoidPeriodicSol`,
  `ODE.not_tendsto_zero_trapezoidPeriodicSol`, `ODE.not_exp_decay_trapezoidPeriodicSol`
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace ODE

/-! ### 1. Periodic, AC, and Integral Helpers -/

section Helpers

private lemma measurable_floor_div (P : ℝ) : Measurable (fun t : ℝ ↦ (⌊t / P⌋ : ℝ)) :=
  measurable_from_top.comp (Int.measurable_floor.comp (measurable_id.div_const P))

private lemma measurable_rem (P : ℝ) : Measurable (fun t : ℝ ↦ t - P * (⌊t / P⌋ : ℝ)) :=
  measurable_id.sub ((measurable_floor_div P).const_mul P)

private lemma measurable_incr_periodic {P : ℝ} {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (fun t : ℝ ↦ P * (⌊t / P⌋ : ℝ) + g (t - P * (⌊t / P⌋ : ℝ))) :=
  ((measurable_floor_div P).const_mul P).add (hg.comp (measurable_rem P))

private lemma rem_mem_Ico {P : ℝ} (hP : 0 < P) (t : ℝ) : t - P * (⌊t / P⌋ : ℝ) ∈ Ico 0 P :=
  ⟨sub_nonneg.mpr (by linarith [(le_div_iff₀ hP).mp (Int.floor_le (t / P))]),
    by linarith [(div_lt_iff₀ hP).mp (Int.lt_floor_add_one (t / P))]⟩

private lemma floor_div_eq_zero {P u : ℝ} (hP : 0 < P) (hu0 : 0 ≤ u) (hu1 : u < P) :
    ⌊u / P⌋ = 0 :=
  Int.floor_eq_iff.mpr ⟨by simp [div_nonneg hu0 hP.le], by simp [(div_lt_one hP).mpr hu1]⟩

private lemma floor_add_mul_div_ne {P : ℝ} (hP : P ≠ 0) (t : ℝ) (n : ℤ) :
    ⌊(t + P * n) / P⌋ = ⌊t / P⌋ + n := by
  rw [show (t + P * (n : ℝ)) / P = t / P + n by field_simp [hP], Int.floor_add_intCast]

private lemma rem_add_mul_ne {P : ℝ} (hP : P ≠ 0) (t : ℝ) (n : ℤ) :
    (t + P * n) - P * (⌊(t + P * n) / P⌋ : ℝ) = t - P * (⌊t / P⌋ : ℝ) := by
  rw [floor_add_mul_div_ne hP]; push_cast; ring

private lemma periodic_of_rem {P : ℝ} (g : ℝ → ℝ) (t : ℝ) (n : ℤ) :
    g ((t + P * n) - P * (⌊(t + P * n) / P⌋ : ℝ)) = g (t - P * (⌊t / P⌋ : ℝ)) := by
  by_cases hP : P = 0; · simp only [hP, zero_mul, add_zero]
  · rw [rem_add_mul_ne hP]

private lemma incr_periodic_of_rem {P : ℝ} (g : ℝ → ℝ) (t : ℝ) (n : ℤ) :
    P * (⌊(t + P * n) / P⌋ : ℝ) + g ((t + P * n) - P * (⌊(t + P * n) / P⌋ : ℝ)) =
      P * (⌊t / P⌋ : ℝ) + g (t - P * (⌊t / P⌋ : ℝ)) + P * n := by
  by_cases hP : P = 0; · simp only [hP, zero_mul, add_zero]
  · rw [rem_add_mul_ne hP, floor_add_mul_div_ne hP]; push_cast; ring

private lemma continuous_of_periodic_Icc {f : ℝ → ℝ} {P : ℝ} (hP : 0 < P)
    (hf_cont : ContinuousOn f (Icc 0 P))
    (hf_mul : ∀ (t : ℝ) (n : ℤ), f (t + P * n) = f t) : Continuous f := by
  have hn : ∀ n : ℤ, ContinuousOn f (Icc (P * n) (P * ((n + 1 : ℤ) : ℝ))) := fun n ↦
    (hf_cont.comp (continuous_sub_right (P * (n : ℝ))).continuousOn fun t ht ↦ by
      push_cast at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr
      fun t _ ↦ by have h1 := hf_mul (t - P * n) n; rwa [sub_add_cancel] at h1
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  let n : ℤ := ⌊t / P⌋; have hrem := rem_mem_Ico hP t
  have h1 : ContinuousOn f (Icc (P * ((n - 1 : ℤ) : ℝ)) (P * n)) := by
    simpa [sub_add_cancel] using hn (n - 1)
  have hn1 : ((n - 1 : ℤ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
  have hn2 : (n : ℝ) ≤ ((n + 1 : ℤ) : ℝ) := by push_cast; linarith
  have hbig : ContinuousOn f (Icc (P * ((n - 1 : ℤ) : ℝ)) (P * ((n + 1 : ℤ) : ℝ))) := by
    rw [← Icc_union_Icc_eq_Icc (mul_le_mul_of_nonneg_left hn1 hP.le)
      (mul_le_mul_of_nonneg_left hn2 hP.le)]
    exact h1.union_of_isClosed (hn n) isClosed_Icc isClosed_Icc
  exact hbig.continuousAt (Icc_mem_nhds (by push_cast; linarith [hrem.1])
    (by push_cast; linarith [hrem.2]))

private lemma hasDerivAt_of_periodic {c τ x : ℝ → ℝ} {P : ℝ} {S₀ : Set ℝ}
    (hP : 0 < P) (hx_mul : ∀ (t : ℝ) (n : ℤ), x (t + P * n) = x t)
    (hc_mul : ∀ (t : ℝ) (n : ℤ), c (t + P * n) = c t)
    (hτ_mul : ∀ (t : ℝ) (n : ℤ), τ (t + P * n) = τ t + P * n)
    (hx_deriv : ∀ u ∈ Ioo 0 P \ S₀, HasDerivAt x (-c u * x (τ u)) u) {t : ℝ}
    (ht_not : t ∉ {v : ℝ | ∃ n : ℤ, v = P * n} ∪
      {v : ℝ | ∃ n : ℤ, ∃ r ∈ S₀, v = P * n + r}) : HasDerivAt x (-c t * x (τ t)) t := by
  let n : ℤ := ⌊t / P⌋; let u : ℝ := t - P * n; have hrem := rem_mem_Ico hP t
  have hu_pos : 0 < u := lt_of_le_of_ne hrem.1 fun h0 ↦
    ht_not (Or.inl ⟨n, by dsimp only [u] at h0; linarith⟩)
  have hu_not : u ∉ S₀ := fun huS ↦ ht_not (Or.inr ⟨n, u, huS, by dsimp only [u]; ring⟩)
  have hd_shift : HasDerivAt (fun v : ℝ ↦ x (v - P * n)) (-c u * x (τ u)) t :=
    ((hx_deriv u ⟨⟨hu_pos, hrem.2⟩, hu_not⟩).comp t
      ((hasDerivAt_id' t).sub_const (P * (n : ℝ)))).congr_deriv (by ring)
  have hmem : t ∈ Ioo (P * (n : ℝ)) (P * (n : ℝ) + P) :=
    ⟨by dsimp only [u] at hu_pos; linarith, by dsimp only [n]; linarith [hrem.2]⟩
  have hev : x =ᶠ[𝓝 t] fun v : ℝ ↦ x (v - P * n) := by
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with v _
    have hv_eq := hx_mul (v - P * n) n; rwa [sub_add_cancel] at hv_eq
  have heq_d : -c u * x (τ u) = -c t * x (τ t) := by
    rw [show t = u + P * n by dsimp only [u]; ring, hc_mul u n, hτ_mul u n, hx_mul (τ u) n]
  exact (hd_shift.congr_of_eventuallyEq hev).congr_deriv heq_d

private lemma countable_period_shifts (P : ℝ) {S₀ : Set ℝ} (hS₀ : S₀.Countable) :
    ({v : ℝ | ∃ n : ℤ, v = P * n} ∪ {v : ℝ | ∃ n : ℤ, ∃ r ∈ S₀, v = P * n + r}).Countable :=
  ((countable_range fun n : ℤ ↦ P * (n : ℝ)).mono (by rintro v ⟨n, rfl⟩; exact ⟨n, rfl⟩)).union
    ((countable_iUnion fun n : ℤ ↦ hS₀.image (fun r : ℝ ↦ P * n + r)).mono (by
      rintro v ⟨n, r, hr, rfl⟩; exact mem_iUnion.mpr ⟨n, r, hr, rfl⟩))

private lemma isLinearDelaySolOn_of_bound {c τ x : ℝ → ℝ} {B : Set ℝ}
    (hx_cont : Continuous x) (hx_bd : ∀ t : ℝ, |x t| ≤ 1)
    (hc_meas : Measurable c) (hc_bd : ∀ t : ℝ, |c t| ≤ 1) (hτ_meas : Measurable τ)
    (hB : B.Countable) (hderiv : ∀ t ∉ B, HasDerivAt x (-c t * x (τ t)) t)
    (t₀ : ℝ) : IsLinearDelaySolOn c τ t₀ x := by
  refine ⟨isLocallyACOnIci_of_hasDerivAt_off_countable_of_intervalIntegrable hx_cont.continuousOn hB
    (fun t ht ↦ hderiv t ht.2) fun _ _ _ _ ↦ (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
      (hc_meas.neg.mul (hx_cont.measurable.comp hτ_meas)).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_neg]
        nlinarith [hc_bd t, hx_bd (τ t), abs_nonneg (c t), abs_nonneg (x (τ t))]), ?_⟩
  filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (hB.measure_zero volume))] with t ht
  exact hderiv t ht

private lemma monotone_of_incr_periodic {P a : ℝ} {g : ℝ → ℝ} (hP : 0 < P)
    (hg_lb : ∀ u ∈ Ico 0 P, a ≤ g u) (hg_ub : ∀ u ∈ Ico 0 P, g u ≤ a + P)
    (hg_mono : MonotoneOn g (Ico 0 P)) :
    Monotone (fun t : ℝ ↦ P * (⌊t / P⌋ : ℝ) + g (t - P * (⌊t / P⌋ : ℝ))) := by
  intro s t hst; let ns : ℤ := ⌊s / P⌋; let nt : ℤ := ⌊t / P⌋
  have hs_mem := rem_mem_Ico hP s; have ht_mem := rem_mem_Ico hP t
  rcases (Int.floor_mono (div_le_div_of_nonneg_right hst hP.le)).eq_or_lt with hEq | hlt
  · exact add_le_add (by rw [hEq]) (hg_mono hs_mem ht_mem (by rw [hEq]; linarith))
  · have hstep : (ns : ℝ) + 1 ≤ nt := by exact_mod_cast Int.add_one_le_of_lt hlt
    nlinarith [hg_ub (s - P * ns) hs_mem, hg_lb (t - P * nt) ht_mem]

private lemma intervalIntegral_eq_const_mul_sub_of_eqOn_Ioo {f : ℝ → ℝ} {a b k : ℝ}
    (hab : a ≤ b) (hf : ∀ z ∈ Ioo a b, f z = k) : ∫ z in a..b, f z = k * (b - a) := by
  have hcongr : ∫ z in a..b, f z = ∫ _ in a..b, k := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (by simp : volume {z | ¬ z ≠ b} = 0)] with z hzb hz
    rw [uIoc_of_le hab] at hz; exact hf z ⟨hz.1, lt_of_le_of_ne hz.2 hzb⟩
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

private lemma shift_integral_abs_periodic {c τ : ℝ → ℝ} {P : ℝ}
    (hc_mul : ∀ (z : ℝ) (n : ℤ), c (z + P * n) = c z)
    (hτ_mul : ∀ (z : ℝ) (n : ℤ), τ (z + P * n) = τ z + P * n) (t : ℝ) :
    ∫ z in τ t..t, |c z| = ∫ z in τ (t - P * ⌊t / P⌋)..(t - P * ⌊t / P⌋), |c z| := by
  let n : ℤ := ⌊t / P⌋; let u : ℝ := t - P * n; have ht : t = u + P * n := by dsimp only [u]; ring
  have hτt : τ t = τ u + P * n := by conv_lhs => rw [ht]; exact hτ_mul u n
  have hlhs : ∫ z in τ t..t, |c z| = ∫ z in (τ u + P * n)..(u + P * n), |c z| := by rw [← hτt, ← ht]
  rw [hlhs, ← intervalIntegral.integral_comp_add_right (fun z ↦ |c z|) (P * n)]
  exact intervalIntegral.integral_congr fun z _ ↦ by rw [hc_mul z n]

end Helpers

/-! ### 2. Part (iii): $3$-Periodic Trapezoid Witness -/

section TrapezoidPeriodic

/-- The $3$-periodic trapezoid solution $\tilde{x}_2$ on $\mathbb{R}$: $u$ on $[0, 1]$, $1$ on
$[1, 2]$, and $3 - u$ on $[2, 3]$. -/
noncomputable def trapezoidPeriodicSol (t : ℝ) : ℝ :=
  let u := t - 3 * ⌊t / 3⌋; if u ≤ 1 then u else if u ≤ 2 then 1 else 3 - u

/-- Definitional unfolding of `ODE.trapezoidPeriodicSol`. -/
theorem trapezoidPeriodicSol_def : trapezoidPeriodicSol = fun t : ℝ ↦
    let u := t - 3 * ⌊t / 3⌋; if u ≤ 1 then u else if u ≤ 2 then 1 else 3 - u := rfl

/-- Pointwise evaluation of `ODE.trapezoidPeriodicSol`. -/
@[simp, grind =] theorem trapezoidPeriodicSol_apply (t : ℝ) : trapezoidPeriodicSol t =
    if t - 3 * ⌊t / 3⌋ ≤ 1 then t - 3 * ⌊t / 3⌋
    else if t - 3 * ⌊t / 3⌋ ≤ 2 then 1 else 3 - (t - 3 * ⌊t / 3⌋) := rfl

private lemma trapezoidPeriodicSol_add_mul (t : ℝ) (n : ℤ) :
    trapezoidPeriodicSol (t + 3 * n) = trapezoidPeriodicSol t :=
  periodic_of_rem (fun u ↦ if u ≤ 1 then u else if u ≤ 2 then 1 else 3 - u) t n

private lemma trapezoidPeriodicSol_of_mem_left {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    trapezoidPeriodicSol t = t := by
  rw [trapezoidPeriodicSol_apply, floor_div_eq_zero (by norm_num) ht.1 (by linarith [ht.2])]
  simp only [Int.cast_zero, mul_zero, sub_zero, ht.2, ↓reduceIte]

private lemma trapezoidPeriodicSol_of_mem_mid {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 2) :
    trapezoidPeriodicSol t = 1 := by
  rw [trapezoidPeriodicSol_apply, floor_div_eq_zero (by norm_num) (by linarith [ht.1])
    (by linarith [ht.2])]; simp only [Int.cast_zero, mul_zero, sub_zero]
  split_ifs <;> linarith [ht.1, ht.2]

private lemma trapezoidPeriodicSol_of_mem_right {t : ℝ} (ht : t ∈ Icc (2 : ℝ) 3) :
    trapezoidPeriodicSol t = 3 - t := by
  rcases ht.2.lt_or_eq with hlt | rfl
  · rw [trapezoidPeriodicSol_apply, floor_div_eq_zero (by norm_num) (by linarith [ht.1]) hlt]
    simp only [Int.cast_zero, mul_zero, sub_zero]; split_ifs <;> linarith [ht.1]
  · rw [show (3 : ℝ) = 0 + 3 * ((1 : ℤ) : ℝ) by push_cast; ring, trapezoidPeriodicSol_add_mul,
      trapezoidPeriodicSol_of_mem_left ⟨le_rfl, zero_le_one⟩]; norm_num

private lemma trapezoidPeriodicSol_abs_le_one (t : ℝ) : |trapezoidPeriodicSol t| ≤ 1 := by
  have hrem := rem_mem_Ico (by norm_num : (0 : ℝ) < 3) t
  let n : ℤ := ⌊t / 3⌋; let u : ℝ := t - 3 * n
  rw [show t = u + 3 * n by dsimp only [u]; ring, trapezoidPeriodicSol_add_mul]
  rcases le_or_gt u 1 with h1 | h1
  · rw [trapezoidPeriodicSol_of_mem_left ⟨hrem.1, h1⟩, abs_of_nonneg hrem.1]; exact h1
  · rcases le_or_gt u 2 with h2 | h2
    · rw [trapezoidPeriodicSol_of_mem_mid ⟨h1.le, h2⟩, abs_one]
    · rw [trapezoidPeriodicSol_of_mem_right ⟨h2.le, hrem.2.le⟩,
        abs_of_nonneg (by linarith [hrem.2])]; linarith

private lemma continuous_trapezoidPeriodicSol : Continuous trapezoidPeriodicSol := by
  have h012 : ContinuousOn trapezoidPeriodicSol (Icc 0 2) := by
    rw [← Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2)]
    exact (continuous_id.continuousOn.congr fun _ ht ↦ trapezoidPeriodicSol_of_mem_left
      ht).union_of_isClosed (continuousOn_const.congr fun _ ht ↦ trapezoidPeriodicSol_of_mem_mid ht)
      isClosed_Icc isClosed_Icc
  have h03 : ContinuousOn trapezoidPeriodicSol (Icc 0 3) := by
    rw [← Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 3)]
    exact h012.union_of_isClosed ((continuous_const.sub continuous_id).continuousOn.congr
      fun _ ht ↦ trapezoidPeriodicSol_of_mem_right ht) isClosed_Icc isClosed_Icc
  exact continuous_of_periodic_Icc (by norm_num : (0 : ℝ) < 3) h03 trapezoidPeriodicSol_add_mul

/-- The $3$-periodic sign-changing coefficient $\check{c}_2$: `-1` on `[0, 1)`, `0` on `[1, 2)`, and
`1` on `[2, 3)`. -/
noncomputable def trapezoidPeriodicCoeff (t : ℝ) : ℝ :=
  if t - 3 * ⌊t / 3⌋ < 1 then -1 else if t - 3 * ⌊t / 3⌋ < 2 then 0 else 1

/-- Definitional unfolding of `ODE.trapezoidPeriodicCoeff`. -/
theorem trapezoidPeriodicCoeff_def : trapezoidPeriodicCoeff = fun t : ℝ ↦
    if t - 3 * ⌊t / 3⌋ < 1 then (-1 : ℝ) else if t - 3 * ⌊t / 3⌋ < 2 then 0 else 1 := rfl

/-- Pointwise evaluation of `ODE.trapezoidPeriodicCoeff`. -/
@[simp, grind =] theorem trapezoidPeriodicCoeff_apply (t : ℝ) : trapezoidPeriodicCoeff t =
    if t - 3 * ⌊t / 3⌋ < 1 then -1 else if t - 3 * ⌊t / 3⌋ < 2 then 0 else 1 := rfl

/-- Uniform bound `|trapezoidPeriodicCoeff t| ≤ 1` everywhere on `ℝ`. -/
theorem abs_trapezoidPeriodicCoeff_le_one (t : ℝ) : |trapezoidPeriodicCoeff t| ≤ 1 := by
  rw [trapezoidPeriodicCoeff_apply]; split_ifs <;> norm_num

private lemma measurable_trapezoidPeriodicCoeff : Measurable trapezoidPeriodicCoeff := by
  rw [trapezoidPeriodicCoeff_def]; have hm := measurable_rem 3
  exact Measurable.ite (measurableSet_lt hm measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt hm measurable_const) measurable_const measurable_const)

/-- `ODE.trapezoidPeriodicCoeff` is locally integrable on every ray `[a, ∞)`. -/
theorem locallyIntegrableOn_trapezoidPeriodicCoeff (a : ℝ) :
    LocallyIntegrableOn trapezoidPeriodicCoeff (Ici a) volume :=
  (locallyIntegrableOn_const (1 : ℝ)).mono measurable_trapezoidPeriodicCoeff.aestronglyMeasurable
    (Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, norm_one]; exact abs_trapezoidPeriodicCoeff_le_one t)

private lemma trapezoidPeriodicCoeff_add_mul (t : ℝ) (n : ℤ) :
    trapezoidPeriodicCoeff (t + 3 * n) = trapezoidPeriodicCoeff t :=
  periodic_of_rem (fun u ↦ if u < 1 then -1 else if u < 2 then 0 else 1) t n

/-- The $3$-increment-periodic delay $\check{\tau}_2$: `3n - 2` on `[3n, 3n + 1)`, `t - 1` on
`[3n + 1, 3n + 2)`, and `3n + 1` on `[3n + 2, 3n + 3)`. -/
noncomputable def trapezoidPeriodicDelay (t : ℝ) : ℝ :=
  3 * ⌊t / 3⌋ + if t - 3 * ⌊t / 3⌋ < 1 then -2
    else if t - 3 * ⌊t / 3⌋ < 2 then t - 3 * ⌊t / 3⌋ - 1 else 1

/-- Definitional unfolding of `ODE.trapezoidPeriodicDelay`. -/
theorem trapezoidPeriodicDelay_def : trapezoidPeriodicDelay = fun t : ℝ ↦
    3 * ⌊t / 3⌋ + if t - 3 * ⌊t / 3⌋ < 1 then -2
      else if t - 3 * ⌊t / 3⌋ < 2 then t - 3 * ⌊t / 3⌋ - 1 else 1 := rfl

/-- Pointwise evaluation of `ODE.trapezoidPeriodicDelay`. -/
@[simp, grind =] theorem trapezoidPeriodicDelay_apply (t : ℝ) : trapezoidPeriodicDelay t =
    3 * ⌊t / 3⌋ + if t - 3 * ⌊t / 3⌋ < 1 then -2
      else if t - 3 * ⌊t / 3⌋ < 2 then t - 3 * ⌊t / 3⌋ - 1 else 1 := rfl

private lemma trapezoidPeriodicDelay_add_mul (t : ℝ) (n : ℤ) :
    trapezoidPeriodicDelay (t + 3 * n) = trapezoidPeriodicDelay t + 3 * n :=
  incr_periodic_of_rem (fun u ↦ if u < 1 then -2 else if u < 2 then u - 1 else 1) t n

private lemma measurable_trapezoidPeriodicDelay : Measurable trapezoidPeriodicDelay := by
  change Measurable (fun t : ℝ ↦ (3 : ℝ) * (⌊t / 3⌋ : ℝ) +
    (fun u : ℝ ↦ if u < 1 then -2 else if u < 2 then u - 1 else 1) (t - 3 * (⌊t / 3⌋ : ℝ)))
  exact measurable_incr_periodic (Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (measurable_id.sub_const 1) measurable_const))

private lemma trapezoidPeriodicDelay_bounds (t : ℝ) :
    t - 3 ≤ trapezoidPeriodicDelay t ∧ trapezoidPeriodicDelay t ≤ t - 1 := by
  have hrem := rem_mem_Ico (by norm_num : (0 : ℝ) < 3) t; rw [trapezoidPeriodicDelay_apply]
  change t - 3 ≤ 3 * ⌊t / 3⌋ + _ ∧ 3 * ⌊t / 3⌋ + _ ≤ t - 1
  split_ifs <;> exact ⟨by linarith [hrem.1, hrem.2], by linarith [hrem.1, hrem.2]⟩

/-- Monotonicity of `ODE.trapezoidPeriodicDelay` on `ℝ`. -/
theorem monotone_trapezoidPeriodicDelay : Monotone trapezoidPeriodicDelay := by
  rw [trapezoidPeriodicDelay_def]; exact monotone_of_incr_periodic (P := 3) (a := -2)
    (g := fun u : ℝ ↦ if u < 1 then -2 else if u < 2 then u - 1 else 1) (by norm_num)
    (fun u hu ↦ by split_ifs <;> linarith [hu.1, hu.2])
    (fun u hu ↦ by split_ifs <;> linarith [hu.1, hu.2])
    (fun u₁ hu₁ u₂ hu₂ hu ↦ by dsimp only; split_ifs <;> linarith [hu₁.1, hu₁.2, hu₂.1, hu₂.2])

/-- Minimal delayed argument `tauMin` of `ODE.trapezoidPeriodicDelay` equals itself. -/
theorem tauMin_trapezoidPeriodicDelay (t : ℝ) :
    tauMin trapezoidPeriodicDelay t = trapezoidPeriodicDelay t :=
  le_antisymm (tauMin_le_apply ⟨_, fun _ ⟨_, hv, hEq⟩ ↦ hEq ▸
      monotone_trapezoidPeriodicDelay hv⟩ le_rfl)
    (le_tauMin fun _ hv ↦ monotone_trapezoidPeriodicDelay hv)

/-- `ODE.trapezoidPeriodicDelay` is an admissible delay on every ray `[a, ∞)`. -/
theorem isAdmissibleDelay_trapezoidPeriodicDelay (a : ℝ) :
    IsAdmissibleDelay trapezoidPeriodicDelay a :=
  isAdmissibleDelay_of_measurable measurable_trapezoidPeriodicDelay
    (fun t _ ↦ by linarith [(trapezoidPeriodicDelay_bounds t).2])
    (tendsto_atTop_atTop.mpr fun M ↦ ⟨M + 3, fun t ht ↦ by
      linarith [(trapezoidPeriodicDelay_bounds t).1]⟩)

/-- Delay threshold `(t₁, ρ) = (2, 5)` above `0` for `ODE.trapezoidPeriodicDelay`. -/
theorem hasDelayThreshold_trapezoidPeriodicDelay :
    HasDelayThreshold trapezoidPeriodicDelay 0 2 5 := by
  have h2 : trapezoidPeriodicDelay 2 = 1 := by
    rw [trapezoidPeriodicDelay_apply, floor_div_eq_zero (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have h4 : trapezoidPeriodicDelay 4 = 3 := by
    rw [show (4 : ℝ) = 1 + 3 * ((1 : ℤ) : ℝ) by push_cast; ring, trapezoidPeriodicDelay_add_mul,
      trapezoidPeriodicDelay_apply, floor_div_eq_zero (by norm_num) zero_le_one (by norm_num)]
    norm_num
  rw [hasDelayThreshold_zero_iff]
  have hmem : (4 : ℝ) ∈ {t : ℝ | 0 < t ∧ 2 < tauMin trapezoidPeriodicDelay t} := by
    rw [mem_ofPred_eq, tauMin_trapezoidPeriodicDelay, h4]; norm_num
  refine ⟨by norm_num, by rw [tauMin_trapezoidPeriodicDelay, h2]; norm_num, ⟨4, hmem⟩, ?_⟩
  have hinf := csInf_le (⟨0, fun _ ht ↦ ht.1.le⟩ :
    BddBelow {t : ℝ | 0 < t ∧ 2 < tauMin trapezoidPeriodicDelay t}) hmem; linarith

private lemma abs_trapezoidPeriodicCoeff_eq_on_Ioo :
    (∀ z ∈ Ioo (-2 : ℝ) (-1), |trapezoidPeriodicCoeff z| = 0) ∧
    (∀ z ∈ Ioo (-1 : ℝ) 0, |trapezoidPeriodicCoeff z| = 1) ∧
    (∀ z ∈ Ioo (0 : ℝ) 1, |trapezoidPeriodicCoeff z| = 1) ∧
    (∀ z ∈ Ioo (1 : ℝ) 2, |trapezoidPeriodicCoeff z| = 0) ∧
    (∀ z ∈ Ioo (2 : ℝ) 3, |trapezoidPeriodicCoeff z| = 1) := by
  have h01 : ∀ z ∈ Ioo (0 : ℝ) 1, |trapezoidPeriodicCoeff z| = 1 := fun z hz ↦ by
    rw [trapezoidPeriodicCoeff_apply, floor_div_eq_zero (by norm_num) hz.1.le (by linarith [hz.2])]
    simp only [Int.cast_zero, mul_zero, sub_zero, hz.2, ↓reduceIte, abs_neg, abs_one]
  have h12 : ∀ z ∈ Ioo (1 : ℝ) 2, |trapezoidPeriodicCoeff z| = 0 := fun z hz ↦ by
    rw [trapezoidPeriodicCoeff_apply, floor_div_eq_zero (by norm_num) (by linarith [hz.1])
      (by linarith [hz.2])]; simp only [Int.cast_zero, mul_zero, sub_zero, not_lt.mpr hz.1.le,
        ↓reduceIte, hz.2, abs_zero]
  have h23 : ∀ z ∈ Ioo (2 : ℝ) 3, |trapezoidPeriodicCoeff z| = 1 := fun z hz ↦ by
    rw [trapezoidPeriodicCoeff_apply, floor_div_eq_zero (by norm_num) (by linarith [hz.1]) hz.2]
    simp only [Int.cast_zero, mul_zero, sub_zero, show ¬ z < 1 by linarith [hz.1], ↓reduceIte,
      not_lt.mpr hz.1.le, abs_one]
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, h01, h12, h23⟩ <;>
    rw [show z = (z + 3) + 3 * ((-1 : ℤ) : ℝ) by push_cast; ring, trapezoidPeriodicCoeff_add_mul]
  · exact h12 (z + 3) ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · exact h23 (z + 3) ⟨by linarith [hz.1], by linarith [hz.2]⟩

private lemma integral_abs_trapezoidPeriodicCoeff_Icc {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun z ↦ |trapezoidPeriodicCoeff z|) volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (((locallyIntegrableOn_trapezoidPeriodicCoeff a).integrableOn_compact_subset
      (fun _ (hz : _ ∈ Icc a b) ↦ hz.1) isCompact_Icc).abs)

private lemma integral_abs_trapezoidPeriodicCoeff_period :
    ∫ z in (0 : ℝ)..3, |trapezoidPeriodicCoeff z| = 2 := by
  have hc := abs_trapezoidPeriodicCoeff_eq_on_Ioo
  rw [← intervalIntegral.integral_add_adjacent_intervals (integral_abs_trapezoidPeriodicCoeff_Icc
      (by norm_num : (0 : ℝ) ≤ 2)) (integral_abs_trapezoidPeriodicCoeff_Icc (by norm_num :
      (2 : ℝ) ≤ 3)), ← intervalIntegral.integral_add_adjacent_intervals
      (integral_abs_trapezoidPeriodicCoeff_Icc (by norm_num : (0 : ℝ) ≤ 1))
      (integral_abs_trapezoidPeriodicCoeff_Icc (by norm_num : (1 : ℝ) ≤ 2)),
    intervalIntegral_eq_const_mul_sub_of_eqOn_Ioo (by norm_num) hc.2.2.1,
    intervalIntegral_eq_const_mul_sub_of_eqOn_Ioo (by norm_num) hc.2.2.2.1,
    intervalIntegral_eq_const_mul_sub_of_eqOn_Ioo (by norm_num) hc.2.2.2.2]; norm_num

private lemma integral_abs_trapezoidPeriodicCoeff_of_lt_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    ∫ z in trapezoidPeriodicDelay u..u, |trapezoidPeriodicCoeff z| = 1 + u := by
  have hc := abs_trapezoidPeriodicCoeff_eq_on_Ioo
  rw [show trapezoidPeriodicDelay u = -2 by
      rw [trapezoidPeriodicDelay_apply, floor_div_eq_zero (by norm_num) hu0 (by linarith)]
      simp only [Int.cast_zero, mul_zero, sub_zero, zero_add, hu1, ↓reduceIte],
    ← intervalIntegral.integral_add_adjacent_intervals (integral_abs_trapezoidPeriodicCoeff_Icc
      (by norm_num : (-2 : ℝ) ≤ 0)) (integral_abs_trapezoidPeriodicCoeff_Icc hu0),
    ← intervalIntegral.integral_add_adjacent_intervals (integral_abs_trapezoidPeriodicCoeff_Icc
      (by norm_num : (-2 : ℝ) ≤ -1)) (integral_abs_trapezoidPeriodicCoeff_Icc (by norm_num :
      (-1 : ℝ) ≤ 0)), intervalIntegral_eq_const_mul_sub_of_eqOn_Ioo (by norm_num) hc.1,
    intervalIntegral_eq_const_mul_sub_of_eqOn_Ioo (by norm_num) hc.2.1,
    intervalIntegral_eq_const_mul_sub_of_eqOn_Ioo hu0 fun z hz ↦ hc.2.2.1 z ⟨hz.1, hz.2.trans hu1⟩]
  ring

/-- Exact `sSup` integral delay `2` on every ray `Ici ρ` for `ODE.trapezoidPeriodicDelay`. -/
theorem sSup_integral_trapezoidPeriodicDelay (ρ : ℝ) :
    BddAbove ((fun t ↦ ∫ z in trapezoidPeriodicDelay t..t, |trapezoidPeriodicCoeff z|) '' Ici ρ) ∧
      sSup ((fun t ↦ ∫ z in trapezoidPeriodicDelay t..t, |trapezoidPeriodicCoeff z|) '' Ici ρ) =
        2 := by
  have hc := abs_trapezoidPeriodicCoeff_eq_on_Ioo; have hP : (0 : ℝ) < 3 := by norm_num
  have hle : ∀ t ≥ ρ, ∫ z in trapezoidPeriodicDelay t..t, |trapezoidPeriodicCoeff z| ≤ 2 := by
    intro t _
    rw [shift_integral_abs_periodic trapezoidPeriodicCoeff_add_mul trapezoidPeriodicDelay_add_mul]
    let u : ℝ := t - 3 * ⌊t / 3⌋; have hu := rem_mem_Ico hP t
    have hfl : ⌊u / 3⌋ = 0 := floor_div_eq_zero hP hu.1 hu.2
    rcases lt_or_ge u 1 with hu1 | hu1
    · rw [show ∫ z in trapezoidPeriodicDelay u..u, |trapezoidPeriodicCoeff z| = 1 + u from
        integral_abs_trapezoidPeriodicCoeff_of_lt_one hu.1 hu1]; linarith
    · rcases lt_or_ge u 2 with hu2 | hu2
      · rw [show trapezoidPeriodicDelay u = u - 1 by
            rw [trapezoidPeriodicDelay_apply, hfl]; simp only [Int.cast_zero, mul_zero, sub_zero,
              zero_add]; split_ifs <;> linarith,
          ← intervalIntegral.integral_add_adjacent_intervals
            (integral_abs_trapezoidPeriodicCoeff_Icc (by linarith : u - 1 ≤ 1))
            (integral_abs_trapezoidPeriodicCoeff_Icc hu1),
          intervalIntegral_eq_const_mul_sub_of_eqOn_Ioo (by linarith) fun z hz ↦
            hc.2.2.1 z ⟨by linarith [hz.1], hz.2⟩, intervalIntegral_eq_const_mul_sub_of_eqOn_Ioo hu1
            fun z hz ↦ hc.2.2.2.1 z ⟨hz.1, hz.2.trans hu2⟩]; linarith
      · rw [show trapezoidPeriodicDelay u = 1 by
            rw [trapezoidPeriodicDelay_apply, hfl]; simp only [Int.cast_zero, mul_zero, sub_zero,
              zero_add]; split_ifs <;> linarith,
          ← intervalIntegral.integral_add_adjacent_intervals
            (integral_abs_trapezoidPeriodicCoeff_Icc (by norm_num : (1 : ℝ) ≤ 2))
            (integral_abs_trapezoidPeriodicCoeff_Icc hu2),
          intervalIntegral_eq_const_mul_sub_of_eqOn_Ioo (by norm_num) hc.2.2.2.1,
          intervalIntegral_eq_const_mul_sub_of_eqOn_Ioo hu2 fun z hz ↦
            hc.2.2.2.2 z ⟨hz.1, hz.2.trans hu.2⟩]; linarith [hu.2]
  have hbdd : BddAbove ((fun t ↦ ∫ z in trapezoidPeriodicDelay t..t,
      |trapezoidPeriodicCoeff z|) '' Ici ρ) := ⟨2, fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ hle t ht⟩
  refine ⟨hbdd, le_antisymm (csSup_le ⟨_, ρ, le_rfl, rfl⟩ fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ hle t ht) ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_int_gt (ρ / 3)
  let δ : ℝ := min (1 / 2) (ε / 2); let u : ℝ := 1 - δ; let t : ℝ := u + 3 * k
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  have hu0 : 0 ≤ u := by dsimp only [u, δ]; linarith [min_le_left (1 / 2 : ℝ) (ε / 2)]
  have ht_ge : ρ ≤ t := by have := (div_lt_iff₀ hP).mp hk; dsimp only [t]; linarith
  have hval : ∫ z in trapezoidPeriodicDelay t..t, |trapezoidPeriodicCoeff z| = 1 + u := by
    rw [shift_integral_abs_periodic trapezoidPeriodicCoeff_add_mul trapezoidPeriodicDelay_add_mul,
      show t - 3 * ⌊t / 3⌋ = u by dsimp only [t]; rw [floor_add_mul_div_ne hP.ne',
        floor_div_eq_zero hP hu0 (by dsimp only [u]; linarith), zero_add]; ring,
      integral_abs_trapezoidPeriodicCoeff_of_lt_one hu0 (by dsimp only [u]; linarith)]
  have hle_sup := le_csSup hbdd ⟨t, ht_ge, rfl⟩; dsimp only at hle_sup; rw [hval] at hle_sup
  dsimp only [u] at hle_sup; linarith [min_le_right (1 / 2 : ℝ) (ε / 2)]

/-- Uniform two-step delay and $L^1$ mass bounds (`C = 6`, `D = 1`). -/
theorem trapezoidPeriodicDelay_uniform_bounds (t : ℝ) :
    t - (tauMin trapezoidPeriodicDelay)^[2] t ≤ 6 ∧
      1 ≤ ∫ z in (tauMin trapezoidPeriodicDelay)^[2] t..t, |trapezoidPeriodicCoeff z| := by
  have hb1 := trapezoidPeriodicDelay_bounds t
  have hb2 := trapezoidPeriodicDelay_bounds (trapezoidPeriodicDelay t)
  rw [Function.iterate_succ_apply', Function.iterate_one, tauMin_trapezoidPeriodicDelay,
    tauMin_trapezoidPeriodicDelay]; refine ⟨by linarith, ?_⟩
  have hper : Function.Periodic (fun z ↦ 1 - |trapezoidPeriodicCoeff z|) 3 := fun z ↦ by
    dsimp only; rw [show z + 3 = z + 3 * ((1 : ℤ) : ℝ) by push_cast; ring,
      trapezoidPeriodicCoeff_add_mul]
  have hint_period : ∫ z in (t - 2)..(t + 1), (1 - |trapezoidPeriodicCoeff z|) = 1 := by
    have hshift : ∫ z in (t - 2)..(t + 1), (1 - |trapezoidPeriodicCoeff z|) =
        ∫ z in (0 : ℝ)..3, (1 - |trapezoidPeriodicCoeff z|) := by
      have h := hper.intervalIntegral_add_eq (t - 2) 0
      rwa [zero_add, show t - 2 + 3 = t + 1 by ring] at h
    rw [hshift, intervalIntegral.integral_sub intervalIntegrable_const
        (integral_abs_trapezoidPeriodicCoeff_Icc (by norm_num : (0 : ℝ) ≤ 3)),
      integral_abs_trapezoidPeriodicCoeff_period, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hmono : ∫ z in (t - 2)..t, (1 - |trapezoidPeriodicCoeff z|) ≤
      ∫ z in (t - 2)..(t + 1), (1 - |trapezoidPeriodicCoeff z|) :=
    intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      (Eventually.of_forall fun z ↦ sub_nonneg.mpr (abs_trapezoidPeriodicCoeff_le_one z))
      (intervalIntegrable_const.sub (integral_abs_trapezoidPeriodicCoeff_Icc (by linarith :
        t - 2 ≤ t + 1)))
  have hsub : ∫ z in (t - 2)..t, (1 - |trapezoidPeriodicCoeff z|) =
      2 - ∫ z in (t - 2)..t, |trapezoidPeriodicCoeff z| := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
        (integral_abs_trapezoidPeriodicCoeff_Icc (by linarith : t - 2 ≤ t)),
      intervalIntegral.integral_const, smul_eq_mul]; ring
  exact (by linarith : 1 ≤ ∫ z in (t - 2)..t, |trapezoidPeriodicCoeff z|).trans
    (intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (integral_abs_trapezoidPeriodicCoeff_Icc
        (by linarith)))

private lemma hasDerivAt_trapezoidPeriodicSol_Ioo {u : ℝ} (hu0 : 0 < u) (hu3 : u < 3)
    (hu1 : u ≠ 1) (hu2 : u ≠ 2) :
    HasDerivAt trapezoidPeriodicSol
      (-trapezoidPeriodicCoeff u * trapezoidPeriodicSol (trapezoidPeriodicDelay u)) u := by
  have hfl : ⌊u / 3⌋ = 0 := floor_div_eq_zero (by norm_num) hu0.le hu3
  rcases lt_or_gt_of_ne hu1 with hlt1 | hgt1
  · rw [show trapezoidPeriodicCoeff u = -1 by rw [trapezoidPeriodicCoeff_apply, hfl]; simp only
        [Int.cast_zero, mul_zero, sub_zero, hlt1, ↓reduceIte],
      show trapezoidPeriodicDelay u = -2 by rw [trapezoidPeriodicDelay_apply, hfl]; simp only
        [Int.cast_zero, mul_zero, sub_zero, zero_add, hlt1, ↓reduceIte],
      show trapezoidPeriodicSol (-2) = 1 by rw [show (-2 : ℝ) = 1 + 3 * ((-1 : ℤ) : ℝ) by
        push_cast; ring, trapezoidPeriodicSol_add_mul, trapezoidPeriodicSol_of_mem_left
        ⟨zero_le_one, le_rfl⟩]]
    have hev : trapezoidPeriodicSol =ᶠ[𝓝 u] id := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hu0, hlt1⟩] with v hv
      exact trapezoidPeriodicSol_of_mem_left ⟨hv.1.le, hv.2.le⟩
    simpa using (hasDerivAt_id u).congr_of_eventuallyEq hev
  · rcases lt_or_gt_of_ne hu2 with hlt2 | hgt2
    · rw [show trapezoidPeriodicCoeff u = 0 by rw [trapezoidPeriodicCoeff_apply, hfl]; simp only
          [Int.cast_zero, mul_zero, sub_zero]; split_ifs <;> linarith, neg_zero, zero_mul]
      have hev : trapezoidPeriodicSol =ᶠ[𝓝 u] fun _ ↦ (1 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt1, hlt2⟩] with v hv
        exact trapezoidPeriodicSol_of_mem_mid ⟨hv.1.le, hv.2.le⟩
      exact (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq hev
    · rw [show trapezoidPeriodicCoeff u = 1 by rw [trapezoidPeriodicCoeff_apply, hfl]; simp only
          [Int.cast_zero, mul_zero, sub_zero]; split_ifs <;> linarith,
        show trapezoidPeriodicDelay u = 1 by rw [trapezoidPeriodicDelay_apply, hfl]; simp only
          [Int.cast_zero, mul_zero, sub_zero, zero_add]; split_ifs <;> linarith,
        trapezoidPeriodicSol_of_mem_left ⟨zero_le_one, le_rfl⟩]
      have hev : trapezoidPeriodicSol =ᶠ[𝓝 u] fun v ↦ 3 - v := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt2, hu3⟩] with v hv
        exact trapezoidPeriodicSol_of_mem_right ⟨hv.1.le, hv.2.le⟩
      simpa using ((hasDerivAt_id' u).const_sub (3 : ℝ)).congr_of_eventuallyEq hev

/-- `ODE.trapezoidPeriodicSol` solves `x'(t) + check_c_2(t) x(check_τ_2(t)) = 0` on `[t₀, ∞)`.
-/
theorem isLinearDelaySolOn_trapezoidPeriodicSol (t₀ : ℝ) :
    IsLinearDelaySolOn trapezoidPeriodicCoeff trapezoidPeriodicDelay t₀ trapezoidPeriodicSol := by
  let S₀ : Set ℝ := {1, 2}; have hS₀ : S₀.Countable := (Set.countable_singleton _).insert _
  refine isLinearDelaySolOn_of_bound continuous_trapezoidPeriodicSol
    trapezoidPeriodicSol_abs_le_one measurable_trapezoidPeriodicCoeff
    abs_trapezoidPeriodicCoeff_le_one measurable_trapezoidPeriodicDelay
    (countable_period_shifts 3 hS₀) (fun t ht ↦ ?_) t₀
  exact hasDerivAt_of_periodic (by norm_num : (0 : ℝ) < 3) trapezoidPeriodicSol_add_mul
    trapezoidPeriodicCoeff_add_mul trapezoidPeriodicDelay_add_mul
    (fun u hu ↦ hasDerivAt_trapezoidPeriodicSol_Ioo hu.1.1 hu.1.2
      (fun h ↦ hu.2 (Or.inl h)) (fun h ↦ hu.2 (Or.inr h))) ht

/-- `ODE.trapezoidPeriodicSol` is $2$-rapidly oscillating with respect to
`ODE.trapezoidPeriodicCoeff`. -/
theorem isRapidlyOscillating_trapezoidPeriodicSol (t₀ : ℝ) :
    IsRapidlyOscillating trapezoidPeriodicCoeff t₀ 2 trapezoidPeriodicSol := by
  have hzero : ∀ k : ℤ, trapezoidPeriodicSol (3 * k) = 0 := fun k ↦ by
    rw [show (3 : ℝ) * k = 0 + 3 * k by ring, trapezoidPeriodicSol_add_mul,
      trapezoidPeriodicSol_of_mem_left ⟨le_rfl, zero_le_one⟩]
  refine ⟨by norm_num, fun T ↦ ?_, t₀, le_rfl, fun A B _ hAB hnozero ↦ ?_⟩
  · obtain ⟨k, hk⟩ := exists_int_gt (T / 3)
    exact ⟨3 * k, by linarith [(div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)).mp hk], hzero k⟩
  · let k : ℤ := ⌊A / 3⌋
    have h1 : 3 * (k : ℝ) ≤ A := by
      linarith [(le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mp (Int.floor_le (A / 3))]
    have h2 : A < 3 * ((k + 1 : ℤ) : ℝ) := by
      push_cast
      linarith [(div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)).mp (Int.lt_floor_add_one (A / 3))]
    have h3 : B ≤ 3 * ((k + 1 : ℤ) : ℝ) := by
      by_contra hnot; exact hnozero (3 * ((k + 1 : ℤ) : ℝ)) ⟨h2, not_le.mp hnot⟩ (hzero (k + 1))
    have hper : Function.Periodic (fun z ↦ |trapezoidPeriodicCoeff z|) 3 := fun z ↦ by
      dsimp only; rw [show z + 3 = z + 3 * ((1 : ℤ) : ℝ) by push_cast; ring,
        trapezoidPeriodicCoeff_add_mul]
    have hint_le := intervalIntegral.integral_mono_interval h1 hAB.le h3
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (integral_abs_trapezoidPeriodicCoeff_Icc (by push_cast; linarith))
    rw [show (3 : ℝ) * ((k + 1 : ℤ) : ℝ) = (3 : ℝ) * k + 3 by push_cast; ring] at hint_le
    have h := hper.intervalIntegral_add_eq (3 * k) 0; rw [zero_add] at h
    exact hint_le.trans_eq (h.trans integral_abs_trapezoidPeriodicCoeff_period)

/-- `ODE.trapezoidPeriodicSol` does not converge to `0` as `t → +∞`. -/
theorem not_tendsto_zero_trapezoidPeriodicSol : ¬ Tendsto trapezoidPeriodicSol atTop (𝓝 0) := by
  intro htend; obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt ((T - 1) / 3)
  have hd := hT (1 + 3 * n) (by linarith [(div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)).mp hn])
  rw [Real.dist_eq, sub_zero, show 1 + 3 * (n : ℝ) = 1 + 3 * ((n : ℤ) : ℝ) by norm_cast,
    trapezoidPeriodicSol_add_mul, trapezoidPeriodicSol_of_mem_left ⟨zero_le_one, le_rfl⟩,
    abs_one] at hd; norm_num at hd

/-- `ODE.trapezoidPeriodicSol` fails every exponential decay bound on `[t₁, ∞)`. -/
theorem not_exp_decay_trapezoidPeriodicSol (t₁ : ℝ) :
    ¬ ∃ M > 0, ∃ γ > 0, ∃ δ > 0, ∀ t ≥ t₁, |trapezoidPeriodicSol t| ≤
      M * sSup ((fun u ↦ |trapezoidPeriodicSol u|) '' Icc t₁ (t₁ + δ)) *
        Real.exp (-γ * (t - t₁)) := by
  rintro ⟨M, _, γ, hγ, δ, _, hbound⟩
  let S : ℝ := sSup ((fun u ↦ |trapezoidPeriodicSol u|) '' Icc t₁ (t₁ + δ))
  have htend : Tendsto (fun t : ℝ ↦ M * S * Real.exp (-γ * (t - t₁))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ -γ * (t - t₁)) atTop atBot :=
      (tendsto_atTop_add_const_right atTop (-t₁) tendsto_id).const_mul_atTop_of_neg
        (neg_lt_zero.mpr hγ)
    simpa only [mul_zero, Function.comp_apply, sub_eq_add_neg, mul_neg] using
      (Real.tendsto_exp_atBot.comp hlin).const_mul (M * S)
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt ((max t₁ T - 1) / 3); let t : ℝ := 1 + 3 * (k : ℝ)
  have hge : max t₁ T ≤ t := by
    have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)).mp hk; dsimp only [t]; linarith
  have hval : |trapezoidPeriodicSol t| = 1 := by
    dsimp only [t]; rw [show 1 + 3 * (k : ℝ) = 1 + 3 * ((k : ℤ) : ℝ) by norm_cast,
      trapezoidPeriodicSol_add_mul, trapezoidPeriodicSol_of_mem_left ⟨zero_le_one, le_rfl⟩, abs_one]
  have hlt : M * S * Real.exp (-γ * (t - t₁)) < 1 / 2 := by
    have hd := hT t ((le_max_right _ _).trans hge); rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans_lt hd
  linarith [hbound t ((le_max_left _ _).trans hge)]

end TrapezoidPeriodic

end ODE
