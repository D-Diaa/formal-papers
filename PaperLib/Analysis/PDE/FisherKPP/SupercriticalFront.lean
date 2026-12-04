/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.FisherKPP.TravelingWave

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Supercritical Fisher--KPP Traveling Fronts, Translation Uniqueness, and Logistic Steepness

This module extends the one-dimensional traveling-front theory of Fisher--KPP reaction
nonlinearities `f : ℝ → ℝ` (`IsFisherKPP f`) to all supercritical and critical wave speeds
`c ≥ kppMinimalSpeed f`, establishes uniqueness up to translation for arbitrary speed `c`,
proves derivative decay `φ'(s) → 0` as `s → ±∞` for every traveling front, and proves the strict
phase-speed bound `-φ'(s) < 1 / (4 c)` for logistic traveling fronts.

## Main declarations

* `FisherKPP.exists_isTravelingFront_of_minimalSpeed_le`: existence of a traveling front `φ` of
  speed `c` normalized by `φ 0 = 1 / 2` for every `c ≥ kppMinimalSpeed f`.
* `FisherKPP.kppSupercriticalFront`: canonical Fisher--KPP traveling front of speed `c`
  normalized by `kppSupercriticalFront f c 0 = 1 / 2`.
* `FisherKPP.isTravelingFront_kppSupercriticalFront`, `FisherKPP.kppSupercriticalFront_zero`,
  `FisherKPP.kppSupercriticalFront_mem_Ioo`, `FisherKPP.kppSupercriticalFront_deriv_neg`,
  `FisherKPP.strictAnti_kppSupercriticalFront`,
  `FisherKPP.tendsto_kppSupercriticalFront_atBot`,
  `FisherKPP.tendsto_kppSupercriticalFront_atTop`, `FisherKPP.kppSupercriticalFront_ode`:
  analytic API for `kppSupercriticalFront`.
* `FisherKPP.eq_shift_of_isTravelingFront`,
  `FisherKPP.eq_shift_kppSupercriticalFront_of_isTravelingFront`: uniqueness up to translation
  for Fisher--KPP traveling fronts at any speed `c`.
* `FisherKPP.tendsto_deriv_isTravelingFront_atTop`,
  `FisherKPP.tendsto_deriv_isTravelingFront_atBot`: asymptotic vanishing `φ'(±∞) = 0`.
* `FisherKPP.logistic_phaseSpeed_lt_one_div_four_mul`: strict phase-speed bound
  `-φ'(s) < 1 / (4 c)` for logistic traveling fronts of speed `c > 0`.
-/

public section

noncomputable section

namespace FisherKPP

open TauCeti.PDE Set Filter
open scoped NNReal Topology

/-! ### Private planar ODE and shooting helpers -/

section Helpers

/-- First zero of a continuous function on `[a, b]` starting strictly positive at `a`. -/
private theorem exists_first_zero_of_continuousOn {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b)) (ha : 0 < g a) (hneg : ∃ x ∈ Icc a b, g x ≤ 0) :
    ∃ x₀ ∈ Ioc a b, g x₀ = 0 ∧ ∀ x ∈ Icc a x₀, 0 ≤ g x := by
  let S : Set ℝ := Icc a b ∩ g ⁻¹' Iic 0
  have hSne : S.Nonempty := hneg
  have hSbdd : BddBelow S := ⟨a, fun x hx ↦ hx.1.1⟩
  have hSclosed : IsClosed S := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set x₀ := sInf S
  have hx₀ : x₀ ∈ S := hSclosed.csInf_mem hSne hSbdd
  have hx₀_gt : a < x₀ := lt_of_le_of_ne hx₀.1.1 fun h ↦ by
    have : g a ≤ 0 := h ▸ hx₀.2
    linarith
  have hnn_lt : ∀ x ∈ Ico a x₀, 0 < g x := fun x hx ↦ by
    by_contra h
    push Not at h
    exact not_le_of_gt hx.2 (csInf_le hSbdd ⟨⟨hx.1, hx.2.le.trans hx₀.1.2⟩, h⟩)
  have hgx₀_nn : 0 ≤ g x₀ := by
    have hcont : ContinuousWithinAt g (Icc a b) x₀ := hg x₀ hx₀.1
    have htend : Tendsto g (𝓝[Ico a x₀] x₀) (𝓝 (g x₀)) :=
      hcont.tendsto.mono_left (nhdsWithin_mono x₀ fun x hx ↦ ⟨hx.1, hx.2.le.trans hx₀.1.2⟩)
    have hne : (𝓝[Ico a x₀] x₀).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT hx₀_gt]
      infer_instance
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hnn_lt x hx).le
  refine ⟨x₀, ⟨hx₀_gt, hx₀.1.2⟩, le_antisymm hx₀.2 hgx₀_nn, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · exact hgx₀_nn
  · exact (hnn_lt x ⟨hx.1, hlt⟩).le

/-- Positive uniform lower bound of `kppExt f` on `[a, b] ⊆ (0, 1)`. -/
private theorem exists_pos_lower_bound_kppExt {f : ℝ → ℝ} (hf : IsFisherKPP f) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∃ m > 0, ∀ s ∈ Icc a b, m ≤ kppExt f s := by
  have hsub : Icc a b ⊆ Ioo 0 1 := fun s hs ↦ ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab⟩
    (hf.continuousOn.mono fun s hs ↦ Ioo_subset_Icc_self (hsub hs))
  refine ⟨f s₀, hf.pos_of_mem_Ioo (hsub hs₀), fun s hs ↦ ?_⟩
  rw [kppExt_of_mem_Icc (Ioo_subset_Icc_self (hsub hs))]
  exact hmin hs

/-- Planar autonomous vector field `(u, v) ↦ (-v, kppExt f u - c * v)`. -/
private def kppField (f : ℝ → ℝ) (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-p.2, kppExt f p.1 - c * p.2)

private theorem lipschitzWith_kppField {f : ℝ → ℝ} (hf : IsFisherKPP f) (c : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (kppField f c) := by
  obtain ⟨L, hL⟩ := hf.exists_lipschitzWith_kppExt
  refine ⟨L + ‖c‖₊ + 1, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
  rw [Prod.dist_eq, Prod.dist_eq]
  have hm : 0 ≤ max (dist p.1 q.1) (dist p.2 q.2) := le_max_of_le_left dist_nonneg
  have h1 : dist (-p.2) (-q.2) ≤ ((L : ℝ) + ‖c‖ + 1) * max (dist p.1 q.1) (dist p.2 q.2) := by
    rw [dist_neg_neg]
    have hle : dist p.2 q.2 ≤ max (dist p.1 q.1) (dist p.2 q.2) := le_max_right _ _
    nlinarith [L.coe_nonneg, norm_nonneg c]
  have hL' : |kppExt f p.1 - kppExt f q.1| ≤ (L : ℝ) * dist p.1 q.1 := by
    simpa [Real.dist_eq] using hL.dist_le_mul p.1 q.1
  have h2 : dist (kppExt f p.1 - c * p.2) (kppExt f q.1 - c * q.2) ≤
      ((L : ℝ) + ‖c‖ + 1) * max (dist p.1 q.1) (dist p.2 q.2) := by
    rw [Real.dist_eq]
    have hsub : (kppExt f p.1 - c * p.2) - (kppExt f q.1 - c * q.2) =
        (kppExt f p.1 - kppExt f q.1) - c * (p.2 - q.2) := by ring
    rw [hsub]
    calc |(kppExt f p.1 - kppExt f q.1) - c * (p.2 - q.2)|
        ≤ |kppExt f p.1 - kppExt f q.1| + |c * (p.2 - q.2)| := abs_sub _ _
      _ = |kppExt f p.1 - kppExt f q.1| + ‖c‖ * dist p.2 q.2 := by
          rw [abs_mul, Real.norm_eq_abs, Real.dist_eq]
      _ ≤ (L : ℝ) * dist p.1 q.1 + ‖c‖ * dist p.2 q.2 := by linarith
      _ ≤ (L : ℝ) * max (dist p.1 q.1) (dist p.2 q.2) +
            ‖c‖ * max (dist p.1 q.1) (dist p.2 q.2) := by
          gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
      _ ≤ ((L : ℝ) + ‖c‖ + 1) * max (dist p.1 q.1) (dist p.2 q.2) := by nlinarith
  simpa [kppField, NNReal.coe_add, NNReal.coe_one, coe_nnNorm] using max_le h1 h2

private theorem hasDerivAt_fst_kppFlow {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppField f c)) (p₀ : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ (ODE.globalSolution (kppField f c) hK p₀ s).1)
      (-(ODE.globalSolution (kppField f c) hK p₀ t).2) t :=
  (ODE.hasDerivAt_globalSolution (kppField f c) hK p₀ t).fst

private theorem hasDerivAt_snd_kppFlow {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppField f c)) (p₀ : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ (ODE.globalSolution (kppField f c) hK p₀ s).2)
      (kppExt f (ODE.globalSolution (kppField f c) hK p₀ t).1 -
        c * (ODE.globalSolution (kppField f c) hK p₀ t).2) t :=
  (ODE.hasDerivAt_globalSolution (kppField f c) hK p₀ t).snd

private theorem contDiff_fst_kppFlow {f : ℝ → ℝ} (hf : IsFisherKPP f) {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppField f c)) (p₀ : ℝ × ℝ) :
    ContDiff ℝ 2 (fun s ↦ (ODE.globalSolution (kppField f c) hK p₀ s).1) := by
  let u := fun s ↦ (ODE.globalSolution (kppField f c) hK p₀ s).1
  let v := fun s ↦ (ODE.globalSolution (kppField f c) hK p₀ s).2
  have hu : Differentiable ℝ u := fun t ↦ (hasDerivAt_fst_kppFlow hK p₀ t).differentiableAt
  have hu' : deriv u = fun t ↦ -v t := funext fun t ↦ (hasDerivAt_fst_kppFlow hK p₀ t).deriv
  have hv_deriv : ∀ t, HasDerivAt (fun s ↦ -v s) (-(kppExt f (u t) - c * v t)) t :=
    fun t ↦ (hasDerivAt_snd_kppFlow hK p₀ t).neg
  have hcd1 : ContDiff ℝ 1 (deriv u) := by
    rw [hu', contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hv_deriv t).differentiableAt, ?_⟩
    rw [show deriv (fun s ↦ -v s) = fun t ↦ -(kppExt f (u t) - c * v t) from
      funext fun t ↦ (hv_deriv t).deriv]
    exact ((hf.continuous_kppExt.comp (ODE.continuous_globalSolution_apply _ hK p₀).fst).sub
      (continuous_const.mul (ODE.continuous_globalSolution_apply _ hK p₀).snd)).neg
  have h2 : ContDiff ℝ ((1 : ℕ) + 1) u := by
    rw [contDiff_succ_iff_deriv]
    exact ⟨hu, by simp, hcd1⟩
  exact_mod_cast h2

private theorem ode_fst_kppFlow {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppField f c)) (p₀ : ℝ × ℝ) (t : ℝ) :
    deriv (deriv (fun s ↦ (ODE.globalSolution (kppField f c) hK p₀ s).1)) t +
      c * deriv (fun s ↦ (ODE.globalSolution (kppField f c) hK p₀ s).1) t +
      kppExt f (ODE.globalSolution (kppField f c) hK p₀ t).1 = 0 := by
  let u := fun s ↦ (ODE.globalSolution (kppField f c) hK p₀ s).1
  let v := fun s ↦ (ODE.globalSolution (kppField f c) hK p₀ s).2
  have hu' : deriv u = fun s ↦ -v s := funext fun s ↦ (hasDerivAt_fst_kppFlow hK p₀ s).deriv
  have hd2 : deriv (deriv u) t = -(kppExt f (u t) - c * v t) := by
    rw [hu']; exact (hasDerivAt_snd_kppFlow hK p₀ t).neg.deriv
  rw [hd2, congrFun hu' t]
  ring

private theorem monotone_exp_mul_snd_kppFlow {f : ℝ → ℝ} (hf : IsFisherKPP f) {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppField f c)) (p₀ : ℝ × ℝ) :
    Monotone (fun t ↦ Real.exp (c * t) * (ODE.globalSolution (kppField f c) hK p₀ t).2) := by
  have hderiv : ∀ t, HasDerivAt
      (fun s ↦ Real.exp (c * s) * (ODE.globalSolution (kppField f c) hK p₀ s).2)
      (Real.exp (c * t) * kppExt f (ODE.globalSolution (kppField f c) hK p₀ t).1) t := by
    intro t
    have hexp : HasDerivAt (fun s ↦ Real.exp (c * s)) (Real.exp (c * t) * c) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul c).exp
    convert hexp.mul (hasDerivAt_snd_kppFlow hK p₀ t) using 1
    ring
  exact monotone_of_deriv_nonneg (fun t ↦ (hderiv t).differentiableAt) fun t ↦ by
    rw [(hderiv t).deriv]
    exact mul_nonneg (Real.exp_pos _).le (kppExt_nonneg hf _)

private theorem hasDerivAt_snd_sub_mul_fst_kppFlow {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppField f c)) (p₀ : ℝ × ℝ) (t : ℝ) :
    HasDerivAt
      (fun s ↦ (ODE.globalSolution (kppField f c) hK p₀ s).2 -
        c * (ODE.globalSolution (kppField f c) hK p₀ s).1)
      (kppExt f (ODE.globalSolution (kppField f c) hK p₀ t).1) t := by
  convert (hasDerivAt_snd_kppFlow hK p₀ t).sub
    ((hasDerivAt_fst_kppFlow hK p₀ t).const_mul c) using 1
  ring

private theorem hasDerivAt_exp_mul_sub_kppFlow {f : ℝ → ℝ} {c a μ d₀ : ℝ}
    (hadd : a + μ = c) (hmul : a * μ = d₀) {K : ℝ≥0}
    (hK : LipschitzWith K (kppField f c)) (p₀ : ℝ × ℝ) (t : ℝ) :
    HasDerivAt
      (fun s ↦ Real.exp (μ * s) *
        (a * (ODE.globalSolution (kppField f c) hK p₀ s).1 -
          (ODE.globalSolution (kppField f c) hK p₀ s).2))
      (Real.exp (μ * t) *
        (d₀ * (ODE.globalSolution (kppField f c) hK p₀ t).1 -
          kppExt f (ODE.globalSolution (kppField f c) hK p₀ t).1)) t := by
  have hexp : HasDerivAt (fun s ↦ Real.exp (μ * s)) (Real.exp (μ * t) * μ) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul μ).exp
  have hw : HasDerivAt
      (fun s ↦ a * (ODE.globalSolution (kppField f c) hK p₀ s).1 -
        (ODE.globalSolution (kppField f c) hK p₀ s).2)
      (a * (-(ODE.globalSolution (kppField f c) hK p₀ t).2) -
        (kppExt f (ODE.globalSolution (kppField f c) hK p₀ t).1 -
          c * (ODE.globalSolution (kppField f c) hK p₀ t).2)) t :=
    ((hasDerivAt_fst_kppFlow hK p₀ t).const_mul a).fun_sub (hasDerivAt_snd_kppFlow hK p₀ t)
  convert hexp.mul hw using 1
  let u1 := (ODE.globalSolution (kppField f c) hK p₀ t).1
  let v1 := (ODE.globalSolution (kppField f c) hK p₀ t).2
  change Real.exp (μ * t) * (d₀ * u1 - kppExt f u1) =
    Real.exp (μ * t) * μ * (a * u1 - v1) +
      Real.exp (μ * t) * (a * (-v1) - (kppExt f u1 - c * v1))
  rw [← hadd, ← hmul]
  ring

private theorem dist_kppFlow_lt {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppField f c)) {t gap α₀ α : ℝ} (ht : t < 0)
    (hα : dist α α₀ < gap / Real.exp ((K : ℝ) * |t|)) {r : ℝ} (hr : r ∈ Icc t 0) :
    dist (ODE.globalSolution (kppField f c) hK (1 / 2, α) r)
      (ODE.globalSolution (kppField f c) hK (1 / 2, α₀) r) < gap := by
  have habs : |r| ≤ |t| := by
    rw [abs_of_nonpos hr.2, abs_of_neg ht]; linarith [hr.1]
  have h1 := ODE.dist_globalSolution_le (kppField f c) hK (1 / 2, α) (1 / 2, α₀) r
  have hinit : dist ((1 / 2 : ℝ), α) ((1 / 2 : ℝ), α₀) = dist α α₀ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  rw [hinit] at h1
  have hE : 0 < Real.exp ((K : ℝ) * |t|) := Real.exp_pos _
  have h2 : Real.exp ((K : ℝ) * |r|) ≤ Real.exp ((K : ℝ) * |t|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs K.coe_nonneg)
  exact h1.trans_lt ((mul_le_mul_of_nonneg_left h2 dist_nonneg).trans_lt ((lt_div_iff₀ hE).mp hα))

end Helpers

/-! ### Supercritical shooting proof -/

section SupercriticalShooting

private def kppShootA {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppField f c)) : Set ℝ :=
  {α | ∃ t < 0, (ODE.globalSolution (kppField f c) hK (1 / 2, α) t).2 < 0 ∧
    ∀ r ∈ Icc t 0, (ODE.globalSolution (kppField f c) hK (1 / 2, α) r).1 < 1}

private def kppShootB {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppField f c)) : Set ℝ :=
  {α | ∃ t < 0, 1 < (ODE.globalSolution (kppField f c) hK (1 / 2, α) t).1 ∧
    ∀ r ∈ Icc t 0, 0 < (ODE.globalSolution (kppField f c) hK (1 / 2, α) r).2}

private theorem disjoint_kppShootA_kppShootB {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppField f c)) :
    Disjoint (kppShootA hK) (kppShootB hK) := by
  rw [Set.disjoint_left]
  rintro α ⟨t₁, ht₁, hv₁, hu₁⟩ ⟨t₂, ht₂, hu₂, hv₂⟩
  rcases le_total t₁ t₂ with h12 | h21
  · linarith [hu₁ t₂ ⟨h12, ht₂.le⟩]
  · linarith [hv₂ t₁ ⟨h21, ht₁.le⟩]

private theorem isOpen_kppShootA {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppField f c)) : IsOpen (kppShootA hK) := by
  rw [Metric.isOpen_iff]
  rintro α₀ ⟨t, ht, hv_neg, hu_lt⟩
  obtain ⟨r₀, hr₀, hrmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, right_mem_Icc.mpr ht.le⟩
    (ODE.continuous_globalSolution_apply _ hK (1 / 2, α₀)).fst.continuousOn
  set M := (ODE.globalSolution (kppField f c) hK (1 / 2, α₀) r₀).1
  set gap := min (1 - M) (-(ODE.globalSolution (kppField f c) hK (1 / 2, α₀) t).2)
  have hgap : 0 < gap := lt_min (sub_pos.mpr (hu_lt r₀ hr₀)) (neg_pos.mpr hv_neg)
  refine ⟨gap / Real.exp ((K : ℝ) * |t|), div_pos hgap (Real.exp_pos _), fun α hα ↦ ?_⟩
  rw [Metric.mem_ball] at hα
  refine ⟨t, ht, ?_, fun r hr ↦ ?_⟩
  · have hd := dist_kppFlow_lt hK ht hα (left_mem_Icc.mpr ht.le)
    rw [Prod.dist_eq] at hd
    have hvd : dist (ODE.globalSolution (kppField f c) hK (1 / 2, α) t).2
        (ODE.globalSolution (kppField f c) hK (1 / 2, α₀) t).2 < gap :=
      (le_max_right _ _).trans_lt hd
    rw [Real.dist_eq, abs_lt] at hvd
    linarith [min_le_right (1 - M) (-(ODE.globalSolution (kppField f c) hK (1 / 2, α₀) t).2)]
  · have hd := dist_kppFlow_lt hK ht hα hr
    rw [Prod.dist_eq] at hd
    have hud : dist (ODE.globalSolution (kppField f c) hK (1 / 2, α) r).1
        (ODE.globalSolution (kppField f c) hK (1 / 2, α₀) r).1 < gap :=
      (le_max_left _ _).trans_lt hd
    rw [Real.dist_eq, abs_lt] at hud
    have hle1 : (ODE.globalSolution (kppField f c) hK (1 / 2, α₀) r).1 ≤ M := hrmax hr
    linarith [min_le_left (1 - M) (-(ODE.globalSolution (kppField f c) hK (1 / 2, α₀) t).2)]

private theorem isOpen_kppShootB {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppField f c)) : IsOpen (kppShootB hK) := by
  rw [Metric.isOpen_iff]
  rintro α₀ ⟨t, ht, hu_gt, hv_pos⟩
  obtain ⟨r₀, hr₀, hrmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, right_mem_Icc.mpr ht.le⟩
    (ODE.continuous_globalSolution_apply _ hK (1 / 2, α₀)).snd.continuousOn
  set m := (ODE.globalSolution (kppField f c) hK (1 / 2, α₀) r₀).2
  set gap := min ((ODE.globalSolution (kppField f c) hK (1 / 2, α₀) t).1 - 1) m
  have hgap : 0 < gap := lt_min (sub_pos.mpr hu_gt) (hv_pos r₀ hr₀)
  refine ⟨gap / Real.exp ((K : ℝ) * |t|), div_pos hgap (Real.exp_pos _), fun α hα ↦ ?_⟩
  rw [Metric.mem_ball] at hα
  refine ⟨t, ht, ?_, fun r hr ↦ ?_⟩
  · have hd := dist_kppFlow_lt hK ht hα (left_mem_Icc.mpr ht.le)
    rw [Prod.dist_eq] at hd
    have hud : dist (ODE.globalSolution (kppField f c) hK (1 / 2, α) t).1
        (ODE.globalSolution (kppField f c) hK (1 / 2, α₀) t).1 < gap :=
      (le_max_left _ _).trans_lt hd
    rw [Real.dist_eq, abs_lt] at hud
    linarith [min_le_left ((ODE.globalSolution (kppField f c) hK (1 / 2, α₀) t).1 - 1) m]
  · have hd := dist_kppFlow_lt hK ht hα hr
    rw [Prod.dist_eq] at hd
    have hvd : dist (ODE.globalSolution (kppField f c) hK (1 / 2, α) r).2
        (ODE.globalSolution (kppField f c) hK (1 / 2, α₀) r).2 < gap :=
      (le_max_right _ _).trans_lt hd
    rw [Real.dist_eq, abs_lt] at hvd
    have hle1 : m ≤ (ODE.globalSolution (kppField f c) hK (1 / 2, α₀) r).2 := hrmin hr
    linarith [min_le_right ((ODE.globalSolution (kppField f c) hK (1 / 2, α₀) t).1 - 1) m]

private theorem kppSupercriticalFlow_forward_behavior {f : ℝ → ℝ} (hf : IsFisherKPP f)
    {c a μ : ℝ} (hc_pos : 0 < c) (ha_pos : 0 < a) (hadd : a + μ = c)
    (hmul : a * μ = kppDerivZero f) {K : ℝ≥0} (hK : LipschitzWith K (kppField f c))
    {α : ℝ} (hα : α ∈ Ioc 0 (a / 2)) :
    (∀ t ≥ 0,
        0 < (ODE.globalSolution (kppField f c) hK (1 / 2, α) t).1 ∧
        (ODE.globalSolution (kppField f c) hK (1 / 2, α) t).1 ≤ 1 / 2 ∧
        0 < (ODE.globalSolution (kppField f c) hK (1 / 2, α) t).2 ∧
        (ODE.globalSolution (kppField f c) hK (1 / 2, α) t).2 ≤
          a * (ODE.globalSolution (kppField f c) hK (1 / 2, α) t).1) ∧
    Tendsto (fun t ↦ (ODE.globalSolution (kppField f c) hK (1 / 2, α) t).1) atTop (𝓝 0) := by
  let u := fun s ↦ (ODE.globalSolution (kppField f c) hK (1 / 2, α) s).1
  let v := fun s ↦ (ODE.globalSolution (kppField f c) hK (1 / 2, α) s).2
  have hu0 : u 0 = 1 / 2 := by simp [u]
  have hv0 : v 0 = α := by simp [v]
  have hu_cont : Continuous u := (ODE.continuous_globalSolution_apply _ hK _).fst
  have hv_pos : ∀ t ≥ 0, 0 < v t := fun t ht ↦ by
    have hmono := monotone_exp_mul_snd_kppFlow hf hK (1 / 2, α) ht
    simp only [mul_zero, Real.exp_zero, one_mul, ODE.globalSolution_zero] at hmono
    have hexp : 0 < Real.exp (c * t) := Real.exp_pos _
    change Real.exp (c * t) * v t ≥ α at hmono
    nlinarith [hα.1]
  have hg_mono : ∀ {T : ℝ}, 0 ≤ T → (∀ t ∈ Icc 0 T, 0 ≤ u t) →
      ∀ t ∈ Icc 0 T, v t ≤ a * u t := by
    intro T hT hu_nn t ht
    have hderiv := hasDerivAt_exp_mul_sub_kppFlow hadd hmul hK (1 / 2, α)
    have hmono : MonotoneOn (fun s ↦ Real.exp (μ * s) * (a * u s - v s)) (Icc 0 T) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
        (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
          rw [(hderiv s).deriv]
          have hlin := hf.kppExt_le_mul_derivZero (hu_nn s (interior_subset hs))
          exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hlin)
    have h0t := hmono (left_mem_Icc.mpr hT) ht ht.1
    simp only [mul_zero, Real.exp_zero, one_mul, hu0, hv0] at h0t
    have hg0 : 0 ≤ a * (1 / 2) - α := by linarith [hα.2]
    have hexp : 0 < Real.exp (μ * t) := Real.exp_pos _
    nlinarith
  have hu_pos : ∀ t ≥ 0, 0 < u t := by
    intro T hT
    by_contra hnot
    push Not at hnot
    obtain ⟨t₀, ht₀, hu_zero, hu_nn⟩ := exists_first_zero_of_continuousOn
      hu_cont.continuousOn (by rw [hu0]; norm_num) ⟨T, right_mem_Icc.mpr hT, hnot⟩
    have hv_le := hg_mono ht₀.1.le hu_nn t₀ (right_mem_Icc.mpr ht₀.1.le)
    rw [hu_zero, mul_zero] at hv_le
    linarith [hv_pos t₀ ht₀.1.le]
  have hu_anti : AntitoneOn u (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hu_cont.continuousOn
      (fun t _ ↦ (hasDerivAt_fst_kppFlow hK _ t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [(hasDerivAt_fst_kppFlow hK _ t).deriv]
        exact neg_nonpos.mpr (hv_pos t (interior_subset ht)).le
  have hwedge : ∀ t ≥ 0, 0 < u t ∧ u t ≤ 1 / 2 ∧ 0 < v t ∧ v t ≤ a * u t := fun t ht ↦
    ⟨hu_pos t ht, (hu_anti self_mem_Ici ht ht).trans_eq hu0, hv_pos t ht,
      hg_mono ht (fun s hs ↦ (hu_pos s hs.1).le) t (right_mem_Icc.mpr ht)⟩
  refine ⟨hwedge, ?_⟩
  have hbdd : BddBelow (u '' Ici 0) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact (hu_pos t ht).le⟩
  set L := sInf (u '' Ici 0)
  have htendL : Tendsto u atTop (𝓝 L) := by
    have ht := tendsto_atTop_ciInf (f := fun t : Ici (0 : ℝ) ↦ u t)
      (fun s t hst ↦ hu_anti s.2 t.2 hst)
      ⟨0, by rintro _ ⟨t, rfl⟩; exact (hu_pos t.1 t.2).le⟩
    have hrange : range (fun t : Ici (0 : ℝ) ↦ u t) = u '' Ici 0 := by ext y; simp [mem_image]
    rw [iInf, hrange, Metric.tendsto_atTop] at ht
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨⟨N, hN⟩, hN'⟩ := ht ε hε
    exact ⟨N, fun t ht' ↦ hN' ⟨t, hN.trans ht'⟩ ht'⟩
  have hL_nn : 0 ≤ L := le_csInf ⟨u 0, ⟨0, self_mem_Ici, rfl⟩⟩
    (by rintro _ ⟨t, ht, rfl⟩; exact (hu_pos t ht).le)
  have hL_le : L ≤ 1 / 2 := hu0 ▸ csInf_le hbdd ⟨0, self_mem_Ici, rfl⟩
  have hL_zero : L = 0 := by
    by_contra hne
    obtain ⟨m, hm_pos, hm⟩ := exists_pos_lower_bound_kppExt hf
      (lt_of_le_of_ne hL_nn (Ne.symm hne)) hL_le (by norm_num)
    set T := (a / 2 + c / 2 + 1) / m
    have hT_pos : 0 < T := by positivity
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun r ↦ v r - c * u r)
      (fun r ↦ kppExt f (u r)) hT_pos
      (fun s _ ↦ (hasDerivAt_snd_sub_mul_fst_kppFlow hK _ s).continuousAt.continuousWithinAt)
      (fun s _ ↦ hasDerivAt_snd_sub_mul_fst_kppFlow hK _ s)
    have hge : m ≤ kppExt f (u ξ) := hm (u ξ)
      ⟨csInf_le hbdd ⟨ξ, hξ.1.le, rfl⟩, (hwedge ξ hξ.1.le).2.1⟩
    rw [hξeq, le_div_iff₀ (by linarith : (0 : ℝ) < T - 0), hv0, hu0] at hge
    have hmT : m * (T - 0) = a / 2 + c / 2 + 1 := by
      dsimp only [T]; field_simp [hm_pos.ne']; ring
    have hTw := hwedge T hT_pos.le
    nlinarith [hα.1]
  rwa [hL_zero] at htendL

private theorem kppSupercriticalShootA_inter_nonempty {f : ℝ → ℝ} (hf : IsFisherKPP f)
    {c a : ℝ} (hc_pos : 0 < c) (ha_pos : 0 < a) {K : ℝ≥0}
    (hK : LipschitzWith K (kppField f c)) :
    (Ioc 0 (a / 2) ∩ kppShootA hK).Nonempty := by
  obtain ⟨m, hm_pos, hm⟩ := exists_pos_lower_bound_kppExt hf
    (a := 1 / 2) (b := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
  set α := min (a / 2) (min (Real.exp (-c) / 4) (Real.exp (-c) * m / 2))
  have hα_pos : 0 < α := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hα_exp : α * Real.exp c ≤ 1 / 4 := by
    have h1 : α ≤ Real.exp (-c) / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos c).le
    rwa [div_mul_eq_mul_div, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  have hα_m : α < Real.exp (-c) * m := by
    have h1 : α ≤ Real.exp (-c) * m / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : 0 < Real.exp (-c) * m := by positivity
    linarith
  let u := fun s ↦ (ODE.globalSolution (kppField f c) hK (1 / 2, α) s).1
  let v := fun s ↦ (ODE.globalSolution (kppField f c) hK (1 / 2, α) s).2
  have hu0 : u 0 = 1 / 2 := by simp [u]
  have hv0 : v 0 = α := by simp [v]
  have hv_ub : ∀ s ∈ Icc (-1 : ℝ) 0, v s ≤ α * Real.exp c := fun s hs ↦ by
    have hmono := monotone_exp_mul_snd_kppFlow hf hK (1 / 2, α) hs.2
    simp only [mul_zero, Real.exp_zero, one_mul, ODE.globalSolution_zero] at hmono
    change Real.exp (c * s) * v s ≤ α at hmono
    have h1 : v s ≤ α * Real.exp (-(c * s)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      linarith
    have h2 : Real.exp (-(c * s)) ≤ Real.exp c :=
      Real.exp_le_exp.mpr (by nlinarith [hs.1, hc_pos])
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hα_pos.le)
  have hu_ub : ∀ r ∈ Icc (-1 : ℝ) 0, u r ≤ 3 / 4 := fun r hr ↦ by
    rcases eq_or_lt_of_le hr.2 with rfl | hlt
    · rw [hu0]; norm_num
    · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope u (fun s ↦ -v s) hlt
        (fun s _ ↦ (hasDerivAt_fst_kppFlow hK _ s).continuousAt.continuousWithinAt)
        (fun s _ ↦ hasDerivAt_fst_kppFlow hK _ s)
      have hslope : -(α * Real.exp c) ≤ (u 0 - u r) / (0 - r) := by
        rw [← hξeq]; linarith [hv_ub ξ ⟨hr.1.trans hξ.1.le, hξ.2.le⟩]
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 0 - r), hu0] at hslope
      have hprod : α * Real.exp c * (-r) ≤ α * Real.exp c := by
        have hpos : 0 < α * Real.exp c := mul_pos hα_pos (Real.exp_pos c)
        nlinarith [hr.1]
      linarith
  have hex_neg : ∃ t ∈ Icc (-1 : ℝ) 0, v t < 0 := by
    by_contra hnot
    push Not at hnot
    have hanti : AntitoneOn u (Icc (-1) 0) :=
      antitoneOn_of_deriv_nonpos (convex_Icc (-1) 0)
        (ODE.continuous_globalSolution_apply _ hK _).fst.continuousOn
        (fun s _ ↦ (hasDerivAt_fst_kppFlow hK _ s).differentiableAt.differentiableWithinAt)
        fun s hs ↦ by
          rw [(hasDerivAt_fst_kppFlow hK _ s).deriv]
          exact neg_nonpos.mpr (hnot s (interior_subset hs))
    have hderiv_w : ∀ s, HasDerivAt (fun r ↦ Real.exp (c * r) * v r)
        (Real.exp (c * s) * kppExt f (u s)) s := fun s ↦ by
      have hexp : HasDerivAt (fun r ↦ Real.exp (c * r)) (Real.exp (c * s) * c) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul c).exp
      convert hexp.mul (hasDerivAt_snd_kppFlow hK _ s) using 1
      ring
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun r ↦ Real.exp (c * r) * v r)
      (fun s ↦ Real.exp (c * s) * kppExt f (u s)) (by norm_num : (-1 : ℝ) < 0)
      (fun s _ ↦ (hderiv_w s).continuousAt.continuousWithinAt)
      (fun s _ ↦ hderiv_w s)
    have hξmem : ξ ∈ Icc (-1 : ℝ) 0 := Ioo_subset_Icc_self hξ
    have hfξ : m ≤ kppExt f (u ξ) := hm (u ξ)
      ⟨hu0 ▸ hanti hξmem (right_mem_Icc.mpr (by norm_num)) hξmem.2, hu_ub ξ hξmem⟩
    have hexpξ : Real.exp (-c) ≤ Real.exp (c * ξ) :=
      Real.exp_le_exp.mpr (by nlinarith [hξmem.1, hc_pos])
    have hprod : Real.exp (-c) * m ≤ Real.exp (c * ξ) * kppExt f (u ξ) :=
      mul_le_mul hexpξ hfξ hm_pos.le (Real.exp_pos _).le
    rw [hξeq] at hprod
    simp only [mul_zero, Real.exp_zero, one_mul, hv0, mul_neg_one, sub_neg_eq_add,
      zero_add, div_one] at hprod
    have hv_nn : 0 ≤ Real.exp (-c) * v (-1) :=
      mul_nonneg (Real.exp_pos _).le (hnot (-1) (left_mem_Icc.mpr (by norm_num)))
    linarith
  obtain ⟨t, ht, hvt⟩ := hex_neg
  have ht_neg : t < 0 := lt_of_le_of_ne ht.2 fun h0 ↦ by rw [h0, hv0] at hvt; linarith
  exact ⟨α, ⟨hα_pos, min_le_left _ _⟩, t, ht_neg, hvt,
    fun r hr ↦ (hu_ub r ⟨ht.1.trans hr.1, hr.2⟩).trans_lt (by norm_num)⟩

private theorem kppSupercriticalShootB_inter_nonempty {f : ℝ → ℝ} (hf : IsFisherKPP f)
    {c a μ : ℝ} (ha_pos : 0 < a) (hadd : a + μ = c) (hmul : a * μ = kppDerivZero f)
    {K : ℝ≥0} (hK : LipschitzWith K (kppField f c)) :
    (Ioc 0 (a / 2) ∩ kppShootB hK).Nonempty := by
  let u := fun s ↦ (ODE.globalSolution (kppField f c) hK (1 / 2, a / 2) s).1
  let v := fun s ↦ (ODE.globalSolution (kppField f c) hK (1 / 2, a / 2) s).2
  have hu0 : u 0 = 1 / 2 := by simp [u]
  have hv0 : v 0 = a / 2 := by simp [v]
  have hu_cont : Continuous u := (ODE.continuous_globalSolution_apply _ hK _).fst
  have hderiv_g := hasDerivAt_exp_mul_sub_kppFlow hadd hmul hK (1 / 2, a / 2)
  have hu_ge_half : ∀ r ≤ 0, 1 / 2 ≤ u r := by
    by_contra hnot
    push Not at hnot
    obtain ⟨T, hT_le, huT⟩ := hnot
    have hT_lt : T < 0 := lt_of_le_of_ne hT_le fun h0 ↦ by rw [h0, hu0] at huT; linarith
    have hslope : Tendsto (fun t ↦ (u t - u 0) / (t - 0)) (𝓝[<] 0) (𝓝 (-(a / 2))) := by
      have h := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_fst_kppFlow hK (1 / 2, a / 2) 0)
      rw [show (ODE.globalSolution (kppField f c) hK (1 / 2, a / 2) 0).2 = a / 2 from hv0] at h
      exact (h.mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Iio 0) fun x hx ↦ ne_of_lt hx)).congr
        fun x ↦ slope_def_field _ _ _
    obtain ⟨ε, hε, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope (a / 2) (by positivity)
    set δ := max (T / 2) (-(ε / 2))
    have hT_lt_δ : T < δ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hδ_lt_zero : δ < 0 := max_lt (by linarith) (by linarith)
    have hq_neg : ∀ t : ℝ, t < 0 → dist t 0 < ε → (u t - u 0) / (t - 0) < 0 :=
      fun t ht_lt hdist ↦ by
        have h1 := hball ht_lt hdist
        rw [Real.dist_eq, abs_lt] at h1
        linarith
    have hu_delta_ge : ∀ t ∈ Icc δ 0, 1 / 2 ≤ u t := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
      · exact hu0.ge
      · have hdist : dist t 0 < ε := by
          rw [Real.dist_eq, sub_zero, abs_of_neg ht_lt]
          linarith [le_max_right (T / 2) (-(ε / 2)), ht.1]
        have hq := hq_neg t ht_lt hdist
        have := ((div_neg_iff.mp hq).resolve_right fun h ↦ by linarith).1
        linarith
    have huδ_gt : 1 / 2 < u δ := by
      have hdist : dist δ 0 < ε := by
        rw [Real.dist_eq, sub_zero, abs_of_neg hδ_lt_zero]
        linarith [le_max_right (T / 2) (-(ε / 2))]
      have hq := hq_neg δ hδ_lt_zero hdist
      have := ((div_neg_iff.mp hq).resolve_right fun h ↦ by linarith).1
      linarith
    let h : ℝ → ℝ := fun s ↦ u (-s) - 1 / 2
    have hh_cont : ContinuousOn h (Icc (-δ) (-T)) :=
      (hu_cont.comp continuous_neg).sub continuous_const |>.continuousOn
    obtain ⟨s₁, hs₁, hhs₁, hh_nn⟩ := exists_first_zero_of_continuousOn hh_cont
      (by dsimp only [h]; rw [neg_neg]; linarith)
      ⟨-T, right_mem_Icc.mpr (by linarith), by dsimp only [h]; rw [neg_neg]; linarith⟩
    set t₁ := -s₁
    have ht₁_neg : t₁ < 0 := by linarith [hs₁.1]
    have hut₁ : u t₁ = 1 / 2 := by dsimp only [h, t₁] at hhs₁; linarith
    have hu_seg_nn : ∀ r ∈ Icc t₁ 0, 0 ≤ u r := fun r hr ↦ by
      have hhalf : 1 / 2 ≤ u r := by
        rcases le_total r δ with hle | hge
        · have hmem : -r ∈ Icc (-δ) s₁ := ⟨by linarith, by dsimp only [t₁] at hr; linarith [hr.1]⟩
          have := hh_nn (-r) hmem
          dsimp only [h] at this
          rw [neg_neg] at this
          linarith
        · exact hu_delta_ge r ⟨hge, hr.2⟩
      linarith
    have hmono : MonotoneOn (fun s ↦ Real.exp (μ * s) * (a * u s - v s)) (Icc t₁ 0) :=
      monotoneOn_of_deriv_nonneg (convex_Icc t₁ 0)
        (fun s _ ↦ (hderiv_g s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hderiv_g s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
          rw [(hderiv_g s).deriv]
          exact mul_nonneg (Real.exp_pos _).le
            (sub_nonneg.mpr (hf.kppExt_le_mul_derivZero (hu_seg_nn s (interior_subset hs))))
    have hv_seg : ∀ r ∈ Icc t₁ 0, a / 2 ≤ v r := fun r hr ↦ by
      have h1 := hmono hr (right_mem_Icc.mpr ht₁_neg.le) hr.2
      simp only [mul_zero, Real.exp_zero, one_mul, hu0, hv0] at h1
      have h2 : a * (1 / 2) - a / 2 = 0 := by ring
      rw [h2] at h1
      have hle : a * u r - v r ≤ 0 := by nlinarith [Real.exp_pos (μ * r)]
      nlinarith [hu_seg_nn r hr, show (1 / 2 : ℝ) ≤ u r by
        rcases le_total r δ with hle' | hge'
        · have := hh_nn (-r) ⟨by linarith, by dsimp only [t₁] at hr; linarith [hr.1]⟩
          dsimp only [h] at this; rw [neg_neg] at this; linarith
        · exact hu_delta_ge r ⟨hge', hr.2⟩]
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope u (fun s ↦ -v s) ht₁_neg
      hu_cont.continuousOn (fun s _ ↦ hasDerivAt_fst_kppFlow hK _ s)
    have hvξ := hv_seg ξ (Ioo_subset_Icc_self hξ)
    rw [hu0, hut₁, sub_self, zero_div] at hξeq
    linarith
  have hmono_g : MonotoneOn (fun s ↦ Real.exp (μ * s) * (a * u s - v s)) (Iic 0) :=
    monotoneOn_of_deriv_nonneg (convex_Iic 0)
      (fun s _ ↦ (hderiv_g s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hderiv_g s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
        rw [(hderiv_g s).deriv]
        have hu_nn : 0 ≤ u s := by linarith [hu_ge_half s (interior_subset hs)]
        exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hf.kppExt_le_mul_derivZero hu_nn))
  have hv_lb : ∀ r ≤ 0, a / 2 ≤ v r := fun r hr ↦ by
    have h1 := hmono_g hr self_mem_Iic hr
    simp only [mul_zero, Real.exp_zero, one_mul, hu0, hv0] at h1
    have h2 : a * (1 / 2) - a / 2 = 0 := by ring
    rw [h2] at h1
    have hle : a * u r - v r ≤ 0 := by nlinarith [Real.exp_pos (μ * r)]
    nlinarith [hu_ge_half r hr]
  set t₀ := -(4 / a)
  have ht₀_neg : t₀ < 0 := neg_neg_of_pos (by positivity)
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope u (fun s ↦ -v s) ht₀_neg
    hu_cont.continuousOn (fun s _ ↦ hasDerivAt_fst_kppFlow hK _ s)
  have hslope : (u 0 - u t₀) / (0 - t₀) ≤ -(a / 2) := by
    rw [← hξeq]; linarith [hv_lb ξ hξ.2.le]
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 0 - t₀), hu0] at hslope
  have hprod : -(a / 2) * (0 - t₀) = -2 := by dsimp only [t₀]; field_simp [ha_pos.ne']; ring
  rw [hprod] at hslope
  refine ⟨a / 2, ⟨by positivity, le_rfl⟩, t₀, ht₀_neg, by linarith, fun r hr ↦ ?_⟩
  exact (by positivity : (0 : ℝ) < a / 2).trans_le (hv_lb r hr.2)

private theorem kppFlow_backward_invariance {f : ℝ → ℝ} (hf : IsFisherKPP f) {c : ℝ}
    {K : ℝ≥0} (hK : LipschitzWith K (kppField f c)) {α : ℝ} (hα_pos : 0 < α)
    (hαA : α ∉ kppShootA hK) (hαB : α ∉ kppShootB hK) :
    ∀ t ≤ 0,
      0 < (ODE.globalSolution (kppField f c) hK (1 / 2, α) t).2 ∧
      (ODE.globalSolution (kppField f c) hK (1 / 2, α) t).1 < 1 := by
  let u := fun s ↦ (ODE.globalSolution (kppField f c) hK (1 / 2, α) s).1
  let v := fun s ↦ (ODE.globalSolution (kppField f c) hK (1 / 2, α) s).2
  have hu0 : u 0 = 1 / 2 := by simp [u]
  have hv0 : v 0 = α := by simp [v]
  have hu_cont : Continuous u := (ODE.continuous_globalSolution_apply _ hK _).fst
  have hv_cont : Continuous v := (ODE.continuous_globalSolution_apply _ hK _).snd
  by_contra hnot
  push Not at hnot
  let S : Set ℝ := {t | t ≤ 0 ∧ (v t ≤ 0 ∨ 1 ≤ u t)}
  have hSne : S.Nonempty := by
    obtain ⟨t, ht, hbad⟩ := hnot
    refine ⟨t, ht, ?_⟩
    by_cases hv : v t ≤ 0
    · exact Or.inl hv
    · push Not at hv; exact Or.inr (hbad hv)
  have hSbdd : BddAbove S := ⟨0, fun t ht ↦ ht.1⟩
  have hSclosed : IsClosed S :=
    isClosed_Iic.inter
      ((isClosed_le hv_cont continuous_const).union (isClosed_le continuous_const hu_cont))
  set t₀ := sSup S
  have ht₀_mem : t₀ ∈ S := hSclosed.csSup_mem hSne hSbdd
  have ht₀_neg : t₀ < 0 := lt_of_le_of_ne ht₀_mem.1 fun h0 ↦ by
    rcases ht₀_mem.2 with hv | hu
    · rw [h0, hv0] at hv; linarith
    · rw [h0, hu0] at hu; norm_num at hu
  have hgood : ∀ r ∈ Ioc t₀ 0, 0 < v r ∧ u r < 1 := fun r hr ↦ by
    have hr_not : r ∉ S := fun hmem ↦ not_le_of_gt hr.1 (le_csSup hSbdd hmem)
    simp only [S, mem_ofPred_eq, not_and, not_or, not_le] at hr_not
    exact hr_not hr.2
  have hv₀_nn : 0 ≤ v t₀ := ge_of_tendsto
    (hv_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [Ioc_mem_nhdsGT ht₀_neg] with r hr; exact (hgood r hr).1.le)
  have hu₀_le : u t₀ ≤ 1 := le_of_tendsto
    (hu_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [Ioc_mem_nhdsGT ht₀_neg] with r hr; exact (hgood r hr).2.le)
  have hu_anti_seg : AntitoneOn u (Icc t₀ 0) :=
    antitoneOn_of_deriv_nonpos (convex_Icc t₀ 0) hu_cont.continuousOn
      (fun s _ ↦ (hasDerivAt_fst_kppFlow hK _ s).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        rw [interior_Icc] at hs
        rw [(hasDerivAt_fst_kppFlow hK _ s).deriv]
        exact neg_nonpos.mpr (hgood s ⟨hs.1, hs.2.le⟩).1.le
  have hu₀_ge : 1 / 2 ≤ u t₀ :=
    hu0 ▸ hu_anti_seg (left_mem_Icc.mpr ht₀_neg.le) (right_mem_Icc.mpr ht₀_neg.le) ht₀_neg.le
  by_cases hv_zero : v t₀ = 0
  · by_cases hu_one : u t₀ = 1
    · have hconst : ∀ s : ℝ,
          HasDerivAt (fun _ : ℝ ↦ ((1 : ℝ), (0 : ℝ))) (kppField f c (1, 0)) s := fun s ↦ by
        rw [show kppField f c (1, 0) = (0, 0) by simp [kppField, hf.map_one]]
        exact hasDerivAt_const s ((1 : ℝ), (0 : ℝ))
      have hsol_const := ODE.eq_globalSolution (kppField f c) hK hconst
      have hflow := ODE.globalSolution_add (kppField f c) hK (1 / 2, α) t₀ (-t₀)
      rw [add_neg_cancel, ODE.globalSolution_zero,
        show ODE.globalSolution (kppField f c) hK (1 / 2, α) t₀ = (1, 0) from
          Prod.ext hu_one hv_zero, ← hsol_const] at hflow
      have := congrArg Prod.fst hflow
      norm_num at this
    · have hu₀_lt : u t₀ < 1 := lt_of_le_of_ne hu₀_le hu_one
      have hv'_pos : 0 < kppExt f (u t₀) - c * v t₀ := by
        rw [hv_zero, mul_zero, sub_zero, kppExt_of_mem_Icc ⟨by linarith, hu₀_lt.le⟩]
        exact hf.pos_of_mem_Ioo ⟨by linarith, hu₀_lt⟩
      have hslope_v : Tendsto (fun t ↦ (v t - v t₀) / (t - t₀)) (𝓝[<] t₀)
          (𝓝 (kppExt f (u t₀) - c * v t₀)) := by
        have h := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_snd_kppFlow hK (1 / 2, α) t₀)
        exact (h.mono_left (nhdsWithin_mono t₀ fun x hx ↦ ne_of_lt hx)).congr fun x ↦
          slope_def_field _ _ _
      have hev_v : ∀ᶠ t in 𝓝[<] t₀, v t < 0 := by
        filter_upwards [hslope_v.eventually (Ioi_mem_nhds hv'_pos), self_mem_nhdsWithin]
          with t ht hlt
        rw [hv_zero, sub_zero] at ht
        exact ((div_pos_iff.mp ht).resolve_left fun h ↦ not_lt_of_gt (sub_neg.mpr hlt) h.2).1
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
        (hu_cont.continuousAt.eventually (Iio_mem_nhds hu₀_lt))
      obtain ⟨t, ⟨hv_t, ht_gt⟩, ht_lt⟩ :=
        ((hev_v.and (Ioo_mem_nhdsLT (a := t₀ - δ) (by linarith))).and self_mem_nhdsWithin).exists
      refine hαA ⟨t, ht_lt.trans ht₀_neg, hv_t, fun r hr ↦ ?_⟩
      rcases le_or_gt r t₀ with hle | hgt
      · exact hball (by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
          linarith [hr.1, ht_gt.1])
      · exact (hgood r ⟨hgt, hr.2⟩).2
  · have hv₀_pos : 0 < v t₀ := lt_of_le_of_ne hv₀_nn (Ne.symm hv_zero)
    have hu_one : u t₀ = 1 :=
      le_antisymm hu₀_le (ht₀_mem.2.resolve_left (not_le_of_gt hv₀_pos))
    have hslope_u : Tendsto (fun t ↦ (u t - u t₀) / (t - t₀)) (𝓝[<] t₀) (𝓝 (-v t₀)) := by
      have h := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_fst_kppFlow hK (1 / 2, α) t₀)
      exact (h.mono_left (nhdsWithin_mono t₀ fun x hx ↦ ne_of_lt hx)).congr fun x ↦
        slope_def_field _ _ _
    have hev_u : ∀ᶠ t in 𝓝[<] t₀, 1 < u t := by
      filter_upwards [hslope_u.eventually (Iio_mem_nhds (neg_neg_of_pos hv₀_pos)),
        self_mem_nhdsWithin] with t ht hlt
      rw [hu_one] at ht
      have := ((div_neg_iff.mp ht).resolve_right fun h ↦ not_lt_of_gt (sub_neg.mpr hlt) h.2).1
      linarith
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (hv_cont.continuousAt.eventually (Ioi_mem_nhds hv₀_pos))
    obtain ⟨t, ⟨hu_t, ht_gt⟩, ht_lt⟩ :=
      ((hev_u.and (Ioo_mem_nhdsLT (a := t₀ - δ) (by linarith))).and self_mem_nhdsWithin).exists
    refine hαB ⟨t, ht_lt.trans ht₀_neg, hu_t, fun r hr ↦ ?_⟩
    rcases le_or_gt r t₀ with hle | hgt
    · exact hball (by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
        linarith [hr.1, ht_gt.1])
    · exact (hgood r ⟨hgt, hr.2⟩).1

end SupercriticalShooting

/-! ### Existence and canonical supercritical front -/

section SupercriticalExistence

/-- Existence of a Fisher--KPP traveling front `φ` of speed `c` normalized by `φ 0 = 1 / 2` for
every speed `c ≥ kppMinimalSpeed f`. -/
theorem exists_isTravelingFront_of_minimalSpeed_le {f : ℝ → ℝ} (hf : IsFisherKPP f)
    {c : ℝ} (hc : kppMinimalSpeed f ≤ c) :
    ∃ φ : ℝ → ℝ, IsTravelingFront f c φ ∧ φ 0 = 1 / 2 := by
  set d₀ := kppDerivZero f
  have hd₀_pos : 0 < d₀ := hf.derivWithin_pos
  have hc_pos : 0 < c := hf.minimalSpeed_pos.trans_le hc
  have hdisc_nn : 0 ≤ c ^ 2 - 4 * d₀ := by
    have hsq : kppMinimalSpeed f ^ 2 ≤ c ^ 2 := by nlinarith [hf.minimalSpeed_pos]
    rw [kppMinimalSpeed_sq hd₀_pos.le] at hsq
    linarith
  set Δ := Real.sqrt (c ^ 2 - 4 * d₀)
  have hΔ_sq : Δ ^ 2 = c ^ 2 - 4 * d₀ := Real.sq_sqrt hdisc_nn
  have hΔ_nn : 0 ≤ Δ := Real.sqrt_nonneg _
  set a := (c - Δ) / 2
  set μ := (c + Δ) / 2
  have hadd : a + μ = c := by dsimp only [a, μ]; ring
  have hmul : a * μ = d₀ := by
    calc a * μ = (c ^ 2 - Δ ^ 2) / 4 := by dsimp only [a, μ]; ring
      _ = (c ^ 2 - (c ^ 2 - 4 * d₀)) / 4 := by rw [hΔ_sq]
      _ = d₀ := by ring
  have hμ_pos : 0 < μ := by dsimp only [μ]; linarith
  have ha_pos : 0 < a := by nlinarith
  obtain ⟨K, hK⟩ := lipschitzWith_kppField hf c
  have hex_star : ∃ α ∈ Ioc 0 (a / 2), α ∉ kppShootA hK ∧ α ∉ kppShootB hK := by
    by_contra hnot
    push Not at hnot
    have hcov : Ioc 0 (a / 2) ⊆ kppShootA hK ∪ kppShootB hK := fun α hα ↦ by
      by_cases hA : α ∈ kppShootA hK
      · exact Or.inl hA
      · exact Or.inr (hnot α hα hA)
    obtain ⟨α, -, hαA, hαB⟩ := isPreconnected_Ioc (a := (0 : ℝ)) (b := a / 2) _ _
      (isOpen_kppShootA hK) (isOpen_kppShootB hK) hcov
      (kppSupercriticalShootA_inter_nonempty hf hc_pos ha_pos hK)
      (kppSupercriticalShootB_inter_nonempty hf ha_pos hadd hmul hK)
    exact Set.disjoint_left.mp (disjoint_kppShootA_kppShootB hK) hαA hαB
  obtain ⟨α, hα, hαA, hαB⟩ := hex_star
  let u := fun s ↦ (ODE.globalSolution (kppField f c) hK (1 / 2, α) s).1
  let v := fun s ↦ (ODE.globalSolution (kppField f c) hK (1 / 2, α) s).2
  have hu0 : u 0 = 1 / 2 := by simp [u]
  have hv0 : v 0 = α := by simp [v]
  obtain ⟨hfwd, htend_top⟩ :=
    kppSupercriticalFlow_forward_behavior hf hc_pos ha_pos hadd hmul hK hα
  have hbwd := kppFlow_backward_invariance hf hK hα.1 hαA hαB
  have hv_all : ∀ t : ℝ, 0 < v t := fun t ↦
    if ht : 0 ≤ t then (hfwd t ht).2.2.1 else (hbwd t (le_of_not_ge ht)).1
  have hu_strictAnti : StrictAnti u := strictAnti_of_deriv_neg fun t ↦ by
    rw [(hasDerivAt_fst_kppFlow hK _ t).deriv]; exact neg_neg_of_pos (hv_all t)
  have hu_Ioo : ∀ t : ℝ, u t ∈ Ioo 0 1 := fun t ↦ by
    rcases le_total 0 t with ht | ht
    · exact ⟨(hfwd t ht).1, (hfwd t ht).2.1.trans_lt (by norm_num)⟩
    · exact ⟨by linarith [hu0 ▸ hu_strictAnti.antitone ht], (hbwd t ht).2⟩
  have htend_bot : Tendsto u atBot (𝓝 1) := by
    have hbdd_top : BddAbove (u '' Iic 0) := ⟨1, by rintro _ ⟨t, -, rfl⟩; exact (hu_Ioo t).2.le⟩
    set L := sSup (u '' Iic 0)
    have htendL : Tendsto u atBot (𝓝 L) := by
      have ht := tendsto_atTop_ciSup (f := fun t : Ici (0 : ℝ) ↦ u (-t))
        (fun s t hst ↦ hu_strictAnti.antitone (neg_le_neg hst))
        ⟨1, by rintro _ ⟨t, rfl⟩; exact (hu_Ioo (-t)).2.le⟩
      have hrange : range (fun t : Ici (0 : ℝ) ↦ u (-t)) = u '' Iic 0 := by
        ext y
        simp only [mem_range, mem_image, mem_Iic, Subtype.exists, mem_Ici]
        exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨-t, neg_nonpos.mpr ht, h⟩,
          fun ⟨t, ht, h⟩ ↦ ⟨-t, neg_nonneg.mpr ht, by simpa using h⟩⟩
      rw [iSup, hrange] at ht
      have ht' : Tendsto (fun t : ℝ ↦ u (-t)) atTop (𝓝 L) := by
        rw [Metric.tendsto_atTop] at ht ⊢
        intro ε hε
        obtain ⟨⟨N, hN⟩, hN'⟩ := ht ε hε
        exact ⟨N, fun t ht' ↦ hN' ⟨t, hN.trans ht'⟩ ht'⟩
      simpa [Function.comp_def] using ht'.comp tendsto_neg_atBot_atTop
    have hL_ge : 1 / 2 ≤ L := hu0 ▸ le_csSup hbdd_top ⟨0, self_mem_Iic, rfl⟩
    have hL_le : L ≤ 1 := csSup_le ⟨u 0, ⟨0, self_mem_Iic, rfl⟩⟩
      (by rintro _ ⟨t, -, rfl⟩; exact (hu_Ioo t).2.le)
    have hL_one : L = 1 := by
      by_contra hne
      obtain ⟨m, hm_pos, hm⟩ := exists_pos_lower_bound_kppExt hf
        (by norm_num) hL_ge (lt_of_le_of_ne hL_le hne)
      set T := -((c + α + 1) / m)
      have hT_neg : T < 0 := neg_neg_of_pos (div_pos (by linarith [hα.1]) hm_pos)
      obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun r ↦ v r - c * u r)
        (fun s ↦ kppExt f (u s)) hT_neg
        (fun s _ ↦ (hasDerivAt_snd_sub_mul_fst_kppFlow hK _ s).continuousAt.continuousWithinAt)
        (fun s _ ↦ hasDerivAt_snd_sub_mul_fst_kppFlow hK _ s)
      have hfξ : m ≤ kppExt f (u ξ) := hm (u ξ)
        ⟨hu0 ▸ hu_strictAnti.antitone hξ.2.le, le_csSup hbdd_top ⟨ξ, hξ.2.le, rfl⟩⟩
      rw [hξeq, le_div_iff₀ (by linarith : (0 : ℝ) < 0 - T), hv0, hu0] at hfξ
      have hmT : m * (0 - T) = c + α + 1 := by dsimp only [T]; field_simp [hm_pos.ne']; ring
      nlinarith [(hu_Ioo T).2, hv_all T]
    rwa [hL_one] at htendL
  exact ⟨u, (isTravelingFront_iff f c u).mpr ⟨contDiff_fst_kppFlow hf hK _, hu_Ioo,
    hu_strictAnti, htend_bot, htend_top, ode_fst_kppFlow hK _⟩, hu0⟩

/-- The canonical Fisher--KPP traveling front `φ` of speed `c` associated with `f`, normalized by
`kppSupercriticalFront f c 0 = 1 / 2` when `IsFisherKPP f` and `kppMinimalSpeed f ≤ c`, and
identically `0` otherwise. -/
def kppSupercriticalFront (f : ℝ → ℝ) (c : ℝ) : ℝ → ℝ :=
  @dite _ (IsFisherKPP f ∧ kppMinimalSpeed f ≤ c) (Classical.propDecidable _)
    (fun h ↦ (exists_isTravelingFront_of_minimalSpeed_le h.1 h.2).choose)
    (fun _ ↦ fun _ ↦ 0)

theorem kppSupercriticalFront_def (f : ℝ → ℝ) (c : ℝ) :
    kppSupercriticalFront f c =
      @dite _ (IsFisherKPP f ∧ kppMinimalSpeed f ≤ c) (Classical.propDecidable _)
        (fun h ↦ (exists_isTravelingFront_of_minimalSpeed_le h.1 h.2).choose)
        (fun _ ↦ fun _ ↦ 0) := by
  rfl

section KppSupercriticalFrontAPI

variable {f : ℝ → ℝ} {c : ℝ}

/-- For a Fisher--KPP nonlinearity `f` and `c ≥ kppMinimalSpeed f`, `kppSupercriticalFront f c`
is a traveling front of speed `c`. -/
theorem isTravelingFront_kppSupercriticalFront (hf : IsFisherKPP f)
    (hc : kppMinimalSpeed f ≤ c) :
    IsTravelingFront f c (kppSupercriticalFront f c) := by
  rw [kppSupercriticalFront_def, dite_eq_left ⟨hf, hc⟩]
  exact (exists_isTravelingFront_of_minimalSpeed_le hf hc).choose_spec.1

/-- Normalization of the canonical supercritical traveling front:
`kppSupercriticalFront f c 0 = 1 / 2`. -/
theorem kppSupercriticalFront_zero (hf : IsFisherKPP f) (hc : kppMinimalSpeed f ≤ c) :
    kppSupercriticalFront f c 0 = 1 / 2 := by
  rw [kppSupercriticalFront_def, dite_eq_left ⟨hf, hc⟩]
  exact (exists_isTravelingFront_of_minimalSpeed_le hf hc).choose_spec.2

theorem kppSupercriticalFront_mem_Ioo (hf : IsFisherKPP f) (hc : kppMinimalSpeed f ≤ c)
    (s : ℝ) : kppSupercriticalFront f c s ∈ Ioo 0 1 :=
  (isTravelingFront_kppSupercriticalFront hf hc).mem_Ioo s

theorem kppSupercriticalFront_deriv_neg (hf : IsFisherKPP f) (hc : kppMinimalSpeed f ≤ c)
    (s : ℝ) : deriv (kppSupercriticalFront f c) s < 0 :=
  (isTravelingFront_kppSupercriticalFront hf hc).deriv_neg hf s

theorem strictAnti_kppSupercriticalFront (hf : IsFisherKPP f) (hc : kppMinimalSpeed f ≤ c) :
    StrictAnti (kppSupercriticalFront f c) :=
  (isTravelingFront_kppSupercriticalFront hf hc).strictAnti

theorem tendsto_kppSupercriticalFront_atBot (hf : IsFisherKPP f)
    (hc : kppMinimalSpeed f ≤ c) :
    Tendsto (kppSupercriticalFront f c) atBot (𝓝 1) :=
  (isTravelingFront_kppSupercriticalFront hf hc).tendsto_atBot

theorem tendsto_kppSupercriticalFront_atTop (hf : IsFisherKPP f)
    (hc : kppMinimalSpeed f ≤ c) :
    Tendsto (kppSupercriticalFront f c) atTop (𝓝 0) :=
  (isTravelingFront_kppSupercriticalFront hf hc).tendsto_atTop

theorem kppSupercriticalFront_ode (hf : IsFisherKPP f) (hc : kppMinimalSpeed f ≤ c) (s : ℝ) :
    deriv (deriv (kppSupercriticalFront f c)) s + c * deriv (kppSupercriticalFront f c) s +
      kppExt f (kppSupercriticalFront f c s) = 0 :=
  (isTravelingFront_kppSupercriticalFront hf hc).ode s

end KppSupercriticalFrontAPI

end SupercriticalExistence

/-! ### Translation uniqueness and derivative decay at infinity -/

section UniquenessAndDecay

/-- Continuous inverse of any traveling front on `(0, 1)`. -/
private theorem continuousAt_invFun_front {f : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (hφ : IsTravelingFront f c φ) {y : ℝ} (hy : y ∈ Ioo 0 1) :
    ContinuousAt (Function.invFun φ) y := by
  set g := Function.invFun φ
  have hfg : ∀ z ∈ Ioo 0 1, φ (g z) = z := fun z hz ↦
    Function.invFun_eq (show z ∈ range φ by rwa [hφ.range_eq_Ioo])
  rw [Metric.continuousAt_iff]
  intro ε hε
  set t := g y
  have ht : φ t = y := hfg y hy
  have hlo : φ (t + ε / 2) < y := ht ▸ hφ.strictAnti (by linarith)
  have hhi : y < φ (t - ε / 2) := ht ▸ hφ.strictAnti (by linarith)
  set δ := min (y - φ (t + ε / 2)) (φ (t - ε / 2) - y)
  refine ⟨δ, lt_min (sub_pos.mpr hlo) (sub_pos.mpr hhi), fun z hz ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hz ⊢
  have hz_lo : φ (t + ε / 2) < z := by
    linarith [min_le_left (y - φ (t + ε / 2)) (φ (t - ε / 2) - y)]
  have hz_hi : z < φ (t - ε / 2) := by
    linarith [min_le_right (y - φ (t + ε / 2)) (φ (t - ε / 2) - y)]
  have hz_mem : z ∈ Ioo 0 1 := ⟨(hφ.mem_Ioo _).1.trans hz_lo, hz_hi.trans (hφ.mem_Ioo _).2⟩
  have hgz_lt : g z < t + ε / 2 := by
    by_contra hnot; push Not at hnot
    linarith [hfg z hz_mem ▸ hφ.strictAnti.antitone hnot]
  have hgz_gt : t - ε / 2 < g z := by
    by_contra hnot; push Not at hnot
    linarith [hfg z hz_mem ▸ hφ.strictAnti.antitone hnot]
  constructor <;> linarith

/-- Phase-plane speed `V(u) = -φ'(φ⁻¹(u))` solves `V'(u) = c - f(u) / V(u)` on `(0, 1)`. -/
private theorem hasDerivAt_phaseSpeed {f : ℝ → ℝ} (hf : IsFisherKPP f) {c : ℝ} {φ : ℝ → ℝ}
    (hφ : IsTravelingFront f c φ) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    HasDerivAt (fun y ↦ -deriv φ (Function.invFun φ y))
      (c - f u / (-deriv φ (Function.invFun φ u))) u := by
  set g := Function.invFun φ
  have hfg : ∀ᶠ y in 𝓝 u, φ (g y) = y :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun y hy ↦
      Function.invFun_eq (show y ∈ range φ by rwa [hφ.range_eq_Ioo])
  have hgu : φ (g u) = u := Function.invFun_eq (show u ∈ range φ by rwa [hφ.range_eq_Ioo])
  have hd_neg : deriv φ (g u) < 0 := hφ.deriv_neg hf (g u)
  have hg_deriv : HasDerivAt g (deriv φ (g u))⁻¹ u :=
    (hφ.differentiable (g u)).hasDerivAt.of_local_left_inverse
      (continuousAt_invFun_front hφ hu) hd_neg.ne hfg
  have hcomp : HasDerivAt (fun y ↦ -deriv φ (g y))
      (-deriv (deriv φ) (g u) * (deriv φ (g u))⁻¹) u :=
    (hφ.differentiable_deriv (g u)).hasDerivAt.neg.comp u hg_deriv
  have hode := hφ.ode (g u)
  rw [hgu, kppExt_of_mem_Icc (Ioo_subset_Icc_self hu)] at hode
  have hval : -deriv (deriv φ) (g u) * (deriv φ (g u))⁻¹ = c - f u / (-deriv φ (g u)) := by
    have hne : deriv φ (g u) ≠ 0 := hd_neg.ne
    have hne' : -deriv φ (g u) ≠ 0 := neg_ne_zero.mpr hne
    field_simp [hne, hne']
    linarith
  rwa [hval] at hcomp

/-- Slope comparison at `1 / 2`: two traveling fronts of speed `c` normalized by
`ψ₁ 0 = ψ₂ 0 = 1 / 2` must have `-ψ₁'(0) ≤ -ψ₂'(0)`. -/
private theorem neg_deriv_zero_le_of_isTravelingFront {f : ℝ → ℝ} (hf : IsFisherKPP f) {c : ℝ}
    {ψ₁ ψ₂ : ℝ → ℝ} (hψ₁ : IsTravelingFront f c ψ₁) (hψ₂ : IsTravelingFront f c ψ₂)
    (hz₁ : ψ₁ 0 = 1 / 2) (hz₂ : ψ₂ 0 = 1 / 2) :
    -deriv ψ₁ 0 ≤ -deriv ψ₂ 0 := by
  by_contra hlt
  push Not at hlt
  let V₁ : ℝ → ℝ := fun u ↦ -deriv ψ₁ (Function.invFun ψ₁ u)
  let V₂ : ℝ → ℝ := fun u ↦ -deriv ψ₂ (Function.invFun ψ₂ u)
  let D : ℝ → ℝ := fun u ↦ V₁ u - V₂ u
  have hV_pos : ∀ u ∈ Ioo 0 1, 0 < V₁ u ∧ 0 < V₂ u := fun u _ ↦
    ⟨neg_pos.mpr (hψ₁.deriv_neg hf _), neg_pos.mpr (hψ₂.deriv_neg hf _)⟩
  have hD_half : 0 < D (1 / 2) := by
    have h1 : Function.invFun ψ₁ (1 / 2) = 0 :=
      hz₁ ▸ Function.leftInverse_invFun hψ₁.strictAnti.injective 0
    have h2 : Function.invFun ψ₂ (1 / 2) = 0 :=
      hz₂ ▸ Function.leftInverse_invFun hψ₂.strictAnti.injective 0
    dsimp only [D, V₁, V₂]
    rw [h1, h2]; linarith
  have hD_deriv : ∀ u ∈ Ioo 0 1, HasDerivAt D (f u / (V₁ u * V₂ u) * D u) u := fun u hu ↦ by
    have hsub : HasDerivAt D (c - f u / V₁ u - (c - f u / V₂ u)) u :=
      (hasDerivAt_phaseSpeed hf hψ₁ hu).fun_sub (hasDerivAt_phaseSpeed hf hψ₂ hu)
    have hval : c - f u / V₁ u - (c - f u / V₂ u) = f u / (V₁ u * V₂ u) * D u := by
      have h1 : V₁ u ≠ 0 := (hV_pos u hu).1.ne'
      have h2 : V₂ u ≠ 0 := (hV_pos u hu).2.ne'
      dsimp only [D]
      field_simp [h1, h2]
      ring
    rwa [hval] at hsub
  have hD_cont : ContinuousOn D (Ico (1 / 2) 1) := fun u hu ↦
    (hD_deriv u ⟨by linarith [hu.1], hu.2⟩).continuousAt.continuousWithinAt
  have hD_pos : ∀ u ∈ Ico (1 / 2) 1, 0 < D u := by
    intro u₁ hu₁
    by_contra hnot
    push Not at hnot
    have hsub : Icc (1 / 2) u₁ ⊆ Ico (1 / 2) 1 := fun u hu ↦ ⟨hu.1, hu.2.trans_lt hu₁.2⟩
    obtain ⟨u₀, hu₀, hDu₀, hDnn⟩ := exists_first_zero_of_continuousOn
      (hD_cont.mono hsub) hD_half ⟨u₁, right_mem_Icc.mpr hu₁.1, hnot⟩
    have hmono : MonotoneOn D (Icc (1 / 2) u₀) :=
      monotoneOn_of_deriv_nonneg (convex_Icc (1 / 2) u₀)
        (hD_cont.mono fun u hu ↦ hsub ⟨hu.1, hu.2.trans hu₀.2⟩)
        (fun u hu ↦
          (hD_deriv u ⟨by linarith [(interior_subset hu).1],
            ((interior_subset hu).2.trans hu₀.2).trans_lt hu₁.2⟩
          ).differentiableAt.differentiableWithinAt) fun u hu ↦ by
          have hum := interior_subset hu
          have huoo : u ∈ Ioo 0 1 := ⟨by linarith [hum.1], (hum.2.trans hu₀.2).trans_lt hu₁.2⟩
          rw [(hD_deriv u huoo).deriv]
          exact mul_nonneg (div_nonneg (hf.pos_of_mem_Ioo huoo).le
            (mul_pos (hV_pos u huoo).1 (hV_pos u huoo).2).le) (hDnn u hum)
    linarith [hmono (left_mem_Icc.mpr hu₀.1.le) (right_mem_Icc.mpr hu₀.1.le) hu₀.1.le]
  have hD_mono : MonotoneOn D (Ico (1 / 2) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ico (1 / 2) 1) hD_cont
      (fun u hu ↦ (hD_deriv u ⟨by linarith [(interior_subset hu).1], (interior_subset hu).2⟩
        ).differentiableAt.differentiableWithinAt) fun u hu ↦ by
        have hum := interior_subset hu
        have huoo : u ∈ Ioo 0 1 := ⟨by linarith [hum.1], hum.2⟩
        rw [(hD_deriv u huoo).deriv]
        exact mul_nonneg (div_nonneg (hf.pos_of_mem_Ioo huoo).le
          (mul_pos (hV_pos u huoo).1 (hV_pos u huoo).2).le) (hD_pos u hum).le
  set d := D (1 / 2)
  have hslope_le : ∀ t ≤ 0, deriv ψ₁ t ≤ -d := fun t ht ↦ by
    have hut : ψ₁ t ∈ Ico (1 / 2) 1 := ⟨hz₁ ▸ hψ₁.strictAnti.antitone ht, (hψ₁.mem_Ioo t).2⟩
    have hDt : d ≤ D (ψ₁ t) := hD_mono ⟨le_rfl, by norm_num⟩ hut hut.1
    have hV1t : V₁ (ψ₁ t) = -deriv ψ₁ t := by
      dsimp only [V₁]; rw [Function.leftInverse_invFun hψ₁.strictAnti.injective t]
    have hV2t : 0 < V₂ (ψ₁ t) := (hV_pos (ψ₁ t) ⟨by linarith [hut.1], hut.2⟩).2
    dsimp only [D] at hDt
    linarith
  set T := -(1 / d)
  have hT_neg : T < 0 := neg_neg_of_pos (by positivity)
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope ψ₁ (deriv ψ₁) hT_neg
    hψ₁.continuous.continuousOn (fun s _ ↦ (hψ₁.differentiable s).hasDerivAt)
  have h1 : (ψ₁ 0 - ψ₁ T) / (0 - T) ≤ -d := hξeq ▸ hslope_le ξ hξ.2.le
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 0 - T), hz₁] at h1
  have hprod : -d * (0 - T) = -1 := by dsimp only [T]; field_simp [hD_half.ne']; ring
  rw [hprod] at h1
  linarith [(hψ₁.mem_Ioo T).2]

/-- **Uniqueness up to translation** of Fisher--KPP traveling fronts of any speed `c`: if `φ₁`
and `φ₂` are traveling fronts of speed `c` with `φ₁ s₁ = φ₂ s₂`, then `φ₁ (s + s₁) = φ₂ (s + s₂)`
for all `s : ℝ`. -/
theorem eq_shift_of_isTravelingFront {f : ℝ → ℝ} (hf : IsFisherKPP f) {c : ℝ}
    {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsTravelingFront f c φ₁) (h₂ : IsTravelingFront f c φ₂)
    {s₁ s₂ : ℝ} (hs : φ₁ s₁ = φ₂ s₂) (s : ℝ) :
    φ₁ (s + s₁) = φ₂ (s + s₂) := by
  have hhalf₁ : (1 / 2 : ℝ) ∈ range φ₁ := by rw [h₁.range_eq_Ioo]; norm_num
  have hhalf₂ : (1 / 2 : ℝ) ∈ range φ₂ := by rw [h₂.range_eq_Ioo]; norm_num
  obtain ⟨a₁, ha₁⟩ := hhalf₁
  obtain ⟨a₂, ha₂⟩ := hhalf₂
  let ψ₁ := fun t ↦ φ₁ (t + a₁)
  let ψ₂ := fun t ↦ φ₂ (t + a₂)
  have hψ₁ : IsTravelingFront f c ψ₁ := h₁.shift a₁
  have hψ₂ : IsTravelingFront f c ψ₂ := h₂.shift a₂
  have h0₁ : ψ₁ 0 = 1 / 2 := by simpa [ψ₁] using ha₁
  have h0₂ : ψ₂ 0 = 1 / 2 := by simpa [ψ₂] using ha₂
  have hderiv_eq : deriv ψ₁ 0 = deriv ψ₂ 0 := by
    linarith [neg_deriv_zero_le_of_isTravelingFront hf hψ₁ hψ₂ h0₁ h0₂,
      neg_deriv_zero_le_of_isTravelingFront hf hψ₂ hψ₁ h0₂ h0₁]
  obtain ⟨K, hK⟩ := lipschitzWith_kppField hf c
  have hsol : ∀ {φ : ℝ → ℝ}, IsTravelingFront f c φ →
      ∀ t, HasDerivAt (fun r ↦ (φ r, -deriv φ r)) (kppField f c (φ t, -deriv φ t)) t := by
    intro φ hφ t
    have hfst : HasDerivAt φ (kppField f c (φ t, -deriv φ t)).1 t := by
      simpa [kppField] using (hφ.differentiable t).hasDerivAt
    have hsnd : HasDerivAt (fun r ↦ -deriv φ r) (kppField f c (φ t, -deriv φ t)).2 t := by
      convert (hφ.differentiable_deriv t).hasDerivAt.neg using 1
      dsimp only [kppField]
      linarith [hφ.ode t]
    exact hfst.prodMk hsnd
  have heq₁ := ODE.eq_globalSolution (kppField f c) hK (hsol hψ₁)
  have heq₂ := ODE.eq_globalSolution (kppField f c) hK (hsol hψ₂)
  have hinit : (ψ₁ 0, -deriv ψ₁ 0) = (ψ₂ 0, -deriv ψ₂ 0) :=
    Prod.ext (h0₁.trans h0₂.symm) (by rw [hderiv_eq])
  rw [hinit, ← heq₂] at heq₁
  have hshift : ∀ t, φ₁ (t + a₁) = φ₂ (t + a₂) := fun t ↦ congrArg Prod.fst (congrFun heq₁ t)
  have hrel : (s₁ - a₁) + a₂ = s₂ := by
    apply h₂.strictAnti.injective
    rw [← hshift (s₁ - a₁), sub_add_cancel, hs]
  calc φ₁ (s + s₁) = φ₁ ((s + (s₁ - a₁)) + a₁) := by ring_nf
    _ = φ₂ ((s + (s₁ - a₁)) + a₂) := hshift (s + (s₁ - a₁))
    _ = φ₂ (s + s₂) := by rw [add_assoc, hrel]

/-- Any traveling front `ψ` of speed `c ≥ kppMinimalSpeed f` satisfying `ψ s₀ = 1 / 2` coincides
with the translate of `kppSupercriticalFront f c` by `s₀`. -/
theorem eq_shift_kppSupercriticalFront_of_isTravelingFront {f : ℝ → ℝ} (hf : IsFisherKPP f)
    {c : ℝ} (hc : kppMinimalSpeed f ≤ c) {ψ : ℝ → ℝ} (hψ : IsTravelingFront f c ψ)
    {s₀ : ℝ} (hs₀ : ψ s₀ = 1 / 2) (s : ℝ) :
    ψ (s + s₀) = kppSupercriticalFront f c s := by
  have h := eq_shift_of_isTravelingFront hf hψ (isTravelingFront_kppSupercriticalFront hf hc)
    (hs₀.trans (kppSupercriticalFront_zero hf hc).symm) s
  simpa using h

/-- For a Fisher--KPP nonlinearity `f`, `kppSupercriticalFront f (kppMinimalSpeed f)` agrees
everywhere with `kppFront f`. -/
theorem kppSupercriticalFront_minimalSpeed {f : ℝ → ℝ} (hf : IsFisherKPP f) (s : ℝ) :
    kppSupercriticalFront f (kppMinimalSpeed f) s = kppFront f s := by
  have h := eq_shift_of_isTravelingFront hf
    (isTravelingFront_kppSupercriticalFront hf le_rfl) (isTravelingFront_kppFront hf)
    ((kppSupercriticalFront_zero hf le_rfl).trans (kppFront_zero hf).symm) s
  simpa using h

private theorem antitone_deriv_add_mul {f : ℝ → ℝ} (hf : IsFisherKPP f) {c : ℝ} {φ : ℝ → ℝ}
    (hφ : IsTravelingFront f c φ) :
    Antitone (fun s ↦ deriv φ s + c * φ s) := by
  refine antitone_of_deriv_nonpos
    (fun s ↦ (hφ.differentiable_deriv s).add ((hφ.differentiable s).const_mul c)) fun s ↦ ?_
  have hd : HasDerivAt (fun t ↦ deriv φ t + c * φ t)
      (deriv (deriv φ) s + c * deriv φ s) s :=
    (hφ.differentiable_deriv s).hasDerivAt.add ((hφ.differentiable s).hasDerivAt.const_mul c)
  rw [hd.deriv]
  linarith [hφ.ode s, kppExt_nonneg hf (φ s)]

/-- For any Fisher--KPP traveling front `φ`, the derivative `deriv φ s` converges to `0` as
`s → +∞`. -/
theorem tendsto_deriv_isTravelingFront_atTop {f : ℝ → ℝ} (hf : IsFisherKPP f) {c : ℝ}
    {φ : ℝ → ℝ} (hφ : IsTravelingFront f c φ) :
    Tendsto (deriv φ) atTop (𝓝 0) := by
  let g : ℝ → ℝ := fun s ↦ deriv φ s + c * φ s
  have hg_anti : Antitone g := antitone_deriv_add_mul hf hφ
  have hg_bdd : BddBelow (range g) := by
    refine ⟨-1 - |c|, ?_⟩
    rintro _ ⟨s, rfl⟩
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) (by linarith : s < s + 1)
      hφ.continuous.continuousOn (fun t _ ↦ (hφ.differentiable t).hasDerivAt)
    have hd_gt : -1 < deriv φ ξ := by
      rw [hξeq, add_sub_cancel_left, div_one]
      linarith [(hφ.mem_Ioo (s + 1)).1, (hφ.mem_Ioo s).2]
    have hc_bd : -|c| ≤ c * φ ξ := by
      have habs : |c * φ ξ| ≤ |c| := by
        rw [abs_mul, abs_of_pos (hφ.mem_Ioo ξ).1]
        exact mul_le_of_le_one_right (abs_nonneg c) (hφ.mem_Ioo ξ).2.le
      exact neg_le_of_abs_le habs
    have hgs : g ξ ≤ g s := hg_anti hξ.1.le
    dsimp only [g] at hgs
    linarith
  set L := ⨅ s, g s
  have hg_tend : Tendsto g atTop (𝓝 L) := tendsto_atTop_ciInf hg_anti hg_bdd
  have hd_tend : Tendsto (deriv φ) atTop (𝓝 L) := by
    have hsub : deriv φ = fun s ↦ g s - c * φ s := funext fun s ↦ by dsimp only [g]; ring
    rw [hsub]
    simpa using hg_tend.sub (tendsto_const_nhds.mul hφ.tendsto_atTop)
  have hL_zero : L = 0 := by
    have hex : ∀ n : ℕ, ∃ ξ ∈ Ioo (n : ℝ) (n + 1), deriv φ ξ = φ (n + 1) - φ n := by
      intro n
      obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope φ (deriv φ)
        (by linarith : (n : ℝ) < n + 1) hφ.continuous.continuousOn
        (fun t _ ↦ (hφ.differentiable t).hasDerivAt)
      refine ⟨ξ, hξ, ?_⟩
      rw [hξeq, add_sub_cancel_left, div_one]
    choose ξ hξ hξeq using hex
    have hξ_top : Tendsto ξ atTop atTop :=
      tendsto_atTop_mono (fun n ↦ (hξ n).1.le) tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun n ↦ deriv φ (ξ n)) atTop (𝓝 L) := hd_tend.comp hξ_top
    have h2 : Tendsto (fun n : ℕ ↦ φ (n + 1) - φ n) atTop (𝓝 0) := by
      have hn1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa using
        (hφ.tendsto_atTop.comp hn1).sub (hφ.tendsto_atTop.comp tendsto_natCast_atTop_atTop)
    have h1' : Tendsto (fun n ↦ deriv φ (ξ n)) atTop (𝓝 0) := by
      simpa [hξeq] using h2
    exact tendsto_nhds_unique h1 h1'
  rwa [hL_zero] at hd_tend

/-- For any Fisher--KPP traveling front `φ`, the derivative `deriv φ s` converges to `0` as
`s → -∞`. -/
theorem tendsto_deriv_isTravelingFront_atBot {f : ℝ → ℝ} (hf : IsFisherKPP f) {c : ℝ}
    {φ : ℝ → ℝ} (hφ : IsTravelingFront f c φ) :
    Tendsto (deriv φ) atBot (𝓝 0) := by
  let g : ℝ → ℝ := fun s ↦ deriv φ s + c * φ s
  have hg_anti : Antitone g := antitone_deriv_add_mul hf hφ
  let h : ℝ → ℝ := fun t ↦ g (-t)
  have hh_mono : Monotone h := fun s t hst ↦ hg_anti (neg_le_neg hst)
  have hh_bdd : BddAbove (range h) := by
    refine ⟨|c|, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hd_neg : deriv φ (-t) < 0 := hφ.deriv_neg hf (-t)
    have hc_bd : c * φ (-t) ≤ |c| := by
      have habs : |c * φ (-t)| ≤ |c| := by
        rw [abs_mul, abs_of_pos (hφ.mem_Ioo (-t)).1]
        exact mul_le_of_le_one_right (abs_nonneg c) (hφ.mem_Ioo (-t)).2.le
      exact le_of_abs_le habs
    dsimp only [h, g]
    linarith
  set L := ⨆ t, h t
  have hh_tend : Tendsto h atTop (𝓝 L) := tendsto_atTop_ciSup hh_mono hh_bdd
  have hg_tend : Tendsto g atBot (𝓝 L) := by
    have hcomp : g = fun s ↦ h (-s) := funext fun s ↦ by simp [h]
    rw [hcomp]
    exact hh_tend.comp tendsto_neg_atBot_atTop
  have hd_tend : Tendsto (deriv φ) atBot (𝓝 (L - c)) := by
    have hsub : deriv φ = fun s ↦ g s - c * φ s := funext fun s ↦ by dsimp only [g]; ring
    rw [hsub]
    simpa using hg_tend.sub (tendsto_const_nhds.mul hφ.tendsto_atBot)
  have hLc_zero : L - c = 0 := by
    have hex : ∀ n : ℕ, ∃ η ∈ Ioo (-(n + 1 : ℝ)) (-(n : ℝ)),
        deriv φ η = φ (-(n : ℝ)) - φ (-(n + 1 : ℝ)) := by
      intro n
      obtain ⟨η, hη, hηeq⟩ := exists_hasDerivAt_eq_slope φ (deriv φ)
        (by linarith : -(n + 1 : ℝ) < -(n : ℝ)) hφ.continuous.continuousOn
        (fun t _ ↦ (hφ.differentiable t).hasDerivAt)
      refine ⟨η, hη, ?_⟩
      have hden : -(n : ℝ) - -(n + 1 : ℝ) = 1 := by ring
      rw [hηeq, hden, div_one]
    choose η hη hηeq using hex
    have hn_bot : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    have hη_bot : Tendsto η atTop atBot :=
      tendsto_atBot_mono (fun n ↦ (hη n).2.le) hn_bot
    have h1 : Tendsto (fun n ↦ deriv φ (η n)) atTop (𝓝 (L - c)) := hd_tend.comp hη_bot
    have h2 : Tendsto (fun n : ℕ ↦ φ (-(n : ℝ)) - φ (-(n + 1 : ℝ))) atTop (𝓝 0) := by
      have hn1 : Tendsto (fun n : ℕ ↦ -(n + 1 : ℝ)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (hφ.tendsto_atBot.comp hn_bot).sub (hφ.tendsto_atBot.comp hn1)
    have h1' : Tendsto (fun n ↦ deriv φ (η n)) atTop (𝓝 0) := by
      simpa [hηeq] using h2
    exact tendsto_nhds_unique h1 h1'
  rwa [hLc_zero] at hd_tend

end UniquenessAndDecay

/-! ### Strict phase-speed bound for logistic fronts -/

section LogisticSteepness

/-- For the logistic reaction `s ↦ s * (1 - s)` and any wave speed `c > 0`, every traveling
front `φ` of speed `c` satisfies `-φ'(s) < 1 / (4 c)` everywhere on `ℝ`. -/
theorem logistic_phaseSpeed_lt_one_div_four_mul {c : ℝ} (hc : 0 < c) {φ : ℝ → ℝ}
    (hφ : IsTravelingFront (fun s : ℝ ↦ s * (1 - s)) c φ) (s : ℝ) :
    -deriv φ s < 1 / (4 * c) := by
  let fLog : ℝ → ℝ := fun y ↦ y * (1 - y)
  have hf : IsFisherKPP fLog := isFisherKPP_logistic
  let g : ℝ → ℝ := Function.invFun φ
  let S : ℝ → ℝ := fun u ↦ if u ∈ Ioo 0 1 then -deriv φ (g u) else 0
  have hS_Ioo : ∀ {u : ℝ}, u ∈ Ioo 0 1 → S u = -deriv φ (g u) := fun hu ↦ by
    dsimp only [S]; rw [ite_eq_left hu]
  have hS_zero : S 0 = 0 := by
    dsimp only [S]; rw [ite_eq_right fun h ↦ absurd h.1 (lt_irrefl 0)]
  have hS_one : S 1 = 0 := by
    dsimp only [S]; rw [ite_eq_right fun h ↦ absurd h.2 (lt_irrefl 1)]
  have hS_pos : ∀ {u : ℝ}, u ∈ Ioo 0 1 → 0 < S u := fun {u} hu ↦ by
    rw [hS_Ioo hu]
    exact neg_pos.mpr (hφ.deriv_neg hf (g u))
  have hS_deriv : ∀ {u : ℝ}, u ∈ Ioo 0 1 → HasDerivAt S (c - u * (1 - u) / S u) u :=
    fun {u} hu ↦ by
      have hev : ∀ᶠ y in 𝓝 u, S y = -deriv φ (g y) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun y hy ↦ hS_Ioo hy
      rw [hS_Ioo hu]
      exact (hasDerivAt_phaseSpeed hf hφ hu).congr_of_eventuallyEq hev
  have hg_top : Tendsto g (𝓝[>] 0) atTop := by
    rw [tendsto_atTop]
    intro M
    filter_upwards [Ioo_mem_nhdsGT (hφ.mem_Ioo (M + 1)).1] with y hy
    have hy_mem : y ∈ Ioo 0 1 := ⟨hy.1, hy.2.trans (hφ.mem_Ioo (M + 1)).2⟩
    have hlt : φ (g y) < φ (M + 1) := by
      rw [Function.invFun_eq (show y ∈ range φ by rwa [hφ.range_eq_Ioo])]
      exact hy.2
    by_contra hnot
    push Not at hnot
    linarith [hφ.strictAnti (by linarith : g y < M + 1)]
  have hg_bot : Tendsto g (𝓝[<] 1) atBot := by
    rw [tendsto_atBot]
    intro M
    filter_upwards [Ioo_mem_nhdsLT (hφ.mem_Ioo (M - 1)).2] with y hy
    have hy_mem : y ∈ Ioo 0 1 := ⟨(hφ.mem_Ioo (M - 1)).1.trans hy.1, hy.2⟩
    have hlt : φ (M - 1) < φ (g y) := by
      rw [Function.invFun_eq (show y ∈ range φ by rwa [hφ.range_eq_Ioo])]
      exact hy.1
    by_contra hnot
    push Not at hnot
    linarith [hφ.strictAnti (by linarith : M - 1 < g y)]
  have hS_tend_zero : Tendsto (fun y ↦ -deriv φ (g y)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_deriv_isTravelingFront_atTop hf hφ).neg.comp hg_top
  have hS_tend_one : Tendsto (fun y ↦ -deriv φ (g y)) (𝓝[<] 1) (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_deriv_isTravelingFront_atBot hf hφ).neg.comp hg_bot
  have hS_cont : ContinuousOn S (Icc 0 1) := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · rw [ContinuousWithinAt, hS_zero, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hS_tend_zero ε hε
      refine ⟨min δ 1, lt_min hδ zero_lt_one, fun y hy hdist ↦ ?_⟩
      rcases eq_or_lt_of_le hy.1 with rfl | hy0
      · simpa [hS_zero] using hε
      · have hy1 : y < 1 := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hy0] at hdist
          exact hdist.trans_le (min_le_right _ _)
        rw [hS_Ioo ⟨hy0, hy1⟩]
        exact hball hy0 (hdist.trans_le (min_le_left _ _))
    · rcases eq_or_lt_of_le hu.2 with rfl | hu1
      · rw [ContinuousWithinAt, hS_one, Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hS_tend_one ε hε
        refine ⟨min δ 1, lt_min hδ zero_lt_one, fun y hy hdist ↦ ?_⟩
        rcases eq_or_lt_of_le hy.2 with rfl | hy1
        · simpa [hS_one] using hε
        · have hy0 : 0 < y := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy1)] at hdist
            linarith [min_le_right δ 1]
          rw [hS_Ioo ⟨hy0, hy1⟩]
          exact hball hy1 (hdist.trans_le (min_le_left _ _))
      · exact (hS_deriv ⟨hu0, hu1⟩).continuousAt.continuousWithinAt
  obtain ⟨u₀, hu₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hS_cont
  have hS_half_pos : 0 < S (1 / 2) := hS_pos (by norm_num)
  have hu₀_mem : u₀ ∈ Ioo 0 1 := by
    have hle : S (1 / 2) ≤ S u₀ := hmax (by norm_num)
    refine ⟨lt_of_le_of_ne hu₀.1 fun h ↦ ?_, lt_of_le_of_ne hu₀.2 fun h ↦ ?_⟩
    · rw [← h, hS_zero] at hle; linarith
    · rw [h, hS_one] at hle; linarith
  have hmax_local : IsLocalMax S u₀ :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu₀_mem)
      fun u hu ↦ hmax (Ioo_subset_Icc_self hu)
  have hd_zero : deriv S u₀ = 0 := hmax_local.deriv_eq_zero
  have hd_eq : deriv S u₀ = c - u₀ * (1 - u₀) / S u₀ := (hS_deriv hu₀_mem).deriv
  have hSu₀_pos : 0 < S u₀ := hS_pos hu₀_mem
  have hSu₀_val : S u₀ = u₀ * (1 - u₀) / c := by
    have h1 : u₀ * (1 - u₀) / S u₀ = c := by linarith
    rw [div_eq_iff hSu₀_pos.ne'] at h1
    rw [eq_div_iff hc.ne']
    linarith
  have hquad : u₀ * (1 - u₀) ≤ 1 / 4 := by nlinarith [sq_nonneg (u₀ - 1 / 2)]
  have hSu₀_le : S u₀ ≤ 1 / (4 * c) := by
    rw [hSu₀_val]
    calc u₀ * (1 - u₀) / c ≤ (1 / 4) / c := div_le_div_of_nonneg_right hquad hc.le
      _ = 1 / (4 * c) := by ring
  have hS_phi : -deriv φ s = S (φ s) := by
    rw [hS_Ioo (hφ.mem_Ioo s)]
    dsimp only [g]
    rw [Function.leftInverse_invFun hφ.strictAnti.injective s]
  have hle_all : S (φ s) ≤ 1 / (4 * c) :=
    (hmax (Ioo_subset_Icc_self (hφ.mem_Ioo s))).trans hSu₀_le
  by_contra hnot
  push Not at hnot
  have hSu₀_eq : S u₀ = 1 / (4 * c) := by
    have h1 : S (φ s) ≤ S u₀ := hmax (Ioo_subset_Icc_self (hφ.mem_Ioo s))
    linarith
  have hu₀_half : u₀ = 1 / 2 := by
    have hq : u₀ * (1 - u₀) = 1 / 4 := by
      have h1 : u₀ * (1 - u₀) / c = 1 / (4 * c) := hSu₀_val ▸ hSu₀_eq
      field_simp [hc.ne'] at h1
      linarith
    have hsq : (u₀ - 1 / 2) ^ 2 = 0 := by linarith
    nlinarith
  have hS_half_eq : S (1 / 2) = 1 / (4 * c) := hu₀_half ▸ hSu₀_eq
  have hsub_oo : Icc (1 / 2 : ℝ) (3 / 4) ⊆ Ioo 0 1 := fun u hu ↦
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  let q : ℝ → ℝ := fun t ↦ c / S (projIcc (1 / 2) (3 / 4) (by norm_num) t)
  have hq_on : ContinuousOn (fun t ↦ c / S t) (Icc (1 / 2) (3 / 4)) :=
    continuousOn_const.div (hS_cont.mono fun u hu ↦ Ioo_subset_Icc_self (hsub_oo hu))
      fun u hu ↦ (hS_pos (hsub_oo hu)).ne'
  have hq_cont : Continuous q :=
    hq_on.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun t ↦ (projIcc (1 / 2) (3 / 4) (by norm_num) t).2
  let P : ℝ → ℝ := fun u ↦ ∫ t in (1 / 2 : ℝ)..u, q t
  have hP_half : P (1 / 2) = 0 := intervalIntegral.integral_same
  have hP_deriv : ∀ u ∈ Icc (1 / 2 : ℝ) (3 / 4), HasDerivAt P (c / S u) u := fun u hu ↦ by
    have h := intervalIntegral.integral_hasDerivAt_right
      (hq_cont.intervalIntegrable (1 / 2) u) (hq_cont.stronglyMeasurableAtFilter _ _)
      hq_cont.continuousAt
    simpa [P, q, projIcc_of_mem _ hu] using h
  let W : ℝ → ℝ := fun u ↦ Real.exp (-P u) * (c * S u - u * (1 - u))
  have hW_deriv : ∀ u ∈ Icc (1 / 2 : ℝ) (3 / 4),
      HasDerivAt W (Real.exp (-P u) * (2 * u - 1)) u := fun u hu ↦ by
    have huoo := hsub_oo hu
    have hSu_ne : S u ≠ 0 := (hS_pos huoo).ne'
    have hexp : HasDerivAt (fun x ↦ Real.exp (-P x)) (Real.exp (-P u) * (-(c / S u))) u :=
      (hP_deriv u hu).neg.exp
    have hpoly : HasDerivAt (fun x : ℝ ↦ x * (1 - x)) (1 * (1 - u) + u * (0 - 1)) u :=
      (hasDerivAt_id u).mul ((hasDerivAt_const u 1).sub (hasDerivAt_id u))
    have hfac : HasDerivAt (fun x ↦ c * S x - x * (1 - x))
        (c * (c - u * (1 - u) / S u) - (1 * (1 - u) + u * (0 - 1))) u :=
      ((hS_deriv huoo).const_mul c).sub hpoly
    convert hexp.mul hfac using 1
    field_simp [hSu_ne]
    ring
  have hW_mono : StrictMonoOn W (Icc (1 / 2) (3 / 4)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (1 / 2) (3 / 4))
      (fun u hu ↦ (hW_deriv u hu).continuousAt.continuousWithinAt) fun u hu ↦ ?_
    rw [interior_Icc] at hu
    rw [(hW_deriv u (Ioo_subset_Icc_self hu)).deriv]
    exact mul_pos (Real.exp_pos _) (by linarith [hu.1])
  have hW_half : W (1 / 2) = 0 := by
    dsimp only [W]
    rw [hP_half, neg_zero, Real.exp_zero, one_mul, hS_half_eq]
    field_simp [hc.ne']
    ring
  have hS_mono : StrictMonoOn S (Icc (1 / 2) (3 / 4)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (1 / 2) (3 / 4))
      (hS_cont.mono fun u hu ↦ Ioo_subset_Icc_self (hsub_oo hu)) fun u hu ↦ ?_
    rw [interior_Icc] at hu
    have huoo := hsub_oo (Ioo_subset_Icc_self hu)
    have hWu : W (1 / 2) < W u :=
      hW_mono (left_mem_Icc.mpr (by norm_num)) (Ioo_subset_Icc_self hu) hu.1
    rw [hW_half] at hWu
    have hdiff_pos : 0 < c * S u - u * (1 - u) := by
      by_contra hnot'
      push Not at hnot'
      have : W u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hnot'
      linarith
    rw [(hS_deriv huoo).deriv]
    have hSu_pos : 0 < S u := hS_pos huoo
    have hval : c - u * (1 - u) / S u = (c * S u - u * (1 - u)) / S u := by
      field_simp [hSu_pos.ne']
    rw [hval]
    exact div_pos hdiff_pos hSu_pos
  have hS_lt : S (1 / 2) < S (3 / 4) :=
    hS_mono (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num)) (by norm_num)
  have hS_le : S (3 / 4) ≤ S u₀ := hmax (by norm_num)
  linarith

end LogisticSteepness

/-! ### Non-vacuity witness -/

section Witness

/-- Concrete non-vacuity witness on the logistic reaction `s ↦ s * (1 - s)` at supercritical speed
`3 > 2`: `kppSupercriticalFront (fun s : ℝ ↦ s * (1 - s)) 3` is a traveling front of speed `3`
taking value `1 / 2` at `0` and satisfying `-φ'(s) < 1 / 12` everywhere on `ℝ`. -/
theorem logistic_supercriticalFront_witness :
    IsTravelingFront (fun s : ℝ ↦ s * (1 - s)) 3
        (kppSupercriticalFront (fun s : ℝ ↦ s * (1 - s)) 3) ∧
      kppSupercriticalFront (fun s : ℝ ↦ s * (1 - s)) 3 0 = 1 / 2 ∧
      ∀ s : ℝ, -deriv (kppSupercriticalFront (fun s : ℝ ↦ s * (1 - s)) 3) s < 1 / 12 := by
  have hf := isFisherKPP_logistic
  have hc : kppMinimalSpeed (fun s : ℝ ↦ s * (1 - s)) ≤ 3 := by
    rw [kppMinimalSpeed_logistic]
    norm_num
  have hfront := isTravelingFront_kppSupercriticalFront hf hc
  refine ⟨hfront, kppSupercriticalFront_zero hf hc, fun s ↦ ?_⟩
  have hbound := logistic_phaseSpeed_lt_one_div_four_mul (by norm_num : (0 : ℝ) < 3) hfront s
  linarith

end Witness

end FisherKPP
