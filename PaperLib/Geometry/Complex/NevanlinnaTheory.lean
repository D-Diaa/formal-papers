/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Nevanlinna.Counting
public import PaperLib.Analysis.Nevanlinna.LogDeriv
public import PaperLib.Analysis.Nevanlinna.Milloux
public import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
public import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Nevanlinna Defect Relation and Projective Value Distribution of Holomorphic Curves

This module develops Nevanlinna's defect and ramification theory for transcendental meromorphic
functions `f : ℂ → ℂ` together with the Cartan–Ahlfors–Shimizu First Main Theorem for holomorphic
curves into complex projective spaces, all proved unconditionally under standard Lean axioms from
`Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem` and
`PaperLib.Analysis.Nevanlinna.Milloux`.

## Main declarations

* `PaperLib.ValueDistribution.nevanlinnaDefect`, `PaperLib.ValueDistribution.truncatedDefect`,
  `PaperLib.ValueDistribution.ramificationDefect`: Nevanlinna deficiency `δ(a, f)`, total truncated
  deficiency `Θ(a, f)`, and ramification index `θ(a, f)` for `a : WithTop ℂ`.
* `PaperLib.ValueDistribution.exists_abs_characteristic_coe_sub_top_le`,
  `PaperLib.ValueDistribution.tendsto_characteristic_div_top`: quantitative First Main Theorem
  invariance `|T(r, a₀, f) - T(r, ∞, f)| ≤ C` and asymptotic ratio convergence
  `T(r, a, f) / T(r, ∞, f) → 1`.
* `PaperLib.ValueDistribution.nevanlinnaDefect_nonneg`,
  `PaperLib.ValueDistribution.ramificationDefect_nonneg`,
  `PaperLib.ValueDistribution.nevanlinnaDefect_add_ramificationDefect_le_truncatedDefect`,
  `PaperLib.ValueDistribution.truncatedDefect_le_one`,
  `PaperLib.ValueDistribution.nevanlinnaDefect_eq_liminf_proximity`: interval bounds
  `0 ≤ δ(a, f) ≤ δ(a, f) + θ(a, f) ≤ Θ(a, f) ≤ 1` and the proximity `liminf` representation of
  `δ(a, f)`.
* `PaperLib.ValueDistribution.sum_truncatedDefect_le_two`,
  `PaperLib.ValueDistribution.sum_nevanlinnaDefect_add_ramificationDefect_le_two`,
  `PaperLib.ValueDistribution.sum_nevanlinnaDefect_le_two`,
  `PaperLib.ValueDistribution.countable_pos_truncatedDefect`,
  `PaperLib.ValueDistribution.countable_pos_nevanlinnaDefect`: Nevanlinna's defect and ramification
  relations `∑ a ∈ S₀, Θ(a, f) ≤ 2` and countability of deficient values.
* `PaperLib.ValueDistribution.nevanlinnaDefect_exp_zero`,
  `PaperLib.ValueDistribution.nevanlinnaDefect_exp_top`,
  `PaperLib.ValueDistribution.nevanlinnaDefect_exp_zero_add_top`,
  `PaperLib.ValueDistribution.nevanlinnaDefect_exp_of_ne_zero`: exact sharpness benchmark on
  `Complex.exp` saturating `δ(0, exp) + δ(⊤, exp) = 2` with `δ(a₀, exp) = Θ(a₀, exp) = 0` for all
  `a₀ ≠ 0`.
* `PaperLib.ValueDistribution.curveCharacteristic`, `PaperLib.ValueDistribution.curveProximity`,
  `PaperLib.ValueDistribution.curveCounting`, `PaperLib.ValueDistribution.curveCharacteristic_smul`,
  `PaperLib.ValueDistribution.curveProximity_add_curveCounting_eq`,
  `PaperLib.ValueDistribution.liftEntireCurve`,
  `PaperLib.ValueDistribution.abs_curveCharacteristic_liftEntireCurve_sub_le`: projective
  gauge-invariant Cartan characteristic, hyperplane proximity and counting functions, Cartan's
  First Main Theorem for nowhere-vanishing holomorphic curves `f : ℂ → E`, and comparison with the
  scalar Nevanlinna characteristic on `liftEntireCurve g`.
-/

public section

noncomputable section

open Filter Function MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped BigOperators ENNReal Finset

namespace PaperLib.ValueDistribution

open _root_.ValueDistribution

/-! ### 1. Nevanlinna Defect, Truncated Defect, and Ramification Index -/

section Defects

/-- **Nevanlinna Deficiency** `δ(a, f) = 1 - limsup_{r → ∞} N(r, a, f) / T(r, ∞, f)` of a value
`a ∈ ℂ ∪ {∞}` for `f : ℂ → ℂ`. -/
def nevanlinnaDefect (f : ℂ → ℂ) (a : WithTop ℂ) : ℝ :=
  1 - limsup (fun r : ℝ ↦ logCounting f a r / characteristic f ⊤ r) atTop

/-- **Total Truncated Deficiency** `Θ(a, f) = 1 - limsup_{r → ∞} N̄(r, a, f) / T(r, ∞, f)` of a
value `a ∈ ℂ ∪ {∞}` for `f : ℂ → ℂ`. -/
def truncatedDefect (f : ℂ → ℂ) (a : WithTop ℂ) : ℝ :=
  1 - limsup (fun r : ℝ ↦ truncatedLogCounting f a r / characteristic f ⊤ r) atTop

/-- **Nevanlinna Ramification Index**
`θ(a, f) = liminf_{r → ∞} (N(r, a, f) - N̄(r, a, f)) / T(r, ∞, f)` of `a ∈ ℂ ∪ {∞}`. -/
def ramificationDefect (f : ℂ → ℂ) (a : WithTop ℂ) : ℝ :=
  liminf (fun r : ℝ ↦ (logCounting f a r - truncatedLogCounting f a r) / characteristic f ⊤ r)
    atTop

theorem nevanlinnaDefect_def (f : ℂ → ℂ) (a : WithTop ℂ) :
    nevanlinnaDefect f a =
      1 - limsup (fun r : ℝ ↦ logCounting f a r / characteristic f ⊤ r) atTop := by rfl

theorem truncatedDefect_def (f : ℂ → ℂ) (a : WithTop ℂ) :
    truncatedDefect f a =
      1 - limsup (fun r : ℝ ↦ truncatedLogCounting f a r / characteristic f ⊤ r) atTop := by rfl

theorem ramificationDefect_def (f : ℂ → ℂ) (a : WithTop ℂ) :
    ramificationDefect f a =
      liminf (fun r : ℝ ↦ (logCounting f a r - truncatedLogCounting f a r) / characteristic f ⊤ r)
        atTop := by rfl

/-- **Quantitative First Main Theorem at Finite Values**: for any meromorphic `f : ℂ → ℂ` and
`a₀ : ℂ`, there exists `C ≥ 0` such that `|characteristic f a₀ r - characteristic f ⊤ r| ≤ C` for
all `r : ℝ`. -/
theorem exists_abs_characteristic_coe_sub_top_le {f : ℂ → ℂ} (hf : Meromorphic f) (a₀ : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, |characteristic f a₀ r - characteristic f ⊤ r| ≤ C := by
  let g : ℂ → ℂ := f - fun _ ↦ a₀
  have hg : Meromorphic g := hf.fun_sub (Meromorphic.const a₀)
  have hchar_eq : ∀ r : ℝ, characteristic f a₀ r = characteristic g⁻¹ ⊤ r := fun r ↦ by
    simp only [characteristic, Pi.add_apply, proximity_coe_eq_proximity_sub_const_zero,
      logCounting_coe_eq_logCounting_sub_const_zero, proximity_inv, logCounting_inv, g]
  set C₁ := max |Real.log ‖g 0‖| |Real.log ‖meromorphicTrailingCoeffAt g 0‖|
  set C₂ := log⁺ ‖a₀‖ + Real.log 2
  have hC₁ : 0 ≤ C₁ := (abs_nonneg _).trans (le_max_left _ _)
  have hC₂ : 0 ≤ C₂ := add_nonneg posLog_nonneg (Real.log_nonneg one_le_two)
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun r ↦ ?_⟩
  rw [hchar_eq r]
  have hinv := characteristic_sub_characteristic_inv_le hg (R := r)
  have hshift : |characteristic f ⊤ r - characteristic g ⊤ r| ≤ C₂ :=
    abs_characteristic_sub_characteristic_shift_le hf (a₀ := a₀) (r := r)
  rw [abs_le] at hinv hshift ⊢
  constructor <;> linarith

/-- For any transcendental meromorphic `f` and any `a : WithTop ℂ`, the normalized characteristic
ratio `characteristic f a r / characteristic f ⊤ r` tends to `1` as `r → +∞`. -/
theorem tendsto_characteristic_div_top {f : ℂ → ℂ} (hf : IsTranscendental f) (a : WithTop ℂ) :
    Tendsto (fun r : ℝ ↦ characteristic f a r / characteristic f ⊤ r) atTop (𝓝 1) := by
  cases a with
  | top =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hf.2.1] with r hpos
    exact (div_self hpos.ne').symm
  | coe a₀ =>
    obtain ⟨C, _, hC⟩ := exists_abs_characteristic_coe_sub_top_le hf.meromorphic a₀
    have hzero : Tendsto (fun r : ℝ ↦
        (characteristic f a₀ r - characteristic f ⊤ r) / characteristic f ⊤ r) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun r ↦ C / characteristic f ⊤ r) ?_
        (tendsto_const_nhds.div_atTop hf.tendsto_characteristic_top_atTop)
      filter_upwards [hf.2.1] with r hpos
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
      exact div_le_div_of_nonneg_right (hC r) hpos.le
    have h1 := hzero.add (tendsto_const_nhds (x := (1 : ℝ)))
    rw [ zero_add ] at h1
    refine h1.congr' ?_
    filter_upwards [hf.2.1] with r hpos
    rw [sub_div, div_self hpos.ne', sub_add_cancel]

private lemma truncatedLogCounting_nonneg' {f : ℂ → ℂ} (a : WithTop ℂ) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ truncatedLogCounting f a r := by
  cases a with
  | top =>
    rw [truncatedLogCounting_top]
    exact Function.locallyFinsuppWithin.logCounting_truncate_nonneg (negPart_nonneg _) hr
  | coe a₀ =>
    rw [truncatedLogCounting_coe]
    exact Function.locallyFinsuppWithin.logCounting_truncate_nonneg (posPart_nonneg _) hr

private lemma logCounting_div_eventually_bounds {f : ℂ → ℂ} (hf : IsTranscendental f)
    (a : WithTop ℂ) :
    ∀ᶠ r : ℝ in atTop,
      0 ≤ truncatedLogCounting f a r / characteristic f ⊤ r ∧
      truncatedLogCounting f a r / characteristic f ⊤ r ≤
        logCounting f a r / characteristic f ⊤ r ∧
      logCounting f a r / characteristic f ⊤ r ≤ 2 ∧
      0 ≤ proximity f a r / characteristic f ⊤ r ∧
      proximity f a r / characteristic f ⊤ r ≤ 2 ∧
      0 ≤ (logCounting f a r - truncatedLogCounting f a r) / characteristic f ⊤ r ∧
      (logCounting f a r - truncatedLogCounting f a r) / characteristic f ⊤ r ≤ 2 := by
  have hlim := (tendsto_characteristic_div_top hf a).eventually (Iio_mem_nhds one_lt_two)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hf.2.1, hlim] with r hr1 hT hlt2
  have htr_nn : 0 ≤ truncatedLogCounting f a r := truncatedLogCounting_nonneg' a hr1
  have htr_le : truncatedLogCounting f a r ≤ logCounting f a r :=
    truncatedLogCounting_le (f := f) (a := a) hr1
  have hm_nn : 0 ≤ proximity f a r := proximity_nonneg (f := f) (a := a) r
  have : 0 ≤ logCounting f a r := logCounting_nonneg hr1
  have hchar : proximity f a r + logCounting f a r = characteristic f a r := rfl
  have hN_div_le : logCounting f a r / characteristic f ⊤ r ≤ 2 := by
    calc logCounting f a r / characteristic f ⊤ r
        ≤ characteristic f a r / characteristic f ⊤ r :=
          div_le_div_of_nonneg_right (by linarith) hT.le
      _ ≤ 2 := le_of_lt hlt2
  have hm_div_le : proximity f a r / characteristic f ⊤ r ≤ 2 := by
    calc proximity f a r / characteristic f ⊤ r
        ≤ characteristic f a r / characteristic f ⊤ r :=
          div_le_div_of_nonneg_right (by linarith) hT.le
      _ ≤ 2 := le_of_lt hlt2
  have hram_le : (logCounting f a r - truncatedLogCounting f a r) / characteristic f ⊤ r ≤ 2 := by
    calc (logCounting f a r - truncatedLogCounting f a r) / characteristic f ⊤ r
        ≤ logCounting f a r / characteristic f ⊤ r :=
          div_le_div_of_nonneg_right (by linarith) hT.le
      _ ≤ 2 := hN_div_le
  exact ⟨div_nonneg htr_nn hT.le, div_le_div_of_nonneg_right htr_le hT.le, hN_div_le,
    div_nonneg hm_nn hT.le, hm_div_le, div_nonneg (sub_nonneg.mpr htr_le) hT.le, hram_le⟩

/-- For any transcendental meromorphic `f` and `a : WithTop ℂ`, `0 ≤ nevanlinnaDefect f a`. -/
theorem nevanlinnaDefect_nonneg {f : ℂ → ℂ} (hf : IsTranscendental f) (a : WithTop ℂ) :
    0 ≤ nevanlinnaDefect f a := by
  rw [nevanlinnaDefect_def, sub_nonneg]
  have hb := logCounting_div_eventually_bounds hf a
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop
      (fun r : ℝ ↦ logCounting f a r / characteristic f ⊤ r) :=
    IsCoboundedUnder.of_frequently_ge (hb.mono fun _ h ↦ h.1.trans h.2.1).frequently
  have hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun r : ℝ ↦ characteristic f a r / characteristic f ⊤ r) :=
    isBoundedUnder_of_eventually_le <|
      (tendsto_characteristic_div_top hf a).eventually (Iic_mem_nhds one_lt_two)
  have hle : ∀ᶠ r : ℝ in atTop,
      logCounting f a r / characteristic f ⊤ r ≤
        characteristic f a r / characteristic f ⊤ r := by
    filter_upwards [hf.2.1] with r hT
    refine div_le_div_of_nonneg_right ?_ hT.le
    have hm : 0 ≤ proximity f a r := proximity_nonneg (f := f) (a := a) r
    change logCounting f a r ≤ proximity f a r + logCounting f a r
    linarith
  exact (limsup_le_limsup hle hcobdd hbdd).trans_eq (tendsto_characteristic_div_top hf a).limsup_eq

/-- For any transcendental meromorphic `f` and `a : WithTop ℂ`, `0 ≤ ramificationDefect f a`. -/
theorem ramificationDefect_nonneg {f : ℂ → ℂ} (hf : IsTranscendental f) (a : WithTop ℂ) :
    0 ≤ ramificationDefect f a := by
  rw [ramificationDefect_def]
  have hb := logCounting_div_eventually_bounds hf a
  refine le_liminf_of_le ?_ (hb.mono fun _ h ↦ h.2.2.2.2.2.1)
  exact IsCoboundedUnder.of_frequently_le (hb.mono fun _ h ↦ h.2.2.2.2.2.2).frequently

/-- **Hayman's Defect–Ramification Inequality**: for any transcendental meromorphic `f` and
`a : WithTop ℂ`, `nevanlinnaDefect f a + ramificationDefect f a ≤ truncatedDefect f a`. -/
theorem nevanlinnaDefect_add_ramificationDefect_le_truncatedDefect {f : ℂ → ℂ}
    (hf : IsTranscendental f) (a : WithTop ℂ) :
    nevanlinnaDefect f a + ramificationDefect f a ≤ truncatedDefect f a := by
  have hb := logCounting_div_eventually_bounds hf a
  let u : ℝ → ℝ := fun r ↦ truncatedLogCounting f a r / characteristic f ⊤ r
  let v : ℝ → ℝ :=
    fun r ↦ (logCounting f a r - truncatedLogCounting f a r) / characteristic f ⊤ r
  let w : ℝ → ℝ := fun r ↦ logCounting f a r / characteristic f ⊤ r
  have hu_le : IsBoundedUnder (· ≤ ·) atTop u :=
    isBoundedUnder_of_eventually_le (hb.mono fun _ h ↦ h.2.1.trans h.2.2.1)
  have hu_cobdd : IsCoboundedUnder (· ≤ ·) atTop u :=
    IsCoboundedUnder.of_frequently_ge (hb.mono fun _ h ↦ h.1).frequently
  have hv_le : IsBoundedUnder (· ≤ ·) atTop v :=
    isBoundedUnder_of_eventually_le (hb.mono fun _ h ↦ h.2.2.2.2.2.2)
  have hv_ge : IsBoundedUnder (· ≥ ·) atTop v :=
    isBoundedUnder_of_eventually_ge (hb.mono fun _ h ↦ h.2.2.2.2.2.1)
  have hsum : u + v = w := by
    ext r; simp only [Pi.add_apply, u, v, w]; ring
  have hadd := le_limsup_add hu_le hu_cobdd hv_le hv_ge
  rw [hsum] at hadd
  rw [nevanlinnaDefect_def, ramificationDefect_def, truncatedDefect_def]
  change (1 - limsup w atTop) + liminf v atTop ≤ 1 - limsup u atTop
  linarith

/-- For any transcendental meromorphic `f` and `a : WithTop ℂ`,
`nevanlinnaDefect f a ≤ truncatedDefect f a`. -/
theorem nevanlinnaDefect_le_truncatedDefect {f : ℂ → ℂ} (hf : IsTranscendental f)
    (a : WithTop ℂ) : nevanlinnaDefect f a ≤ truncatedDefect f a := by
  linarith [nevanlinnaDefect_add_ramificationDefect_le_truncatedDefect hf a,
    ramificationDefect_nonneg hf a]

/-- For any transcendental meromorphic `f` and `a : WithTop ℂ`, `0 ≤ truncatedDefect f a`. -/
theorem truncatedDefect_nonneg {f : ℂ → ℂ} (hf : IsTranscendental f) (a : WithTop ℂ) :
    0 ≤ truncatedDefect f a :=
  (nevanlinnaDefect_nonneg hf a).trans (nevanlinnaDefect_le_truncatedDefect hf a)

/-- For any transcendental meromorphic `f` and `a : WithTop ℂ`, `truncatedDefect f a ≤ 1`. -/
theorem truncatedDefect_le_one {f : ℂ → ℂ} (hf : IsTranscendental f) (a : WithTop ℂ) :
    truncatedDefect f a ≤ 1 := by
  rw [truncatedDefect_def]
  have hb := logCounting_div_eventually_bounds hf a
  have h0 : 0 ≤ limsup (fun r : ℝ ↦ truncatedLogCounting f a r / characteristic f ⊤ r) atTop :=
    le_limsup_of_frequently_le (hb.mono fun _ h ↦ h.1).frequently
      (isBoundedUnder_of_eventually_le (hb.mono fun _ h ↦ h.2.1.trans h.2.2.1))
  linarith

/-- For any transcendental meromorphic `f` and `a : WithTop ℂ`, `nevanlinnaDefect f a ≤ 1`. -/
theorem nevanlinnaDefect_le_one {f : ℂ → ℂ} (hf : IsTranscendental f) (a : WithTop ℂ) :
    nevanlinnaDefect f a ≤ 1 :=
  (nevanlinnaDefect_le_truncatedDefect hf a).trans (truncatedDefect_le_one hf a)

/-- **Proximity Representation of Nevanlinna Deficiency**: for any transcendental meromorphic `f`
and `a : WithTop ℂ`, `nevanlinnaDefect f a = liminf_{r → ∞} m(r, a, f) / T(r, ∞, f)`. -/
theorem nevanlinnaDefect_eq_liminf_proximity {f : ℂ → ℂ} (hf : IsTranscendental f)
    (a : WithTop ℂ) :
    nevanlinnaDefect f a =
      liminf (fun r : ℝ ↦ proximity f a r / characteristic f ⊤ r) atTop := by
  have hb := logCounting_div_eventually_bounds hf a
  let u : ℝ → ℝ := fun r ↦ logCounting f a r / characteristic f ⊤ r
  let v : ℝ → ℝ := fun r ↦ proximity f a r / characteristic f ⊤ r
  let s : ℝ → ℝ := fun r ↦ characteristic f a r / characteristic f ⊤ r
  have hsum : u + v = s := by
    ext r; simp only [Pi.add_apply, u, v, s, characteristic]; ring
  have hu_le : IsBoundedUnder (· ≤ ·) atTop u :=
    isBoundedUnder_of_eventually_le (hb.mono fun _ h ↦ h.2.2.1)
  have hu_ge : IsBoundedUnder (· ≥ ·) atTop u :=
    isBoundedUnder_of_eventually_ge (hb.mono fun _ h ↦ h.1.trans h.2.1)
  have hu_cobdd : IsCoboundedUnder (· ≤ ·) atTop u :=
    IsCoboundedUnder.of_frequently_ge (hb.mono fun _ h ↦ h.1.trans h.2.1).frequently
  have hv_le : IsBoundedUnder (· ≤ ·) atTop v :=
    isBoundedUnder_of_eventually_le (hb.mono fun _ h ↦ h.2.2.2.2.1)
  have hv_ge : IsBoundedUnder (· ≥ ·) atTop v :=
    isBoundedUnder_of_eventually_ge (hb.mono fun _ h ↦ h.2.2.2.1)
  have hv_cobdd_ge : IsCoboundedUnder (· ≥ ·) atTop v :=
    IsCoboundedUnder.of_frequently_le (hb.mono fun _ h ↦ h.2.2.2.2.1).frequently
  have h1 := le_limsup_add hu_le hu_cobdd hv_le hv_ge
  have h2 := liminf_add_le hu_ge hu_le hv_ge hv_cobdd_ge
  rw [hsum, (tendsto_characteristic_div_top hf a).limsup_eq] at h1
  rw [hsum, (tendsto_characteristic_div_top hf a).liminf_eq] at h2
  rw [nevanlinnaDefect_def]
  change 1 - limsup u atTop = liminf v atTop
  linarith

/-! ### 2. Nevanlinna's Defect Relation and Countability of Deficient Values -/

private theorem truncatedDefect_top_add_sum_le_two {f : ℂ → ℂ} (hf : IsTranscendental f)
    (S : Finset ℂ) :
    truncatedDefect f ⊤ + ∑ c ∈ S, truncatedDefect f c ≤ 2 := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set k : ℝ := (#S : ℝ) + 2
  have hk_pos : 0 < k := by positivity
  set η : ℝ := ε / k
  have hη : 0 < η := div_pos hε hk_pos
  let q : WithTop ℂ → ℝ → ℝ := fun b r ↦ truncatedLogCounting f b r / characteristic f ⊤ r
  have hq_ev : ∀ b : WithTop ℂ, ∀ᶠ r : ℝ in atTop, q b r < limsup (q b) atTop + η := fun b ↦ by
    have hb := logCounting_div_eventually_bounds hf b
    exact eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hη)
      (isBoundedUnder_of_eventually_le (hb.mono fun _ h ↦ h.2.1.trans h.2.2.1))
  have hfin_ev : ∀ T : Finset ℂ, ∀ᶠ r : ℝ in atTop, ∀ c ∈ T, q c r < limsup (q c) atTop + η := by
    classical
    intro T
    induction T using Finset.induction with
    | empty => exact Eventually.of_forall fun _ c hc ↦ False.elim (Finset.notMem_empty c hc)
    | insert a s _ ih =>
      exact ((hq_ev a).and ih).mono fun r hr c hc ↦
        (Finset.mem_insert.mp hc).elim (fun hca ↦ hca ▸ hr.1) (hr.2 c)
  have hS_ev := hfin_ev S
  obtain ⟨R, hR_small, hSMT⟩ := secondMainTheorem_isSmallError hf S
  obtain ⟨E, hE_dens, hE_bd⟩ := (isSmallError_def f R).mp hR_small
  obtain ⟨r, hr_notMem, hT_pos, hsmt_r, hR_r, hq_top, hq_S⟩ :=
    (hE_dens.frequently_notMem.and_eventually
      (hf.2.1.and (hSMT.and ((hE_bd η hη).and ((hq_ev ⊤).and hS_ev))))).exists
  have hR_le : R r ≤ η * characteristic f ⊤ r :=
    (le_abs_self (R r)).trans (hR_r hr_notMem)
  have hdiv_lo : ((#S : ℝ) - 1) - η ≤ q ⊤ r + ∑ c ∈ S, q c r := by
    have hmul : (((#S : ℝ) - 1) - η) * characteristic f ⊤ r ≤
        truncatedLogCounting f ⊤ r + ∑ c ∈ S, truncatedLogCounting f c r := by
      nlinarith
    have hdiv := (div_le_div_of_nonneg_right hmul hT_pos.le)
    rwa [mul_div_cancel_right₀ _ hT_pos.ne', add_div, Finset.sum_div] at hdiv
  have hsum_up : ∑ c ∈ S, q c r ≤ (∑ c ∈ S, limsup (q c) atTop) + (#S : ℝ) * η := by
    calc ∑ c ∈ S, q c r
        ≤ ∑ c ∈ S, (limsup (q c) atTop + η) :=
          Finset.sum_le_sum fun c hc ↦ (hq_S c hc).le
      _ = (∑ c ∈ S, limsup (q c) atTop) + (#S : ℝ) * η := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hdef_sum : truncatedDefect f ⊤ + ∑ c ∈ S, truncatedDefect f c =
      (1 + (#S : ℝ)) - (limsup (q ⊤) atTop + ∑ c ∈ S, limsup (q c) atTop) := by
    simp only [truncatedDefect_def, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, q]
    ring
  have hk_eta : ((#S : ℝ) + 2) * η = ε := mul_div_cancel₀ ε hk_pos.ne'
  linarith

/-- **Nevanlinna's Truncated Defect Relation**: for every transcendental meromorphic function
`f : ℂ → ℂ` and every finite set `S₀ : Finset (WithTop ℂ)`,
`∑ a ∈ S₀, truncatedDefect f a ≤ 2`. -/
theorem sum_truncatedDefect_le_two {f : ℂ → ℂ} (hf : IsTranscendental f)
    (S₀ : Finset (WithTop ℂ)) :
    ∑ a ∈ S₀, truncatedDefect f a ≤ 2 := by
  classical
  let S : Finset ℂ := S₀.biUnion (WithTop.recTopCoe ∅ fun c : ℂ ↦ ({c} : Finset ℂ))
  let T : Finset (WithTop ℂ) := insert ⊤ (S.image fun c : ℂ ↦ (c : WithTop ℂ))
  have hsub : S₀ ⊆ T := by
    intro a ha
    cases a with
    | top => exact Finset.mem_insert_self ⊤ _
    | coe c =>
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c, ?_, rfl⟩)
      exact Finset.mem_biUnion.mpr ⟨(c : WithTop ℂ), ha, Finset.mem_singleton_self c⟩
  have hle_T : ∑ a ∈ S₀, truncatedDefect f a ≤ ∑ a ∈ T, truncatedDefect f a :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ ↦ truncatedDefect_nonneg hf b
  have hnotMem : (⊤ : WithTop ℂ) ∉ S.image (fun c : ℂ ↦ (c : WithTop ℂ)) := by
    simp
  have hT_eq : ∑ a ∈ T, truncatedDefect f a =
      truncatedDefect f ⊤ + ∑ c ∈ S, truncatedDefect f c := by
    rw [Finset.sum_insert hnotMem,
      Finset.sum_image (fun x _ y _ hxy ↦ WithTop.coe_inj.mp hxy)]
  exact hle_T.trans (hT_eq.trans_le (truncatedDefect_top_add_sum_le_two hf S))

/-- **Nevanlinna's Defect and Ramification Relation**: for any transcendental meromorphic
`f : ℂ → ℂ` and `S₀ : Finset (WithTop ℂ)`,
`∑ a ∈ S₀, (nevanlinnaDefect f a + ramificationDefect f a) ≤ 2`. -/
theorem sum_nevanlinnaDefect_add_ramificationDefect_le_two {f : ℂ → ℂ} (hf : IsTranscendental f)
    (S₀ : Finset (WithTop ℂ)) :
    ∑ a ∈ S₀, (nevanlinnaDefect f a + ramificationDefect f a) ≤ 2 :=
  (Finset.sum_le_sum fun a _ ↦
    nevanlinnaDefect_add_ramificationDefect_le_truncatedDefect hf a).trans
    (sum_truncatedDefect_le_two hf S₀)

/-- **Nevanlinna's Defect Relation**: for every transcendental meromorphic function `f : ℂ → ℂ`
and every finite set `S₀ : Finset (WithTop ℂ)`, `∑ a ∈ S₀, nevanlinnaDefect f a ≤ 2`. -/
theorem sum_nevanlinnaDefect_le_two {f : ℂ → ℂ} (hf : IsTranscendental f)
    (S₀ : Finset (WithTop ℂ)) :
    ∑ a ∈ S₀, nevanlinnaDefect f a ≤ 2 :=
  (Finset.sum_le_sum fun a _ ↦ nevanlinnaDefect_le_truncatedDefect hf a).trans
    (sum_truncatedDefect_le_two hf S₀)

/-- Quantitative threshold corollary: if every `a ∈ S₀` has `ε ≤ truncatedDefect f a`, then
`(#S₀ : ℝ) * ε ≤ 2`. -/
theorem card_mul_le_two_of_le_truncatedDefect {f : ℂ → ℂ} (hf : IsTranscendental f)
    {S₀ : Finset (WithTop ℂ)} {ε : ℝ} (hε : ∀ a ∈ S₀, ε ≤ truncatedDefect f a) :
    (#S₀ : ℝ) * ε ≤ 2 := by
  calc (#S₀ : ℝ) * ε = ∑ _a ∈ S₀, ε := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ S₀, truncatedDefect f a := Finset.sum_le_sum hε
    _ ≤ 2 := sum_truncatedDefect_le_two hf S₀

/-- For any `ε > 0`, the set `{a : WithTop ℂ | ε ≤ truncatedDefect f a}` is finite. -/
theorem finite_ge_truncatedDefect {f : ℂ → ℂ} (hf : IsTranscendental f) {ε : ℝ} (hε : 0 < ε) :
    {a : WithTop ℂ | ε ≤ truncatedDefect f a}.Finite := by
  by_contra hinf
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  obtain ⟨S₀, hS₀_sub, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf m
  have h1 : (m : ℝ) * ε ≤ 2 := by
    rw [← hcard]
    exact card_mul_le_two_of_le_truncatedDefect hf fun a ha ↦ hS₀_sub ha
  have h2 : 2 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
  linarith

/-- **Countability of Truncated Deficient Values**: for any transcendental meromorphic `f`, at
most countably many values `a ∈ ℂ ∪ {∞}` satisfy `0 < Θ(a, f)`. -/
theorem countable_pos_truncatedDefect {f : ℂ → ℂ} (hf : IsTranscendental f) :
    {a : WithTop ℂ | 0 < truncatedDefect f a}.Countable := by
  have heq : {a : WithTop ℂ | 0 < truncatedDefect f a} =
      ⋃ n : ℕ, {a : WithTop ℂ | (1 / ((n : ℝ) + 1)) ≤ truncatedDefect f a} := by
    ext a
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hpos
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / truncatedDefect f a)
      refine ⟨n, ?_⟩
      have hn1 : 1 < ((n : ℝ) + 1) * truncatedDefect f a :=
        (div_lt_iff₀ hpos).mp (by linarith)
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    · rintro ⟨n, hn⟩
      exact (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)).trans_le hn
  rw [heq]
  exact countable_iUnion fun n ↦ (finite_ge_truncatedDefect hf (by positivity)).countable

/-- **Countability of Nevanlinna Deficient Values**: for any transcendental meromorphic `f`, at
most countably many values `a ∈ ℂ ∪ {∞}` satisfy `0 < δ(a, f)`. -/
theorem countable_pos_nevanlinnaDefect {f : ℂ → ℂ} (hf : IsTranscendental f) :
    {a : WithTop ℂ | 0 < nevanlinnaDefect f a}.Countable :=
  (countable_pos_truncatedDefect hf).mono fun a (ha : 0 < nevanlinnaDefect f a) ↦
    ha.trans_le (nevanlinnaDefect_le_truncatedDefect hf a)

/-! ### 3. Omitted Values and Exact Sharpness Benchmark on `Complex.exp` -/

/-- Whenever `logCounting f a = 0`, both `nevanlinnaDefect f a = 1` and
`truncatedDefect f a = 1` (assuming `hf : IsTranscendental f`). -/
theorem nevanlinnaDefect_eq_one_of_logCounting_eq_zero {f : ℂ → ℂ} (hf : IsTranscendental f)
    {a : WithTop ℂ} (hN : logCounting f a = 0) :
    nevanlinnaDefect f a = 1 ∧ truncatedDefect f a = 1 := by
  have h1 : nevanlinnaDefect f a = 1 := by
    rw [nevanlinnaDefect_def, hN]
    simp
  exact ⟨h1, le_antisymm (truncatedDefect_le_one hf a)
    (h1 ▸ nevanlinnaDefect_le_truncatedDefect hf a)⟩

/-- Every transcendental entire function (`Differentiable ℂ f`) has defect `1` at `⊤`. -/
theorem nevanlinnaDefect_eq_one_of_differentiable_top {f : ℂ → ℂ} (hf_diff : Differentiable ℂ f)
    (hf : IsTranscendental f) :
    nevanlinnaDefect f ⊤ = 1 ∧ truncatedDefect f ⊤ = 1 := by
  refine nevanlinnaDefect_eq_one_of_logCounting_eq_zero hf ?_
  have hneg : (divisor f univ)⁻ = 0 := by
    ext z
    simp only [Function.locallyFinsuppWithin.negPart_apply, Function.locallyFinsuppWithin.coe_zero,
      Pi.zero_apply, negPart_eq_zero]
    rw [divisor_apply hf.meromorphic.meromorphicOn (mem_univ z)]
    exact WithTop.untop₀_nonneg.mpr (hf_diff.analyticAt z).meromorphicOrderAt_nonneg
  rw [logCounting_top, hneg, map_zero]

/-- If a transcendental entire function `f` omits `a₀ : ℂ` (`∀ z, f z ≠ a₀`), then
`nevanlinnaDefect f a₀ = 1` and `truncatedDefect f a₀ = 1`. -/
theorem nevanlinnaDefect_eq_one_of_differentiable_ne {f : ℂ → ℂ} (hf_diff : Differentiable ℂ f)
    (hf : IsTranscendental f) {a₀ : ℂ} (hne : ∀ z : ℂ, f z ≠ a₀) :
    nevanlinnaDefect f a₀ = 1 ∧ truncatedDefect f a₀ = 1 := by
  refine nevanlinnaDefect_eq_one_of_logCounting_eq_zero hf ?_
  have hdiv : divisor (fun z ↦ f z - a₀) univ = 0 := by
    ext z
    have han : AnalyticAt ℂ (fun w ↦ f w - a₀) z := (hf_diff.analyticAt z).sub analyticAt_const
    have hord : meromorphicOrderAt (fun w ↦ f w - a₀) z = 0 := by
      rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr (hne z))]
      rfl
    rw [divisor_apply (hf.meromorphic.fun_sub (Meromorphic.const a₀)).meromorphicOn (mem_univ z),
      hord]
    rfl
  rw [logCounting_coe, hdiv, posPart_zero, map_zero]

@[simp, grind =]
theorem nevanlinnaDefect_exp_top : nevanlinnaDefect Complex.exp ⊤ = 1 :=
  (nevanlinnaDefect_eq_one_of_differentiable_top Complex.differentiable_exp isTranscendental_exp).1

@[simp, grind =]
theorem truncatedDefect_exp_top : truncatedDefect Complex.exp ⊤ = 1 :=
  (nevanlinnaDefect_eq_one_of_differentiable_top Complex.differentiable_exp isTranscendental_exp).2

@[simp, grind =]
theorem nevanlinnaDefect_exp_zero : nevanlinnaDefect Complex.exp 0 = 1 :=
  (nevanlinnaDefect_eq_one_of_differentiable_ne Complex.differentiable_exp isTranscendental_exp
    Complex.exp_ne_zero).1

@[simp, grind =]
theorem truncatedDefect_exp_zero : truncatedDefect Complex.exp 0 = 1 :=
  (nevanlinnaDefect_eq_one_of_differentiable_ne Complex.differentiable_exp isTranscendental_exp
    Complex.exp_ne_zero).2

/-- **Sharpness of Nevanlinna's Defect Relation on `Complex.exp`**: the sum of deficiencies at `0`
and `⊤` equals `2`, saturating the universal upper bound `≤ 2`. -/
theorem nevanlinnaDefect_exp_zero_add_top :
    nevanlinnaDefect Complex.exp 0 + nevanlinnaDefect Complex.exp ⊤ = 2 := by
  rw [nevanlinnaDefect_exp_zero, nevanlinnaDefect_exp_top]; norm_num

/-- For every nonzero complex value `a₀ ≠ 0`, `truncatedDefect Complex.exp a₀ = 0`. -/
theorem truncatedDefect_exp_of_ne_zero {a₀ : ℂ} (ha₀ : a₀ ≠ 0) :
    truncatedDefect Complex.exp a₀ = 0 := by
  classical
  let S₀ : Finset (WithTop ℂ) := {0, ⊤, (a₀ : WithTop ℂ)}
  have h0top : (0 : WithTop ℂ) ≠ ⊤ := WithTop.coe_ne_top
  have h0a : (0 : WithTop ℂ) ≠ (a₀ : WithTop ℂ) := fun h ↦ ha₀ (WithTop.coe_inj.mp h).symm
  have htopa : (⊤ : WithTop ℂ) ≠ (a₀ : WithTop ℂ) := WithTop.top_ne_coe
  have hsum_le := sum_truncatedDefect_le_two isTranscendental_exp S₀
  have hsum_eq : ∑ b ∈ S₀, truncatedDefect Complex.exp b =
      truncatedDefect Complex.exp 0 + truncatedDefect Complex.exp ⊤ +
        truncatedDefect Complex.exp a₀ := by
    dsimp only [S₀]
    rw [Finset.sum_insert (by simp [h0top, h0a]), Finset.sum_insert (by simp [htopa]),
      Finset.sum_singleton]
    ring
  rw [hsum_eq, truncatedDefect_exp_zero, truncatedDefect_exp_top] at hsum_le
  exact le_antisymm (by linarith) (truncatedDefect_nonneg isTranscendental_exp a₀)

/-- For every nonzero complex value `a₀ ≠ 0`, `nevanlinnaDefect Complex.exp a₀ = 0`. -/
theorem nevanlinnaDefect_exp_of_ne_zero {a₀ : ℂ} (ha₀ : a₀ ≠ 0) :
    nevanlinnaDefect Complex.exp a₀ = 0 :=
  le_antisymm
    ((nevanlinnaDefect_le_truncatedDefect isTranscendental_exp a₀).trans_eq
      (truncatedDefect_exp_of_ne_zero ha₀))
    (nevanlinnaDefect_nonneg isTranscendental_exp a₀)

end Defects

/-! ### 4. Cartan–Ahlfors–Shimizu Value Distribution of Projective Holomorphic Curves -/

section HolomorphicCurves

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **Cartan Characteristic Function** `T_f(r) = (2π)⁻¹ ∫₀^{2π} log ‖f(r e^{iθ})‖ dθ - log ‖f(0)‖`
of a reduced holomorphic curve `f : ℂ → E` into `ℙ(E)`. -/
@[expose]
def curveCharacteristic (f : ℂ → E) (r : ℝ) : ℝ :=
  circleAverage (fun z ↦ Real.log ‖f z‖) 0 r - Real.log ‖f 0‖

/-- **Hyperplane Proximity Function**
`m_f(r, H_α) = (2π)⁻¹ ∫₀^{2π} log (‖α‖ ‖f(r e^{iθ})‖ / ‖⟪α, f(r e^{iθ})⟫‖) dθ` measuring how
closely the projective curve `[f]` approaches the hyperplane `⟪α, ·⟫ = 0`. -/
@[expose]
def curveProximity (f : ℂ → E) (α : E) (r : ℝ) : ℝ :=
  circleAverage (fun z ↦ Real.log (‖α‖ * ‖f z‖ / ‖inner ℂ α (f z)‖)) 0 r

/-- **Hyperplane Counting Function** `N_f(r, H_α) = logCounting (z ↦ ⟪α, f(z)⟫) 0 r` counting the
intersection multiplicities of `f` with the hyperplane `⟪α, ·⟫ = 0` inside `closedBall 0 |r|`. -/
@[expose]
def curveCounting (f : ℂ → E) (α : E) (r : ℝ) : ℝ :=
  logCounting (fun z ↦ inner ℂ α (f z)) 0 r

omit [InnerProductSpace ℂ E] in
@[simp, grind =]
theorem curveCharacteristic_zero (f : ℂ → E) : curveCharacteristic f 0 = 0 := by
  simp [curveCharacteristic]

@[simp, grind =]
theorem curveCounting_zero (f : ℂ → E) (α : E) : curveCounting f α 0 = 0 := by
  simp [curveCounting]

/-- **Unitary Invariance of the Cartan Characteristic**: composing `f` with any complex linear
isometry `U : E →ₗᵢ[ℂ] F` leaves `curveCharacteristic` strictly unchanged. -/
theorem curveCharacteristic_comp_linearIsometry (U : E →ₗᵢ[ℂ] F) (f : ℂ → E) (r : ℝ) :
    curveCharacteristic (fun z ↦ U (f z)) r = curveCharacteristic f r := by
  simp [curveCharacteristic, U.norm_map]

/-- **Unitary Invariance of Hyperplane Proximity**: applying a unitary equivalence
`U : E ≃ₗᵢ[ℂ] F` to both the curve `f` and hyperplane normal `α` preserves `curveProximity`. -/
theorem curveProximity_comp_linearIsometryEquiv (U : E ≃ₗᵢ[ℂ] F) (f : ℂ → E) (α : E) (r : ℝ) :
    curveProximity (fun z ↦ U (f z)) (U α) r = curveProximity f α r := by
  simp [curveProximity, U.norm_map, U.inner_map_map]

/-- **Unitary Invariance of Hyperplane Counting**: applying a unitary equivalence
`U : E ≃ₗᵢ[ℂ] F` to both `f` and `α` preserves `curveCounting`. -/
theorem curveCounting_comp_linearIsometryEquiv (U : E ≃ₗᵢ[ℂ] F) (f : ℂ → E) (α : E) (r : ℝ) :
    curveCounting (fun z ↦ U (f z)) (U α) r = curveCounting f α r := by
  simp [curveCounting, U.inner_map_map]

/-- **Cauchy–Schwarz Non-Negativity of Hyperplane Proximity**: `0 ≤ curveProximity f α r` holds
unconditionally for every `f : ℂ → E`, `α : E`, and `r : ℝ`. -/
theorem curveProximity_nonneg (f : ℂ → E) (α : E) (r : ℝ) : 0 ≤ curveProximity f α r := by
  rw [curveProximity]
  refine circleAverage_nonneg_of_nonneg fun z _ ↦ ?_
  rcases eq_or_lt_of_le (norm_nonneg (inner ℂ α (f z))) with h0 | hpos
  · rw [← h0, div_zero, Real.log_zero]
  · exact Real.log_nonneg ((one_le_div hpos).mpr (norm_inner_le_norm α (f z)))

private lemma circleIntegrable_log_norm_of_continuous_ne_zero {G : Type*} [NormedAddCommGroup G]
    {u : ℂ → G} (hu : Continuous u) (hne : ∀ z : ℂ, u z ≠ 0) (r : ℝ) :
    CircleIntegrable (fun z ↦ Real.log ‖u z‖) 0 r := by
  unfold CircleIntegrable
  refine Continuous.intervalIntegrable ?_ 0 (2 * Real.pi)
  exact Continuous.log (hu.norm.comp (continuous_circleMap 0 r))
    fun θ ↦ norm_ne_zero_iff.mpr (hne _)

/-- **Projective Gauge Invariance of the Cartan Characteristic**: multiplying a nowhere-vanishing
continuous curve `f : ℂ → E` by any nowhere-vanishing entire function `h : ℂ → ℂ` leaves
`curveCharacteristic` strictly unchanged for every radius `r : ℝ`. -/
theorem curveCharacteristic_smul {h : ℂ → ℂ} (hh : Differentiable ℂ h) (hh0 : ∀ z : ℂ, h z ≠ 0)
    {f : ℂ → E} (hf : Continuous f) (hf0 : ∀ z : ℂ, f z ≠ 0) (r : ℝ) :
    curveCharacteristic (fun z ↦ h z • f z) r = curveCharacteristic f r := by
  have hint_h : CircleIntegrable (fun z ↦ Real.log ‖h z‖) 0 r :=
    circleIntegrable_log_norm_of_continuous_ne_zero hh.continuous hh0 r
  have hint_f : CircleIntegrable (fun z ↦ Real.log ‖f z‖) 0 r :=
    circleIntegrable_log_norm_of_continuous_ne_zero hf hf0 r
  have hlog : (fun z ↦ Real.log ‖h z • f z‖) =
      (fun z ↦ Real.log ‖h z‖) + (fun z ↦ Real.log ‖f z‖) := by
    ext z
    simp only [Pi.add_apply]
    rw [norm_smul, Real.log_mul (norm_ne_zero_iff.mpr (hh0 z)) (norm_ne_zero_iff.mpr (hf0 z))]
  have han_h : AnalyticOnNhd ℂ h (closedBall 0 |r|) :=
    (hh.differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ _)
  have havg_h : circleAverage (fun z ↦ Real.log ‖h z‖) 0 r = Real.log ‖h 0‖ :=
    han_h.circleAverage_log_norm_of_ne_zero fun z _ ↦ hh0 z
  rw [curveCharacteristic, curveCharacteristic, hlog, circleAverage_add hint_h hint_f, havg_h,
    norm_smul, Real.log_mul (norm_ne_zero_iff.mpr (hh0 0)) (norm_ne_zero_iff.mpr (hf0 0))]
  ring

/-- **Cartan's First Main Theorem for Holomorphic Curves**: for any nowhere-vanishing holomorphic
curve `f : ℂ → E` (`Differentiable ℂ f`, `∀ z, f z ≠ 0`), any nonzero hyperplane vector `α : E`
not containing `[f(0)]` (`inner ℂ α (f 0) ≠ 0`), and every radius `r : ℝ`,
`curveProximity f α r + curveCounting f α r =
  curveCharacteristic f r + Real.log (‖α‖ * ‖f 0‖ / ‖inner ℂ α (f 0)‖)`. -/
theorem curveProximity_add_curveCounting_eq {f : ℂ → E} (hf : Differentiable ℂ f)
    (hf0 : ∀ z : ℂ, f z ≠ 0) {α : E} (hα : α ≠ 0) (h0 : inner ℂ α (f 0) ≠ 0) (r : ℝ) :
    curveProximity f α r + curveCounting f α r =
      curveCharacteristic f r + Real.log (‖α‖ * ‖f 0‖ / ‖inner ℂ α (f 0)‖) := by
  by_cases hr : r = 0
  · subst hr
    simp [curveProximity]
  · let g : ℂ → ℂ := fun z ↦ inner ℂ α (f z)
    have hg_diff : Differentiable ℂ g := (innerSL ℂ α).differentiable.comp hf
    have hg_an : AnalyticOnNhd ℂ g univ := hg_diff.differentiableOn.analyticOnNhd isOpen_univ
    have hg_mero : Meromorphic g := fun z ↦ (hg_an z trivial).meromorphicAt
    have hg_top0 : logCounting g ⊤ = 0 := by
      have hneg : (divisor g univ)⁻ = 0 := by
        ext z
        simp only [Function.locallyFinsuppWithin.negPart_apply,
          Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply, negPart_eq_zero]
        rw [divisor_apply hg_mero.meromorphicOn (mem_univ z)]
        exact WithTop.untop₀_nonneg.mpr (hg_an z trivial).meromorphicOrderAt_nonneg
      rw [logCounting_top, hneg, map_zero]
    have htrail : meromorphicTrailingCoeffAt g 0 = g 0 :=
      (hg_an 0 trivial).meromorphicTrailingCoeffAt_of_ne_zero h0
    have hjensen : circleAverage (fun z ↦ Real.log ‖g z‖) 0 r - curveCounting f α r =
        Real.log ‖g 0‖ := by
      have h1 := characteristic_sub_characteristic_inv_of_ne_zero hg_mero hr
      have h2 := congrFun (characteristic_sub_characteristic_inv hg_mero) r
      rw [Pi.sub_apply] at h2
      rw [h2, Pi.sub_apply, log_counting_zero_sub_logCounting_top, Pi.sub_apply, hg_top0,
        Pi.zero_apply, sub_zero, htrail] at h1
      exact h1
    have hcod : (fun z ↦ Real.log (‖α‖ * ‖f z‖ / ‖g z‖)) =ᶠ[codiscreteWithin (sphere 0 |r|)]
        ((fun _ : ℂ ↦ Real.log ‖α‖) + fun z ↦ Real.log ‖f z‖) - fun z ↦ Real.log ‖g z‖ := by
      have hmem : g ⁻¹' {0}ᶜ ∈ codiscreteWithin (sphere (0 : ℂ) |r|) :=
        codiscreteWithin_mono (subset_univ _) (hg_an.preimage_zero_mem_codiscrete h0)
      filter_upwards [hmem] with z hgz
      have hgz' : g z ≠ 0 := by simpa using hgz
      simp only [Pi.sub_apply, Pi.add_apply]
      rw [Real.log_div (mul_ne_zero (norm_ne_zero_iff.mpr hα) (norm_ne_zero_iff.mpr (hf0 z)))
        (norm_ne_zero_iff.mpr hgz'),
        Real.log_mul (norm_ne_zero_iff.mpr hα) (norm_ne_zero_iff.mpr (hf0 z))]
    have hint_c : CircleIntegrable (fun _ : ℂ ↦ Real.log ‖α‖) 0 r :=
      circleIntegrable_const (Real.log ‖α‖) 0 r
    have hint_f : CircleIntegrable (fun z ↦ Real.log ‖f z‖) 0 r :=
      circleIntegrable_log_norm_of_continuous_ne_zero hf.continuous hf0 r
    have hint_g : CircleIntegrable (fun z ↦ Real.log ‖g z‖) 0 r :=
      (hg_an.mono (subset_univ _)).meromorphicOn.circleIntegrable_log_norm
    have hprox : curveProximity f α r =
        Real.log ‖α‖ + circleAverage (fun z ↦ Real.log ‖f z‖) 0 r -
          circleAverage (fun z ↦ Real.log ‖g z‖) 0 r := by
      rw [curveProximity, circleAverage_congr_codiscreteWithin hcod hr,
        circleAverage_sub (hint_c.add hint_f) hint_g, circleAverage_add hint_c hint_f,
        circleAverage_const]
    have hlog0 : Real.log (‖α‖ * ‖f 0‖ / ‖g 0‖) =
        Real.log ‖α‖ + Real.log ‖f 0‖ - Real.log ‖g 0‖ := by
      rw [Real.log_div (mul_ne_zero (norm_ne_zero_iff.mpr hα) (norm_ne_zero_iff.mpr (hf0 0)))
        (norm_ne_zero_iff.mpr h0),
        Real.log_mul (norm_ne_zero_iff.mpr hα) (norm_ne_zero_iff.mpr (hf0 0))]
    change curveProximity f α r + curveCounting f α r =
      curveCharacteristic f r + Real.log (‖α‖ * ‖f 0‖ / ‖g 0‖)
    rw [hprox, curveCharacteristic, hlog0]
    linarith

/-- Homogeneous lift `z ↦ (1, g z) ∈ EuclideanSpace ℂ (Fin 2)` of a scalar function `g : ℂ → ℂ`
to a nowhere-vanishing curve in `ℂ²`. -/
@[expose]
def liftEntireCurve (g : ℂ → ℂ) (z : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![1, g z]

theorem norm_sq_liftEntireCurve (g : ℂ → ℂ) (z : ℂ) :
    ‖liftEntireCurve g z‖ ^ 2 = 1 + ‖g z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [liftEntireCurve]

theorem liftEntireCurve_ne_zero (g : ℂ → ℂ) (z : ℂ) : liftEntireCurve g z ≠ 0 := by
  intro h0
  have hsq := norm_sq_liftEntireCurve g z
  rw [h0, norm_zero, sq, mul_zero] at hsq
  linarith [sq_nonneg ‖g z‖]

theorem one_le_norm_liftEntireCurve (g : ℂ → ℂ) (z : ℂ) : 1 ≤ ‖liftEntireCurve g z‖ := by
  rw [← sq_le_sq₀ zero_le_one (norm_nonneg _), norm_sq_liftEntireCurve]
  linarith [sq_nonneg ‖g z‖]

/-- **Comparison of Cartan and Nevanlinna Characteristics**: for any entire function `g : ℂ → ℂ`
(`Differentiable ℂ g`) and every `r : ℝ`,
`|curveCharacteristic (liftEntireCurve g) r + Real.log ‖liftEntireCurve g 0‖ -
  characteristic g ⊤ r| ≤ Real.log 2`. -/
theorem abs_curveCharacteristic_liftEntireCurve_sub_le {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (r : ℝ) :
    |curveCharacteristic (liftEntireCurve g) r + Real.log ‖liftEntireCurve g 0‖ -
        characteristic g ⊤ r| ≤ Real.log 2 := by
  have hg_an : AnalyticOnNhd ℂ g univ := hg.differentiableOn.analyticOnNhd isOpen_univ
  have hg_mero : Meromorphic g := fun z ↦ (hg_an z trivial).meromorphicAt
  have hchar_eq : characteristic g ⊤ r = proximity g ⊤ r := by
    have hneg : (divisor g univ)⁻ = 0 := by
      ext z
      simp only [Function.locallyFinsuppWithin.negPart_apply,
        Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply, negPart_eq_zero]
      rw [divisor_apply hg_mero.meromorphicOn (mem_univ z)]
      exact WithTop.untop₀_nonneg.mpr (hg_an z trivial).meromorphicOrderAt_nonneg
    simp [characteristic, logCounting_top, hneg]
  have hcont_lift : Continuous (liftEntireCurve g) := by
    change Continuous ((WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)).symm ∘ fun z ↦ ![1, g z])
    refine ContinuousLinearMap.continuous
      (LinearMap.toContinuousLinearMap (WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)).symm.toLinearMap)
      |>.comp ?_
    exact continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const; exact hg.continuous]
  have hint_lift : CircleIntegrable (fun z ↦ Real.log ‖liftEntireCurve g z‖) 0 r :=
    circleIntegrable_log_norm_of_continuous_ne_zero hcont_lift (liftEntireCurve_ne_zero g) r
  have hint_pos : CircleIntegrable (fun z ↦ log⁺ ‖g z‖) 0 r :=
    (hg_an.mono (subset_univ _)).meromorphicOn.circleIntegrable_posLog_norm
  have hpt_lo : ∀ z : ℂ, log⁺ ‖g z‖ ≤ Real.log ‖liftEntireCurve g z‖ := fun z ↦ by
    have h1 : 1 ≤ ‖liftEntireCurve g z‖ := one_le_norm_liftEntireCurve g z
    have hge : ‖g z‖ ≤ ‖liftEntireCurve g z‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_liftEntireCurve]
      linarith
    rcases le_or_gt ‖g z‖ 1 with hle1 | hgt1
    · rw [(posLog_eq_zero_iff ‖g z‖).mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact hle1)]
      exact Real.log_nonneg h1
    · rw [posLog_eq_log (by rw [abs_of_nonneg (norm_nonneg _)]; exact hgt1.le)]
      exact Real.log_le_log (zero_lt_one.trans hgt1) hge
  have hpt_up : ∀ z : ℂ, Real.log ‖liftEntireCurve g z‖ ≤ log⁺ ‖g z‖ + Real.log 2 := fun z ↦ by
    have hpos_lift : 0 < ‖liftEntireCurve g z‖ :=
      zero_lt_one.trans_le (one_le_norm_liftEntireCurve g z)
    have hle_add : ‖liftEntireCurve g z‖ ≤ 1 + ‖g z‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sq_liftEntireCurve]
      nlinarith [norm_nonneg (g z)]
    rcases le_or_gt ‖g z‖ 1 with hle1 | hgt1
    · rw [(posLog_eq_zero_iff ‖g z‖).mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact hle1),
        zero_add]
      exact Real.log_le_log hpos_lift (by linarith)
    · rw [posLog_eq_log (by rw [abs_of_nonneg (norm_nonneg _)]; exact hgt1.le),
        ← Real.log_mul (zero_lt_one.trans hgt1).ne' two_ne_zero]
      exact Real.log_le_log hpos_lift (by linarith)
  rw [curveCharacteristic, sub_add_cancel, hchar_eq, proximity_top, abs_le]
  constructor
  · have hlo := circleAverage_mono hint_pos hint_lift fun z _ ↦ hpt_lo z
    linarith [Real.log_nonneg one_le_two]
  · have hup := circleAverage_mono hint_lift
      (hint_pos.add (circleIntegrable_const (Real.log 2) 0 r))
      fun z _ ↦ hpt_up z
    rw [circleAverage_add hint_pos (circleIntegrable_const (Real.log 2) 0 r),
      circleAverage_const] at hup
    linarith

end HolomorphicCurves

end PaperLib.ValueDistribution
