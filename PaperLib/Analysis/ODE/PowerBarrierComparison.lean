/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Piecewise Power-Barrier ODE Comparison and Weighted Minimum Interpolation

This module develops the general piecewise power-barrier differential comparison framework:

1. **Piecewise power-barrier rate and antiderivative**: for parameters `d > 0` and `r₀ > 0`,
   the rate `ODE.powerBarrierRate d r₀ s = max (s ^ (4 / 3) / d ^ (8 / 3)) (r₀ ^ (-4))` and its
   improper reciprocal integral `ODE.powerBarrierPhi d r₀ y = ∫ s in Ioi y, ...`,
   with integrability, closed forms above and below `d ^ 2 / r₀ ^ 3`, positivity, continuity,
   strict antitonicity, limit at `+∞`, derivatives, an explicit lower bound on `Φ`, and an
   upper bound on `y`.
2. **Differential comparison inequalities**: compact-interval comparison
   (`ODE.powerBarrierPhi_comp_ge_of_deriv_le`) and half-open-interval comparison with passage
   `τ ↓ 0` (`ODE.bddAbove_of_powerBarrier_ode`), yielding uniform upper bounds on nonnegative
   solutions of `E'(t) ≤ A * Fsq(t) * powerBarrierRate d r₀ (E t)` whenever
   `A * I₀ < powerBarrierPhi d r₀ (E 0)`.
3. **Weighted minimum interpolation**: the two-thirds/one-third minimum-interpolation inequality
   `min A B ≤ A ^ (2 / 3) * B ^ (1 / 3)` (`ODE.min_le_rpow_two_thirds_mul_one_third`) for
   nonnegative reals.
4. **Positive evaluations and blow-up sharpness witness**: explicit evaluations at `(1, 1, 1)` and
   `(1, 1, 0)` (`ODE.powerBarrierPhi_one_one_one`, `ODE.powerBarrierPhi_one_one_zero`), and the
   exact finite-time blow-up solution `t ↦ (1 - t / 3) ^ (-3)` showing that the strict threshold
   `A * I₀ < powerBarrierPhi d r₀ (E 0)` cannot be relaxed to `≤`
   (`ODE.exists_powerBarrier_blowup_sharpness`).

## Main declarations

* `ODE.powerBarrierRate`, `ODE.powerBarrierRate_def`
* `ODE.powerBarrierPhi`, `ODE.powerBarrierPhi_def`
* `ODE.integrableOn_inv_powerBarrierRate`
* `ODE.powerBarrierPhi_eq_of_ge`, `ODE.powerBarrierPhi_eq_of_le`
* `ODE.powerBarrierPhi_pos`, `ODE.continuousOn_powerBarrierPhi`,
  `ODE.strictAntiOn_powerBarrierPhi`, `ODE.tendsto_powerBarrierPhi_atTop`
* `ODE.hasDerivWithinAt_powerBarrierPhi`, `ODE.hasDerivAt_powerBarrierPhi`
* `ODE.le_powerBarrierPhi`, `ODE.le_of_le_powerBarrierPhi`
* `ODE.powerBarrierPhi_comp_ge_of_deriv_le`, `ODE.bddAbove_of_powerBarrier_ode`
* `ODE.min_le_rpow_two_thirds_mul_one_third`
* `ODE.powerBarrierPhi_one_one_one`, `ODE.powerBarrierPhi_one_one_zero`
* `ODE.exists_powerBarrier_blowup_sharpness`
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

namespace ODE

/-! ### Piecewise power-barrier rate and antiderivative -/

section PowerBarrier

/-- The piecewise power-barrier growth rate
`max (s ^ (4 / 3) / d ^ (8 / 3)) (r₀ ^ (-4))` for scale parameters `d, r₀ : ℝ`. -/
def powerBarrierRate (d r₀ s : ℝ) : ℝ :=
  max (s ^ ((4 : ℝ) / 3) / d ^ ((8 : ℝ) / 3)) (r₀ ^ (-4 : ℝ))

/-- Definitional unfolding of `ODE.powerBarrierRate`. -/
theorem powerBarrierRate_def (d r₀ s : ℝ) :
    powerBarrierRate d r₀ s = max (s ^ ((4 : ℝ) / 3) / d ^ ((8 : ℝ) / 3)) (r₀ ^ (-4 : ℝ)) :=
  rfl

/-- The improper reciprocal antiderivative
`Φ_{d, r₀}(y) = ∫ s in Ioi y, (powerBarrierRate d r₀ s)⁻¹`. -/
def powerBarrierPhi (d r₀ y : ℝ) : ℝ :=
  ∫ s in Ioi y, (powerBarrierRate d r₀ s)⁻¹

/-- Definitional unfolding of `ODE.powerBarrierPhi`. -/
theorem powerBarrierPhi_def (d r₀ y : ℝ) :
    powerBarrierPhi d r₀ y = ∫ s in Ioi y, (powerBarrierRate d r₀ s)⁻¹ :=
  rfl

private lemma rpow_four_thirds_div_eq_iff {d r₀ s : ℝ} (hd : 0 < d) (hr₀ : 0 < r₀) (hs : 0 ≤ s) :
    r₀ ^ (-4 : ℝ) ≤ s ^ ((4 : ℝ) / 3) / d ^ ((8 : ℝ) / 3) ↔ d ^ 2 / r₀ ^ 3 ≤ s := by
  have hd8 : 0 < d ^ ((8 : ℝ) / 3) := rpow_pos_of_pos hd _
  have hthresh : (d ^ 2 / r₀ ^ 3) ^ ((4 : ℝ) / 3) = d ^ ((8 : ℝ) / 3) * r₀ ^ (-4 : ℝ) := by
    rw [div_rpow (sq_nonneg d) (pow_nonneg hr₀.le 3),
      ← rpow_natCast d 2, ← rpow_natCast r₀ 3, ← rpow_mul hd.le, ← rpow_mul hr₀.le]
    norm_num [div_eq_mul_inv, rpow_neg hr₀.le]
  rw [le_div_iff₀ hd8, mul_comm, ← hthresh]
  have h43 : (0 : ℝ) < 4 / 3 := by norm_num
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    exact not_lt_of_ge h (rpow_lt_rpow hs hlt h43)
  · intro h
    exact rpow_le_rpow (div_nonneg (sq_nonneg d) (pow_nonneg hr₀.le 3)) h h43.le

/-- Positivity of `powerBarrierRate d r₀ s` whenever `0 < r₀`. -/
lemma powerBarrierRate_pos {d r₀ : ℝ} (hr₀ : 0 < r₀) (s : ℝ) :
    0 < powerBarrierRate d r₀ s := by
  rw [powerBarrierRate_def]
  exact lt_max_of_lt_right (rpow_pos_of_pos hr₀ _)

/-- Above the threshold `d ^ 2 / r₀ ^ 3`, `powerBarrierRate d r₀ s` equals
`s ^ (4 / 3) / d ^ (8 / 3)`. -/
lemma powerBarrierRate_eq_of_ge {d r₀ s : ℝ} (hd : 0 < d) (hr₀ : 0 < r₀)
    (hs : d ^ 2 / r₀ ^ 3 ≤ s) :
    powerBarrierRate d r₀ s = s ^ ((4 : ℝ) / 3) / d ^ ((8 : ℝ) / 3) := by
  rw [powerBarrierRate_def]
  have hs0 : 0 ≤ s := (div_nonneg (sq_nonneg d) (pow_nonneg hr₀.le 3)).trans hs
  exact max_eq_left ((rpow_four_thirds_div_eq_iff hd hr₀ hs0).mpr hs)

/-- On `[0, d ^ 2 / r₀ ^ 3]`, `powerBarrierRate d r₀ s` equals the constant `r₀ ^ (-4)`. -/
lemma powerBarrierRate_eq_of_le {d r₀ s : ℝ} (hd : 0 < d) (hr₀ : 0 < r₀)
    (hs0 : 0 ≤ s) (hs : s ≤ d ^ 2 / r₀ ^ 3) :
    powerBarrierRate d r₀ s = r₀ ^ (-4 : ℝ) := by
  rw [powerBarrierRate_def]
  apply max_eq_right
  have hd8 : 0 < d ^ ((8 : ℝ) / 3) := rpow_pos_of_pos hd _
  have hle : s ^ ((4 : ℝ) / 3) ≤ (d ^ 2 / r₀ ^ 3) ^ ((4 : ℝ) / 3) :=
    rpow_le_rpow hs0 hs (by norm_num)
  have hthresh : (d ^ 2 / r₀ ^ 3) ^ ((4 : ℝ) / 3) / d ^ ((8 : ℝ) / 3) = r₀ ^ (-4 : ℝ) := by
    rw [div_rpow (sq_nonneg d) (pow_nonneg hr₀.le 3),
      ← rpow_natCast d 2, ← rpow_natCast r₀ 3, ← rpow_mul hd.le, ← rpow_mul hr₀.le]
    have h2 : ((2 : ℕ) : ℝ) * (4 / 3) = 8 / 3 := by norm_num
    have h3 : ((3 : ℕ) : ℝ) * (4 / 3) = 4 := by norm_num
    rw [h2, h3, div_div, mul_comm (r₀ ^ (4 : ℝ)), ← div_div, div_self hd8.ne', one_div,
      rpow_neg hr₀.le]
  calc
    s ^ ((4 : ℝ) / 3) / d ^ ((8 : ℝ) / 3)
        ≤ (d ^ 2 / r₀ ^ 3) ^ ((4 : ℝ) / 3) / d ^ ((8 : ℝ) / 3) :=
      div_le_div_of_nonneg_right hle hd8.le
    _ = r₀ ^ (-4 : ℝ) := hthresh

/-- Continuity of `s ↦ (powerBarrierRate d r₀ s)⁻¹` on `Ici 0`. -/
lemma continuousOn_inv_powerBarrierRate {d r₀ : ℝ} (hr₀ : 0 < r₀) :
    ContinuousOn (fun s ↦ (powerBarrierRate d r₀ s)⁻¹) (Ici 0) := by
  have hcont : ContinuousOn (fun s ↦ powerBarrierRate d r₀ s) (Ici 0) := by
    have h1 : ContinuousOn (fun s : ℝ ↦ s ^ ((4 : ℝ) / 3) / d ^ ((8 : ℝ) / 3)) (Ici 0) :=
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num)).div_const _
    exact continuous_max.comp_continuousOn (h1.prodMk continuousOn_const)
  exact hcont.inv₀ fun s _ ↦ (powerBarrierRate_pos hr₀ s).ne'

/-- Integrability of `(powerBarrierRate d r₀ ·)⁻¹` on `Ioi y` for all `d > 0`, `r₀ > 0`, `y ≥ 0`. -/
theorem integrableOn_inv_powerBarrierRate {d r₀ y : ℝ} (hd : 0 < d) (hr₀ : 0 < r₀) (hy : 0 ≤ y) :
    IntegrableOn (fun s ↦ (powerBarrierRate d r₀ s)⁻¹) (Ioi y) := by
  let yStar : ℝ := d ^ 2 / r₀ ^ 3
  have hyStar_pos : 0 < yStar := div_pos (sq_pos_of_pos hd) (pow_pos hr₀ 3)
  have hint_tail : ∀ c > 0, yStar ≤ c →
      IntegrableOn (fun s ↦ (powerBarrierRate d r₀ s)⁻¹) (Ioi c) := by
    intro c hc hcy
    have hpow : IntegrableOn (fun s ↦ d ^ ((8 : ℝ) / 3) * s ^ (-(4 : ℝ) / 3)) (Ioi c) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(4 : ℝ) / 3 < -1) hc).const_mul _
    refine hpow.congr_fun (fun s hs ↦ ?_) measurableSet_Ioi
    have hs_ge : yStar ≤ s := hcy.trans (mem_Ioi.mp hs).le
    have hs_pos : 0 < s := hc.trans (mem_Ioi.mp hs)
    dsimp only
    rw [powerBarrierRate_eq_of_ge hd hr₀ hs_ge, inv_div, neg_div, rpow_neg hs_pos.le,
      ← div_eq_mul_inv]
  rcases le_or_gt yStar y with hy_ge | hy_lt
  · exact hint_tail y (hyStar_pos.trans_le hy_ge) hy_ge
  · have hsplit : Ioi y = Ioc y yStar ∪ Ioi yStar := (Ioc_union_Ioi_eq_Ioi hy_lt.le).symm
    rw [hsplit]
    refine IntegrableOn.union ?_ (hint_tail yStar hyStar_pos le_rfl)
    have hcont : ContinuousOn (fun s ↦ (powerBarrierRate d r₀ s)⁻¹) (Icc y yStar) :=
      (continuousOn_inv_powerBarrierRate hr₀).mono fun _ hs ↦ hy.trans hs.1
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- Exact evaluation of `powerBarrierPhi d r₀ y` in the power regime `y ≥ d ^ 2 / r₀ ^ 3`:
`Φ_{d, r₀}(y) = 3 * d ^ (8 / 3) * y ^ (-1 / 3)`. -/
theorem powerBarrierPhi_eq_of_ge {d r₀ y : ℝ} (hd : 0 < d) (hr₀ : 0 < r₀)
    (hy : d ^ 2 / r₀ ^ 3 ≤ y) :
    powerBarrierPhi d r₀ y = 3 * d ^ ((8 : ℝ) / 3) * y ^ (-(1 : ℝ) / 3) := by
  have hy_pos : 0 < y := (div_pos (sq_pos_of_pos hd) (pow_pos hr₀ 3)).trans_le hy
  rw [powerBarrierPhi_def]
  have hcongr : ∫ s in Ioi y, (powerBarrierRate d r₀ s)⁻¹ =
      ∫ s in Ioi y, d ^ ((8 : ℝ) / 3) * s ^ (-(4 : ℝ) / 3) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs_ge : d ^ 2 / r₀ ^ 3 ≤ s := hy.trans (mem_Ioi.mp hs).le
    have hs_pos : 0 < s := hy_pos.trans (mem_Ioi.mp hs)
    rw [powerBarrierRate_eq_of_ge hd hr₀ hs_ge, inv_div, div_eq_mul_inv, neg_div,
      rpow_neg hs_pos.le]
  rw [hcongr, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : -(4 : ℝ) / 3 < -1) hy_pos]
  have hexp : -(4 : ℝ) / 3 + 1 = -(1 : ℝ) / 3 := by norm_num
  rw [hexp]
  ring

/-- Exact evaluation of `powerBarrierPhi d r₀ y` in the flat regime `0 ≤ y ≤ d ^ 2 / r₀ ^ 3`:
`Φ_{d, r₀}(y) = r₀ ^ 4 * (d ^ 2 / r₀ ^ 3 - y) + 3 * d ^ 2 * r₀`. -/
theorem powerBarrierPhi_eq_of_le {d r₀ y : ℝ} (hd : 0 < d) (hr₀ : 0 < r₀)
    (hy0 : 0 ≤ y) (hy : y ≤ d ^ 2 / r₀ ^ 3) :
    powerBarrierPhi d r₀ y = r₀ ^ 4 * (d ^ 2 / r₀ ^ 3 - y) + 3 * d ^ 2 * r₀ := by
  let yStar : ℝ := d ^ 2 / r₀ ^ 3
  have hyStar_pos : 0 < yStar := div_pos (sq_pos_of_pos hd) (pow_pos hr₀ 3)
  rw [powerBarrierPhi_def]
  have hsplit : Ioi y = Ioc y yStar ∪ Ioi yStar := (Ioc_union_Ioi_eq_Ioi hy).symm
  have hdisj : Disjoint (Ioc y yStar) (Ioi yStar) := Ioc_disjoint_Ioi_same
  have hint_full := integrableOn_inv_powerBarrierRate hd hr₀ hy0
  have hint_left : IntegrableOn (fun s ↦ (powerBarrierRate d r₀ s)⁻¹) (Ioc y yStar) :=
    hint_full.mono_set Ioc_subset_Ioi_self
  have hint_right : IntegrableOn (fun s ↦ (powerBarrierRate d r₀ s)⁻¹) (Ioi yStar) :=
    integrableOn_inv_powerBarrierRate hd hr₀ hyStar_pos.le
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint_left hint_right]
  have hleft : ∫ s in Ioc y yStar, (powerBarrierRate d r₀ s)⁻¹ =
      r₀ ^ 4 * (yStar - y) := by
    have hcongr : ∫ s in Ioc y yStar, (powerBarrierRate d r₀ s)⁻¹ =
        ∫ _s in Ioc y yStar, r₀ ^ (4 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [powerBarrierRate_eq_of_le hd hr₀ (hy0.trans hs.1.le) hs.2,
        rpow_neg hr₀.le, inv_inv]
    rw [hcongr, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hy]
    norm_num [mul_comm, yStar]
  have hright : ∫ s in Ioi yStar, (powerBarrierRate d r₀ s)⁻¹ = 3 * d ^ 2 * r₀ := by
    change powerBarrierPhi d r₀ yStar = 3 * d ^ 2 * r₀
    rw [powerBarrierPhi_eq_of_ge hd hr₀ le_rfl]
    have hpow : yStar ^ (-(1 : ℝ) / 3) = d ^ (-(2 : ℝ) / 3) * r₀ := by
      rw [show yStar = d ^ 2 / r₀ ^ 3 from rfl,
        div_rpow (sq_nonneg d) (pow_nonneg hr₀.le 3)]
      have hd2 : (d ^ 2) ^ (-(1 : ℝ) / 3) = d ^ (-(2 : ℝ) / 3) := by
        rw [← rpow_natCast d 2, ← rpow_mul hd.le]; norm_num
      have hr3 : (r₀ ^ 3) ^ (-(1 : ℝ) / 3) = r₀⁻¹ := by
        rw [← rpow_natCast r₀ 3, ← rpow_mul hr₀.le]
        norm_num [rpow_neg_one]
      rw [hd2, hr3, div_inv_eq_mul]
    rw [hpow, mul_assoc, ← mul_assoc (d ^ ((8 : ℝ) / 3)), ← rpow_add hd]
    have h82 : (8 : ℝ) / 3 + -(2 : ℝ) / 3 = 2 := by norm_num
    rw [h82, rpow_two, mul_assoc]
  rw [hleft, hright]

/-- Strict positivity of `powerBarrierPhi d r₀ y` for all `d > 0`, `r₀ > 0`, `y ≥ 0`. -/
theorem powerBarrierPhi_pos {d r₀ y : ℝ} (hd : 0 < d) (hr₀ : 0 < r₀) (hy : 0 ≤ y) :
    0 < powerBarrierPhi d r₀ y := by
  rcases le_or_gt (d ^ 2 / r₀ ^ 3) y with hge | hlt
  · rw [powerBarrierPhi_eq_of_ge hd hr₀ hge]
    have hy_pos : 0 < y := (div_pos (sq_pos_of_pos hd) (pow_pos hr₀ 3)).trans_le hge
    positivity
  · rw [powerBarrierPhi_eq_of_le hd hr₀ hy hlt.le]
    have h1 : 0 ≤ r₀ ^ 4 * (d ^ 2 / r₀ ^ 3 - y) :=
      mul_nonneg (pow_nonneg hr₀.le 4) (sub_nonneg.mpr hlt.le)
    have h2 : 0 < 3 * d ^ 2 * r₀ := by positivity
    linarith

/-- Continuity of `powerBarrierPhi d r₀` on `Ici 0`. -/
theorem continuousOn_powerBarrierPhi {d r₀ : ℝ} (hd : 0 < d) (hr₀ : 0 < r₀) :
    ContinuousOn (powerBarrierPhi d r₀) (Ici 0) := by
  let yStar : ℝ := d ^ 2 / r₀ ^ 3
  have hyStar_pos : 0 < yStar := div_pos (sq_pos_of_pos hd) (pow_pos hr₀ 3)
  have h1 : ContinuousOn (fun y ↦ r₀ ^ 4 * (yStar - y) + 3 * d ^ 2 * r₀) (Icc 0 yStar) := by
    fun_prop
  have h2 : ContinuousOn (fun y ↦ 3 * d ^ ((8 : ℝ) / 3) * y ^ (-(1 : ℝ) / 3)) (Ici yStar) := by
    refine ContinuousOn.mul continuousOn_const ?_
    exact continuousOn_id.rpow_const fun y hy ↦ Or.inl (hyStar_pos.trans_le hy).ne'
  have hphi1 : ContinuousOn (powerBarrierPhi d r₀) (Icc 0 yStar) :=
    h1.congr fun y hy ↦ powerBarrierPhi_eq_of_le hd hr₀ hy.1 hy.2
  have hphi2 : ContinuousOn (powerBarrierPhi d r₀) (Ici yStar) :=
    h2.congr fun y hy ↦ powerBarrierPhi_eq_of_ge hd hr₀ hy
  have hunion : Ici (0 : ℝ) = Icc 0 yStar ∪ Ici yStar := by
    ext y
    simp only [mem_Ici, mem_union, mem_Icc]
    constructor
    · intro hy0
      rcases le_or_gt y yStar with hle | hgt
      · exact Or.inl ⟨hy0, hle⟩
      · exact Or.inr hgt.le
    · rintro (⟨hy0, _⟩ | hge)
      · exact hy0
      · exact hyStar_pos.le.trans hge
  rw [hunion]
  refine ContinuousOn.union_of_isClosed hphi1 hphi2 isClosed_Icc isClosed_Ici

/-- Additive splitting of `powerBarrierPhi`: for `0 ≤ a ≤ b`,
`Φ(a) - Φ(b) = ∫ s in a..b, (powerBarrierRate d r₀ s)⁻¹`. -/
lemma powerBarrierPhi_sub_eq_intervalIntegral {d r₀ a b : ℝ} (hd : 0 < d) (hr₀ : 0 < r₀)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    powerBarrierPhi d r₀ a - powerBarrierPhi d r₀ b =
      ∫ s in a..b, (powerBarrierRate d r₀ s)⁻¹ := by
  have hint_a := integrableOn_inv_powerBarrierRate hd hr₀ ha
  have hint_b := integrableOn_inv_powerBarrierRate hd hr₀ (ha.trans hab)
  have hint_ab : IntegrableOn (fun s ↦ (powerBarrierRate d r₀ s)⁻¹) (Ioc a b) :=
    hint_a.mono_set Ioc_subset_Ioi_self
  rw [powerBarrierPhi_def, powerBarrierPhi_def,
    ← Ioc_union_Ioi_eq_Ioi hab,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_ab hint_b,
    add_sub_cancel_right, intervalIntegral.integral_of_le hab]

/-- One-sided derivative of `powerBarrierPhi d r₀` within `Ici 0` at every `y ≥ 0`:
`HasDerivWithinAt (powerBarrierPhi d r₀) (-(powerBarrierRate d r₀ y)⁻¹) (Ici 0) y`. -/
theorem hasDerivWithinAt_powerBarrierPhi {d r₀ y : ℝ} (hd : 0 < d) (hr₀ : 0 < r₀) (hy : 0 ≤ y) :
    HasDerivWithinAt (powerBarrierPhi d r₀) (-(powerBarrierRate d r₀ y)⁻¹) (Ici 0) y := by
  have hcont : ContinuousOn (fun s ↦ (powerBarrierRate d r₀ s)⁻¹) (Ici 0) :=
    continuousOn_inv_powerBarrierRate hr₀
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · let yStar : ℝ := d ^ 2 / r₀ ^ 3
    have hyStar_pos : 0 < yStar := div_pos (sq_pos_of_pos hd) (pow_pos hr₀ 3)
    have hrate0 : (powerBarrierRate d r₀ 0)⁻¹ = r₀ ^ 4 := by
      rw [powerBarrierRate_eq_of_le hd hr₀ le_rfl hyStar_pos.le, rpow_neg hr₀.le, inv_inv]
      norm_num
    rw [hrate0]
    have haff : HasDerivAt (fun z : ℝ ↦ r₀ ^ 4 * (yStar - z) + 3 * d ^ 2 * r₀) (-(r₀ ^ 4)) 0 := by
      have h1 : HasDerivAt (fun z : ℝ ↦ yStar - z) (-1) 0 := by
        simpa only [zero_sub] using
          (hasDerivAt_const (0 : ℝ) yStar).fun_sub (hasDerivAt_id' (0 : ℝ))
      have h2 := h1.const_mul (r₀ ^ 4)
      simpa only [mul_neg, mul_one] using h2.add_const (3 * d ^ 2 * r₀)
    refine haff.hasDerivWithinAt.congr_of_eventuallyEq ?_
      (powerBarrierPhi_eq_of_le hd hr₀ le_rfl hyStar_pos.le)
    have hmem : Ico (0 : ℝ) yStar ∈ 𝓝[Ici (0 : ℝ)] 0 := by
      rw [mem_nhdsWithin]
      exact ⟨Iio yStar, isOpen_Iio, hyStar_pos, fun z ⟨hz1, hz2⟩ ↦ ⟨hz2, hz1⟩⟩
    filter_upwards [hmem] with z hz
    exact powerBarrierPhi_eq_of_le hd hr₀ hz.1 hz.2.le
  · have hprim : HasDerivAt (fun z ↦ ∫ s in (0 : ℝ)..z, (powerBarrierRate d r₀ s)⁻¹)
        (powerBarrierRate d r₀ y)⁻¹ y := by
      have hint : IntervalIntegrable (fun s ↦ (powerBarrierRate d r₀ s)⁻¹) volume 0 y :=
        (hcont.mono (by rw [uIcc_of_le hy_pos.le]; exact Icc_subset_Ici_self)).intervalIntegrable
      have hmeas : StronglyMeasurableAtFilter (fun s ↦ (powerBarrierRate d r₀ s)⁻¹)
          (𝓝 y) volume :=
        (hcont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi y hy_pos
      exact intervalIntegral.integral_hasDerivAt_right hint hmeas
        (hcont.continuousAt (Ici_mem_nhds hy_pos))
    have hsub : HasDerivAt
        (fun z ↦ powerBarrierPhi d r₀ 0 - ∫ s in (0 : ℝ)..z, (powerBarrierRate d r₀ s)⁻¹)
        (-(powerBarrierRate d r₀ y)⁻¹) y :=
      hprim.const_sub (powerBarrierPhi d r₀ 0)
    refine hsub.hasDerivWithinAt.congr (fun z hz ↦ ?_) ?_
    · have hEq := powerBarrierPhi_sub_eq_intervalIntegral hd hr₀ le_rfl hz
      linarith
    · have hEq := powerBarrierPhi_sub_eq_intervalIntegral hd hr₀ le_rfl hy_pos.le
      linarith

/-- Two-sided derivative of `powerBarrierPhi d r₀` at every `y > 0`. -/
theorem hasDerivAt_powerBarrierPhi {d r₀ y : ℝ} (hd : 0 < d) (hr₀ : 0 < r₀) (hy : 0 < y) :
    HasDerivAt (powerBarrierPhi d r₀) (-(powerBarrierRate d r₀ y)⁻¹) y :=
  (hasDerivWithinAt_powerBarrierPhi hd hr₀ hy.le).hasDerivAt (Ici_mem_nhds hy)

/-- Strict antitonicity of `powerBarrierPhi d r₀` on `Ici 0`. -/
theorem strictAntiOn_powerBarrierPhi {d r₀ : ℝ} (hd : 0 < d) (hr₀ : 0 < r₀) :
    StrictAntiOn (powerBarrierPhi d r₀) (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) (continuousOn_powerBarrierPhi hd hr₀) ?_
  intro y hy
  rw [interior_Ici] at hy
  rw [(hasDerivAt_powerBarrierPhi hd hr₀ hy).deriv]
  exact neg_lt_zero.mpr (inv_pos.mpr (powerBarrierRate_pos hr₀ y))

/-- Limit at `+∞`: `powerBarrierPhi d r₀ y → 0` as `y → +∞`. -/
theorem tendsto_powerBarrierPhi_atTop {d r₀ : ℝ} (hd : 0 < d) (hr₀ : 0 < r₀) :
    Tendsto (powerBarrierPhi d r₀) atTop (𝓝 0) := by
  have htail : Tendsto (fun y : ℝ ↦ 3 * d ^ ((8 : ℝ) / 3) * y ^ (-(1 : ℝ) / 3))
      atTop (𝓝 (3 * d ^ ((8 : ℝ) / 3) * 0)) := by
    refine Tendsto.const_mul _ ?_
    simpa only [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)
  rw [mul_zero] at htail
  refine htail.congr' ?_
  filter_upwards [Ici_mem_atTop (d ^ 2 / r₀ ^ 3)] with y hy
  exact (powerBarrierPhi_eq_of_ge hd hr₀ hy).symm

/-- Explicit lower bound on `powerBarrierPhi`: for all `d > 0`, `r₀ > 0`, `y ≥ 0`,
`3 * d ^ (8 / 3) * (max y (d ^ 2 / r₀ ^ 3)) ^ (-1 / 3) ≤ powerBarrierPhi d r₀ y`. -/
theorem le_powerBarrierPhi {d r₀ y : ℝ} (hd : 0 < d) (hr₀ : 0 < r₀) (hy : 0 ≤ y) :
    3 * d ^ ((8 : ℝ) / 3) * (max y (d ^ 2 / r₀ ^ 3)) ^ (-(1 : ℝ) / 3) ≤
      powerBarrierPhi d r₀ y := by
  have hmax_ge : d ^ 2 / r₀ ^ 3 ≤ max y (d ^ 2 / r₀ ^ 3) := le_max_right _ _
  have hmax_ge_y : y ≤ max y (d ^ 2 / r₀ ^ 3) := le_max_left _ _
  rw [← powerBarrierPhi_eq_of_ge hd hr₀ hmax_ge]
  exact (strictAntiOn_powerBarrierPhi hd hr₀).antitoneOn hy (hy.trans hmax_ge_y) hmax_ge_y

/-- Inversion of the explicit lower bound on `powerBarrierPhi`: if `0 < δ ≤ powerBarrierPhi d r₀ y`,
then `y ≤ max (d ^ 2 / r₀ ^ 3) ((3 * d ^ (8 / 3) / δ) ^ 3)`. -/
theorem le_of_le_powerBarrierPhi {d r₀ y δ : ℝ} (hd : 0 < d) (hr₀ : 0 < r₀)
    (hδ : 0 < δ) (hΦ : δ ≤ powerBarrierPhi d r₀ y) :
    y ≤ max (d ^ 2 / r₀ ^ 3) ((3 * d ^ ((8 : ℝ) / 3) / δ) ^ 3) := by
  rcases le_or_gt y (d ^ 2 / r₀ ^ 3) with hle | hgt
  · exact hle.trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    rw [powerBarrierPhi_eq_of_ge hd hr₀ hgt.le] at hΦ
    have hy_pos : 0 < y := (div_pos (sq_pos_of_pos hd) (pow_pos hr₀ 3)).trans hgt
    have hy13_pos : 0 < y ^ ((1 : ℝ) / 3) := rpow_pos_of_pos hy_pos _
    have hmul : δ * y ^ ((1 : ℝ) / 3) ≤ 3 * d ^ ((8 : ℝ) / 3) := by
      have h1 := mul_le_mul_of_nonneg_right hΦ hy13_pos.le
      rw [mul_assoc, ← rpow_add hy_pos] at h1
      have h0 : -(1 : ℝ) / 3 + 1 / 3 = 0 := by norm_num
      rwa [h0, rpow_zero, mul_one] at h1
    have hdiv : y ^ ((1 : ℝ) / 3) ≤ 3 * d ^ ((8 : ℝ) / 3) / δ := by
      rwa [le_div_iff₀ hδ, mul_comm]
    have hcube := pow_le_pow_left₀ hy13_pos.le hdiv 3
    have hy_eq : (y ^ ((1 : ℝ) / 3)) ^ 3 = y := by
      rw [← rpow_natCast, ← rpow_mul hy_pos.le]
      norm_num
    rwa [hy_eq] at hcube

end PowerBarrier

/-! ### ODE differential comparison theorems -/

section ODEComparison

/-- **Compact-interval comparison for the piecewise power-barrier ODE.**
If `E` is continuous and nonnegative on `[τ, T]` with
`E'(t) ≤ A * Fsq(t) * powerBarrierRate d r₀ (E t)` on `(τ, T)` and `Fsq` is continuous on `[τ, T]`,
`powerBarrierPhi d r₀ (E τ) - A * ∫ s in τ..t, Fsq s ≤ powerBarrierPhi d r₀ (E t)`. -/
theorem powerBarrierPhi_comp_ge_of_deriv_le {d r₀ A τ T : ℝ} {E E' Fsq : ℝ → ℝ}
    (hd : 0 < d) (hr₀ : 0 < r₀) (hτT : τ ≤ T)
    (hE_cont : ContinuousOn E (Icc τ T)) (hE_nonneg : ∀ t ∈ Icc τ T, 0 ≤ E t)
    (hE_deriv : ∀ t ∈ Ioo τ T, HasDerivAt E (E' t) t)
    (hE_ineq : ∀ t ∈ Ioo τ T, E' t ≤ A * Fsq t * powerBarrierRate d r₀ (E t))
    (hF_cont : ContinuousOn Fsq (Icc τ T)) :
    ∀ t ∈ Icc τ T,
      powerBarrierPhi d r₀ (E τ) - A * ∫ s in τ..t, Fsq s ≤ powerBarrierPhi d r₀ (E t) := by
  let H : ℝ → ℝ := fun t ↦ powerBarrierPhi d r₀ (E t) + A * ∫ s in τ..t, Fsq s
  have hH_cont : ContinuousOn H (Icc τ T) := by
    have hΦE : ContinuousOn (fun t ↦ powerBarrierPhi d r₀ (E t)) (Icc τ T) :=
      (continuousOn_powerBarrierPhi hd hr₀).comp hE_cont fun t ht ↦ hE_nonneg t ht
    have hI : ContinuousOn (fun t ↦ ∫ s in τ..t, Fsq s) (Icc τ T) := by
      have hint : IntegrableOn Fsq (uIcc τ T) volume := by
        rw [uIcc_of_le hτT]
        exact hF_cont.integrableOn_Icc
      have hprim := intervalIntegral.continuousOn_primitive_interval hint
      rwa [uIcc_of_le hτT] at hprim
    exact hΦE.add (continuousOn_const.mul hI)
  have hH_deriv : ∀ t ∈ Ioo τ T,
      HasDerivAt H (-(powerBarrierRate d r₀ (E t))⁻¹ * E' t + A * Fsq t) t := by
    intro t ht
    have hE_ev : ∀ᶠ s in 𝓝 t, E s ∈ Ici (0 : ℝ) :=
      Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun s hs ↦ hE_nonneg s hs
    have hΦd : HasDerivAt (fun s ↦ powerBarrierPhi d r₀ (E s))
        (-(powerBarrierRate d r₀ (E t))⁻¹ * E' t) t :=
      (hasDerivWithinAt_powerBarrierPhi hd hr₀
        (hE_nonneg t (Ioo_subset_Icc_self ht))).comp_hasDerivAt t (hE_deriv t ht) hE_ev
    have hId : HasDerivAt (fun s ↦ ∫ u in τ..s, Fsq u) (Fsq t) t := by
      have hint : IntervalIntegrable Fsq volume τ t :=
        (hF_cont.mono (by
          rw [uIcc_of_le ht.1.le]
          exact Icc_subset_Icc_right ht.2.le)).intervalIntegrable
      have hmeas : StronglyMeasurableAtFilter Fsq (𝓝 t) volume :=
        (hF_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
      exact intervalIntegral.integral_hasDerivAt_right hint hmeas
        (hF_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))
    exact hΦd.add (hId.const_mul A)
  have hH_mono : MonotoneOn H (Icc τ T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc τ T) hH_cont
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      exact (hH_deriv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      rw [(hH_deriv t ht).deriv]
      have hrate : 0 < powerBarrierRate d r₀ (E t) := powerBarrierRate_pos hr₀ (E t)
      have hdiv : (powerBarrierRate d r₀ (E t))⁻¹ * E' t ≤ A * Fsq t := by
        rw [inv_mul_le_iff₀ hrate, mul_comm (powerBarrierRate d r₀ (E t))]
        exact hE_ineq t ht
      linarith
  intro t ht
  have hle := hH_mono ⟨le_rfl, hτT⟩ ht ht.1
  simp only [H, intervalIntegral.integral_same, mul_zero, add_zero] at hle
  linarith

/-- **Half-open interval comparison with initial-time passage `τ ↓ 0`.**
For a nonnegative solution `E` on `[0, Tstar)` satisfying
`E'(t) ≤ A * Fsq(t) * powerBarrierRate d r₀ (E t)` on `(0, Tstar)` with
`∫ s in τ..t, Fsq s ≤ I₀` for all `0 < τ ≤ t < Tstar`, if
`A * I₀ < powerBarrierPhi d r₀ (E 0)`, then for every `t ∈ [0, Tstar)` both the
barrier lower bound `powerBarrierPhi d r₀ (E 0) - A * I₀ ≤ powerBarrierPhi d r₀ (E t)` and the
uniform explicit upper bound
`E t ≤ max (d ^ 2 / r₀ ^ 3) ((3 * d ^ (8 / 3) / (powerBarrierPhi d r₀ (E 0) - A * I₀)) ^ 3)`
hold. -/
theorem bddAbove_of_powerBarrier_ode {d r₀ A I₀ Tstar : ℝ} {E E' Fsq : ℝ → ℝ}
    (hd : 0 < d) (hr₀ : 0 < r₀) (hA : 0 ≤ A) (hT : 0 < Tstar)
    (hE_cont : ContinuousOn E (Ico 0 Tstar)) (hE_nonneg : ∀ t ∈ Ico 0 Tstar, 0 ≤ E t)
    (hE_deriv : ∀ t ∈ Ioo 0 Tstar, HasDerivAt E (E' t) t)
    (hE_ineq : ∀ t ∈ Ioo 0 Tstar, E' t ≤ A * Fsq t * powerBarrierRate d r₀ (E t))
    (hF_cont : ContinuousOn Fsq (Ioo 0 Tstar))
    (hF_int : ∀ τ t, 0 < τ → τ ≤ t → t < Tstar → ∫ s in τ..t, Fsq s ≤ I₀)
    (hsmall : A * I₀ < powerBarrierPhi d r₀ (E 0)) :
    ∀ t ∈ Ico 0 Tstar,
      powerBarrierPhi d r₀ (E 0) - A * I₀ ≤ powerBarrierPhi d r₀ (E t) ∧
      E t ≤ max (d ^ 2 / r₀ ^ 3)
        ((3 * d ^ ((8 : ℝ) / 3) / (powerBarrierPhi d r₀ (E 0) - A * I₀)) ^ 3) := by
  intro t ht
  have hΦ_bound : powerBarrierPhi d r₀ (E 0) - A * I₀ ≤ powerBarrierPhi d r₀ (E t) := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have h0_le : 0 ≤ I₀ := by
        have hself := hF_int (Tstar / 2) (Tstar / 2) (half_pos hT) le_rfl (half_lt_self hT)
        simpa only [intervalIntegral.integral_same] using hself
      linarith [mul_nonneg hA h0_le]
    · have hstep : ∀ τ ∈ Ioo (0 : ℝ) t,
          powerBarrierPhi d r₀ (E τ) - A * I₀ ≤ powerBarrierPhi d r₀ (E t) := by
        intro τ hτ
        have hsub : Icc τ t ⊆ Ico 0 Tstar := fun _ hs ↦
          ⟨hτ.1.le.trans hs.1, hs.2.trans_lt ht.2⟩
        have hsub_oo : Ioo τ t ⊆ Ioo 0 Tstar := fun _ hs ↦
          ⟨hτ.1.trans hs.1, hs.2.trans ht.2⟩
        have hsub_F : Icc τ t ⊆ Ioo 0 Tstar := fun _ hs ↦
          ⟨hτ.1.trans_le hs.1, hs.2.trans_lt ht.2⟩
        have hcomp := powerBarrierPhi_comp_ge_of_deriv_le hd hr₀ hτ.2.le
          (hE_cont.mono hsub) (fun s hs ↦ hE_nonneg s (hsub hs))
          (fun s hs ↦ hE_deriv s (hsub_oo hs))
          (fun s hs ↦ hE_ineq s (hsub_oo hs))
          (hF_cont.mono hsub_F) t ⟨hτ.2.le, le_rfl⟩
        have hint_le : A * ∫ s in τ..t, Fsq s ≤ A * I₀ :=
          mul_le_mul_of_nonneg_left (hF_int τ t hτ.1 hτ.2.le ht.2) hA
        linarith
      have hΦE_cont : ContinuousOn (fun s ↦ powerBarrierPhi d r₀ (E s)) (Ico 0 Tstar) :=
        (continuousOn_powerBarrierPhi hd hr₀).comp hE_cont fun s hs ↦ hE_nonneg s hs
      have htend : Tendsto (fun τ ↦ powerBarrierPhi d r₀ (E τ) - A * I₀) (𝓝[>] (0 : ℝ))
          (𝓝 (powerBarrierPhi d r₀ (E 0) - A * I₀)) := by
        have h0 := (hΦE_cont 0 ⟨le_rfl, hT⟩).mono_left
          (nhdsWithin_le_of_mem (Ico_mem_nhdsGT hT))
        exact h0.sub tendsto_const_nhds
      exact le_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsGT ht_pos) hstep)
  exact ⟨hΦ_bound,
    le_of_le_powerBarrierPhi hd hr₀ (sub_pos.mpr hsmall) hΦ_bound⟩

end ODEComparison

/-! ### Weighted minimum interpolation -/

section MinInterpolation

/-- Weighted minimum-interpolation inequality: for all `A, B ≥ 0`,
`min A B ≤ A ^ (2 / 3) * B ^ (1 / 3)`. -/
theorem min_le_rpow_two_thirds_mul_one_third {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    min A B ≤ A ^ ((2 : ℝ) / 3) * B ^ ((1 : ℝ) / 3) := by
  have hm : 0 ≤ min A B := le_min hA hB
  have h1 : (min A B) ^ ((2 : ℝ) / 3) ≤ A ^ ((2 : ℝ) / 3) :=
    rpow_le_rpow hm (min_le_left A B) (by norm_num)
  have h2 : (min A B) ^ ((1 : ℝ) / 3) ≤ B ^ ((1 : ℝ) / 3) :=
    rpow_le_rpow hm (min_le_right A B) (by norm_num)
  have hprod : (min A B) ^ ((2 : ℝ) / 3) * (min A B) ^ ((1 : ℝ) / 3) ≤
      A ^ ((2 : ℝ) / 3) * B ^ ((1 : ℝ) / 3) :=
    mul_le_mul h1 h2 (rpow_nonneg hm _) (rpow_nonneg hA _)
  rcases eq_or_lt_of_le hm with hm0 | hm_pos
  · rw [← hm0]
    positivity
  · rw [← rpow_add hm_pos] at hprod
    have h23 : (2 : ℝ) / 3 + 1 / 3 = 1 := by norm_num
    rwa [h23, rpow_one] at hprod

end MinInterpolation

/-! ### Positive evaluations and blow-up sharpness witness -/

section Witnesses

/-- Positive evaluation witness: `powerBarrierPhi 1 1 1 = 3`. -/
theorem powerBarrierPhi_one_one_one : powerBarrierPhi 1 1 1 = 3 := by
  rw [powerBarrierPhi_eq_of_ge zero_lt_one zero_lt_one (by norm_num)]
  norm_num

/-- Positive evaluation witness: `powerBarrierPhi 1 1 0 = 4`. -/
theorem powerBarrierPhi_one_one_zero : powerBarrierPhi 1 1 0 = 4 := by
  rw [powerBarrierPhi_eq_of_le zero_lt_one zero_lt_one le_rfl (by norm_num)]
  norm_num

/-- **Blow-up sharpness witness for the power-barrier ODE threshold.**
With `d = 1`, `r₀ = 1`, `A = 1`, `Fsq ≡ 1`, and `E(t) = (1 - t / 3) ^ (-3)` on `[0, 3)`, we have
`E(0) = 1`, `powerBarrierPhi 1 1 (E 0) = 3 = ∫ s in 0..3, 1`, `E'(t) = powerBarrierRate 1 1 (E t)`
on `(0, 3)`, and `E(t) → +∞` as `t → 3⁻`. Thus the strict hypothesis
`A * I₀ < powerBarrierPhi d r₀ (E 0)` in `ODE.bddAbove_of_powerBarrier_ode` is sharp and cannot
be relaxed to `≤`. -/
theorem exists_powerBarrier_blowup_sharpness :
    ∃ E : ℝ → ℝ,
      E 0 = 1 ∧
      powerBarrierPhi 1 1 (E 0) = 3 ∧
      ContinuousOn E (Ico 0 3) ∧
      (∀ t ∈ Ico (0 : ℝ) 3, 1 ≤ E t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 3, HasDerivAt E (powerBarrierRate 1 1 (E t)) t) ∧
      Tendsto E (𝓝[<] (3 : ℝ)) atTop := by
  let E : ℝ → ℝ := fun t ↦ (1 - t / 3) ^ (-3 : ℝ)
  refine ⟨E, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [E]; norm_num
  · have h0 : E 0 = 1 := by dsimp only [E]; norm_num
    rw [h0, powerBarrierPhi_one_one_one]
  · refine ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl ?_
    linarith [ht.2]
  · intro t ht
    have hpos : 0 < 1 - t / 3 := by linarith [ht.2]
    have hle1 : 1 - t / 3 ≤ 1 := by linarith [ht.1]
    dsimp only [E]
    rw [rpow_neg hpos.le]
    exact one_le_inv₀ (rpow_pos_of_pos hpos _) |>.mpr (rpow_le_one hpos.le hle1 (by norm_num))
  · intro t ht
    have hpos : 0 < 1 - t / 3 := by linarith [ht.2]
    have hle1 : 1 - t / 3 ≤ 1 := by linarith [ht.1.le]
    have hE_ge1 : 1 ≤ E t := by
      dsimp only [E]
      rw [rpow_neg hpos.le]
      exact one_le_inv₀ (rpow_pos_of_pos hpos _) |>.mpr (rpow_le_one hpos.le hle1 (by norm_num))
    have hrate : powerBarrierRate 1 1 (E t) = (1 - t / 3) ^ (-4 : ℝ) := by
      rw [powerBarrierRate_eq_of_ge zero_lt_one zero_lt_one (by simpa using hE_ge1)]
      dsimp only [E]
      rw [one_rpow, div_one, ← rpow_mul hpos.le]
      norm_num
    rw [hrate]
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s / 3) (-(1 / 3 : ℝ)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s / 3) (0 - 1 / 3) t :=
        (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const (3 : ℝ))
      simpa only [zero_sub] using h1
    convert hlin.rpow_const (p := (-3 : ℝ)) (Or.inl hpos.ne') using 1
    have hsub : (-3 : ℝ) - 1 = -4 := by norm_num
    rw [hsub]
    ring
  · have hlin_tend : Tendsto (fun t : ℝ ↦ 1 - t / 3) (𝓝[<] (3 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun t : ℝ ↦ 1 - t / 3) := by fun_prop
        have h0 : (1 : ℝ) - 3 / 3 = 0 := by norm_num
        rw [← h0]
        exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        change 0 < 1 - t / 3
        linarith [mem_Iio.mp ht]
    have hinv : Tendsto (fun u : ℝ ↦ u⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
    have hcube : Tendsto (fun v : ℝ ↦ v ^ (3 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    have hcomp : Tendsto (fun t : ℝ ↦ ((1 - t / 3)⁻¹) ^ (3 : ℝ)) (𝓝[<] (3 : ℝ)) atTop :=
      hcube.comp (hinv.comp hlin_tend)
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hpos : 0 < 1 - t / 3 := by linarith [mem_Iio.mp ht]
    dsimp only [E]
    rw [rpow_neg hpos.le, inv_rpow hpos.le]

end Witnesses

end ODE
