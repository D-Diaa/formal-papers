module

public import PaperLib.Analysis.FockSpace.ExponentialType
public import TauCeti.Analysis.Complex.GrowthOrder

import PaperLib.Analysis.Complex.HadamardOrderTwo
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Entire Functions of Exponential Type and Quotient Growth Bounds

This module defines the quantitative exponential-type predicate
`PaperLib.Complex.HasEntireExponentialType`, the numerical exponential type
`PaperLib.Complex.entireExponentialType`, and the finiteness predicate
`PaperLib.Complex.HasFiniteExponentialType` on entire functions `F : ℂ → ℂ`, establishing:

1. Equivalence with the logarithmic growth `limsup` formula on `Metric.cobounded ℂ` for
   `F ≠ 0` and `τ ≥ 0`.
2. Closure under constants, linear combinations, products (`τ₁ + τ₂`), finite sums, complex
   argument scaling (`‖a‖ * τ`), translation, the conjugate-mirror involution `Complex.conjMirror`,
   differentiation `deriv`, and divided differences `dslope`.
3. The quotient growth lemma `PaperLib.Complex.orderLE_div_of_hasEntireExponentialType`: if `F`
   and `A ≠ 0` have exponential type and `G` is entire with `F = A * G`, then
   `TauCeti.OrderLE G (3 / 2)`, proved via Hadamard factorization
   (`Complex.exists_hadamard_factorization_orderTwo`), the Dupuy--Levin minimum-modulus estimate
   (`Complex.exists_norm_canonicalProductGenusOne_ge_exp_neg_rpow`) on large circles avoiding
   excluded balls, and the maximum modulus principle.

## Main declarations

* `PaperLib.Complex.HasEntireExponentialType`, `PaperLib.Complex.hasEntireExponentialType_def`,
  `PaperLib.Complex.HasFiniteExponentialType`, `PaperLib.Complex.hasFiniteExponentialType_def`,
  `PaperLib.Complex.entireExponentialType`, `PaperLib.Complex.entireExponentialType_def`:
  exponential-type predicates and numerical exponential type.
* `PaperLib.Complex.hasEntireExponentialType_iff_limsup_le`,
  `PaperLib.Complex.hasEntireExponentialType_iff_limsup_le_of_ne_zero`,
  `PaperLib.Complex.coe_entireExponentialType_eq_limsup`: equivalence with the `Filter.limsup`
  characterization.
* `PaperLib.Complex.hasEntireExponentialType_const`,
  `PaperLib.Complex.HasEntireExponentialType.add`,
  `PaperLib.Complex.HasEntireExponentialType.neg`, `PaperLib.Complex.HasEntireExponentialType.sub`,
  `PaperLib.Complex.HasEntireExponentialType.mul`, `PaperLib.Complex.HasEntireExponentialType.sum`,
  `PaperLib.Complex.HasEntireExponentialType.comp_scale`,
  `PaperLib.Complex.HasEntireExponentialType.comp_add`,
  `PaperLib.Complex.HasEntireExponentialType.conjMirror`,
  `PaperLib.Complex.HasEntireExponentialType.deriv`,
  `PaperLib.Complex.HasEntireExponentialType.dslope`,
  `PaperLib.Complex.hasEntireExponentialType_of_tau_le`: closure lemmas.
* `PaperLib.Complex.orderLE_div_of_hasEntireExponentialType`: entire quotients of exponential-type
  functions have growth order at most `3 / 2`.
* `PaperLib.Complex.hasEntireExponentialType_cexp_mul`,
  `PaperLib.Complex.not_hasEntireExponentialType_cexp_sq`: positive and sharpness witnesses.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set Topology

open Complex

namespace PaperLib.Complex

/-! ### Exponential-type predicates and numerical exponential type -/

section Definitions

/-- An entire function `F : ℂ → ℂ` has *exponential type at most `τ`* if `F` is entire and for
every `ε > 0` there exists `C > 0` such that `‖F z‖ ≤ C * Real.exp ((τ + ε) * ‖z‖)` for all
`z : ℂ`. -/
def HasEntireExponentialType (F : ℂ → ℂ) (τ : ℝ) : Prop :=
  Differentiable ℂ F ∧ ∀ ε > 0, ∃ C > 0, ∀ z : ℂ, ‖F z‖ ≤ C * Real.exp ((τ + ε) * ‖z‖)

/-- Definitional unfolding of `PaperLib.Complex.HasEntireExponentialType`. -/
theorem hasEntireExponentialType_def (F : ℂ → ℂ) (τ : ℝ) :
    HasEntireExponentialType F τ ↔
      Differentiable ℂ F ∧ ∀ ε > 0, ∃ C > 0, ∀ z : ℂ, ‖F z‖ ≤ C * Real.exp ((τ + ε) * ‖z‖) :=
  Iff.rfl

/-- Every function satisfying `HasEntireExponentialType F τ` is entire. -/
theorem HasEntireExponentialType.differentiable {F : ℂ → ℂ} {τ : ℝ}
    (hF : HasEntireExponentialType F τ) :
    Differentiable ℂ F :=
  hF.1

/-- Monotonicity of `HasEntireExponentialType` in the exponential type parameter `τ`. -/
theorem hasEntireExponentialType_of_tau_le {F : ℂ → ℂ} {τ₁ τ₂ : ℝ}
    (hF : HasEntireExponentialType F τ₁) (hτ : τ₁ ≤ τ₂) : HasEntireExponentialType F τ₂ := by
  refine ⟨hF.1, fun ε hε ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := hF.2 ε hε
  refine ⟨C, hC, fun z ↦ (hb z).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z))) hC.le

/-- Dot-notation alias for `PaperLib.Complex.hasEntireExponentialType_of_tau_le`. -/
theorem HasEntireExponentialType.mono {F : ℂ → ℂ} {τ₁ τ₂ : ℝ}
    (hF : HasEntireExponentialType F τ₁) (hτ : τ₁ ≤ τ₂) : HasEntireExponentialType F τ₂ :=
  hasEntireExponentialType_of_tau_le hF hτ

/-- An entire function `F : ℂ → ℂ` has *finite exponential type* if it satisfies
`HasEntireExponentialType F τ` for some `τ ≥ 0`. -/
def HasFiniteExponentialType (F : ℂ → ℂ) : Prop :=
  ∃ τ ≥ 0, HasEntireExponentialType F τ

/-- Definitional unfolding of `PaperLib.Complex.HasFiniteExponentialType`. -/
theorem hasFiniteExponentialType_def (F : ℂ → ℂ) :
    HasFiniteExponentialType F ↔ ∃ τ ≥ 0, HasEntireExponentialType F τ :=
  Iff.rfl

/-- Equivalence between `HasFiniteExponentialType` and `Complex.IsExponentialType1`. -/
theorem hasFiniteExponentialType_iff_isExponentialType1 (F : ℂ → ℂ) :
    HasFiniteExponentialType F ↔ IsExponentialType1 F := by
  rw [hasFiniteExponentialType_def, isExponentialType1_def]
  constructor
  · rintro ⟨τ, hτ, hd, hb⟩
    obtain ⟨C, hC, hCb⟩ := hb 1 zero_lt_one
    exact ⟨hd, C, hC, τ + 1, by linarith, hCb⟩
  · rintro ⟨hd, C, hC, a, ha, hb⟩
    refine ⟨a, ha.le, hd, fun ε hε ↦ ⟨C, hC, fun z ↦ (hb z).trans ?_⟩⟩
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z))) hC.le

/-- Every function with `HasFiniteExponentialType` is entire. -/
theorem HasFiniteExponentialType.differentiable {F : ℂ → ℂ} (hF : HasFiniteExponentialType F) :
    Differentiable ℂ F :=
  let ⟨_, _, h⟩ := hF
  h.differentiable

/-- Every function satisfying `HasEntireExponentialType F τ` with `0 ≤ τ` has finite exponential
type. -/
theorem HasEntireExponentialType.hasFiniteExponentialType {F : ℂ → ℂ} {τ : ℝ}
    (hF : HasEntireExponentialType F τ) (hτ : 0 ≤ τ) : HasFiniteExponentialType F :=
  ⟨τ, hτ, hF⟩

/-- The numerical *exponential type* of `F : ℂ → ℂ`, defined as
`sInf {τ : ℝ | 0 ≤ τ ∧ HasEntireExponentialType F τ}`. -/
def entireExponentialType (F : ℂ → ℂ) : ℝ :=
  sInf {τ : ℝ | 0 ≤ τ ∧ HasEntireExponentialType F τ}

/-- Definitional unfolding of `PaperLib.Complex.entireExponentialType`. -/
theorem entireExponentialType_def (F : ℂ → ℂ) :
    entireExponentialType F = sInf {τ : ℝ | 0 ≤ τ ∧ HasEntireExponentialType F τ} := by
  rw [entireExponentialType]

/-- The numerical exponential type is always nonnegative. -/
theorem entireExponentialType_nonneg (F : ℂ → ℂ) : 0 ≤ entireExponentialType F := by
  rw [entireExponentialType_def]
  exact Real.sInf_nonneg fun _ h ↦ h.1

/-- If `0 ≤ τ` and `HasEntireExponentialType F τ`, then `entireExponentialType F ≤ τ`. -/
theorem entireExponentialType_le_of_hasEntireExponentialType {F : ℂ → ℂ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hF : HasEntireExponentialType F τ) : entireExponentialType F ≤ τ := by
  rw [entireExponentialType_def]
  exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hτ, hF⟩

/-- If `HasFiniteExponentialType F` and `entireExponentialType F < τ`, then
`HasEntireExponentialType F τ`. -/
theorem hasEntireExponentialType_of_entireExponentialType_lt {F : ℂ → ℂ} {τ : ℝ}
    (hfin : HasFiniteExponentialType F) (hlt : entireExponentialType F < τ) :
    HasEntireExponentialType F τ := by
  rw [entireExponentialType_def] at hlt
  obtain ⟨τ₀, hτ₀_nn, hτ₀⟩ := hfin
  have hne : {s : ℝ | 0 ≤ s ∧ HasEntireExponentialType F s}.Nonempty := ⟨τ₀, hτ₀_nn, hτ₀⟩
  obtain ⟨s, ⟨_, hs⟩, hsτ⟩ := exists_lt_of_csInf_lt hne hlt
  exact hs.mono hsτ.le

/-- Any entire function of finite exponential type satisfies `HasEntireExponentialType` at its exact
numerical exponential type `entireExponentialType F`. -/
theorem hasEntireExponentialType_entireExponentialType {F : ℂ → ℂ}
    (hfin : HasFiniteExponentialType F) :
    HasEntireExponentialType F (entireExponentialType F) := by
  refine ⟨hfin.differentiable, fun ε hε ↦ ?_⟩
  have h := hasEntireExponentialType_of_entireExponentialType_lt hfin
    (by linarith : entireExponentialType F < entireExponentialType F + ε / 2)
  obtain ⟨C, hC, hb⟩ := h.2 (ε / 2) (half_pos hε)
  refine ⟨C, hC, fun z ↦ (hb z).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z))) hC.le

/-- Any function with `HasEntireExponentialType F τ` has growth order at most `1`
(`TauCeti.OrderLE F 1`). -/
theorem HasEntireExponentialType.orderLE_one {F : ℂ → ℂ} {τ : ℝ}
    (hF : HasEntireExponentialType F τ) :
    TauCeti.OrderLE F 1 := by
  rw [TauCeti.orderLE_def]
  intro A' hA'
  obtain ⟨C, _, hb⟩ := hF.2 1 zero_lt_one
  refine (Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun z ↦ ?_)).trans
    (TauCeti.isBigO_exp_mul_norm_rpow (τ + 1) hA')
  simpa only [Real.norm_eq_abs, Real.abs_exp, Real.rpow_one] using hb z

end Definitions

/-! ### Equivalence with the logarithmic growth `limsup` formula -/

section Limsup

private theorem eq_zero_of_hasEntireExponentialType_neg {F : ℂ → ℂ} {τ : ℝ}
    (hF : HasEntireExponentialType F τ) (hτ : τ < 0) : F = 0 := by
  obtain ⟨C, hC, hCb⟩ := hF.2 (-τ / 2) (by linarith)
  have hbd : ∀ z : ℂ, ‖F z‖ ≤ C := fun z ↦ by
    have hexp : Real.exp ((τ + -τ / 2) * ‖z‖) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (norm_nonneg z))
    exact (hCb z).trans (mul_le_of_le_one_right hC.le hexp)
  have hconst := hF.1.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.mpr
    ⟨C, by rintro _ ⟨z, rfl⟩; exact hbd z⟩)
  have htend : Tendsto (fun z : ℂ ↦ ‖F z‖) (cobounded ℂ) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun z : ℂ ↦ C * Real.exp ((τ / 2) * ‖z‖))
      (Eventually.of_forall fun z ↦ by
        rw [norm_norm]
        exact (hCb z).trans_eq (by ring_nf)) ?_
    have hmul : Tendsto (fun z : ℂ ↦ (τ / 2) * ‖z‖) (cobounded ℂ) atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_norm_cobounded_atTop
    simpa using (Real.tendsto_exp_atBot.comp hmul).const_mul C
  ext z
  have hFz := tendsto_nhds_unique (htend.congr fun w ↦ by rw [hconst w z]) tendsto_const_nhds
  simpa using norm_eq_zero.mp hFz.symm

private theorem eventually_norm_le_exp_of_limsup_lt {F : ℂ → ℂ} {τ : ℝ}
    (hlim : Filter.limsup (fun z : ℂ ↦ (‖z‖⁻¹ * Real.log ‖F z‖ : EReal)) (cobounded ℂ) <
      (τ : EReal)) :
    ∀ᶠ z : ℂ in cobounded ℂ, ‖F z‖ ≤ Real.exp (τ * ‖z‖) := by
  have hev := Filter.eventually_lt_of_limsup_lt hlim
  obtain ⟨R, _, hR⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp hev
  rw [Filter.hasBasis_cobounded_norm.eventually_iff]
  refine ⟨max R 1, trivial, fun z hz ↦ ?_⟩
  have hzR : R ≤ ‖z‖ := (le_max_left R 1).trans hz
  have hzpos : 0 < ‖z‖ := zero_lt_one.trans_le ((le_max_right R 1).trans hz)
  have hlt_real : ‖z‖⁻¹ * Real.log ‖F z‖ < τ := EReal.coe_lt_coe_iff.mp (hR hzR)
  by_cases hFz : F z = 0
  · simp only [hFz, norm_zero]
    exact (Real.exp_pos _).le
  · have hlog : Real.log ‖F z‖ < τ * ‖z‖ := by
      have h1 := mul_lt_mul_of_pos_left hlt_real hzpos
      rw [← mul_assoc, mul_inv_cancel₀ hzpos.ne', one_mul] at h1
      exact h1.trans_eq (mul_comm _ _)
    rw [← Real.exp_log (norm_pos_iff.mpr hFz)]
    exact (Real.exp_lt_exp.mpr hlog).le

/-- For any nonzero entire function `F : ℂ → ℂ`, the logarithmic growth `limsup` on
`Metric.cobounded ℂ` is nonnegative. -/
theorem limsup_norm_log_nonneg_of_differentiable_ne_zero {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hFne : F ≠ 0) :
    0 ≤ Filter.limsup (fun z : ℂ ↦ (‖z‖⁻¹ * Real.log ‖F z‖ : EReal)) (cobounded ℂ) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨τ, hτ_neg, hτ_gt⟩ : ∃ τ : ℝ, τ < 0 ∧
      Filter.limsup (fun z : ℂ ↦ (‖z‖⁻¹ * Real.log ‖F z‖ : EReal)) (cobounded ℂ) < (τ : EReal) := by
    by_cases hbot_eq :
        Filter.limsup (fun z : ℂ ↦ (‖z‖⁻¹ * Real.log ‖F z‖ : EReal)) (cobounded ℂ) = ⊥
    · exact ⟨-1, by norm_num, by rw [hbot_eq]; exact EReal.bot_lt_coe _⟩
    · have htop_ne :
          Filter.limsup (fun z : ℂ ↦ (‖z‖⁻¹ * Real.log ‖F z‖ : EReal)) (cobounded ℂ) ≠ ⊤ :=
        (hlt.trans (EReal.coe_lt_top 0)).ne
      set L : ℝ :=
        (Filter.limsup (fun z : ℂ ↦ (‖z‖⁻¹ * Real.log ‖F z‖ : EReal)) (cobounded ℂ)).toReal
      have hL_eq : (L : EReal) =
          Filter.limsup (fun z : ℂ ↦ (‖z‖⁻¹ * Real.log ‖F z‖ : EReal)) (cobounded ℂ) :=
        EReal.coe_toReal htop_ne hbot_eq
      have hL_neg : L < 0 := by
        rw [← EReal.coe_lt_coe_iff, hL_eq]
        exact hlt
      exact ⟨L / 2, by linarith, by rw [← hL_eq, EReal.coe_lt_coe_iff]; linarith⟩
  have hev := eventually_norm_le_exp_of_limsup_lt hτ_gt
  obtain ⟨R, _, hR⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp hev
  let R' : ℝ := max R 0
  have hcont : ContinuousOn (fun z : ℂ ↦ ‖F z‖) (closedBall 0 R') :=
    hF.continuous.norm.continuousOn
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R').bddAbove_image hcont
  let C : ℝ := max 1 ((max M 0) * Real.exp (-τ * R'))
  have hbd : ∀ z : ℂ, ‖F z‖ ≤ C := fun z ↦ by
    by_cases hz : R' ≤ ‖z‖
    · have h1 : ‖F z‖ ≤ Real.exp (τ * ‖z‖) := hR ((le_max_left R 0).trans hz)
      have h2 : Real.exp (τ * ‖z‖) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hτ_neg.le (norm_nonneg z))
      exact h1.trans (h2.trans (le_max_left _ _))
    · push Not at hz
      have hMz : ‖F z‖ ≤ M := hM ⟨z, mem_closedBall_zero_iff.mpr hz.le, rfl⟩
      have h1 : 1 ≤ Real.exp (-τ * R') :=
        Real.one_le_exp (mul_nonneg (neg_nonneg.mpr hτ_neg.le) (le_max_right R 0))
      calc ‖F z‖ ≤ max M 0 := hMz.trans (le_max_left _ _)
        _ ≤ max M 0 * Real.exp (-τ * R') := le_mul_of_one_le_right (le_max_right _ _) h1
        _ ≤ C := le_max_right _ _
  have hconst := hF.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.mpr
    ⟨C, by rintro _ ⟨z, rfl⟩; exact hbd z⟩)
  have htend : Tendsto (fun z : ℂ ↦ ‖F z‖) (cobounded ℂ) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun z : ℂ ↦ Real.exp (τ * ‖z‖))
      (hev.mono fun z hz ↦ by simpa only [norm_norm] using hz) ?_
    exact Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg hτ_neg tendsto_norm_cobounded_atTop)
  apply hFne
  ext z
  have hFz := tendsto_nhds_unique (htend.congr fun w ↦ by rw [hconst w z]) tendsto_const_nhds
  simpa using norm_eq_zero.mp hFz.symm

/-- **Limsup characterization of exponential type** for `0 ≤ τ`: an entire function `F : ℂ → ℂ`
satisfies `HasEntireExponentialType F τ` if and only if
`Filter.limsup (fun z : ℂ ↦ (‖z‖⁻¹ * Real.log ‖F z‖ : EReal)) (Metric.cobounded ℂ) ≤ (τ : EReal)`.
-/
theorem hasEntireExponentialType_iff_limsup_le {F : ℂ → ℂ} (hF : Differentiable ℂ F) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    HasEntireExponentialType F τ ↔
      Filter.limsup (fun z : ℂ ↦ (‖z‖⁻¹ * Real.log ‖F z‖ : EReal)) (cobounded ℂ) ≤ (τ : EReal) := by
  constructor
  · intro hFτ
    rw [Filter.limsup_le_iff]
    intro y hy
    by_cases hy_top : y = ⊤
    · subst hy_top
      filter_upwards with z
      exact EReal.coe_lt_top _
    · have hy_bot : y ≠ ⊥ := fun hbot ↦ absurd (hbot ▸ hy) not_lt_bot
      set y_real : ℝ := y.toReal
      have hy_eq : (y_real : EReal) = y := EReal.coe_toReal hy_top hy_bot
      rw [← hy_eq] at hy ⊢
      have hτy : τ < y_real := EReal.coe_lt_coe_iff.mp hy
      let ε : ℝ := (y_real - τ) / 3
      have hε : 0 < ε := by dsimp [ε]; linarith
      obtain ⟨C, hC, hb⟩ := hFτ.2 ε hε
      let R : ℝ := max 1 (|Real.log C| / ε + 1)
      rw [Filter.hasBasis_cobounded_norm.eventually_iff]
      refine ⟨R, trivial, fun z hz ↦ ?_⟩
      have hz1 : 1 ≤ ‖z‖ := (le_max_left 1 _).trans hz
      have hzpos : 0 < ‖z‖ := zero_lt_one.trans_le hz1
      have hz_log : |Real.log C| / ε < ‖z‖ := by
        have := (le_max_right 1 (|Real.log C| / ε + 1)).trans hz
        linarith
      rw [← EReal.coe_mul, EReal.coe_lt_coe_iff]
      by_cases hFz : F z = 0
      · simp only [hFz, norm_zero, Real.log_zero, mul_zero]
        exact hτ.trans_lt hτy
      · have hlog : Real.log ‖F z‖ ≤ Real.log C + (τ + ε) * ‖z‖ := by
          have h1 := Real.log_le_log (norm_pos_iff.mpr hFz) (hb z)
          rwa [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
        have hdiv_log : ‖z‖⁻¹ * Real.log C < ε := by
          have h1 : ‖z‖⁻¹ * Real.log C ≤ ‖z‖⁻¹ * |Real.log C| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (inv_nonneg.mpr hzpos.le)
          have h2 : ‖z‖⁻¹ * |Real.log C| < ε := by
            rw [inv_mul_lt_iff₀ hzpos]
            exact (div_lt_iff₀ hε).mp hz_log
          exact h1.trans_lt h2
        calc ‖z‖⁻¹ * Real.log ‖F z‖
            ≤ ‖z‖⁻¹ * (Real.log C + (τ + ε) * ‖z‖) :=
              mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hzpos.le)
          _ = ‖z‖⁻¹ * Real.log C + (τ + ε) := by
              rw [mul_add, ← mul_assoc, mul_comm ‖z‖⁻¹ (τ + ε), mul_assoc,
                inv_mul_cancel₀ hzpos.ne', mul_one]
          _ < ε + (τ + ε) := by linarith
          _ < y_real := by dsimp [ε]; linarith
  · intro hlim
    refine ⟨hF, fun ε hε ↦ ?_⟩
    have hlt : Filter.limsup (fun z : ℂ ↦ (‖z‖⁻¹ * Real.log ‖F z‖ : EReal)) (cobounded ℂ) <
        ((τ + ε : ℝ) : EReal) :=
      hlim.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
    have hev := eventually_norm_le_exp_of_limsup_lt hlt
    obtain ⟨R, _, hR⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp hev
    let R' : ℝ := max R 0
    have hcont : ContinuousOn (fun z : ℂ ↦ ‖F z‖) (closedBall 0 R') :=
      hF.continuous.norm.continuousOn
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R').bddAbove_image hcont
    refine ⟨max M 1, zero_lt_one.trans_le (le_max_right _ _), fun z ↦ ?_⟩
    by_cases hz : R' ≤ ‖z‖
    · exact (hR ((le_max_left R 0).trans hz)).trans
        (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_right _ _))
    · push Not at hz
      have hMz : ‖F z‖ ≤ M := hM ⟨z, mem_closedBall_zero_iff.mpr hz.le, rfl⟩
      have hexp1 : 1 ≤ Real.exp ((τ + ε) * ‖z‖) :=
        Real.one_le_exp (mul_nonneg (by linarith) (norm_nonneg z))
      calc ‖F z‖ ≤ max M 1 := hMz.trans (le_max_left _ _)
        _ ≤ max M 1 * Real.exp ((τ + ε) * ‖z‖) :=
            le_mul_of_one_le_right (zero_le_one.trans (le_max_right _ _)) hexp1

/-- **Limsup characterization of exponential type for nonzero entire functions** (for arbitrary
real `τ : ℝ`): if `F ≠ 0` is entire, then `HasEntireExponentialType F τ` holds if and only if
`Filter.limsup (fun z : ℂ ↦ (‖z‖⁻¹ * Real.log ‖F z‖ : EReal)) (Metric.cobounded ℂ) ≤ (τ : EReal)`.
-/
theorem hasEntireExponentialType_iff_limsup_le_of_ne_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hFne : F ≠ 0) (τ : ℝ) :
    HasEntireExponentialType F τ ↔
      Filter.limsup (fun z : ℂ ↦ (‖z‖⁻¹ * Real.log ‖F z‖ : EReal)) (cobounded ℂ) ≤ (τ : EReal) := by
  rcases le_or_gt 0 τ with hτ | hτ
  · exact hasEntireExponentialType_iff_limsup_le hF hτ
  · refine ⟨fun h ↦ False.elim (hFne (eq_zero_of_hasEntireExponentialType_neg h hτ)), fun h ↦ ?_⟩
    have h0 := limsup_norm_log_nonneg_of_differentiable_ne_zero hF hFne
    exact False.elim (not_lt.mpr (EReal.coe_le_coe_iff.mp (h0.trans h)) hτ)

/-- For a nonzero entire function of finite exponential type, its numerical exponential type
coincides with the logarithmic growth `limsup` on `Metric.cobounded ℂ`. -/
theorem coe_entireExponentialType_eq_limsup {F : ℂ → ℂ} (hFne : F ≠ 0)
    (hfin : HasFiniteExponentialType F) :
    (entireExponentialType F : EReal) =
      Filter.limsup (fun z : ℂ ↦ (‖z‖⁻¹ * Real.log ‖F z‖ : EReal)) (cobounded ℂ) := by
  have hle : Filter.limsup (fun z : ℂ ↦ (‖z‖⁻¹ * Real.log ‖F z‖ : EReal)) (cobounded ℂ) ≤
      (entireExponentialType F : EReal) :=
    (hasEntireExponentialType_iff_limsup_le hfin.differentiable (entireExponentialType_nonneg F)).mp
      (hasEntireExponentialType_entireExponentialType hfin)
  have hge0 : 0 ≤ Filter.limsup (fun z : ℂ ↦ (‖z‖⁻¹ * Real.log ‖F z‖ : EReal)) (cobounded ℂ) :=
    limsup_norm_log_nonneg_of_differentiable_ne_zero hfin.differentiable hFne
  have hne_top :
      Filter.limsup (fun z : ℂ ↦ (‖z‖⁻¹ * Real.log ‖F z‖ : EReal)) (cobounded ℂ) ≠ ⊤ :=
    (hle.trans_lt (EReal.coe_lt_top _)).ne
  have hne_bot :
      Filter.limsup (fun z : ℂ ↦ (‖z‖⁻¹ * Real.log ‖F z‖ : EReal)) (cobounded ℂ) ≠ ⊥ :=
    (EReal.bot_lt_coe 0 |>.trans_le hge0).ne'
  set L : ℝ :=
    (Filter.limsup (fun z : ℂ ↦ (‖z‖⁻¹ * Real.log ‖F z‖ : EReal)) (cobounded ℂ)).toReal
  have hL_eq : (L : EReal) =
      Filter.limsup (fun z : ℂ ↦ (‖z‖⁻¹ * Real.log ‖F z‖ : EReal)) (cobounded ℂ) :=
    EReal.coe_toReal hne_top hne_bot
  have hL_nn : 0 ≤ L := EReal.coe_le_coe_iff.mp (hL_eq ▸ hge0)
  have hFL : HasEntireExponentialType F L :=
    (hasEntireExponentialType_iff_limsup_le hfin.differentiable hL_nn).mpr hL_eq.ge
  exact le_antisymm (hL_eq ▸ EReal.coe_le_coe_iff.mpr
    (entireExponentialType_le_of_hasEntireExponentialType hL_nn hFL)) hle

end Limsup

/-! ### Closure properties -/

section Closure

/-- The zero function has exponential type `τ` for every `τ : ℝ`. -/
theorem hasEntireExponentialType_zero (τ : ℝ) : HasEntireExponentialType (0 : ℂ → ℂ) τ :=
  ⟨differentiable_const 0, fun _ _ ↦ ⟨1, zero_lt_one, fun z ↦ by
    simp only [Pi.zero_apply, norm_zero, one_mul]
    exact (Real.exp_pos _).le⟩⟩

/-- Constant functions have exponential type `τ` for every `τ ≥ 0`. -/
theorem hasEntireExponentialType_const (c : ℂ) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasEntireExponentialType (fun _ : ℂ ↦ c) τ :=
  ⟨differentiable_const c, fun ε hε ↦ ⟨‖c‖ + 1, by positivity, fun z ↦ by
    have hexp : 1 ≤ Real.exp ((τ + ε) * ‖z‖) :=
      Real.one_le_exp (mul_nonneg (by linarith) (norm_nonneg z))
    calc ‖c‖ ≤ ‖c‖ + 1 := by linarith
      _ ≤ (‖c‖ + 1) * Real.exp ((τ + ε) * ‖z‖) := le_mul_of_one_le_right (by positivity) hexp⟩⟩

/-- Constant functions have numerical exponential type `0`. -/
@[simp]
theorem entireExponentialType_const (c : ℂ) : entireExponentialType (fun _ : ℂ ↦ c) = 0 :=
  le_antisymm
    (entireExponentialType_le_of_hasEntireExponentialType le_rfl
      (hasEntireExponentialType_const c le_rfl))
    (entireExponentialType_nonneg _)

/-- Closure of `HasEntireExponentialType` under addition, taking the maximum of the two types. -/
theorem HasEntireExponentialType.add {F G : ℂ → ℂ} {τ₁ τ₂ : ℝ}
    (hF : HasEntireExponentialType F τ₁) (hG : HasEntireExponentialType G τ₂) :
    HasEntireExponentialType (F + G) (max τ₁ τ₂) := by
  refine ⟨hF.1.add hG.1, fun ε hε ↦ ?_⟩
  obtain ⟨CF, hCF, hbF⟩ := (hF.mono (le_max_left τ₁ τ₂)).2 ε hε
  obtain ⟨CG, hCG, hbG⟩ := (hG.mono (le_max_right τ₁ τ₂)).2 ε hε
  refine ⟨CF + CG, add_pos hCF hCG, fun z ↦ ?_⟩
  calc ‖(F + G) z‖ ≤ ‖F z‖ + ‖G z‖ := norm_add_le _ _
    _ ≤ CF * Real.exp ((max τ₁ τ₂ + ε) * ‖z‖) + CG * Real.exp ((max τ₁ τ₂ + ε) * ‖z‖) :=
        add_le_add (hbF z) (hbG z)
    _ = (CF + CG) * Real.exp ((max τ₁ τ₂ + ε) * ‖z‖) := by ring

/-- Closure of `HasEntireExponentialType` under negation. -/
theorem HasEntireExponentialType.neg {F : ℂ → ℂ} {τ : ℝ} (hF : HasEntireExponentialType F τ) :
    HasEntireExponentialType (-F) τ := by
  refine ⟨hF.1.neg, fun ε hε ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := hF.2 ε hε
  exact ⟨C, hC, fun z ↦ by simpa only [Pi.neg_apply, norm_neg] using hb z⟩

/-- Closure of `HasEntireExponentialType` under subtraction, taking the maximum of the two types. -/
theorem HasEntireExponentialType.sub {F G : ℂ → ℂ} {τ₁ τ₂ : ℝ}
    (hF : HasEntireExponentialType F τ₁) (hG : HasEntireExponentialType G τ₂) :
    HasEntireExponentialType (F - G) (max τ₁ τ₂) := by
  rw [sub_eq_add_neg]
  exact hF.add hG.neg

/-- Closure of `HasEntireExponentialType` under constant scalar multiplication. -/
theorem HasEntireExponentialType.const_mul (c : ℂ) {F : ℂ → ℂ} {τ : ℝ}
    (hF : HasEntireExponentialType F τ) : HasEntireExponentialType (fun z ↦ c * F z) τ := by
  refine ⟨hF.1.const_mul c, fun ε hε ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := hF.2 ε hε
  refine ⟨(‖c‖ + 1) * C, by positivity, fun z ↦ ?_⟩
  rw [norm_mul]
  calc ‖c‖ * ‖F z‖ ≤ (‖c‖ + 1) * (C * Real.exp ((τ + ε) * ‖z‖)) :=
        mul_le_mul (by linarith) (hb z) (norm_nonneg _) (by positivity)
    _ = (‖c‖ + 1) * C * Real.exp ((τ + ε) * ‖z‖) := by ring

/-- Closure of `HasEntireExponentialType` under pointwise multiplication, adding the two types. -/
theorem HasEntireExponentialType.mul {F G : ℂ → ℂ} {τ₁ τ₂ : ℝ}
    (hF : HasEntireExponentialType F τ₁) (hG : HasEntireExponentialType G τ₂) :
    HasEntireExponentialType (F * G) (τ₁ + τ₂) := by
  refine ⟨hF.1.mul hG.1, fun ε hε ↦ ?_⟩
  obtain ⟨CF, hCF, hbF⟩ := hF.2 (ε / 2) (half_pos hε)
  obtain ⟨CG, hCG, hbG⟩ := hG.2 (ε / 2) (half_pos hε)
  refine ⟨CF * CG, mul_pos hCF hCG, fun z ↦ ?_⟩
  rw [Pi.mul_apply, norm_mul]
  calc ‖F z‖ * ‖G z‖
      ≤ (CF * Real.exp ((τ₁ + ε / 2) * ‖z‖)) * (CG * Real.exp ((τ₂ + ε / 2) * ‖z‖)) :=
        mul_le_mul (hbF z) (hbG z) (norm_nonneg _) (by positivity)
    _ = CF * CG * (Real.exp ((τ₁ + ε / 2) * ‖z‖) * Real.exp ((τ₂ + ε / 2) * ‖z‖)) := by ring
    _ = CF * CG * Real.exp ((τ₁ + τ₂ + ε) * ‖z‖) := by
        rw [← Real.exp_add]; congr 2; ring

/-- Closure of `HasEntireExponentialType` under finite sums. -/
theorem HasEntireExponentialType.sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} {τ : ℝ}
    (hF : ∀ i ∈ s, HasEntireExponentialType (F i) τ) :
    HasEntireExponentialType (fun z ↦ ∑ i ∈ s, F i z) τ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (by simpa only [Pi.zero_def] using hasEntireExponentialType_zero τ :
        HasEntireExponentialType (fun _ : ℂ ↦ (0 : ℂ)) τ)
  | @insert i s hi ih =>
    have heq : (fun z ↦ ∑ j ∈ insert i s, F j z) = F i + fun z ↦ ∑ j ∈ s, F j z := by
      ext z; simp [Finset.sum_insert hi]
    rw [heq]
    have h1 := hF i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
    simpa only [max_self] using h1.add h2

/-- Scaling the complex argument `z ↦ F (a * z)` multiplies the exponential type by `‖a‖`. -/
theorem HasEntireExponentialType.comp_scale (a : ℂ) {F : ℂ → ℂ} {τ : ℝ}
    (hF : HasEntireExponentialType F τ) :
    HasEntireExponentialType (fun z ↦ F (a * z)) (‖a‖ * τ) := by
  rcases lt_or_ge τ 0 with hτ | hτ
  · have h0 := eq_zero_of_hasEntireExponentialType_neg hF hτ
    simpa only [h0, Pi.zero_def] using hasEntireExponentialType_zero (‖a‖ * τ)
  · rcases eq_or_ne a 0 with rfl | ha
    · simpa using hasEntireExponentialType_const (F 0) le_rfl
    · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      refine ⟨hF.1.comp (differentiable_id.const_mul a), fun ε hε ↦ ?_⟩
      obtain ⟨C, hC, hb⟩ := hF.2 (ε / ‖a‖) (div_pos hε ha_pos)
      refine ⟨C, hC, fun z ↦ (hb (a * z)).trans_eq ?_⟩
      rw [norm_mul]
      congr 2
      field_simp [ha_pos.ne']

/-- Translating the complex argument `z ↦ F (z + b)` preserves `HasEntireExponentialType F τ`. -/
theorem HasEntireExponentialType.comp_add (b : ℂ) {F : ℂ → ℂ} {τ : ℝ}
    (hF : HasEntireExponentialType F τ) :
    HasEntireExponentialType (fun z ↦ F (z + b)) τ := by
  rcases lt_or_ge τ 0 with hτ | hτ
  · have h0 := eq_zero_of_hasEntireExponentialType_neg hF hτ
    simpa only [h0, Pi.zero_def] using hasEntireExponentialType_zero τ
  · refine ⟨hF.1.comp (differentiable_id.add_const b), fun ε hε ↦ ?_⟩
    obtain ⟨C, hC, hb⟩ := hF.2 ε hε
    refine ⟨C * Real.exp ((τ + ε) * ‖b‖), by positivity, fun z ↦ (hb (z + b)).trans ?_⟩
    have htri : (τ + ε) * ‖z + b‖ ≤ (τ + ε) * ‖b‖ + (τ + ε) * ‖z‖ := by
      have h1 : ‖z + b‖ ≤ ‖z‖ + ‖b‖ := norm_add_le z b
      nlinarith
    calc C * Real.exp ((τ + ε) * ‖z + b‖)
        ≤ C * Real.exp ((τ + ε) * ‖b‖ + (τ + ε) * ‖z‖) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htri) hC.le
      _ = C * Real.exp ((τ + ε) * ‖b‖) * Real.exp ((τ + ε) * ‖z‖) := by
          rw [Real.exp_add, mul_assoc]

/-- `Complex.conjMirror` preserves `HasEntireExponentialType`. -/
theorem HasEntireExponentialType.conjMirror {F : ℂ → ℂ} {τ : ℝ}
    (hF : HasEntireExponentialType F τ) : HasEntireExponentialType (conjMirror F) τ := by
  refine ⟨differentiable_conjMirror hF.1, fun ε hε ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := hF.2 ε hε
  refine ⟨C, hC, fun z ↦ ?_⟩
  simpa only [conjMirror_apply, RingHomIsometric.norm_map] using hb (starRingEnd ℂ z)

/-- `HasEntireExponentialType` is invariant under `Complex.conjMirror`. -/
@[simp]
theorem hasEntireExponentialType_conjMirror_iff (F : ℂ → ℂ) (τ : ℝ) :
    HasEntireExponentialType (conjMirror F) τ ↔ HasEntireExponentialType F τ :=
  ⟨fun h ↦ by simpa only [conjMirror_conjMirror] using h.conjMirror,
    fun h ↦ h.conjMirror⟩

/-- The numerical exponential type is invariant under `Complex.conjMirror`. -/
@[simp]
theorem entireExponentialType_conjMirror (F : ℂ → ℂ) :
    entireExponentialType (conjMirror F) = entireExponentialType F := by
  simp only [entireExponentialType_def, hasEntireExponentialType_conjMirror_iff]

/-- Closure of `HasEntireExponentialType` under complex differentiation `deriv`. -/
theorem HasEntireExponentialType.deriv {F : ℂ → ℂ} {τ : ℝ} (hF : HasEntireExponentialType F τ) :
    HasEntireExponentialType (deriv F) τ := by
  rcases lt_or_ge τ 0 with hτ | hτ
  · have h0 := eq_zero_of_hasEntireExponentialType_neg hF hτ
    simpa [h0] using hasEntireExponentialType_zero τ
  · refine ⟨hF.1.deriv, fun ε hε ↦ ?_⟩
    obtain ⟨C, hC, hb⟩ := hF.2 ε hε
    refine ⟨C * Real.exp (τ + ε), by positivity, fun z ↦ ?_⟩
    have hbd : ∀ w ∈ sphere z 1, ‖F w‖ ≤ C * Real.exp ((τ + ε) * (‖z‖ + 1)) := fun w hw ↦ by
      have hw_norm : ‖w‖ ≤ ‖z‖ + 1 := by
        have h1 : ‖w - z‖ = 1 := by simpa [mem_sphere_iff_norm] using hw
        calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
          _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
          _ = ‖z‖ + 1 := by rw [h1, add_comm]
      exact (hb w).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw_norm (by linarith))) hC.le)
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (c := z) (R := 1) zero_lt_one hF.1.diffContOnCl hbd
    rw [div_one, mul_add, mul_one, Real.exp_add] at hcauchy
    linarith

/-- Closure of `HasEntireExponentialType` under divided differences `dslope F w`. -/
theorem HasEntireExponentialType.dslope {F : ℂ → ℂ} {τ : ℝ}
    (hF : HasEntireExponentialType F τ) (w : ℂ) :
    HasEntireExponentialType (_root_.dslope F w) τ := by
  rcases lt_or_ge τ 0 with hτ | hτ
  · have h0 := eq_zero_of_hasEntireExponentialType_neg hF hτ
    have hd0 : _root_.dslope F w = 0 := by
      ext z
      by_cases h : z = w
      · simp [h, h0]
      · rw [dslope_of_ne _ h, slope_def_field, h0]
        simp
    simpa only [hd0] using hasEntireExponentialType_zero τ
  · have hdiff : Differentiable ℂ (_root_.dslope F w) := fun z ↦
      ((hF.1.analyticAt z).dslope w).differentiableAt
    refine ⟨hdiff, fun ε hε ↦ ?_⟩
    obtain ⟨C, hC, hb⟩ := hF.2 ε hε
    have hcont : ContinuousOn (fun z : ℂ ↦ ‖_root_.dslope F w z‖) (closedBall w 1) :=
      hdiff.continuous.norm.continuousOn
    obtain ⟨M, hM⟩ := (isCompact_closedBall w 1).bddAbove_image hcont
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ⟨w, mem_closedBall_self zero_le_one, rfl⟩)
    refine ⟨max M (C + ‖F w‖) + 1, by linarith [le_max_left M (C + ‖F w‖)], fun z ↦ ?_⟩
    by_cases hz : z ∈ closedBall w 1
    · have hMz : ‖_root_.dslope F w z‖ ≤ M := hM ⟨z, hz, rfl⟩
      have hexp : 1 ≤ Real.exp ((τ + ε) * ‖z‖) :=
        Real.one_le_exp (mul_nonneg (by linarith) (norm_nonneg z))
      calc ‖_root_.dslope F w z‖ ≤ max M (C + ‖F w‖) + 1 := by
            linarith [le_max_left M (C + ‖F w‖)]
        _ ≤ (max M (C + ‖F w‖) + 1) * Real.exp ((τ + ε) * ‖z‖) :=
            le_mul_of_one_le_right (by positivity) hexp
    · rw [mem_closedBall, dist_eq_norm, not_le] at hz
      have hne : z ≠ w := fun heq ↦ by rw [heq, sub_self, norm_zero] at hz; linarith
      rw [dslope_of_ne _ hne, slope_def_field, norm_div]
      have hexp : 1 ≤ Real.exp ((τ + ε) * ‖z‖) :=
        Real.one_le_exp (mul_nonneg (by linarith) (norm_nonneg z))
      have hnum : ‖F z - F w‖ ≤ (C + ‖F w‖) * Real.exp ((τ + ε) * ‖z‖) := by
        calc ‖F z - F w‖ ≤ ‖F z‖ + ‖F w‖ := norm_sub_le _ _
          _ ≤ C * Real.exp ((τ + ε) * ‖z‖) + ‖F w‖ * Real.exp ((τ + ε) * ‖z‖) :=
              add_le_add (hb z) (le_mul_of_one_le_right (norm_nonneg _) hexp)
          _ = (C + ‖F w‖) * Real.exp ((τ + ε) * ‖z‖) := by ring
      calc ‖F z - F w‖ / ‖z - w‖ ≤ ‖F z - F w‖ / 1 :=
            div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hz.le
        _ = ‖F z - F w‖ := div_one _
        _ ≤ (C + ‖F w‖) * Real.exp ((τ + ε) * ‖z‖) := hnum
        _ ≤ (max M (C + ‖F w‖) + 1) * Real.exp ((τ + ε) * ‖z‖) :=
            mul_le_mul_of_nonneg_right (by linarith [le_max_right M (C + ‖F w‖)])
              (Real.exp_pos _).le

end Closure

/-! ### Quotient growth lemma via Hadamard factorization and minimum modulus -/

section QuotientGrowth

private theorem exists_real_avoiding_balls {ι : Type*}
    (c : ι → ℂ) (ε : ι → ℝ) (hε : Summable ε) (R₀ : ℝ) :
    ∃ R : ℝ, max R₀ 0 ≤ R ∧
      R ≤ max R₀ 0 + (2 * (∑' i : ι, max (ε i) 0) + 1) ∧
      ∀ (i : ι) (z : ℂ), ‖z‖ = R → z ∉ Metric.ball (c i) (ε i) := by
  have : Countable ε.support := hε.countable_support
  have hsum_max : Summable (fun i : ι ↦ max (ε i) 0) :=
    hε.norm.of_nonneg_of_le (fun _ ↦ le_max_right _ _) fun i ↦
      max_le (le_abs_self _) (abs_nonneg _)
  set M : ℝ := ∑' i : ι, max (ε i) 0
  have _hM_nn : 0 ≤ M := tsum_nonneg fun _ ↦ le_max_right _ _
  set L : ℝ := 2 * M + 1
  have hL_pos : 0 < L := by positivity
  set R₁ : ℝ := max R₀ 0
  have hmeas : ¬ (Set.Icc R₁ (R₁ + L) ⊆
      ⋃ i : ε.support, Set.Ioo (‖c i‖ - max (ε i) 0) (‖c i‖ + max (ε i) 0)) := by
    intro hsub
    have hvol := MeasureTheory.measure_mono (μ := volume) hsub
    rw [Real.volume_Icc, add_sub_cancel_left] at hvol
    have hunion : volume (⋃ i : ε.support, Set.Ioo (‖c i‖ - max (ε i) 0) (‖c i‖ + max (ε i) 0)) ≤
        ∑' i : ε.support, ENNReal.ofReal (2 * max (ε i) 0) := by
      refine (measure_iUnion_le _).trans (tsum_le_tsum fun i ↦ ?_)
      rw [Real.volume_Ioo]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))
    have htsum_eq :
        ∑' i : ε.support, ENNReal.ofReal (2 * max (ε i) 0) = ENNReal.ofReal (2 * M) := by
      have hsum_pos : Summable (fun i : ι ↦ 2 * max (ε i) 0) := hsum_max.mul_left 2
      have hsup : ∑' i : ε.support, (2 * max (ε (i : ι)) 0) = ∑' i : ι, (2 * max (ε i) 0) := by
        refine tsum_subtype_eq_of_support_subset (f := fun i ↦ 2 * max (ε i) 0) (s := ε.support)
          fun i hi ↦ ?_
        by_contra hi0
        rw [Function.mem_support, not_not] at hi0
        exact hi (by simp [hi0])
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg zero_le_two (le_max_right _ _))
          (hsum_pos.subtype (· ∈ ε.support)), hsup, tsum_mul_left]
    have hlt : ENNReal.ofReal (2 * M) < ENNReal.ofReal L :=
      ENNReal.ofReal_lt_ofReal_iff hL_pos |>.mpr (by dsimp [L]; linarith)
    exact lt_irrefl _ ((hvol.trans (hunion.trans_eq htsum_eq)).trans_lt hlt)
  obtain ⟨R, ⟨hR_lo, hR_hi⟩, hR_not⟩ := Set.not_subset.mp hmeas
  refine ⟨R, hR_lo, hR_hi, fun i z hz hzball ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hzball
  have htri : |R - ‖c i‖| ≤ ‖z - c i‖ := hz ▸ abs_norm_sub_norm_le z (c i)
  have hε_pos : 0 < ε i := lt_of_le_of_lt (norm_nonneg _) hzball
  have habs : |R - ‖c i‖| < max (ε i) 0 := by
    rw [max_eq_left hε_pos.le]; exact htri.trans_lt hzball
  rw [abs_sub_lt_iff] at habs
  exact hR_not (Set.mem_iUnion.mpr ⟨⟨i, Function.mem_support.mpr hε_pos.ne'⟩,
    by linarith, by linarith⟩)

private lemma mmp_div_bound {A H N D : ℂ → ℂ} {r r' c C_P a_D C_N K_N : ℝ}
    (hr'1 : 1 ≤ r') (hH : Differentiable ℂ H) (hc : 0 < c) (hCP : 0 ≤ C_P)
    (haD : 0 ≤ a_D) (hCN : 0 ≤ C_N) (hKN : 0 ≤ K_N)
    (hsum_eps : Summable (fun ρ : (MeromorphicOn.divisor A Set.univ).support ↦
      ‖(ρ : ℂ)‖ ^ (-r)))
    (hD_low : ∀ z : ℂ, (∀ ρ : (MeromorphicOn.divisor A Set.univ).support,
        z ∉ Metric.ball (ρ : ℂ) (‖(ρ : ℂ)‖ ^ (-r))) →
      c * Real.exp (-(a_D * ‖z‖ + C_P * ‖z‖ ^ r')) ≤ ‖D z‖)
    (hN_bd : ∀ z : ℂ, ‖N z‖ ≤ C_N * Real.exp (K_N * ‖z‖))
    (hprod : ∀ z : ℂ, H z * D z = N z) :
    ∀ w : ℂ, 2 * (∑' ρ : (MeromorphicOn.divisor A Set.univ).support, ‖(ρ : ℂ)‖ ^ (-r)) + 2 ≤ ‖w‖ →
      ‖H w‖ ≤ (C_N / c) * Real.exp ((2 ^ r' * (K_N + a_D + C_P)) * ‖w‖ ^ r') := by
  set M_eps : ℝ := ∑' ρ : (MeromorphicOn.divisor A Set.univ).support, ‖(ρ : ℂ)‖ ^ (-r)
  intro w hw
  have hM_nn : 0 ≤ M_eps := tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hw1 : 1 ≤ ‖w‖ := by linarith
  obtain ⟨R, hR_lo, hR_hi, hR_avoid⟩ := exists_real_avoiding_balls
    (fun ρ : (MeromorphicOn.divisor A Set.univ).support ↦ (ρ : ℂ))
    (fun ρ ↦ ‖(ρ : ℂ)‖ ^ (-r)) hsum_eps (‖w‖ + 1)
  rw [max_eq_left (by positivity : (0 : ℝ) ≤ ‖w‖ + 1)] at hR_lo hR_hi
  rw [show (∑' ρ : (MeromorphicOn.divisor A Set.univ).support,
      max (‖(ρ : ℂ)‖ ^ (-r)) 0) = M_eps from
    tsum_congr fun ρ ↦ max_eq_left (Real.rpow_nonneg (norm_nonneg _) _)] at hR_hi
  have hR_w : ‖w‖ < R := by linarith
  have hR_le_2w : R ≤ 2 * ‖w‖ := by linarith
  have hR_ge1 : 1 ≤ R := hw1.trans hR_w.le
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge1
  have hsph : ∀ ζ ∈ sphere (0 : ℂ) R,
      ‖H ζ‖ ≤ (C_N / c) * Real.exp ((2 ^ r' * (K_N + a_D + C_P)) * ‖w‖ ^ r') := by
    intro ζ hζ
    have hζ_norm : ‖ζ‖ = R := by simpa [mem_sphere_zero_iff_norm] using hζ
    have hDζ : c * Real.exp (-(a_D * R + C_P * R ^ r')) ≤ ‖D ζ‖ := by
      simpa [hζ_norm] using hD_low ζ (fun ρ ↦ hR_avoid ρ ζ hζ_norm)
    have hDζ_pos : 0 < ‖D ζ‖ := lt_of_lt_of_le (by positivity) hDζ
    have hNζ : ‖N ζ‖ ≤ C_N * Real.exp (K_N * R) := by simpa [hζ_norm] using hN_bd ζ
    have hdiv : ‖H ζ‖ = ‖N ζ‖ / ‖D ζ‖ :=
      (eq_div_iff hDζ_pos.ne').mpr (by rw [← norm_mul, hprod ζ])
    have hR_r' : R ≤ R ^ r' := by
      simpa using Real.rpow_le_rpow_of_exponent_le hR_ge1 hr'1
    have hR_2w : R ^ r' ≤ (2 * ‖w‖) ^ r' := Real.rpow_le_rpow hR_pos.le hR_le_2w (by positivity)
    rw [hdiv, div_le_iff₀ hDζ_pos]
    calc ‖N ζ‖ ≤ C_N * Real.exp (K_N * R) := hNζ
      _ = (C_N / c) * Real.exp (K_N * R + (a_D * R + C_P * R ^ r')) *
            (c * Real.exp (-(a_D * R + C_P * R ^ r'))) := by
          have h1 : Real.exp (K_N * R + (a_D * R + C_P * R ^ r')) *
                Real.exp (-(a_D * R + C_P * R ^ r')) = Real.exp (K_N * R) := by
              rw [← Real.exp_add]; congr 1; ring
          calc C_N * Real.exp (K_N * R)
              = (C_N / c) * c * (Real.exp (K_N * R + (a_D * R + C_P * R ^ r')) *
                  Real.exp (-(a_D * R + C_P * R ^ r'))) := by
                rw [div_mul_cancel₀ _ hc.ne', h1]
            _ = (C_N / c) * Real.exp (K_N * R + (a_D * R + C_P * R ^ r')) *
                  (c * Real.exp (-(a_D * R + C_P * R ^ r'))) := by ring
      _ ≤ (C_N / c) * Real.exp ((2 ^ r' * (K_N + a_D + C_P)) * ‖w‖ ^ r') * ‖D ζ‖ := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
            (div_nonneg hCN hc.le)) hDζ (by positivity) (by positivity)
          rw [Real.mul_rpow zero_le_two (norm_nonneg w)] at hR_2w
          calc K_N * R + (a_D * R + C_P * R ^ r')
              ≤ K_N * R ^ r' + (a_D * R ^ r' + C_P * R ^ r') := by gcongr
            _ = (K_N + a_D + C_P) * R ^ r' := by ring
            _ ≤ (K_N + a_D + C_P) * ((2 : ℝ) ^ r' * ‖w‖ ^ r') :=
                mul_le_mul_of_nonneg_left hR_2w (by positivity)
            _ = (2 ^ r' * (K_N + a_D + C_P)) * ‖w‖ ^ r' := by ring
  exact Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) R)
    Metric.isBounded_ball ⟨hH.differentiableOn, hH.continuous.continuousOn⟩
    (fun ζ hζ ↦ hsph ζ (Metric.frontier_ball_subset_sphere hζ))
    (subset_closure (by simpa [mem_ball] using hR_w))

private theorem eq_zero_quad_coeff_of_hadamard {q₁ q₂ : ℂ} {r' M_eps C_A c K_exp : ℝ}
    (hr' : r' < 2) (hCA : 0 < C_A) (hc : 0 < c)
    (hexp_bd : ∀ w : ℂ, 2 * M_eps + 2 ≤ ‖w‖ →
      ‖Complex.exp (q₂ * w ^ 2 + q₁ * w)‖ ≤ (C_A / c) * Real.exp (K_exp * ‖w‖ ^ r')) :
    q₂ = 0 := by
  by_contra hq₂_ne
  let v : ℂ := Complex.exp (Complex.log (starRingEnd ℂ q₂) / 2)
  have hv_sq : v ^ 2 = starRingEnd ℂ q₂ := by
    dsimp [v]
    rw [sq, ← Complex.exp_add, add_halves,
      Complex.exp_log ((map_ne_zero (starRingEnd ℂ)).mpr hq₂_ne)]
  have hv_ne : v ≠ 0 := Complex.exp_ne_zero _
  let u : ℂ := v / (‖v‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
      div_self (norm_ne_zero_iff.mpr hv_ne)]
  have hu_sq : q₂ * u ^ 2 = (‖q₂‖ : ℂ) := by
    have hv_norm_sq : (‖v‖ : ℂ) ^ 2 = (‖q₂‖ : ℂ) := by
      have h1 : ‖v‖ ^ 2 = ‖q₂‖ := by rw [← norm_pow, hv_sq, RingHomIsometric.norm_map]
      exact_mod_cast h1
    have hq₂_c : (‖q₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hq₂_ne)
    dsimp [u]
    rw [div_pow, mul_div_assoc', hv_norm_sq, hv_sq, Complex.mul_conj', sq (‖q₂‖ : ℂ),
      mul_div_cancel_right₀ _ hq₂_c]
  have hq₂_pos : 0 < ‖q₂‖ := norm_pos_iff.mpr hq₂_ne
  have htend : Tendsto (fun t : ℝ ↦ ‖q₂‖ * t ^ 2 + (q₁ * u).re * t - K_exp * t ^ r')
      atTop atTop := by
    have hfactor :
        (fun t : ℝ ↦ t ^ (2 : ℝ) * (‖q₂‖ + (q₁ * u).re * t ^ (-1 : ℝ) -
          K_exp * t ^ (r' - 2))) =ᶠ[atTop]
        fun t : ℝ ↦ ‖q₂‖ * t ^ 2 + (q₁ * u).re * t - K_exp * t ^ r' := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have h1 : t ^ (2 : ℝ) * t ^ (-1 : ℝ) = t := by rw [← Real.rpow_add ht]; norm_num
      have h2 : t ^ (2 : ℝ) * t ^ (r' - 2) = t ^ r' := by
        rw [← Real.rpow_add ht, add_sub_cancel]
      calc t ^ (2 : ℝ) * (‖q₂‖ + (q₁ * u).re * t ^ (-1 : ℝ) - K_exp * t ^ (r' - 2))
          = ‖q₂‖ * t ^ (2 : ℝ) + (q₁ * u).re * (t ^ (2 : ℝ) * t ^ (-1 : ℝ)) -
              K_exp * (t ^ (2 : ℝ) * t ^ (r' - 2)) := by ring
        _ = ‖q₂‖ * t ^ 2 + (q₁ * u).re * t - K_exp * t ^ r' := by
            rw [h1, h2, Real.rpow_two]
    refine Filter.Tendsto.congr' hfactor ?_
    refine Filter.Tendsto.atTop_mul_pos hq₂_pos (tendsto_rpow_atTop (by norm_num)) ?_
    have h1 : Tendsto (fun t : ℝ ↦ (q₁ * u).re * t ^ (-1 : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).const_mul (q₁ * u).re
    have h2 : Tendsto (fun t : ℝ ↦ K_exp * t ^ (r' - 2)) atTop (𝓝 0) := by
      simpa [neg_neg] using (tendsto_rpow_neg_atTop (by linarith : 0 < -(r' - 2))).const_mul K_exp
    simpa using ((tendsto_const_nhds (x := ‖q₂‖)).add h1).sub h2
  obtain ⟨t, ht_ge, ht_big⟩ :=
    ((eventually_ge_atTop (max (2 * M_eps + 2) 1)).and
      (htend.eventually_gt_atTop (Real.log (C_A / c) + 1))).exists
  have ht_norm : ‖(t : ℂ) * u‖ = t := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
      ((le_max_right _ 1).trans ht_ge |>.trans' zero_le_one), hu_norm, mul_one]
  have hbd_t := hexp_bd ((t : ℂ) * u) (by rw [ht_norm]; exact (le_max_left _ 1).trans ht_ge)
  rw [ht_norm, Complex.norm_exp] at hbd_t
  have hre_t : (q₂ * ((t : ℂ) * u) ^ 2 + q₁ * ((t : ℂ) * u)).re =
      ‖q₂‖ * t ^ 2 + (q₁ * u).re * t := by
    rw [mul_pow, mul_comm ((t : ℂ) ^ 2) (u ^ 2), ← mul_assoc q₂, hu_sq,
      show (t : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) from (Complex.ofReal_pow t 2).symm,
      show q₁ * ((t : ℂ) * u) = (q₁ * u) * (t : ℂ) by ring]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
  rw [hre_t] at hbd_t
  have hlog := Real.log_le_log (Real.exp_pos _) hbd_t
  rw [Real.log_exp, Real.log_mul (div_pos hCA hc).ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  linarith

private theorem orderLE_div_of_hasEntireExponentialType_at_zero
    {F A G : ℂ → ℂ} {τF τA : ℝ}
    (hF : HasEntireExponentialType F τF) (hA : HasEntireExponentialType A τA) (hA0 : A 0 = 1)
    (hG : Differentiable ℂ G) (hEq : F = A * G) :
    TauCeti.OrderLE G (3 / 2) := by
  have hA0_ne : A 0 ≠ 0 := by rw [hA0]; exact one_ne_zero
  have hA_ord1 : TauCeti.OrderLE A 1 := hA.orderLE_one
  have hA_ord2 : TauCeti.OrderLE A 2 := hA_ord1.mono (by norm_num)
  have hA_zce : zeroConvergenceExponent A ≤ 1 :=
    (zeroConvergenceExponent_le_growthOrder hA.1 hA0_ne hA_ord1.isFiniteOrder).trans
      (growthOrder_le_of_orderLE zero_le_one hA_ord1)
  obtain ⟨q₁, q₂, hfac⟩ :=
    exists_hadamard_factorization_orderTwo hA.1 hA0 hA_ord2 (by linarith)
  set r : ℝ := 5 / 4
  set r' : ℝ := 11 / 8
  have hsum_r : Summable (fun ρ : (MeromorphicOn.divisor A Set.univ).support ↦
      (MeromorphicOn.divisor A Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r)) :=
    summable_divisor_of_zeroConvergenceExponent_lt hA.1 hA0_ne hA_ord1.isFiniteOrder
      (by dsimp [r]; linarith)
  have hsum_eps : Summable (fun ρ : (MeromorphicOn.divisor A Set.univ).support ↦
      ‖(ρ : ℂ)‖ ^ (-r)) := by
    refine hsum_r.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun ρ ↦ ?_
    have han : AnalyticOnNhd ℂ A Set.univ := fun w _ ↦ hA.1.analyticAt w
    have hpos : (1 : ℤ) ≤ MeromorphicOn.divisor A Set.univ (ρ : ℂ) :=
      lt_of_le_of_ne (MeromorphicOn.AnalyticOnNhd.divisor_nonneg han _) ρ.2.symm
    have hm1 : (1 : ℝ) ≤ (MeromorphicOn.divisor A Set.univ ρ : ℝ) := by exact_mod_cast hpos
    simpa using mul_le_mul_of_nonneg_right hm1 (Real.rpow_nonneg (norm_nonneg _) _)
  obtain ⟨c, hc_pos, C_P, hCP_pos, hP_low⟩ :=
    exists_norm_canonicalProductGenusOne_ge_exp_neg_rpow hA.1 hA0_ne (r := r) (r' := r')
      (by dsimp [r]; norm_num) (by dsimp [r]; norm_num)
      (by dsimp [r, r']; norm_num) hsum_r
  set P : ℂ → ℂ := canonicalProductGenusOne A
  set M_eps : ℝ := ∑' ρ : (MeromorphicOn.divisor A Set.univ).support, ‖(ρ : ℂ)‖ ^ (-r)
  obtain ⟨C_A, hCA_pos, hCA_bd⟩ := hA.2 1 zero_lt_one
  obtain ⟨C_F, hCF_pos, hCF_bd⟩ := hF.2 1 zero_lt_one
  have hexp_bd := mmp_div_bound (A := A) (H := fun z ↦ Complex.exp (q₂ * z ^ 2 + q₁ * z))
    (N := A) (D := P) (r := r) (r' := r') (c := c) (C_P := C_P) (a_D := 0)
    (C_N := C_A) (K_N := |τA + 1|) (by dsimp [r']; norm_num)
    (by fun_prop) hc_pos hCP_pos.le le_rfl hCA_pos.le (abs_nonneg _) hsum_eps
    (fun z hz ↦ by simpa using hP_low z hz)
    (fun z ↦ (hCA_bd z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg z))) hCA_pos.le))
    (fun z ↦ (hfac z).symm)
  have hq₂ : q₂ = 0 := eq_zero_quad_coeff_of_hadamard (by dsimp [r']; norm_num)
    hCA_pos hc_pos hexp_bd
  have hfac1 : ∀ z : ℂ, A z = Complex.exp (q₁ * z) * P z := fun z ↦ by simpa [hq₂] using hfac z
  have hG_bd := mmp_div_bound (A := A) (H := G) (N := F) (D := A) (r := r) (r' := r')
    (c := c) (C_P := C_P) (a_D := ‖q₁‖) (C_N := C_F) (K_N := |τF + 1|)
    (by dsimp [r']; norm_num) hG hc_pos hCP_pos.le (norm_nonneg _)
    hCF_pos.le (abs_nonneg _) hsum_eps
    (fun z hz ↦ by
      rw [hfac1 z, norm_mul]
      have hexp_low : Real.exp (-‖q₁‖ * ‖z‖) ≤ ‖Complex.exp (q₁ * z)‖ := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        have hre := neg_le_of_abs_le (Complex.abs_re_le_norm (q₁ * z))
        rw [norm_mul] at hre
        linarith
      calc c * Real.exp (-(‖q₁‖ * ‖z‖ + C_P * ‖z‖ ^ r'))
          = Real.exp (-‖q₁‖ * ‖z‖) * (c * Real.exp (-C_P * ‖z‖ ^ r')) := by
            rw [show -(‖q₁‖ * ‖z‖ + C_P * ‖z‖ ^ r') = -‖q₁‖ * ‖z‖ + (-C_P * ‖z‖ ^ r') by ring,
              Real.exp_add]; ring
        _ ≤ ‖Complex.exp (q₁ * z)‖ * ‖P z‖ :=
            mul_le_mul hexp_low (hP_low z hz) (by positivity) (norm_nonneg _))
    (fun z ↦ (hCF_bd z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg z))) hCF_pos.le))
    (fun z ↦ by rw [mul_comm (G z)]; exact (congrFun hEq z).symm)
  rw [TauCeti.orderLE_def]
  intro A' hA'
  have hr'_lt : r' < A' := by dsimp [r']; linarith
  refine (Asymptotics.IsBigO.of_bound (C_F / c) ?_).trans
    (TauCeti.isBigO_exp_mul_norm_rpow (2 ^ r' * (|τF + 1| + ‖q₁‖ + C_P)) hr'_lt)
  filter_upwards [eventually_cobounded_le_norm (2 * M_eps + 2)] with w hw
  simpa only [Real.norm_eq_abs, Real.abs_exp] using hG_bd w hw

/-- **Quotient growth lemma**: if `F` and `A ≠ 0` satisfy `HasEntireExponentialType` and `G` is
entire with `F = A * G`, then `TauCeti.OrderLE G (3 / 2)`. -/
theorem orderLE_div_of_hasEntireExponentialType {F A G : ℂ → ℂ} {τF τA : ℝ}
    (hF : HasEntireExponentialType F τF) (hA : HasEntireExponentialType A τA) (hAne : A ≠ 0)
    (hG : Differentiable ℂ G) (hEq : F = A * G) :
    TauCeti.OrderLE G (3 / 2) := by
  have hne : ∃ z₀ : ℂ, A z₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hAne (funext h)
  obtain ⟨z₀, hz₀⟩ := hne
  let F₁ : ℂ → ℂ := fun z ↦ (A z₀)⁻¹ * F (z + z₀)
  let A₁ : ℂ → ℂ := fun z ↦ (A z₀)⁻¹ * A (z + z₀)
  let G₁ : ℂ → ℂ := fun z ↦ G (z + z₀)
  have hF₁ : HasEntireExponentialType F₁ τF := (hF.comp_add z₀).const_mul (A z₀)⁻¹
  have hA₁ : HasEntireExponentialType A₁ τA := (hA.comp_add z₀).const_mul (A z₀)⁻¹
  have hA₁0 : A₁ 0 = 1 := by simp [A₁, hz₀]
  have hG₁ : Differentiable ℂ G₁ := hG.comp (differentiable_id.add_const z₀)
  have hEq₁ : F₁ = A₁ * G₁ := by
    ext z
    simp only [F₁, A₁, G₁, Pi.mul_apply]
    rw [congrFun hEq (z + z₀), Pi.mul_apply]
    ring
  have hord := orderLE_div_of_hasEntireExponentialType_at_zero hF₁ hA₁ hA₁0 hG₁ hEq₁
  have hG_eq : G = fun z ↦ G₁ (1 * z + (-z₀)) := by
    ext z; simp [G₁]
  rw [hG_eq]
  exact hord.comp_mul_add 1 (-z₀)

end QuotientGrowth

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness: `z ↦ Complex.exp (a * z)` has exponential type `‖a‖` for every `a : ℂ`. -/
theorem hasEntireExponentialType_cexp_mul (a : ℂ) :
    HasEntireExponentialType (fun z : ℂ ↦ Complex.exp (a * z)) ‖a‖ := by
  refine ⟨(differentiable_id.const_mul a).cexp, fun ε hε ↦ ⟨1, zero_lt_one, fun z ↦ ?_⟩⟩
  rw [one_mul, Complex.norm_exp, Real.exp_le_exp]
  calc (a * z).re ≤ ‖a * z‖ := Complex.re_le_norm _
    _ = ‖a‖ * ‖z‖ := norm_mul a z
    _ ≤ (‖a‖ + ε) * ‖z‖ := by nlinarith [norm_nonneg z]

/-- Exact numerical exponential type of `z ↦ Complex.exp (a * z)`: it equals `‖a‖`. -/
@[simp]
theorem entireExponentialType_cexp_mul (a : ℂ) :
    entireExponentialType (fun z : ℂ ↦ Complex.exp (a * z)) = ‖a‖ := by
  refine le_antisymm
    (entireExponentialType_le_of_hasEntireExponentialType (norm_nonneg a)
      (hasEntireExponentialType_cexp_mul a)) ?_
  by_contra hlt
  push Not at hlt
  let τ : ℝ := (entireExponentialType (fun z : ℂ ↦ Complex.exp (a * z)) + ‖a‖) / 2
  have hexp := hasEntireExponentialType_of_entireExponentialType_lt (τ := τ)
    ((hasEntireExponentialType_cexp_mul a).hasFiniteExponentialType (norm_nonneg a))
    (by dsimp [τ]; linarith)
  have ha_pos : 0 < ‖a‖ := (entireExponentialType_nonneg _).trans_lt hlt
  let ε : ℝ := (‖a‖ - τ) / 2
  have hε : 0 < ε := by dsimp [ε, τ]; linarith
  obtain ⟨C, hC, hb⟩ := hexp.2 ε hε
  let u : ℂ := starRingEnd ℂ a / (‖a‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_div, RingHomIsometric.norm_map, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg a), div_self ha_pos.ne']
  have hau : a * u = (‖a‖ : ℂ) := by
    have ha_c : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
    dsimp [u]
    rw [mul_div_assoc', Complex.mul_conj', ← Complex.ofReal_pow, sq, Complex.ofReal_mul,
      mul_div_cancel_right₀ _ ha_c]
  let t : ℝ := max 1 ((Real.log C + 1) / ε)
  have ht_pos : 0 < t := zero_lt_one.trans_le (le_max_left _ _)
  have hbt := hb ((t : ℂ) * u)
  dsimp only at hbt
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, hu_norm, mul_one,
    show a * ((t : ℂ) * u) = ((‖a‖ * t : ℝ) : ℂ) by
      rw [mul_left_comm, hau]; push_cast; ring,
    Complex.norm_exp_ofReal] at hbt
  have hlog := Real.log_le_log (Real.exp_pos _) hbt
  rw [Real.log_exp, Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have ht_ge : (Real.log C + 1) / ε ≤ t := le_max_right _ _
  have h1 : Real.log C + 1 ≤ ε * t := ((div_le_iff₀ hε).mp ht_ge).trans_eq (mul_comm _ _)
  have h2 : τ + ε = ‖a‖ - ε := by dsimp [ε]; ring
  rw [h2, sub_mul] at hlog
  linarith

/-- Sharpness witness: `z ↦ Complex.exp (z ^ 2)` does not have exponential type `τ` for any
`τ : ℝ`. -/
theorem not_hasEntireExponentialType_cexp_sq (τ : ℝ) :
    ¬ HasEntireExponentialType (fun z : ℂ ↦ Complex.exp (z ^ 2)) τ := by
  intro h
  have h1 : IsExponentialType1 (fun z : ℂ ↦ Complex.exp (z ^ 2)) := by
    rw [← hasFiniteExponentialType_iff_isExponentialType1]
    exact ⟨max τ 0, le_max_right _ _, h.mono (le_max_left _ _)⟩
  exact not_isExponentialType1_exp_sq h1

end Witnesses

end PaperLib.Complex
