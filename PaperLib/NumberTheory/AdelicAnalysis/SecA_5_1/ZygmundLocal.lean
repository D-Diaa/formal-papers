module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import TauCeti.MeasureTheory.Integral.MaximalFunction

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.Basic

/-!
# Zygmund's `L log⁺ L` Local Integrability of the Hardy–Littlewood Maximal Function

This module proves Zygmund's `L log⁺ L` local integrability estimate for the centred
Hardy–Littlewood maximal function `TauCeti.maximalFunction`, its local-plus-global `L¹`
hybrid refinement, the purely local estimate for the radius-truncated maximal function
`MeasureTheory.localMaximalFunction`, and a sharpness counterexample on `ℝ` showing that
global control at infinity (or a radius cutoff) is indispensable for the full maximal
function.

For a finite-dimensional real normed space `E` with additive Haar measure `μ`, any measurable
function `f : E → F`, any `0 < δ < 1`, and any set `S ⊆ E`, splitting the layer-cake integral
of `M f` at height `δ⁻¹` and applying the weak-type `(1, 1)` bound to the truncation of `f`
above `δ * y` yields
`∫⁻ x in S, M f x ∂μ ≤ δ⁻¹ * μ S + (1 - δ)⁻¹ * C₀ * ∫⁻ x, ‖f x‖ * log⁺ ‖f x‖ ∂μ`,
where `C₀` is any weak-type `(1, 1)` constant for `M` (in particular `C₀ = 4 ^ finrank ℝ E`,
or `C₀ = 3` on `ℝ` once the one-dimensional Vitali bound is supplied).

## Main declarations

* `MeasureTheory.lintegral_indicator_inv_Ioi_eq_posLog`: evaluation of the logarithmic
  Tonelli kernel `∫⁻ y in (δ⁻¹, ∞), 1_{δ y < a} y⁻¹ = log⁺ a`.
* `MeasureTheory.setLIntegral_maximalFunction_le_posLog_of_weakType`: Zygmund's `L log⁺ L`
  inequality parameterized by an arbitrary weak-type `(1, 1)` constant `C₀`.
* `MeasureTheory.setLIntegral_maximalFunction_le_posLog`: Haar-measure specialization with
  constant `4 ^ finrank ℝ E`.
* `MeasureTheory.setLIntegral_maximalFunction_lt_top_of_lintegral_mul_posLog_lt_top`,
  `MeasureTheory.ae_maximalFunction_lt_top_of_lintegral_mul_posLog_lt_top`,
  `MeasureTheory.locallyIntegrable_maximalFunction_toReal_of_lintegral_mul_posLog_lt_top`,
  `MeasureTheory.locallyIntegrable_maximalFunction_toReal_of_integrable_mul_posLog`:
  local integrability and almost-everywhere finiteness of `M f` under global `L log⁺ L`
  integrability.
* `MeasureTheory.setLIntegral_maximalFunction_lt_top_of_locallyIntegrable_mul_posLog`,
  `MeasureTheory.locallyIntegrable_maximalFunction_toReal_of_locallyIntegrable_mul_posLog`:
  local integrability of `M f` for globally `L¹` functions that are locally in `L log⁺ L`.
* `MeasureTheory.localMaximalFunction`: the radius-truncated centred maximal function
  `M_{≤ R₀} f`, together with its API, lower semicontinuity, measurability, quantitative
  `L log⁺ L` bound (`MeasureTheory.setLIntegral_localMaximalFunction_le_posLog`), local
  integrability (`MeasureTheory.locallyIntegrable_localMaximalFunction_toReal`), and
  almost-everywhere finiteness (`MeasureTheory.ae_localMaximalFunction_lt_top`) under
  purely local `L log⁺ L` hypotheses.
* `MeasureTheory.locallyIntegrable_exp_abs_and_mul_posLog`,
  `MeasureTheory.maximalFunction_exp_abs_eq_top`: sharpness counterexample `x ↦ exp |x|` on
  `ℝ`, which is locally integrable together with `x ↦ ‖exp |x|‖ * log⁺ ‖exp |x|‖` yet has
  un-truncated maximal function identically `∞`.

## References

* E. Hewitt, K. A. Ross, *Abstract Harmonic Analysis*, Vol. II, Ch. XI, §44.50(d).
* E. M. Stein, *Note on the class `L log L`*, Studia Math. **32** (1969), 305–310.
-/

public section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### 1. Logarithmic Tonelli Kernel -/

/-- For `0 < δ` and `0 ≤ a`, integrating `y⁻¹` over `{y ∈ (δ⁻¹, ∞) | δ * y < a}` evaluates to
`Real.posLog a`. -/
theorem lintegral_indicator_inv_Ioi_eq_posLog {δ a : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) :
    ∫⁻ y in Ioi δ⁻¹, {y : ℝ | δ * y < a}.indicator (fun y ↦ ENNReal.ofReal y⁻¹) y =
      ENNReal.ofReal (Real.posLog a) := by
  rcases le_or_gt a 1 with ha1 | ha1
  · have hzero : ∀ y ∈ Ioi δ⁻¹,
        {y : ℝ | δ * y < a}.indicator (fun y ↦ ENNReal.ofReal y⁻¹) y = 0 := fun y hy ↦ by
      have h1 : 1 < δ * y := by
        simpa [mul_inv_cancel₀ hδ.ne'] using mul_lt_mul_of_pos_left hy hδ
      exact indicator_of_notMem (by simp only [mem_ofPred_eq, not_lt]; linarith) _
    rw [setLIntegral_congr_fun measurableSet_Ioi hzero, lintegral_zero,
      (Real.posLog_eq_zero_iff a).2 (by rw [abs_of_nonneg ha]; exact ha1), ENNReal.ofReal_zero]
  · have hδinv : 0 < δ⁻¹ := inv_pos.mpr hδ
    have hlt : δ⁻¹ < a / δ := by rw [inv_eq_one_div]; exact div_lt_div_of_pos_right ha1 hδ
    have hcongr : ∀ y ∈ Ioi δ⁻¹,
        {y : ℝ | δ * y < a}.indicator (fun y ↦ ENNReal.ofReal y⁻¹) y =
          (Ioo δ⁻¹ (a / δ)).indicator (fun y ↦ ENNReal.ofReal y⁻¹) y := fun y hy ↦ by
      have hiff : y ∈ {y : ℝ | δ * y < a} ↔ y ∈ Ioo δ⁻¹ (a / δ) := by
        rw [mem_ofPred_eq, mem_Ioo, lt_div_iff₀' hδ]; exact ⟨fun h ↦ ⟨hy, h⟩, fun h ↦ h.2⟩
      simp only [indicator_apply, hiff]
    have hint : IntegrableOn (fun y : ℝ ↦ y⁻¹) (Ioo δ⁻¹ (a / δ)) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).1
        (intervalIntegral.intervalIntegrable_inv (fun y hy ↦ by
          rw [uIcc_of_le hlt.le] at hy; exact (hδinv.trans_le hy.1).ne') continuousOn_id)).mono_set
        Ioo_subset_Ioc_self
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo δ⁻¹ (a / δ))] fun y : ℝ ↦ y⁻¹ :=
      (ae_restrict_mem measurableSet_Ioo).mono fun _ hy ↦ inv_nonneg.mpr (hδinv.trans hy.1).le
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_self_of_subset_left Ioo_subset_Ioi_self,
      ← ofReal_integral_eq_lintegral_ofReal hint hnn, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hlt.le,
      integral_inv_of_pos hδinv (div_pos (zero_lt_one.trans ha1) hδ),
      show a / δ / δ⁻¹ = a by field_simp [hδ.ne'],
      Real.posLog_eq_log (by rw [abs_of_nonneg ha]; exact ha1.le)]

/-! ### 2. Parameterized Zygmund `L log⁺ L` Inequality -/

section WeakType

variable {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [SeminormedAddCommGroup F]

/-- **Zygmund's `L log⁺ L` inequality** for the centred Hardy–Littlewood maximal function with an
arbitrary weak-type `(1, 1)` constant `C₀`: for every `0 < δ < 1` and every set `S`,

`∫⁻ x in S, M f x ∂μ ≤ δ⁻¹ * μ S + (1 - δ)⁻¹ * C₀ * ∫⁻ x, ‖f x‖ * log⁺ ‖f x‖ ∂μ`.

Splitting the layer-cake integral at height `δ⁻¹` bounds low heights by `δ⁻¹ * μ S` and high
heights via truncation at level `δ * y`, weak type `(1, 1)`, and Tonelli's theorem. -/
theorem setLIntegral_maximalFunction_le_posLog_of_weakType {μ : Measure E} [SFinite μ]
    {f : E → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ)
    (hMf : AEMeasurable (TauCeti.maximalFunction μ f) μ)
    {C₀ : ℝ≥0∞}
    (hweak : ∀ (g : E → ℝ≥0∞), AEMeasurable g μ → ∀ s : ℝ≥0∞,
      s * μ {x | s < TauCeti.maximalFunction μ g x} ≤ C₀ * ∫⁻ x, g x ∂μ)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (S : Set E) :
    ∫⁻ x in S, TauCeti.maximalFunction μ f x ∂μ ≤
      ENNReal.ofReal δ⁻¹ * μ S +
        ENNReal.ofReal (1 - δ)⁻¹ * C₀ *
          ∫⁻ x, ENNReal.ofReal (‖f x‖ * Real.posLog ‖f x‖) ∂μ := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ₁
  have hδinv : 0 < δ⁻¹ := inv_pos.mpr hδ₀
  have hfn : AEMeasurable (fun x ↦ ‖f x‖) μ := by
    simpa only [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] using hf.ennreal_toReal
  let u : E → ℝ := fun x ↦ max 0 (hfn.mk (fun x ↦ ‖f x‖) x)
  have hu_meas : Measurable u := measurable_const.max hfn.measurable_mk
  have hfu : (fun x ↦ ‖f x‖) =ᵐ[μ] u :=
    hfn.ae_eq_mk.mono fun x hx ↦ by simp only [u, ← hx, max_eq_right (norm_nonneg (f x))]
  let P : Set (ℝ × E) := {q | δ * q.1 < u q.2}
  have hP : MeasurableSet P :=
    measurableSet_lt (measurable_fst.const_mul δ) (hu_meas.comp measurable_snd)
  let G : ℝ × E → ℝ≥0∞ := P.indicator fun q ↦ ENNReal.ofReal q.1⁻¹ * ENNReal.ofReal (u q.2)
  have hG : Measurable G :=
    ((measurable_fst.inv.ennreal_ofReal).mul
      (hu_meas.comp measurable_snd).ennreal_ofReal).indicator hP
  have hG_slice : ∀ y : ℝ, 0 < y → ∫⁻ x, G (y, x) ∂μ =
      ENNReal.ofReal y⁻¹ * ∫⁻ x in {x | ENNReal.ofReal (δ * y) < ‖f x‖ₑ}, ‖f x‖ₑ ∂μ := by
    intro y hy
    have hPy : MeasurableSet {x | δ * y < u x} := measurableSet_lt measurable_const hu_meas
    have hGeq : ∀ x, G (y, x) =
        ENNReal.ofReal y⁻¹ * {x | δ * y < u x}.indicator (fun x ↦ ENNReal.ofReal (u x)) x :=
      fun x ↦ by by_cases hx : δ * y < u x <;> simp [G, P, hx]
    have hset : {x | δ * y < u x} =ᵐ[μ] {x | ENNReal.ofReal (δ * y) < ‖f x‖ₑ} :=
      hfu.mono fun x hx ↦ by
        dsimp only [mem_ofPred_eq] at hx ⊢
        rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_pos hδ₀ hy).le, hx]
    rw [lintegral_congr hGeq, lintegral_const_mul _ (hu_meas.ennreal_ofReal.indicator hPy),
      lintegral_indicator hPy, Measure.restrict_congr_set hset]
    exact congrArg _ (lintegral_congr_ae (ae_restrict_of_ae
      (hfu.mono fun x hx ↦ by dsimp only; rw [← hx, ofReal_norm])))
  have hG_inner : ∀ x : E,
      ∫⁻ y in Ioi δ⁻¹, G (y, x) = ENNReal.ofReal (u x * Real.posLog (u x)) := fun x ↦ by
    have hPx : MeasurableSet {y : ℝ | δ * y < u x} :=
      measurableSet_lt (measurable_id.const_mul δ) measurable_const
    have hGeq : ∀ y, G (y, x) =
        {y : ℝ | δ * y < u x}.indicator (fun y ↦ ENNReal.ofReal y⁻¹) y * ENNReal.ofReal (u x) :=
      fun y ↦ by by_cases hy : δ * y < u x <;> simp [G, P, hy]
    rw [lintegral_congr hGeq, lintegral_mul_const _ ((measurable_inv.ennreal_ofReal).indicator hPx),
      lintegral_indicator_inv_Ioi_eq_posLog hδ₀ (le_max_left 0 _),
      ← ENNReal.ofReal_mul Real.posLog_nonneg, mul_comm]
  have htrunc : ∀ y : ℝ, 0 < y →
      μ {x | ENNReal.ofReal y < TauCeti.maximalFunction μ f x} ≤
        ENNReal.ofReal (1 - δ)⁻¹ * C₀ * ∫⁻ x, G (y, x) ∂μ := fun y hy ↦ by
    have hw := TauCeti.mul_meas_ofReal_lt_le_setLIntegral
      (T := fun g : E → ℝ≥0∞ ↦ TauCeti.maximalFunction μ g)
      (A := C₀) (b := 1) (c := δ) (d := 1 - δ) hf hy zero_le_one hδ₀ h1δ (by linarith)
      (fun g h hg _ ↦ .of_forall fun z ↦
        TauCeti.maximalFunction_add_le (by simpa only [eNorm_eq_self] using hg) z)
      (fun g hg s ↦ by simpa only [eNorm_eq_self] using hweak g hg s)
      (fun g _ ↦ .of_forall fun z ↦ by
        simpa only [ENNReal.ofReal_one, one_mul] using
          TauCeti.maximalFunction_le_eLpNormEssSup μ g z)
    simp only [TauCeti.maximalFunction_enorm, eNorm_eq_self] at hw
    calc μ {x | ENNReal.ofReal y < TauCeti.maximalFunction μ f x}
        = ENNReal.ofReal y⁻¹ *
            (ENNReal.ofReal y * μ {x | ENNReal.ofReal y < TauCeti.maximalFunction μ f x}) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hy.le), inv_mul_cancel₀ hy.ne',
            ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal y⁻¹ * (ENNReal.ofReal (1 - δ)⁻¹ * C₀ *
            ∫⁻ x in {x | ENNReal.ofReal (δ * y) < ‖f x‖ₑ}, ‖f x‖ₑ ∂μ) := mul_le_mul_right hw _
      _ = ENNReal.ofReal (1 - δ)⁻¹ * C₀ * ∫⁻ x, G (y, x) ∂μ := by rw [hG_slice y hy]; ring
  have hlayer : ∫⁻ x in S, TauCeti.maximalFunction μ f x ∂μ =
      ∫⁻ y in Ioi (0 : ℝ),
        (μ.restrict S) {x | ENNReal.ofReal y < TauCeti.maximalFunction μ f x} := by
    simpa only [ENNReal.rpow_one, ENNReal.ofReal_one, one_mul, sub_self, Real.rpow_zero,
      mul_one] using
      TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul (μ.restrict S) hMf.restrict
        zero_lt_one
  rw [hlayer, ← Ioc_union_Ioi_eq_Ioi hδinv.le,
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  refine add_le_add ?_ ?_
  · calc ∫⁻ y in Ioc (0 : ℝ) δ⁻¹,
            (μ.restrict S) {x | ENNReal.ofReal y < TauCeti.maximalFunction μ f x}
        ≤ ∫⁻ _ in Ioc (0 : ℝ) δ⁻¹, μ S :=
          lintegral_mono fun _ ↦
            (measure_mono (subset_univ _)).trans_eq (Measure.restrict_apply_univ S)
      _ = ENNReal.ofReal δ⁻¹ * μ S := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
  · calc ∫⁻ y in Ioi δ⁻¹,
            (μ.restrict S) {x | ENNReal.ofReal y < TauCeti.maximalFunction μ f x}
        ≤ ∫⁻ y in Ioi δ⁻¹, ENNReal.ofReal (1 - δ)⁻¹ * C₀ * ∫⁻ x, G (y, x) ∂μ :=
          setLIntegral_mono' measurableSet_Ioi fun y hy ↦
            (Measure.restrict_le_self _).trans (htrunc y (hδinv.trans hy))
      _ = ENNReal.ofReal (1 - δ)⁻¹ * C₀ * ∫⁻ y in Ioi δ⁻¹, ∫⁻ x, G (y, x) ∂μ :=
          lintegral_const_mul _ hG.lintegral_prod_right'
      _ = ENNReal.ofReal (1 - δ)⁻¹ * C₀ * ∫⁻ x, (∫⁻ y in Ioi δ⁻¹, G (y, x)) ∂μ := by
          rw [lintegral_lintegral_swap (f := fun y x ↦ G (y, x)) hG.aemeasurable]
      _ = ENNReal.ofReal (1 - δ)⁻¹ * C₀ *
            ∫⁻ x, ENNReal.ofReal (‖f x‖ * Real.posLog ‖f x‖) ∂μ := by
          congr 1; simp_rw [hG_inner]
          exact lintegral_congr_ae (hfu.symm.mono fun x hx ↦ by dsimp only; rw [hx])

end WeakType

/-! ### 3. Haar-Measure Zygmund Bounds and Local Integrability -/

section Helpers

variable {E F : Type*} [MeasurableSpace E] [SeminormedAddCommGroup F]

private lemma lintegral_indicator_mul_posLog {μ : Measure E} {f : E → F} {U : Set E}
    (hU : MeasurableSet U) :
    ∫⁻ x, ENNReal.ofReal (‖U.indicator f x‖ * Real.posLog ‖U.indicator f x‖) ∂μ =
      ∫⁻ x in U, ENNReal.ofReal (‖f x‖ * Real.posLog ‖f x‖) ∂μ := by
  rw [← lintegral_indicator hU]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx, indicator_of_mem hx]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, norm_zero, zero_mul, ENNReal.ofReal_zero]

private lemma aemeasurable_enorm_indicator {μ : Measure E} {f : E → F}
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ) {U : Set E} (hU : MeasurableSet U) :
    AEMeasurable (fun x ↦ ‖U.indicator f x‖ₑ) μ := by
  have heq : (fun x ↦ ‖U.indicator f x‖ₑ) = U.indicator (fun x ↦ ‖f x‖ₑ) := by
    ext x; simp [eNorm_indicator_eq_indicator_eNorm]
  rw [heq]; exact hf.indicator hU

end Helpers

section Haar

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SeminormedAddCommGroup F]

omit [BorelSpace E] in
private lemma setLIntegral_mul_posLog_lt_top_ball {μ : Measure E}
    {f : E → F} (hlog : LocallyIntegrable (fun x ↦ ‖f x‖ * Real.posLog ‖f x‖) μ) (R : ℝ) :
    ∫⁻ x in ball (0 : E) R, ENNReal.ofReal (‖f x‖ * Real.posLog ‖f x‖) ∂μ < ∞ := by
  have hfin := ((hlog.integrableOn_isCompact (isCompact_closedBall (0 : E) R)).mono_set
    ball_subset_closedBall).2
  rw [hasFiniteIntegral_iff_eNorm] at hfin
  exact lt_of_eq_of_lt (lintegral_congr fun x ↦
    (Real.eNorm_of_nonneg (mul_nonneg (norm_nonneg (f x)) Real.posLog_nonneg)).symm) hfin

omit [BorelSpace E] in
private lemma locallyIntegrable_toReal_of_compact_lt_top {μ : Measure E} {g : E → ℝ≥0∞}
    (hg : Measurable g) (hfin : ∀ K : Set E, IsCompact K → ∫⁻ x in K, g x ∂μ < ∞) :
    LocallyIntegrable (fun x ↦ (g x).toReal) μ := by
  refine locallyIntegrable_iff.2 fun K hK ↦
    ⟨hg.ennreal_toReal.aestronglyMeasurable.restrict, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) (hfin K hK)
  rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg]; exact ENNReal.ofReal_toReal_le

/-- **Zygmund's `L log⁺ L` inequality** on a finite-dimensional real normed space with additive
Haar measure `μ`: for every `0 < δ < 1` and every set `S`,

`∫⁻ x in S, M f x ∂μ ≤ δ⁻¹ * μ S + (1 - δ)⁻¹ * 4 ^ n * ∫⁻ x, ‖f x‖ * log⁺ ‖f x‖ ∂μ`,

with `n = Module.finrank ℝ E`. -/
theorem setLIntegral_maximalFunction_le_posLog (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (S : Set E) :
    ∫⁻ x in S, TauCeti.maximalFunction μ f x ∂μ ≤
      ENNReal.ofReal δ⁻¹ * μ S +
        ENNReal.ofReal (1 - δ)⁻¹ * 4 ^ Module.finrank ℝ E *
          ∫⁻ x, ENNReal.ofReal (‖f x‖ * Real.posLog ‖f x‖) ∂μ :=
  setLIntegral_maximalFunction_le_posLog_of_weakType hf
    (TauCeti.measurable_maximalFunction μ f).aemeasurable
    (fun g _ s ↦ by
      simpa only [eNorm_eq_self] using TauCeti.mul_measure_lt_maximalFunction_le μ g s)
    hδ₀ hδ₁ S

/-- If `∫⁻ x, ‖f x‖ * log⁺ ‖f x‖ ∂μ < ∞`, then `M f` has finite integral on every finite-measure
set `S`. -/
theorem setLIntegral_maximalFunction_lt_top_of_lintegral_mul_posLog_lt_top
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ)
    (hlog : ∫⁻ x, ENNReal.ofReal (‖f x‖ * Real.posLog ‖f x‖) ∂μ < ∞)
    {S : Set E} (hS : μ S < ∞) :
    ∫⁻ x in S, TauCeti.maximalFunction μ f x ∂μ < ∞ :=
  (setLIntegral_maximalFunction_le_posLog μ hf (δ := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
    S).trans_lt
    (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS,
      ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by finiteness)) hlog⟩)

/-- If `∫⁻ x, ‖f x‖ * log⁺ ‖f x‖ ∂μ < ∞`, then `M f` is finite almost everywhere. Unlike the
weak-type `(1, 1)` finiteness result, this requires no global `L¹` bound on `f` (for instance it
applies to bounded functions with `‖f‖ ≤ 1`). -/
theorem ae_maximalFunction_lt_top_of_lintegral_mul_posLog_lt_top
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ)
    (hlog : ∫⁻ x, ENNReal.ofReal (‖f x‖ * Real.posLog ‖f x‖) ∂μ < ∞) :
    ∀ᵐ x ∂μ, TauCeti.maximalFunction μ f x < ∞ := by
  have h := (ae_restrict_iUnion_iff (fun n : ℕ ↦ ball (0 : E) (n + 1))
    (fun x ↦ TauCeti.maximalFunction μ f x < ∞)).2 fun n ↦
      ae_lt_top' (TauCeti.measurable_maximalFunction μ f).aemeasurable.restrict
        (setLIntegral_maximalFunction_lt_top_of_lintegral_mul_posLog_lt_top μ hf hlog
          measure_ball_lt_top).ne
  rwa [iUnion_ball_nat_succ, Measure.restrict_univ] at h

/-- If `∫⁻ x, ‖f x‖ * log⁺ ‖f x‖ ∂μ < ∞`, then `x ↦ (M f x).toReal` is locally integrable. -/
theorem locallyIntegrable_maximalFunction_toReal_of_lintegral_mul_posLog_lt_top
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ)
    (hlog : ∫⁻ x, ENNReal.ofReal (‖f x‖ * Real.posLog ‖f x‖) ∂μ < ∞) :
    LocallyIntegrable (fun x ↦ (TauCeti.maximalFunction μ f x).toReal) μ :=
  locallyIntegrable_toReal_of_compact_lt_top (TauCeti.measurable_maximalFunction μ f) fun _ hK ↦
    setLIntegral_maximalFunction_lt_top_of_lintegral_mul_posLog_lt_top μ hf hlog hK.measure_lt_top

/-- If `x ↦ ‖f x‖ * log⁺ ‖f x‖` is integrable, then `x ↦ (M f x).toReal` is locally integrable. -/
theorem locallyIntegrable_maximalFunction_toReal_of_integrable_mul_posLog
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ)
    (hlog : Integrable (fun x ↦ ‖f x‖ * Real.posLog ‖f x‖) μ) :
    LocallyIntegrable (fun x ↦ (TauCeti.maximalFunction μ f x).toReal) μ := by
  refine locallyIntegrable_maximalFunction_toReal_of_lintegral_mul_posLog_lt_top μ hf ?_
  have hfin : ∫⁻ x, ‖‖f x‖ * Real.posLog ‖f x‖‖ₑ ∂μ < ∞ := by
    simpa only [hasFiniteIntegral_iff_eNorm] using hlog.2
  refine lt_of_eq_of_lt (lintegral_congr fun x ↦ ?_) hfin
  exact (Real.eNorm_of_nonneg (mul_nonneg (norm_nonneg (f x)) Real.posLog_nonneg)).symm

/-- **Hybrid local Zygmund estimate**: if `f` is globally in `L¹(μ)` (`∫⁻ ‖f‖ₑ < ∞`) and
`‖f‖ * log⁺ ‖f‖` is locally integrable, then `M f` has finite integral on every compact set `K`. -/
theorem setLIntegral_maximalFunction_lt_top_of_locallyIntegrable_mul_posLog
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ)
    (hf1 : ∫⁻ x, ‖f x‖ₑ ∂μ < ∞)
    (hlog : LocallyIntegrable (fun x ↦ ‖f x‖ * Real.posLog ‖f x‖) μ)
    {K : Set E} (hK : IsCompact K) :
    ∫⁻ x in K, TauCeti.maximalFunction μ f x ∂μ < ∞ := by
  obtain ⟨R₀, hKR₀⟩ := hK.isBounded.subset_ball (0 : E)
  let R : ℝ := max R₀ 0
  have hKR : K ⊆ ball (0 : E) R := hKR₀.trans (ball_subset_ball (le_max_left R₀ 0))
  let B : Set E := ball (0 : E) (R + 1)
  let f₁ : E → F := B.indicator f; let f₂ : E → F := Bᶜ.indicator f
  have hsplit : f = f₁ + f₂ := (indicator_self_add_compl B f).symm
  have hf₁_meas : AEMeasurable (fun x ↦ ‖f₁ x‖ₑ) μ :=
    aemeasurable_enorm_indicator hf measurableSet_ball
  have hf₁_log : ∫⁻ x, ENNReal.ofReal (‖f₁ x‖ * Real.posLog ‖f₁ x‖) ∂μ < ∞ := by
    rw [lintegral_indicator_mul_posLog measurableSet_ball]
    exact setLIntegral_mul_posLog_lt_top_ball hlog (R + 1)
  have hM₁ : ∫⁻ x in K, TauCeti.maximalFunction μ f₁ x ∂μ < ∞ :=
    setLIntegral_maximalFunction_lt_top_of_lintegral_mul_posLog_lt_top μ hf₁_meas hf₁_log
      hK.measure_lt_top
  let C : ℝ≥0∞ := (∫⁻ y, ‖f y‖ₑ ∂μ) / μ (ball (0 : E) 1)
  have hC_lt : C < ∞ := ENNReal.div_lt_top hf1.ne (measure_ball_pos μ 0 one_pos).ne'
  have hM₂_pt : ∀ x ∈ ball (0 : E) R, TauCeti.maximalFunction μ f₂ x ≤ C := fun x hx ↦
    TauCeti.maximalFunction_le fun r hr ↦ by
      rcases le_or_gt r 1 with hr1 | hr1
      · have hzero : ∀ y ∈ ball x r, ‖f₂ y‖ₑ = 0 := fun y hy ↦ by
          have hyB : y ∈ B := by rw [mem_ball] at hx hy ⊢; linarith [dist_triangle y x 0]
          simp [f₂, hyB]
        rw [setLAverage_eq, setLIntegral_congr_fun measurableSet_ball hzero, lintegral_zero,
          ENNReal.zero_div]
        exact zero_le
      · rw [setLAverage_eq]
        refine ENNReal.div_le_div ?_ ?_
        · refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun y ↦ ?_)
          by_cases hy : y ∈ Bᶜ <;> simp [f₂, hy]
        · rw [μ.addHaar_ball_center x r]; exact measure_mono (ball_subset_ball hr1.le)
  have hM₂ : ∫⁻ x in K, TauCeti.maximalFunction μ f₂ x ∂μ < ∞ :=
    calc ∫⁻ x in K, TauCeti.maximalFunction μ f₂ x ∂μ
        ≤ ∫⁻ x in ball (0 : E) R, TauCeti.maximalFunction μ f₂ x ∂μ := lintegral_mono_set hKR
      _ ≤ ∫⁻ _ in ball (0 : E) R, C ∂μ := setLIntegral_mono' measurableSet_ball hM₂_pt
      _ = C * μ (ball (0 : E) R) := setLIntegral_const _ _
      _ < ∞ := ENNReal.mul_lt_top hC_lt measure_ball_lt_top
  calc ∫⁻ x in K, TauCeti.maximalFunction μ f x ∂μ
      ≤ ∫⁻ x in K, (TauCeti.maximalFunction μ f₁ x + TauCeti.maximalFunction μ f₂ x) ∂μ :=
        lintegral_mono fun x ↦ by rw [hsplit]; exact TauCeti.maximalFunction_add_le hf₁_meas x
    _ = ∫⁻ x in K, TauCeti.maximalFunction μ f₁ x ∂μ +
          ∫⁻ x in K, TauCeti.maximalFunction μ f₂ x ∂μ :=
        lintegral_add_left (TauCeti.measurable_maximalFunction μ f₁) _
    _ < ∞ := ENNReal.add_lt_top.2 ⟨hM₁, hM₂⟩

/-- **Hybrid local Zygmund theorem**: if `f` is globally in `L¹(μ)` (`∫⁻ ‖f‖ₑ < ∞`) and
`‖f‖ * log⁺ ‖f‖` is locally integrable, then `x ↦ (M f x).toReal` is locally integrable. -/
theorem locallyIntegrable_maximalFunction_toReal_of_locallyIntegrable_mul_posLog
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ)
    (hf1 : ∫⁻ x, ‖f x‖ₑ ∂μ < ∞)
    (hlog : LocallyIntegrable (fun x ↦ ‖f x‖ * Real.posLog ‖f x‖) μ) :
    LocallyIntegrable (fun x ↦ (TauCeti.maximalFunction μ f x).toReal) μ :=
  locallyIntegrable_toReal_of_compact_lt_top (TauCeti.measurable_maximalFunction μ f) fun _ hK ↦
    setLIntegral_maximalFunction_lt_top_of_locallyIntegrable_mul_posLog μ hf hf1 hlog hK

end Haar

/-! ### 4. Radius-Truncated Local Maximal Function -/

section LocalMaximal

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm F]

/-- The **radius-truncated centred Hardy–Littlewood maximal function** of `f` with cutoff `R₀`:
the supremum over radii `0 < r ≤ R₀` of the average of `‖f‖ₑ` over `ball x r`. -/
noncomputable def localMaximalFunction (μ : Measure X) (R₀ : ℝ) (f : X → F) (x : X) : ℝ≥0∞ :=
  ⨆ r ∈ Ioc 0 R₀, ⨍⁻ y in ball x r, ‖f y‖ₑ ∂μ

/-- Definitional unfolding of `MeasureTheory.localMaximalFunction`. -/
theorem localMaximalFunction_def (μ : Measure X) (R₀ : ℝ) (f : X → F) (x : X) :
    localMaximalFunction μ R₀ f x = ⨆ r ∈ Ioc 0 R₀, ⨍⁻ y in ball x r, ‖f y‖ₑ ∂μ := (rfl)

/-- Every ball average of radius `r ∈ (0, R₀]` is bounded by `localMaximalFunction μ R₀ f`. -/
theorem setLAverage_le_localMaximalFunction (μ : Measure X) {R₀ r : ℝ} (f : X → F) (x : X)
    (hr : r ∈ Ioc 0 R₀) :
    ⨍⁻ y in ball x r, ‖f y‖ₑ ∂μ ≤ localMaximalFunction μ R₀ f x := by
  rw [localMaximalFunction_def]
  exact le_iSup₂ (f := fun r (_ : r ∈ Ioc 0 R₀) ↦ ⨍⁻ y in ball x r, ‖f y‖ₑ ∂μ) r hr

/-- A uniform bound over all radii `r ∈ (0, R₀]` bounds `localMaximalFunction μ R₀ f`. -/
theorem localMaximalFunction_le {μ : Measure X} {R₀ : ℝ} {f : X → F} {x : X} {a : ℝ≥0∞}
    (h : ∀ r ∈ Ioc 0 R₀, ⨍⁻ y in ball x r, ‖f y‖ₑ ∂μ ≤ a) :
    localMaximalFunction μ R₀ f x ≤ a := by
  rw [localMaximalFunction_def]; exact iSup₂_le h

/-- `t < localMaximalFunction μ R₀ f x` iff some ball of radius `r ∈ (0, R₀]` has average
exceeding `t`. -/
theorem lt_localMaximalFunction_iff {μ : Measure X} {R₀ : ℝ} {f : X → F} {x : X} {t : ℝ≥0∞} :
    t < localMaximalFunction μ R₀ f x ↔ ∃ r ∈ Ioc 0 R₀, t < ⨍⁻ y in ball x r, ‖f y‖ₑ ∂μ := by
  rw [localMaximalFunction_def]; simp only [lt_iSup_iff, exists_prop]

/-- The radius-truncated maximal function is dominated pointwise by the full maximal function. -/
theorem localMaximalFunction_le_maximalFunction (μ : Measure X) (R₀ : ℝ) (f : X → F) (x : X) :
    localMaximalFunction μ R₀ f x ≤ TauCeti.maximalFunction μ f x :=
  localMaximalFunction_le fun _ hr ↦ TauCeti.setLAverage_le_maximalFunction μ f x hr.1

/-- On any set `U` containing `ball x R₀`, restricting `f` to `U` does not change
`localMaximalFunction μ R₀ f x`. -/
theorem localMaximalFunction_eq_indicator [OpensMeasurableSpace X] [Zero F]
    (μ : Measure X) (R₀ : ℝ) (f : X → F) {U : Set X} {x : X} (hU : ball x R₀ ⊆ U) :
    localMaximalFunction μ R₀ f x = localMaximalFunction μ R₀ (U.indicator f) x := by
  simp only [localMaximalFunction_def]
  refine iSup_congr fun r ↦ iSup_congr fun hr ↦ ?_
  rw [setLAverage_eq, setLAverage_eq]
  congr 1
  exact setLIntegral_congr_fun measurableSet_ball fun y hy ↦
    by rw [indicator_of_mem (hU (ball_subset_ball hr.2 hy))]

end LocalMaximal

section LocalMaximalHaar

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SeminormedAddCommGroup F]

/-- The radius-truncated maximal function is lower semicontinuous for every `f : E → F` and every
cutoff radius `R₀ : ℝ`. -/
theorem lowerSemicontinuous_localMaximalFunction (μ : Measure E) [μ.IsAddHaarMeasure]
    (R₀ : ℝ) (f : E → F) : LowerSemicontinuous (localMaximalFunction μ R₀ f) := by
  intro x t ht
  obtain ⟨r, hr, hlt⟩ := lt_localMaximalFunction_iff.1 ht
  rw [setLAverage_eq] at hlt
  have hmul : t * μ (ball x r) < ∫⁻ z in ball x r, ‖f z‖ₑ ∂μ := ENNReal.mul_lt_of_lt_div hlt
  let rad : ℕ → ℝ := fun n ↦ r * (1 - 1 / ((n : ℝ) + 2))
  have hrad_lt : ∀ n, rad n < r := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    nlinarith [hr.1]
  have hrad_mono : Monotone rad := fun m n hmn ↦
    mul_le_mul_of_nonneg_left
      (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by gcongr)) 1) hr.1.le
  have hunion : ball x r = ⋃ n : ℕ, ball x (rad n) := by
    refine Subset.antisymm (fun z hz ↦ ?_) (iUnion_subset fun n ↦ ball_subset_ball (hrad_lt n).le)
    rw [mem_ball] at hz
    obtain ⟨n, hn⟩ := exists_nat_gt (r / (r - dist z x))
    refine mem_iUnion.2 ⟨n, mem_ball.2 ?_⟩
    have hd : 0 < r - dist z x := sub_pos.mpr hz
    have h1 : r / ((n : ℝ) + 2) < r - dist z x := by
      rw [div_lt_iff₀ (by positivity)]
      have h2 : r < (r - dist z x) * (n : ℝ) := by
        simpa [mul_comm] using (div_lt_iff₀ hd).1 hn
      nlinarith
    have hrad_eq : rad n = r - r / ((n : ℝ) + 2) := by ring
    linarith
  obtain ⟨h, hm, hle, heq⟩ :=
    exists_measurable_le_lintegral_eq (μ.restrict (ball x r)) (fun z ↦ ‖f z‖ₑ)
  have hsup : ∫⁻ z in ball x r, h z ∂μ = ⨆ n : ℕ, ∫⁻ z in ball x (rad n), h z ∂μ := by
    have hind : (ball x r).indicator h = fun z ↦ ⨆ n : ℕ, (ball x (rad n)).indicator h z := by
      ext z
      by_cases hz : z ∈ ball x r
      · rw [indicator_of_mem hz]
        refine le_antisymm ?_ (iSup_le fun n ↦ indicator_le_self _ _ z)
        obtain ⟨n, hn⟩ := mem_iUnion.1 (hunion ▸ hz)
        exact le_iSup_of_le n (by rw [indicator_of_mem hn])
      · rw [indicator_of_notMem hz]
        refine le_antisymm bot_le (iSup_le fun n ↦ ?_)
        rw [indicator_of_notMem (fun hn ↦ hz (hunion ▸ mem_iUnion.2 ⟨n, hn⟩))]
    rw [← lintegral_indicator measurableSet_ball, hind,
      lintegral_iSup (fun n ↦ hm.indicator measurableSet_ball)
        (fun m n hmn z ↦ indicator_le_indicator_of_subset (ball_subset_ball (hrad_mono hmn))
          (fun _ ↦ zero_le) z)]
    exact iSup_congr fun n ↦ lintegral_indicator measurableSet_ball _
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 (by rwa [← hsup, ← heq] : t * μ (ball x r) < _)
  filter_upwards [ball_mem_nhds x (sub_pos.mpr (hrad_lt n))] with y hy
  refine lt_of_lt_of_le ?_ (setLAverage_le_localMaximalFunction μ f y hr)
  rw [setLAverage_eq,
    ENNReal.lt_div_iff_mul_lt (.inl (measure_ball_pos μ y hr.1).ne')
      (.inl measure_ball_lt_top.ne),
    μ.addHaar_ball_center y r, ← μ.addHaar_ball_center x r]
  have hsub : ball x (rad n) ⊆ ball y r := fun z hz ↦ by
    rw [mem_ball] at hz hy ⊢; linarith [dist_triangle z x y, dist_comm x y]
  exact hn.trans_le ((lintegral_mono hle).trans (lintegral_mono_set hsub))

/-- The radius-truncated maximal function is Borel measurable for every `f : E → F` and `R₀ : ℝ`.
-/
@[fun_prop]
theorem measurable_localMaximalFunction (μ : Measure E) [μ.IsAddHaarMeasure]
    (R₀ : ℝ) (f : E → F) : Measurable (localMaximalFunction μ R₀ f) :=
  (lowerSemicontinuous_localMaximalFunction μ R₀ f).measurable

/-- **Purely local Zygmund inequality** for `localMaximalFunction μ R₀ f`: if `S` and `U` are
measurable with `ball x R₀ ⊆ U` for all `x ∈ S`, then for every `0 < δ < 1`,

`∫⁻ x in S, M_{≤ R₀} f x ∂μ ≤ δ⁻¹ * μ S + (1 - δ)⁻¹ * 4 ^ n * ∫⁻ x in U, ‖f x‖ * log⁺ ‖f x‖ ∂μ`.
-/
theorem setLIntegral_localMaximalFunction_le_posLog (μ : Measure E) [μ.IsAddHaarMeasure]
    (R₀ : ℝ) {f : E → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ)
    {S U : Set E} (hS : MeasurableSet S) (hU : MeasurableSet U)
    (hSU : ∀ x ∈ S, ball x R₀ ⊆ U) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∫⁻ x in S, localMaximalFunction μ R₀ f x ∂μ ≤
      ENNReal.ofReal δ⁻¹ * μ S +
        ENNReal.ofReal (1 - δ)⁻¹ * 4 ^ Module.finrank ℝ E *
          ∫⁻ x in U, ENNReal.ofReal (‖f x‖ * Real.posLog ‖f x‖) ∂μ := by
  calc ∫⁻ x in S, localMaximalFunction μ R₀ f x ∂μ
      ≤ ∫⁻ x in S, TauCeti.maximalFunction μ (U.indicator f) x ∂μ :=
        setLIntegral_mono' hS fun x hx ↦ by
          rw [localMaximalFunction_eq_indicator μ R₀ f (hSU x hx)]
          exact localMaximalFunction_le_maximalFunction μ R₀ (U.indicator f) x
    _ ≤ ENNReal.ofReal δ⁻¹ * μ S +
          ENNReal.ofReal (1 - δ)⁻¹ * 4 ^ Module.finrank ℝ E *
            ∫⁻ x in U, ENNReal.ofReal (‖f x‖ * Real.posLog ‖f x‖) ∂μ := by
        rw [← lintegral_indicator_mul_posLog hU]
        exact setLIntegral_maximalFunction_le_posLog μ
          (aemeasurable_enorm_indicator hf hU) hδ₀ hδ₁ S

private lemma setLIntegral_localMaximalFunction_ball_lt_top (μ : Measure E) [μ.IsAddHaarMeasure]
    (R₀ R : ℝ) {f : E → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ)
    (hlog : LocallyIntegrable (fun x ↦ ‖f x‖ * Real.posLog ‖f x‖) μ) :
    ∫⁻ x in ball (0 : E) R, localMaximalFunction μ R₀ f x ∂μ < ∞ := by
  have hSU : ∀ x ∈ ball (0 : E) R, ball x R₀ ⊆ ball (0 : E) (R + max R₀ 0) := fun x hx y hy ↦ by
    rw [mem_ball] at hx hy ⊢; linarith [dist_triangle y x 0, le_max_left R₀ 0]
  exact (setLIntegral_localMaximalFunction_le_posLog μ R₀ hf measurableSet_ball measurableSet_ball
    hSU (δ := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).trans_lt
    (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top,
      ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by finiteness))
        (setLIntegral_mul_posLog_lt_top_ball hlog (R + max R₀ 0))⟩)

/-- Under purely local `L log⁺ L` integrability (with no global decay condition at infinity),
`x ↦ (localMaximalFunction μ R₀ f x).toReal` is locally integrable for every cutoff `R₀ : ℝ`. -/
theorem locallyIntegrable_localMaximalFunction_toReal (μ : Measure E) [μ.IsAddHaarMeasure]
    (R₀ : ℝ) {f : E → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ)
    (hlog : LocallyIntegrable (fun x ↦ ‖f x‖ * Real.posLog ‖f x‖) μ) :
    LocallyIntegrable (fun x ↦ (localMaximalFunction μ R₀ f x).toReal) μ :=
  locallyIntegrable_toReal_of_compact_lt_top (measurable_localMaximalFunction μ R₀ f) fun _ hK ↦
    let ⟨R, hKR⟩ := hK.isBounded.subset_ball (0 : E)
    (lintegral_mono_set hKR).trans_lt (setLIntegral_localMaximalFunction_ball_lt_top μ R₀ R hf hlog)

/-- Under purely local `L log⁺ L` integrability, `localMaximalFunction μ R₀ f` is finite almost
everywhere for every cutoff radius `R₀ : ℝ`. -/
theorem ae_localMaximalFunction_lt_top (μ : Measure E) [μ.IsAddHaarMeasure]
    (R₀ : ℝ) {f : E → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ)
    (hlog : LocallyIntegrable (fun x ↦ ‖f x‖ * Real.posLog ‖f x‖) μ) :
    ∀ᵐ x ∂μ, localMaximalFunction μ R₀ f x < ∞ := by
  have h := (ae_restrict_iUnion_iff (fun n : ℕ ↦ ball (0 : E) (n + 1))
    (fun x ↦ localMaximalFunction μ R₀ f x < ∞)).2 fun n ↦
      ae_lt_top' (measurable_localMaximalFunction μ R₀ f).aemeasurable.restrict
        (setLIntegral_localMaximalFunction_ball_lt_top μ R₀ ((n : ℝ) + 1) hf hlog).ne
  rwa [iUnion_ball_nat_succ, Measure.restrict_univ] at h

end LocalMaximalHaar

/-! ### 5. Sharpness Counterexample on `ℝ` -/

/-- The function `x ↦ Real.exp |x|` is continuous on `ℝ`, so both `x ↦ Real.exp |x|` and
`x ↦ ‖Real.exp |x|‖ * Real.posLog ‖Real.exp |x|‖` are locally integrable with respect to Lebesgue
measure. -/
theorem locallyIntegrable_exp_abs_and_mul_posLog :
    LocallyIntegrable (fun x : ℝ ↦ Real.exp |x|) volume ∧
      LocallyIntegrable (fun x : ℝ ↦ ‖Real.exp |x|‖ * Real.posLog ‖Real.exp |x|‖) volume := by
  have hcont : Continuous (fun x : ℝ ↦ Real.exp |x|) := Real.continuous_exp.comp continuous_abs
  exact ⟨hcont.locallyIntegrable,
    (hcont.norm.mul (Real.continuous_posLog.comp hcont.norm)).locallyIntegrable⟩

/-- The un-truncated centred Hardy–Littlewood maximal function of `y ↦ Real.exp |y|` is
identically `∞` on `ℝ`, showing that purely local `L log⁺ L` integrability is insufficient for
a.e. finiteness of the full maximal function without global control at infinity or a radius
cutoff. -/
theorem maximalFunction_exp_abs_eq_top (x : ℝ) :
    TauCeti.maximalFunction volume (fun y : ℝ ↦ Real.exp |y|) x = ∞ := by
  refine le_antisymm le_top (le_of_forall_lt fun t ht ↦ ?_)
  let r : ℝ := 2 * (|x| + Real.log (4 * t.toReal + 1) + 1)
  have ht_nn : 0 ≤ t.toReal := ENNReal.toReal_nonneg
  have h4t : 0 < 4 * t.toReal + 1 := by linarith
  have hr : 0 < r := by
    have hlog : 0 ≤ Real.log (4 * t.toReal + 1) := Real.log_nonneg (by linarith)
    dsimp [r]; linarith [abs_nonneg x]
  have hsub : Ioo (x + r / 2) (x + r) ⊆ ball x r := fun y hy ↦ by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
  have hlow : ∀ y ∈ Ioo (x + r / 2) (x + r),
      ENNReal.ofReal (Real.exp (r / 2 - |x|)) ≤ ‖Real.exp |y|‖ₑ := fun y hy ↦ by
    rw [Real.eNorm_of_nonneg (Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by
      linarith [hy.1, le_abs_self y, neg_abs_le x]))
  have havg : ENNReal.ofReal (Real.exp (r / 2 - |x|) / 4) ≤
      ⨍⁻ y in ball x r, ‖Real.exp |y|‖ₑ ∂volume := by
    rw [setLAverage_eq, Real.volume_ball]
    calc ENNReal.ofReal (Real.exp (r / 2 - |x|) / 4)
        = ENNReal.ofReal (Real.exp (r / 2 - |x|)) * ENNReal.ofReal (r / 2) /
            ENNReal.ofReal (2 * r) := by
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),
            ← ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < 2 * r)]
          congr 1; field_simp [hr.ne']; ring
      _ = (∫⁻ _ in Ioo (x + r / 2) (x + r), ENNReal.ofReal (Real.exp (r / 2 - |x|))) /
            ENNReal.ofReal (2 * r) := by
          rw [setLIntegral_const, Real.volume_Ioo]
          have hlen : x + r - (x + r / 2) = r / 2 := by ring
          rw [hlen]
      _ ≤ (∫⁻ y in Ioo (x + r / 2) (x + r), ‖Real.exp |y|‖ₑ) / ENNReal.ofReal (2 * r) :=
          ENNReal.div_le_div_right (setLIntegral_mono' measurableSet_Ioo hlow) _
      _ ≤ (∫⁻ y in ball x r, ‖Real.exp |y|‖ₑ) / ENNReal.ofReal (2 * r) :=
          ENNReal.div_le_div_right (lintegral_mono_set hsub) _
  have ht_lt : t < ENNReal.ofReal (Real.exp (r / 2 - |x|) / 4) := by
    rw [← ENNReal.ofReal_toReal ht.ne]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    have hexp : 4 * t.toReal + 1 < Real.exp (r / 2 - |x|) :=
      (Real.exp_log h4t).symm.trans_lt (Real.exp_lt_exp.2 (by dsimp [r]; linarith))
    linarith
  exact ht_lt.trans_le (havg.trans (TauCeti.setLAverage_le_maximalFunction volume _ x hr))

end MeasureTheory
