module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.MeasureTheory.Integral.MaximalFunction
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.Basic

/-!
# One-dimensional interval averages and sharp Vitali maximal estimates

This module connects the centred Hardy–Littlewood maximal function `TauCeti.maximalFunction` on
`ℝ` to symmetric interval averages and establishes sharp Vitali covering and maximal inequalities
with dimensional constant `3 ^ Module.finrank ℝ E` (and `3` on `ℝ`).

Passing from the factor `4` in `TauCeti.mul_measure_le_of_forall_exists_ball` to the sharp factor
`3` is done by applying `Vitali.exists_disjoint_subfamily_covering_enlargement_ball` for every
enlargement factor `τ > 3` and letting `τ ↓ 3` using continuity of `τ ↦ τ ^ n`. Combined with
`TauCeti.mul_meas_ofReal_lt_le_setLIntegral` and Marcinkiewicz interpolation, this yields the
truncated superlevel weak-type estimate and the sharp strong-type `(p, p)` inequalities.

## Main declarations

* `MeasureTheory.setLAverage_ball_eq_ofReal_intervalIntegral`: rewrites the `ℝ≥0∞` average of
  `‖f‖ₑ` over `Metric.ball x r` (`0 < r`) as an interval average over `(x - r)..(x + r)`.
* `MeasureTheory.maximalFunction_real_eq_iSup_intervalIntegral`: expresses
  `TauCeti.maximalFunction volume f x` on `ℝ` as the supremum over `r > 0` of symmetric interval
  averages of `‖f‖`.
* `MeasureTheory.continuous_intervalAverage`: continuity of
  `x ↦ (2 * r)⁻¹ • ∫ y in (x - r)..(x + r), f y` for locally integrable `f`.
* `MeasureTheory.continuous_intervalAverage_norm`: continuity of
  `x ↦ (2 * r)⁻¹ * ∫ y in (x - r)..(x + r), ‖f y‖` for locally integrable `f`.
* `MeasureTheory.mul_measure_le_three_pow_mul_lintegral`: sharp Vitali covering estimate with
  constant `3 ^ Module.finrank ℝ E` for an additive Haar measure.
* `MeasureTheory.mul_measure_lt_maximalFunction_le_three_pow`: sharp weak-type `(1, 1)` maximal
  inequality with constant `3 ^ Module.finrank ℝ E`.
* `MeasureTheory.mul_volume_lt_maximalFunction_le_three`,
  `MeasureTheory.volume_lt_maximalFunction_le_three_div`,
  `MeasureTheory.volume_ofReal_lt_maximalFunction_le_three_div`,
  `MeasureTheory.volume_real_ofReal_lt_maximalFunction_le_three_div`: sharp weak-type `(1, 1)`
  maximal inequalities on `ℝ` with constant `3`.
* `MeasureTheory.mul_measure_ofReal_lt_maximalFunction_le_setLIntegral`,
  `MeasureTheory.volume_ofReal_lt_maximalFunction_le_setLIntegral`: truncated superlevel
  weak-type maximal inequalities with splitting parameter `δ ∈ (0, 1)`.
* `MeasureTheory.lintegral_rpow_maximalFunction_le_three_pow`,
  `MeasureTheory.lintegral_rpow_maximalFunction_real_le`,
  `MeasureTheory.lintegral_rpow_maximalFunction_real_le_three_rpow`,
  `MeasureTheory.eLpNorm_maximalFunction_real_le`: sharp strong-type `(p, p)` maximal inequalities
  for `1 < p < ∞`.
-/

public section

namespace MeasureTheory

open Filter Metric Set
open scoped ENNReal Topology

section OneDimBridge

/-- On `ℝ`, the `L¹`-average of `‖f‖ₑ` over the open ball `Metric.ball x r` (`0 < r`) equals the
`ENNReal.ofReal` image of the symmetric interval average
`(2 * r)⁻¹ * ∫ y in (x - r)..(x + r), ‖f y‖`. -/
theorem setLAverage_ball_eq_ofReal_intervalIntegral {F : Type*} [NormedAddCommGroup F]
    {f : ℝ → F} {x r : ℝ} (hr : 0 < r)
    (hf : IntervalIntegrable (fun y ↦ ‖f y‖) volume (x - r) (x + r)) :
    ⨍⁻ y in Metric.ball x r, ‖f y‖ₑ ∂volume =
      ENNReal.ofReal ((2 * r)⁻¹ * ∫ y in (x - r)..(x + r), ‖f y‖) := by
  have hle : x - r ≤ x + r := by linarith
  have h2r : (0 : ℝ) < 2 * r := by positivity
  rw [setLAverage_eq, Real.volume_ball, Real.ball_eq_Ioo,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, intervalIntegral.integral_of_le hle,
    ENNReal.ofReal_mul (inv_nonneg.2 h2r.le), ENNReal.ofReal_inv_of_pos h2r,
    ofReal_integral_eq_lintegral_ofReal hf.1 (.of_forall fun _ ↦ norm_nonneg _),
    div_eq_mul_inv, mul_comm]
  simp_rw [ofReal_norm]

/-- For a locally integrable function `f : ℝ → F`, the centred Hardy–Littlewood maximal function on
`ℝ` equals the supremum over `r > 0` of the symmetric interval averages of `‖f‖`. -/
theorem maximalFunction_real_eq_iSup_intervalIntegral {F : Type*} [NormedAddCommGroup F]
    {f : ℝ → F} (hf : LocallyIntegrable f volume) (x : ℝ) :
    TauCeti.maximalFunction volume f x =
      ⨆ (r : ℝ) (_ : 0 < r), ENNReal.ofReal ((2 * r)⁻¹ * ∫ y in (x - r)..(x + r), ‖f y‖) := by
  rw [TauCeti.maximalFunction_def]
  refine iSup_congr fun r ↦ iSup_congr fun hr ↦ ?_
  exact setLAverage_ball_eq_ofReal_intervalIntegral hr
    (IntegrableOn.intervalIntegrable (hf.integrableOn_isCompact isCompact_uIcc).norm)

/-- For a locally integrable function `f : ℝ → E` and any `r : ℝ`, the symmetric interval average
`x ↦ (2 * r)⁻¹ • ∫ y in (x - r)..(x + r), f y` is continuous on `ℝ`. -/
theorem continuous_intervalAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : LocallyIntegrable f volume) (r : ℝ) :
    Continuous fun x : ℝ ↦ (2 * r)⁻¹ • ∫ y in (x - r)..(x + r), f y := by
  have hint : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun _ _ ↦
    (hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hprim : Continuous fun b : ℝ ↦ ∫ y in (0 : ℝ)..b, f y :=
    intervalIntegral.continuous_primitive hint 0
  have heq : (fun x : ℝ ↦ (2 * r)⁻¹ • ∫ y in (x - r)..(x + r), f y) =
      fun x : ℝ ↦ (2 * r)⁻¹ • ((∫ y in (0 : ℝ)..(x + r), f y) - ∫ y in (0 : ℝ)..(x - r), f y) := by
    ext x
    rw [intervalIntegral.integral_interval_sub_left (hint 0 (x + r)) (hint 0 (x - r))]
  rw [heq]
  exact ((hprim.comp (continuous_id.add continuous_const)).sub
    (hprim.comp (continuous_id.sub continuous_const))).const_smul (2 * r)⁻¹

/-- For a locally integrable function `f : ℝ → F` and any `r : ℝ`, the symmetric interval average
of the norm `x ↦ (2 * r)⁻¹ * ∫ y in (x - r)..(x + r), ‖f y‖` is continuous on `ℝ`. -/
theorem continuous_intervalAverage_norm {F : Type*} [NormedAddCommGroup F]
    {f : ℝ → F} (hf : LocallyIntegrable f volume) (r : ℝ) :
    Continuous fun x : ℝ ↦ (2 * r)⁻¹ * ∫ y in (x - r)..(x + r), ‖f y‖ := by
  have hnorm : LocallyIntegrable (fun y ↦ ‖f y‖) volume :=
    locallyIntegrableOn_univ.1 (locallyIntegrableOn_univ.2 hf).norm
  simpa only [smul_eq_mul] using continuous_intervalAverage hnorm r

end OneDimBridge

section SharpVitali

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [ENorm F]

/-- **Sharp Vitali covering estimate.** If every point `x ∈ S` is the centre of a ball of radius
`r ∈ (0, R]` on which `t * μ (Metric.ball x r) ≤ ∫⁻ y in Metric.ball x r, g y ∂μ`, then
`t * μ S ≤ 3 ^ Module.finrank ℝ E * ∫⁻ y, g y ∂μ`. -/
theorem mul_measure_le_three_pow_mul_lintegral {μ : Measure E} [μ.IsAddHaarMeasure]
    {S : Set E} {R : ℝ} {t : ℝ≥0∞} {g : E → ℝ≥0∞}
    (hS : ∀ x ∈ S, ∃ r ∈ Set.Ioc 0 R, t * μ (Metric.ball x r) ≤ ∫⁻ y in Metric.ball x r, g y ∂μ) :
    t * μ S ≤ 3 ^ Module.finrank ℝ E * ∫⁻ y, g y ∂μ := by
  rcases eq_or_ne (∫⁻ y, g y ∂μ) ∞ with hI | hI
  · rw [hI, ENNReal.mul_top (pow_ne_zero _ (by norm_num))]
    exact le_top
  choose! r hr hle using hS
  have hτ : ∀ τ : ℝ, 3 < τ →
      t * μ S ≤ ENNReal.ofReal (τ ^ Module.finrank ℝ E) * ∫⁻ y, g y ∂μ := by
    intro τ hτ
    have hτ0 : 0 < τ := by linarith
    obtain ⟨u, huS, hudisj, hucov⟩ :=
      Vitali.exists_disjoint_subfamily_covering_enlargement_ball S id r R
        (fun x hx ↦ (hr x hx).2) τ hτ
    have hucount : u.Countable := hudisj.countable_of_isOpen (fun _ _ ↦ isOpen_ball)
      (fun a ha ↦ nonempty_ball.2 (hr a (huS ha)).1)
    have : Countable u := hucount.to_subtype
    have hsub : S ⊆ ⋃ a : u, Metric.ball (a : E) (τ * r a) := fun x hx ↦ by
      obtain ⟨b, hbu, hcov⟩ := hucov x hx
      exact mem_iUnion.2 ⟨⟨b, hbu⟩, hcov (mem_ball_self (hr x hx).1)⟩
    have hdisj : Pairwise (Function.onFun Disjoint fun a : u ↦ Metric.ball (a : E) (r a)) :=
      fun a b hab ↦ hudisj a.2 b.2 (Subtype.coe_injective.ne hab)
    calc t * μ S
        ≤ t * μ (⋃ a : u, Metric.ball (a : E) (τ * r a)) := by gcongr
      _ ≤ t * ∑' a : u, μ (Metric.ball (a : E) (τ * r a)) := by
          gcongr
          exact measure_iUnion_le _
      _ = ∑' a : u, t * μ (Metric.ball (a : E) (τ * r a)) := ENNReal.tsum_mul_left.symm
      _ = ∑' a : u, ENNReal.ofReal (τ ^ Module.finrank ℝ E) *
            (t * μ (Metric.ball (a : E) (r a))) := by
          congr 1 with a
          rw [μ.addHaar_ball_mul_of_pos (a : E) hτ0, μ.addHaar_ball_center (a : E), mul_left_comm]
      _ ≤ ∑' a : u, ENNReal.ofReal (τ ^ Module.finrank ℝ E) *
            ∫⁻ y in Metric.ball (a : E) (r a), g y ∂μ :=
          _root_.tsum_le_tsum fun a ↦ mul_le_mul_right (hle a (huS a.2)) _
      _ = ENNReal.ofReal (τ ^ Module.finrank ℝ E) *
            ∑' a : u, ∫⁻ y in Metric.ball (a : E) (r a), g y ∂μ := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (τ ^ Module.finrank ℝ E) *
            ∫⁻ y in ⋃ a : u, Metric.ball (a : E) (r a), g y ∂μ := by
          rw [lintegral_iUnion (fun _ ↦ measurableSet_ball) hdisj]
      _ ≤ ENNReal.ofReal (τ ^ Module.finrank ℝ E) * ∫⁻ y, g y ∂μ :=
          mul_le_mul_right (setLIntegral_le_lintegral _ _) _
  have hlim : Tendsto
      (fun τ : ℝ ↦ ENNReal.ofReal (τ ^ Module.finrank ℝ E) * ∫⁻ y, g y ∂μ)
      (𝓝[>] (3 : ℝ)) (𝓝 (3 ^ Module.finrank ℝ E * ∫⁻ y, g y ∂μ)) := by
    have h3 : ENNReal.ofReal ((3 : ℝ) ^ Module.finrank ℝ E) = 3 ^ Module.finrank ℝ E := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    rw [← h3]
    exact ENNReal.Tendsto.mul_const
      (((ENNReal.continuous_ofReal.tendsto _).comp
        ((continuous_pow _).tendsto 3)).mono_left nhdsWithin_le_nhds) (.inr hI)
  exact ge_of_tendsto hlim (eventually_of_mem self_mem_nhdsWithin hτ)

/-- **Sharp weak-type `(1, 1)` Hardy–Littlewood maximal inequality** on a finite-dimensional real
normed space with additive Haar measure `μ`:
`t * μ {x | t < TauCeti.maximalFunction μ f x} ≤ 3 ^ Module.finrank ℝ E * ∫⁻ x, ‖f x‖ₑ ∂μ`. -/
theorem mul_measure_lt_maximalFunction_le_three_pow (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → F) (t : ℝ≥0∞) :
    t * μ {x | t < TauCeti.maximalFunction μ f x} ≤
      3 ^ Module.finrank ℝ E * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  let S : ℕ → Set E := fun N ↦
    {x | ∃ r ∈ Set.Ioc 0 (N : ℝ), t * μ (Metric.ball x r) < ∫⁻ y in Metric.ball x r, ‖f y‖ₑ ∂μ}
  have hS : {x | t < TauCeti.maximalFunction μ f x} = ⋃ N, S N := by
    ext x
    simp only [S, mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨r, hr, hlt⟩ := TauCeti.lt_maximalFunction_iff.mp hx
      obtain ⟨N, hN⟩ := exists_nat_ge r
      rw [setLAverage_eq] at hlt
      exact ⟨N, r, ⟨hr, hN⟩, ENNReal.mul_lt_of_lt_div hlt⟩
    · rintro ⟨N, r, hr, hlt⟩
      refine TauCeti.lt_maximalFunction_iff.mpr ⟨r, hr.1, ?_⟩
      rw [setLAverage_eq]
      exact (ENNReal.lt_div_iff_mul_lt (.inl (measure_ball_pos μ x hr.1).ne')
        (.inl measure_ball_lt_top.ne)).2 hlt
  have hmono : Monotone S := fun _ _ h _ ⟨r, hr, hlt⟩ ↦
    ⟨r, ⟨hr.1, hr.2.trans (by exact_mod_cast h)⟩, hlt⟩
  rw [hS, hmono.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le fun N ↦ mul_measure_le_three_pow_mul_lintegral fun _ ⟨r, hr, hlt⟩ ↦
    ⟨r, hr, hlt.le⟩

end SharpVitali

section OneDimWeakType

/-- **Sharp weak-type `(1, 1)` maximal inequality on `ℝ`** in product form, with constant `3`. -/
theorem mul_volume_lt_maximalFunction_le_three {F : Type*} [ENorm F] (f : ℝ → F) (t : ℝ≥0∞) :
    t * volume {x : ℝ | t < TauCeti.maximalFunction volume f x} ≤ 3 * ∫⁻ x, ‖f x‖ₑ := by
  simpa using mul_measure_lt_maximalFunction_le_three_pow volume f t

/-- **Sharp weak-type `(1, 1)` maximal inequality on `ℝ`** in quotient form, for `t ≠ 0`. -/
theorem volume_lt_maximalFunction_le_three_div {F : Type*} [ENorm F] (f : ℝ → F) {t : ℝ≥0∞}
    (ht : t ≠ 0) :
    volume {x : ℝ | t < TauCeti.maximalFunction volume f x} ≤ 3 * (∫⁻ x, ‖f x‖ₑ) / t := by
  rcases eq_or_ne t ∞ with rfl | ht_top
  · simp
  refine (ENNReal.le_div_iff_mul_le (.inl ht) (.inl ht_top)).2 ?_
  rw [mul_comm]
  exact mul_volume_lt_maximalFunction_le_three f t

/-- **Sharp weak-type `(1, 1)` maximal inequality on `ℝ`** at a positive real threshold `α > 0`
for an integrable function `f : ℝ → F`. -/
theorem volume_ofReal_lt_maximalFunction_le_three_div {F : Type*} [NormedAddCommGroup F]
    {f : ℝ → F} (hf : Integrable f volume) {α : ℝ} (hα : 0 < α) :
    volume {x : ℝ | ENNReal.ofReal α < TauCeti.maximalFunction volume f x} ≤
      ENNReal.ofReal (3 / α * ∫ x, ‖f x‖) := by
  have hα' : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.2 hα).ne'
  refine (volume_lt_maximalFunction_le_three_div f hα').trans_eq ?_
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hf,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 3 / α),
    ENNReal.ofReal_div_of_pos hα, ENNReal.ofReal_ofNat, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- **Sharp weak-type `(1, 1)` maximal inequality on `ℝ`** in `volume.real` form at a positive real
threshold `α > 0` for an integrable function `f : ℝ → F`. -/
theorem volume_real_ofReal_lt_maximalFunction_le_three_div {F : Type*} [NormedAddCommGroup F]
    {f : ℝ → F} (hf : Integrable f volume) {α : ℝ} (hα : 0 < α) :
    volume.real {x : ℝ | ENNReal.ofReal α < TauCeti.maximalFunction volume f x} ≤
      3 / α * ∫ x, ‖f x‖ := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _))
    (volume_ofReal_lt_maximalFunction_le_three_div hf hα)

end OneDimWeakType

section TruncatedWeakType

/-- **Truncated superlevel weak-type maximal inequality** on a finite-dimensional real normed space
with additive Haar measure `μ`: for `0 < δ < 1` and `y > 0`, the superlevel measure of
`TauCeti.maximalFunction μ f` above `y` is controlled by the integral of `‖f‖ₑ` over
`{x | ENNReal.ofReal (δ * y) < ‖f x‖ₑ}`. -/
theorem mul_measure_ofReal_lt_maximalFunction_le_setLIntegral {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [ENorm F] (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ) {δ y : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hy : 0 < y) :
    ENNReal.ofReal y * μ {x | ENNReal.ofReal y < TauCeti.maximalFunction μ f x} ≤
      ENNReal.ofReal (1 - δ)⁻¹ * 3 ^ Module.finrank ℝ E *
        ∫⁻ x in {x | ENNReal.ofReal (δ * y) < ‖f x‖ₑ}, ‖f x‖ₑ ∂μ := by
  have hmain := TauCeti.mul_meas_ofReal_lt_le_setLIntegral
    (T := fun g : E → ℝ≥0∞ ↦ TauCeti.maximalFunction μ g) (A := 3 ^ Module.finrank ℝ E)
    (b := 1) (c := δ) (d := 1 - δ) hf hy zero_le_one hδ0 (sub_pos.2 hδ1) (by linarith)
    (fun g h hg _hh ↦ .of_forall fun z ↦
      TauCeti.maximalFunction_add_le (by simpa only [eNorm_eq_self] using hg) z)
    (fun g _hg s ↦ by
      simpa only [eNorm_eq_self] using mul_measure_lt_maximalFunction_le_three_pow μ g s)
    (fun (g : E → ℝ≥0∞) _hg ↦ .of_forall fun z ↦ by
      simpa only [ENNReal.ofReal_one, one_mul] using TauCeti.maximalFunction_le_eLpNormEssSup μ g z)
  simpa only [TauCeti.maximalFunction_enorm, eNorm_eq_self] using hmain

/-- **Truncated superlevel weak-type maximal inequality on `ℝ`** with splitting parameter
`δ ∈ (0, 1)` and threshold `y > 0`. -/
theorem volume_ofReal_lt_maximalFunction_le_setLIntegral {F : Type*} [ENorm F]
    {f : ℝ → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) volume) {δ y : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hy : 0 < y) :
    ENNReal.ofReal y * volume {x : ℝ | ENNReal.ofReal y < TauCeti.maximalFunction volume f x} ≤
      ENNReal.ofReal (3 / (1 - δ)) *
        ∫⁻ x in {x | ENNReal.ofReal (δ * y) < ‖f x‖ₑ}, ‖f x‖ₑ := by
  have h := mul_measure_ofReal_lt_maximalFunction_le_setLIntegral volume hf hδ0 hδ1 hy
  have hconst : ENNReal.ofReal (1 - δ)⁻¹ * (3 : ℝ≥0∞) ^ Module.finrank ℝ ℝ =
      ENNReal.ofReal (3 / (1 - δ)) := by
    rw [Module.finrank_self, pow_one, mul_comm, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), div_eq_mul_inv]
  rwa [hconst] at h

end TruncatedWeakType

section SharpStrongType

/-- **Sharp strong-type `(p, p)` Hardy–Littlewood maximal inequality** on a finite-dimensional real
normed space with additive Haar measure `μ`, for `1 < p`. -/
theorem lintegral_rpow_maximalFunction_le_three_pow {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [ENorm F] (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, TauCeti.maximalFunction μ f x ^ p ∂μ ≤
      ENNReal.ofReal (2 ^ p * p / (p - 1)) * 3 ^ Module.finrank ℝ E *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  have hmain := TauCeti.lintegral_rpow_le_of_mul_meas_ofReal_lt_le
    (A := ENNReal.ofReal (1 - (2 : ℝ)⁻¹)⁻¹ * 3 ^ Module.finrank ℝ E) (c := 2⁻¹)
    hf (TauCeti.measurable_maximalFunction μ f).aemeasurable hp (by norm_num)
    (fun y hy ↦ mul_measure_ofReal_lt_maximalFunction_le_setLIntegral μ hf
      (by norm_num) (by norm_num) hy)
  have hconst : ENNReal.ofReal (p * (2 : ℝ)⁻¹ ^ (1 - p) / (p - 1)) *
      (ENNReal.ofReal (1 - (2 : ℝ)⁻¹)⁻¹ * 3 ^ Module.finrank ℝ E) =
      ENNReal.ofReal (2 ^ p * p / (p - 1)) * 3 ^ Module.finrank ℝ E := by
    have h2 : (2 : ℝ) * (2 : ℝ)⁻¹ ^ (1 - p) = 2 ^ p := by
      rw [Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_sub]
      nth_rw 1 [← Real.rpow_one (2 : ℝ)]
      rw [← Real.rpow_add two_pos, add_sub_cancel]
    have hhalf : (1 - (2 : ℝ)⁻¹)⁻¹ = 2 := by norm_num
    rw [hhalf, ← mul_assoc, mul_comm (ENNReal.ofReal _), ← ENNReal.ofReal_mul zero_le_two]
    congr 2
    calc 2 * (p * (2 : ℝ)⁻¹ ^ (1 - p) / (p - 1))
        = (2 * (2 : ℝ)⁻¹ ^ (1 - p)) * p / (p - 1) := by ring
      _ = 2 ^ p * p / (p - 1) := by rw [h2]
  rwa [hconst] at hmain

/-- **Sharp strong-type `(p, p)` Hardy–Littlewood maximal inequality on `ℝ`**, for `1 < p`. -/
theorem lintegral_rpow_maximalFunction_real_le {F : Type*} [ENorm F]
    {f : ℝ → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) volume) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, TauCeti.maximalFunction volume f x ^ p ≤
      ENNReal.ofReal (2 ^ p * 3 * p / (p - 1)) * ∫⁻ x, ‖f x‖ₑ ^ p := by
  have h := lintegral_rpow_maximalFunction_le_three_pow volume hf hp
  have hconst : ENNReal.ofReal (2 ^ p * p / (p - 1)) * (3 : ℝ≥0∞) ^ Module.finrank ℝ ℝ =
      ENNReal.ofReal (2 ^ p * 3 * p / (p - 1)) := by
    rw [Module.finrank_self, pow_one, mul_comm, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  rwa [hconst] at h

/-- **Strong-type `(p, p)` Hardy–Littlewood maximal inequality on `ℝ`** with constant
`2 ^ p * 3 ^ p * p / (p - 1)` for `1 < p`, deduced from `lintegral_rpow_maximalFunction_real_le`
via `3 ≤ 3 ^ p`. -/
theorem lintegral_rpow_maximalFunction_real_le_three_rpow {F : Type*} [ENorm F]
    {f : ℝ → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) volume) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, TauCeti.maximalFunction volume f x ^ p ≤
      ENNReal.ofReal (2 ^ p * 3 ^ p * p / (p - 1)) * ∫⁻ x, ‖f x‖ₑ ^ p := by
  refine (lintegral_rpow_maximalFunction_real_le hf hp).trans ?_
  have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ p := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hp.le
  have hp0 : (0 : ℝ) ≤ p := by linarith
  have hp1 : (0 : ℝ) ≤ p - 1 := sub_nonneg.2 hp.le
  gcongr

/-- **Sharp strong-type `(p, p)` Hardy–Littlewood maximal inequality on `ℝ`** in `eLpNorm` form,
for `1 < p` and `p ≠ ∞`. -/
theorem eLpNorm_maximalFunction_real_le {F : Type*} [TopologicalSpace F] [ENorm F]
    {f : ℝ → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) volume) {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    eLpNorm (TauCeti.maximalFunction volume f) p volume ≤
      ENNReal.ofReal ((2 ^ p.toReal * 3 * p.toReal / (p.toReal - 1)) ^ (1 / p.toReal)) *
        eLpNorm f p volume := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp
  have hfle : (∫⁻ x, ‖f x‖ₑ ^ p.toReal) ^ (1 / p.toReal) ≤ eLpNorm f p volume := by
    by_cases hfm : AEStronglyMeasurable f volume
    · exact (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp_top hfm).ge
    · simp [eLpNorm_of_not_aestronglyMeasurable hfm]
  have hconst_nn : 0 ≤ 2 ^ p.toReal * 3 * p.toReal / (p.toReal - 1) :=
    div_nonneg (by positivity) (sub_nonneg.2 hpr.le)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp_top
      (TauCeti.measurable_maximalFunction volume f).aestronglyMeasurable,
    ← ENNReal.ofReal_rpow_of_nonneg hconst_nn (by positivity)]
  calc (∫⁻ x, ‖TauCeti.maximalFunction volume f x‖ₑ ^ p.toReal) ^ (1 / p.toReal)
      ≤ (ENNReal.ofReal (2 ^ p.toReal * 3 * p.toReal / (p.toReal - 1)) *
          ∫⁻ x, ‖f x‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
        refine ENNReal.rpow_le_rpow ?_ (by positivity)
        simpa only [eNorm_eq_self] using lintegral_rpow_maximalFunction_real_le hf hpr
    _ = ENNReal.ofReal (2 ^ p.toReal * 3 * p.toReal / (p.toReal - 1)) ^ (1 / p.toReal) *
          (∫⁻ x, ‖f x‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ ≤ _ := by gcongr

end SharpStrongType

end MeasureTheory
