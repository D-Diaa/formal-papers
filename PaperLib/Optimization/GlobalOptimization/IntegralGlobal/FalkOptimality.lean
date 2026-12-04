module

public import PaperLib.Optimization.GlobalOptimization.IntegralGlobal.RobustSet
public import Mathlib.Data.List.TFAE
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.TFAE
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Falk's Integral Global Optimality Theorem

This module develops Falk's $L^t$-type integral global optimality characterization on topological
measure spaces equipped with open-positive measures (`MeasureTheory.Measure.IsOpenPosMeasure`) and
robust feasible domains (`PaperLib.Optimization.IntegralGlobal.IsRobustSet`), building on
`PaperLib.Optimization.GlobalOptimization.IntegralGlobal.RobustSet`:

1. **Falk's $L^t$-type optimality integral (`PaperLib.Optimization.IntegralGlobal.falkIntegral`)**:
   the extended nonnegative integral $\int_S \max(0, -f(x))^t \, d\mu(x)$, together with its
   definitional API, simplification for nonpositive and negative functions, and bridge to the
   Bochner real-valued integral $\int_S (-f(x))^t \, d\mu(x)$.
2. **Falk's integral global optimality theorem**: on a finite-measure domain, global
   minimization at $\bar{x} \in S$ with $f(\bar{x}) = -1$ forces convergence of both the Lebesgue
   and Bochner Falk integrals as $t \to +\infty$ to $\mu(\{x \in S \mid f(x) = -1\}) < \infty$;
   conversely, on a robust set with an open-positive measure, failure of global minimality for a
   continuous function forces divergence of the Lebesgue Falk integral to $+\infty$ (and of the
   Bochner integral to $+\infty$ when $S$ is compact in a Hausdorff space with $\mu$ finite on
   compacts), yielding full if-and-only-if characterizations.
3. **Shifted-ratio reformulation**: for any continuous function bounded strictly above by $M$ on a
   compact robust set $S$ and any candidate $\bar{x} \in S$, three-way `List.TFAE` equivalence of
   global minimality of $f$ at $\bar{x}$, global minimality of the normalized ratio
   $x \mapsto -((f(x) - M) / (f(\bar{x}) - M))$, and finite convergence of the shifted-ratio
   Lebesgue and Bochner Falk integrals.
4. **Sharpness counterexample**: a non-robust compact counterexample
   $S = [0, 1] \cup \{2\} \subseteq \mathbb{R}$ with nonempty interior where Falk's integral
   converges to $0$ at a non-minimizer $\bar{x} = 0$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.Optimization.IntegralGlobal.falkIntegral`,
  `PaperLib.Optimization.IntegralGlobal.falkIntegral_def`,
  `PaperLib.Optimization.IntegralGlobal.falkIntegral_apply`,
  `PaperLib.Optimization.IntegralGlobal.falkIntegral_eq_lintegral_of_nonpos`,
  `PaperLib.Optimization.IntegralGlobal.falkIntegral_eq_lintegral_of_neg`,
  `PaperLib.Optimization.IntegralGlobal.falkIntegral_eq_ofReal_integral`,
  `PaperLib.Optimization.IntegralGlobal.integral_falk_eq_toReal`.
- `PaperLib.Optimization.IntegralGlobal.tendsto_falkIntegral_of_isMinOn_of_nonpos`,
  `PaperLib.Optimization.IntegralGlobal.tendsto_falkIntegral_of_isMinOn`,
  `PaperLib.Optimization.IntegralGlobal.tendsto_integral_falk_of_isMinOn_of_nonpos`,
  `PaperLib.Optimization.IntegralGlobal.tendsto_integral_falk_of_isMinOn`,
  `PaperLib.Optimization.IntegralGlobal.tendsto_falkIntegral_atTop_of_not_isMinOn_of_nonpos`,
  `PaperLib.Optimization.IntegralGlobal.tendsto_falkIntegral_atTop_of_not_isMinOn`,
  `PaperLib.Optimization.IntegralGlobal.tendsto_integral_falk_atTop_of_not_isMinOn_of_nonpos`,
  `PaperLib.Optimization.IntegralGlobal.tendsto_integral_falk_atTop_of_not_isMinOn`.
- `PaperLib.Optimization.IntegralGlobal.isMinOn_iff_tendsto_falkIntegral_of_nonpos`,
  `PaperLib.Optimization.IntegralGlobal.isMinOn_iff_tendsto_falkIntegral`,
  `PaperLib.Optimization.IntegralGlobal.isMinOn_iff_tendsto_falkIntegral_eq_measure`,
  `PaperLib.Optimization.IntegralGlobal.isMinOn_iff_tendsto_integral_falk_of_nonpos`,
  `PaperLib.Optimization.IntegralGlobal.isMinOn_iff_tendsto_integral_falk`,
  `PaperLib.Optimization.IntegralGlobal.isMinOn_iff_tendsto_integral_falk_eq_measureReal`.
- `PaperLib.Optimization.IntegralGlobal.isMinOn_iff_isMinOn_shiftedRatio`,
  `PaperLib.Optimization.IntegralGlobal.isMinOn_iff_shiftedRatio_tendsto_falkIntegral`,
  `PaperLib.Optimization.IntegralGlobal.isMinOn_iff_shiftedRatio_tendsto_integral_falk`.
- `PaperLib.Optimization.IntegralGlobal.falk_nonrobust_counterexample`.

## References

- M. Pincus, *Letter to the Editor—A Closed Form Solution of Certain Programming Problems*,
  Oper. Res. **16** (1968), 690–694, doi:10.1287/opre.16.3.690.
- J. E. Falk, *Conditions for Global Optimality in Nonlinear Programming*,
  Oper. Res. **21** (1973), 337–340, doi:10.1287/opre.21.1.337.
- S. H. Chew and Q. Zheng, *Integral Global Optimization*, Lecture Notes in Economics and
  Mathematical Systems, Springer, 1988, doi:10.1007/978-3-642-46623-6.
- Q. Zheng and D. Zhuang, *Integral global minimization: Algorithms, implementations and numerical
  tests*, J. Global Optim. **7** (1995), 421–454, doi:10.1007/bf01099651.
- R. Horst and H. Tuy, *Global Optimization*, Springer, 1996, doi:10.1007/978-3-662-03199-5.
-/

public section

noncomputable section

namespace PaperLib.Optimization.IntegralGlobal

open TopologicalSpace MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

/-! ### Falk's $L^t$-type optimality integral -/

section FalkIntegral

variable {α : Type*} [MeasurableSpace α]

/-- Falk's $L^t$-type optimality integral of `f : α → ℝ` over `S : Set α` with respect to
a measure `μ`: $\int_S \max(0, -f(x))^t \, d\mu(x) \in [0, \infty]$. -/
def falkIntegral (μ : Measure α) (f : α → ℝ) (S : Set α) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in S, ENNReal.ofReal ((max 0 (-f x)) ^ t) ∂μ

/-- Definitional unfolding of `PaperLib.Optimization.IntegralGlobal.falkIntegral`. -/
theorem falkIntegral_def (μ : Measure α) (f : α → ℝ) (S : Set α) :
    falkIntegral μ f S = fun t ↦ ∫⁻ x in S, ENNReal.ofReal ((max 0 (-f x)) ^ t) ∂μ := by
  ext t
  rw [falkIntegral]

/-- Pointwise evaluation formula for `PaperLib.Optimization.IntegralGlobal.falkIntegral`. -/
@[simp, grind =]
theorem falkIntegral_apply (μ : Measure α) (f : α → ℝ) (S : Set α) (t : ℝ) :
    falkIntegral μ f S t = ∫⁻ x in S, ENNReal.ofReal ((max 0 (-f x)) ^ t) ∂μ := by
  rw [falkIntegral]

/-- On a measurable set where `f ≤ 0`, `falkIntegral` reduces to the Lebesgue integral of
`ENNReal.ofReal ((-f x) ^ t)`. -/
theorem falkIntegral_eq_lintegral_of_nonpos {μ : Measure α} {f : α → ℝ} {S : Set α}
    (hS : MeasurableSet S) (hf : ∀ x ∈ S, f x ≤ 0) (t : ℝ) :
    falkIntegral μ f S t = ∫⁻ x in S, ENNReal.ofReal ((-f x) ^ t) ∂μ := by
  rw [falkIntegral_apply]
  refine setLIntegral_congr_fun hS fun x hx ↦ ?_
  rw [max_eq_right (neg_nonneg.mpr (hf x hx))]

/-- On a measurable set where `f < 0`, `falkIntegral` reduces to the Lebesgue integral of
`ENNReal.ofReal ((-f x) ^ t)`. -/
theorem falkIntegral_eq_lintegral_of_neg {μ : Measure α} {f : α → ℝ} {S : Set α}
    (hS : MeasurableSet S) (hf : ∀ x ∈ S, f x < 0) (t : ℝ) :
    falkIntegral μ f S t = ∫⁻ x in S, ENNReal.ofReal ((-f x) ^ t) ∂μ :=
  falkIntegral_eq_lintegral_of_nonpos hS (fun x hx ↦ (hf x hx).le) t

/-- Bridge between `falkIntegral` and the Bochner `ℝ`-integral whenever `f ≤ 0` on measurable `S`
and `x ↦ (-f x) ^ t` is integrable on `S`. -/
theorem falkIntegral_eq_ofReal_integral {μ : Measure α} {f : α → ℝ} {S : Set α}
    (hS : MeasurableSet S) (hf : ∀ x ∈ S, f x ≤ 0) {t : ℝ}
    (hint : IntegrableOn (fun x ↦ (-f x) ^ t) S μ) :
    falkIntegral μ f S t = ENNReal.ofReal (∫ x in S, (-f x) ^ t ∂μ) := by
  rw [falkIntegral_eq_lintegral_of_nonpos hS hf t]
  refine (ofReal_integral_eq_lintegral_ofReal hint ?_).symm
  exact (ae_restrict_mem hS).mono fun x hx ↦ Real.rpow_nonneg (neg_nonneg.mpr (hf x hx)) t

/-- Real-valued Bochner integral identity corresponding to `falkIntegral_eq_ofReal_integral`. -/
theorem integral_falk_eq_toReal {μ : Measure α} {f : α → ℝ} {S : Set α}
    (hS : MeasurableSet S) (hf : ∀ x ∈ S, f x ≤ 0) {t : ℝ}
    (hint : IntegrableOn (fun x ↦ (-f x) ^ t) S μ) :
    ∫ x in S, (-f x) ^ t ∂μ = (falkIntegral μ f S t).toReal := by
  rw [falkIntegral_eq_ofReal_integral hS hf hint, ENNReal.toReal_ofReal]
  exact setIntegral_nonneg hS fun x hx ↦ Real.rpow_nonneg (neg_nonneg.mpr (hf x hx)) t

end FalkIntegral

/-! ### Falk's integral global optimality theorem -/

section Optimality

private lemma integrableOn_neg_rpow_of_isMinOn {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {S : Set α} {xBar : α}
    (hS : MeasurableSet S) (hμS : μ S < ⊤) (hf_meas : AEStronglyMeasurable f (μ.restrict S))
    (hf_nonpos : ∀ x ∈ S, f x ≤ 0) (hf_xBar : f xBar = -1) (hmin : IsMinOn f S xBar)
    {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun x ↦ (-f x) ^ t) S μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ (-f x) ^ t) (μ.restrict S) :=
    (Real.continuous_rpow_const ht).comp_aestronglyMeasurable hf_meas.neg
  refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) hμS.ne) hmeas ?_
  filter_upwards [ae_restrict_mem hS] with x hx
  have hle : -1 ≤ f x := by rw [← hf_xBar]; exact hmin hx
  have h0 : 0 ≤ -f x := neg_nonneg.mpr (hf_nonpos x hx)
  have h1 : -f x ≤ 1 := by linarith
  have hp : 0 ≤ (-f x) ^ t := Real.rpow_nonneg h0 t
  rw [Real.norm_of_nonneg hp]
  exact Real.rpow_le_one h0 h1 ht

private lemma integrableOn_neg_rpow_of_continuousOn {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [T2Space α] {μ : Measure α}
    [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hS_comp : IsCompact S) (hf_cont : ContinuousOn f S) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun x ↦ (-f x) ^ t) S μ := by
  have hcont : ContinuousOn (fun x ↦ (-f x) ^ t) S :=
    hf_cont.neg.rpow_const fun _ _ ↦ Or.inr ht
  exact hcont.integrableOn_compact hS_comp

private lemma tendsto_atTop_of_tendsto_ofReal_nhds_top {g : ℝ → ℝ}
    (hg_nonneg : ∀ᶠ t in atTop, 0 ≤ g t)
    (hg_top : Tendsto (fun t ↦ ENNReal.ofReal (g t)) atTop (𝓝 ⊤)) :
    Tendsto g atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  let M' : ℝ := max M 0
  have h_ev := hg_top.eventually (Ioi_mem_nhds (ENNReal.ofReal_lt_top (r := M')))
  filter_upwards [hg_nonneg, h_ev] with t ht0 ht_gt
  have hle : ENNReal.ofReal M' ≤ ENNReal.ofReal (g t) := ht_gt.le
  rw [ENNReal.ofReal_le_ofReal_iff ht0] at hle
  exact (le_max_left M 0).trans hle

/-- **Falk's convergence theorem (nonpositive version, Lebesgue integral)**: if `S` is a
measurable set of finite measure, `f` is `μ.restrict S`-measurable with `f ≤ 0` on `S`, and
`xBar ∈ S` is a global minimizer with `f xBar = -1`, then `falkIntegral μ f S t` converges as
`t → +∞` to `μ {x ∈ S | f x = -1} < ⊤`. -/
theorem tendsto_falkIntegral_of_isMinOn_of_nonpos {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {S : Set α} {xBar : α}
    (hS : MeasurableSet S) (hμS : μ S < ⊤) (hf_meas : AEStronglyMeasurable f (μ.restrict S))
    (hf_nonpos : ∀ x ∈ S, f x ≤ 0) (_hxBar : xBar ∈ S) (hf_xBar : f xBar = -1)
    (hmin : IsMinOn f S xBar) :
    Tendsto (falkIntegral μ f S) atTop (𝓝 (μ {x ∈ S | f x = -1})) ∧
      μ {x ∈ S | f x = -1} < ⊤ := by
  have hfin : μ {x ∈ S | f x = -1} < ⊤ := (measure_mono (sep_subset S _)).trans_lt hμS
  refine ⟨?_, hfin⟩
  let ν : Measure α := μ.restrict S
  have hν_fin : ∫⁻ _ : α, (1 : ℝ≥0∞) ∂ν ≠ ∞ := by
    rw [lintegral_one, Measure.restrict_apply_univ]
    exact hμS.ne
  let g : α → ℝ≥0∞ := fun x ↦ if f x = -1 then 1 else 0
  have hg_int : ∫⁻ x, g x ∂ν = μ {x ∈ S | f x = -1} := by
    let f₀ : α → ℝ := hf_meas.aemeasurable.mk f
    have hf₀_meas : Measurable f₀ := hf_meas.aemeasurable.measurable_mk
    have hf_ae : f =ᵐ[ν] f₀ := hf_meas.aemeasurable.ae_eq_mk
    let A₀ : Set α := {x | f₀ x = -1}
    have hA₀_meas : MeasurableSet A₀ := hf₀_meas (measurableSet_singleton (-1))
    have hg_ae : g =ᵐ[ν] A₀.indicator (fun _ ↦ 1) := by
      filter_upwards [hf_ae] with x hx
      by_cases hfx : f x = -1
      · have hx₀ : x ∈ A₀ := by simpa [A₀, hx] using hfx
        simp [g, hfx, hx₀]
      · have hx₀ : x ∉ A₀ := by simpa [A₀, hx] using hfx
        simp [g, hfx, hx₀]
    have hA₀_eq : (A₀ : Set α) =ᵐ[ν] {x | f x = -1} := by
      filter_upwards [hf_ae] with x hx
      simp [A₀, hx]
    calc
      ∫⁻ x, g x ∂ν = ∫⁻ x, A₀.indicator (fun _ ↦ 1) x ∂ν := lintegral_congr_ae hg_ae
      _ = ν A₀ := by rw [lintegral_indicator hA₀_meas, setLIntegral_one]
      _ = ν {x | f x = -1} := measure_congr hA₀_eq
      _ = μ ({x | f x = -1} ∩ S) := Measure.restrict_apply' hS
      _ = μ {x ∈ S | f x = -1} := by
        congr 1
        ext x
        simp [and_comm]
  have hF_tendsto :
      Tendsto (fun t : ℝ ↦ ∫⁻ x, ENNReal.ofReal ((max 0 (-f x)) ^ t) ∂ν)
        atTop (𝓝 (∫⁻ x, g x ∂ν)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence' (fun _ ↦ (1 : ℝ≥0∞)) ?_ ?_ hν_fin ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hcont : Continuous (fun y : ℝ ↦ ENNReal.ofReal ((max 0 (-y)) ^ t)) :=
        ENNReal.continuous_ofReal.comp
          ((Real.continuous_rpow_const ht).comp (continuous_const.max continuous_id.neg))
      exact hcont.measurable.comp_aemeasurable hf_meas.aemeasurable
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      filter_upwards [ae_restrict_mem hS] with x hx
      have hle : -1 ≤ f x := by rw [← hf_xBar]; exact hmin hx
      have h0 : 0 ≤ -f x := neg_nonneg.mpr (hf_nonpos x hx)
      have h1 : -f x ≤ 1 := by linarith
      rw [max_eq_right h0]
      calc
        ENNReal.ofReal ((-f x) ^ t) ≤ ENNReal.ofReal 1 :=
          ENNReal.ofReal_le_ofReal (Real.rpow_le_one h0 h1 ht)
        _ = 1 := ENNReal.ofReal_one
    · filter_upwards [ae_restrict_mem hS] with x hx
      have hle : -1 ≤ f x := by rw [← hf_xBar]; exact hmin hx
      have h0 : 0 ≤ -f x := neg_nonneg.mpr (hf_nonpos x hx)
      have h1 : -f x ≤ 1 := by linarith
      simp_rw [max_eq_right h0]
      by_cases hfx : f x = -1
      · simp [g, hfx]
      · have hlt : -f x < 1 := lt_of_le_of_ne h1 fun heq ↦ hfx (by linarith)
        have htend : Tendsto (fun t : ℝ ↦ (-f x) ^ t) atTop (𝓝 0) :=
          tendsto_rpow_atTop_of_base_lt_one (-f x) (by linarith) hlt
        have htend' : Tendsto (fun t : ℝ ↦ ENNReal.ofReal ((-f x) ^ t)) atTop (𝓝 0) := by
          rw [← ENNReal.ofReal_zero]
          exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend
        simpa [g, hfx] using htend'
  have hfalk_eq :
      falkIntegral μ f S = fun t : ℝ ↦ ∫⁻ x, ENNReal.ofReal ((max 0 (-f x)) ^ t) ∂ν := by
    ext t
    rw [falkIntegral_apply]
  rw [hfalk_eq, ← hg_int]
  exact hF_tendsto

/-- **Falk's convergence theorem (Lebesgue integral)**: if `S` is a measurable set of finite
measure, `f` is `μ.restrict S`-measurable with `f < 0` on `S`, and `xBar ∈ S` is a global
minimizer with `f xBar = -1`, then `falkIntegral μ f S t` converges as `t → +∞` to
`μ {x ∈ S | f x = -1} < ⊤`. -/
theorem tendsto_falkIntegral_of_isMinOn {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {S : Set α} {xBar : α}
    (hS : MeasurableSet S) (hμS : μ S < ⊤) (hf_meas : AEStronglyMeasurable f (μ.restrict S))
    (hf_neg : ∀ x ∈ S, f x < 0) (hxBar : xBar ∈ S) (hf_xBar : f xBar = -1)
    (hmin : IsMinOn f S xBar) :
    Tendsto (falkIntegral μ f S) atTop (𝓝 (μ {x ∈ S | f x = -1})) ∧
      μ {x ∈ S | f x = -1} < ⊤ :=
  tendsto_falkIntegral_of_isMinOn_of_nonpos hS hμS hf_meas (fun x hx ↦ (hf_neg x hx).le)
    hxBar hf_xBar hmin

/-- **Falk's convergence theorem (nonpositive version, Bochner integral)**: under the same
hypotheses with `f ≤ 0` on `S`, `∫ x in S, (-f x) ^ t ∂μ` converges as `t → +∞` to
`μ.real {x ∈ S | f x = -1}`. -/
theorem tendsto_integral_falk_of_isMinOn_of_nonpos {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {S : Set α} {xBar : α}
    (hS : MeasurableSet S) (hμS : μ S < ⊤) (hf_meas : AEStronglyMeasurable f (μ.restrict S))
    (hf_nonpos : ∀ x ∈ S, f x ≤ 0) (hxBar : xBar ∈ S) (hf_xBar : f xBar = -1)
    (hmin : IsMinOn f S xBar) :
    Tendsto (fun t : ℝ ↦ ∫ x in S, (-f x) ^ t ∂μ) atTop (𝓝 (μ.real {x ∈ S | f x = -1})) := by
  obtain ⟨htend, hfin⟩ :=
    tendsto_falkIntegral_of_isMinOn_of_nonpos hS hμS hf_meas hf_nonpos hxBar hf_xBar hmin
  have htoReal :
      Tendsto (fun t : ℝ ↦ (falkIntegral μ f S t).toReal) atTop
        (𝓝 (μ {x ∈ S | f x = -1}).toReal) :=
    (ENNReal.tendsto_toReal hfin.ne).comp htend
  refine htoReal.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hint := integrableOn_neg_rpow_of_isMinOn hS hμS hf_meas hf_nonpos hf_xBar hmin ht
  exact (integral_falk_eq_toReal hS hf_nonpos hint).symm

/-- **Falk's convergence theorem (Bochner integral)**: if `S` is a measurable set of finite
measure, `f` is `μ.restrict S`-measurable with `f < 0` on `S`, and `xBar ∈ S` is a global
minimizer with `f xBar = -1`, then `∫ x in S, (-f x) ^ t ∂μ` converges as `t → +∞` to
`μ.real {x ∈ S | f x = -1}`. -/
theorem tendsto_integral_falk_of_isMinOn {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {S : Set α} {xBar : α}
    (hS : MeasurableSet S) (hμS : μ S < ⊤) (hf_meas : AEStronglyMeasurable f (μ.restrict S))
    (hf_neg : ∀ x ∈ S, f x < 0) (hxBar : xBar ∈ S) (hf_xBar : f xBar = -1)
    (hmin : IsMinOn f S xBar) :
    Tendsto (fun t : ℝ ↦ ∫ x in S, (-f x) ^ t ∂μ) atTop (𝓝 (μ.real {x ∈ S | f x = -1})) :=
  tendsto_integral_falk_of_isMinOn_of_nonpos hS hμS hf_meas (fun x hx ↦ (hf_neg x hx).le)
    hxBar hf_xBar hmin

/-- **Falk's divergence theorem on robust sets (nonpositive version, Lebesgue integral)**: if `μ`
is open-positive, `S` is robust, `f` is continuous on `S` with `f ≤ 0` on `S`, and `xBar ∈ S`
with `f xBar = -1` fails to minimize `f` globally on `S`, then `falkIntegral μ f S t → ⊤`. -/
theorem tendsto_falkIntegral_atTop_of_not_isMinOn_of_nonpos {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [μ.IsOpenPosMeasure]
    {f : α → ℝ} {S : Set α} {xBar : α}
    (hS : IsRobustSet S) (hf_nonpos : ∀ x ∈ S, f x ≤ 0) (hf_cont : ContinuousOn f S)
    (_hxBar : xBar ∈ S) (hf_xBar : f xBar = -1) (hnot_min : ¬ IsMinOn f S xBar) :
    Tendsto (falkIntegral μ f S) atTop (𝓝 ⊤) := by
  have hnot_all : ¬ ∀ x ∈ S, f xBar ≤ f x := hnot_min
  push Not at hnot_all
  obtain ⟨x₀, hx₀, hx₀_lt⟩ := hnot_all
  rw [hf_xBar] at hx₀_lt
  obtain ⟨c, hfx₀_c, hc_lt⟩ := exists_between hx₀_lt
  have h1_c : 1 < -c := by linarith
  let D : Set α := {x ∈ S | f x < c}
  have hf_robust : IsUpperRobustOn f S := hS.isUpperRobustOn_of_continuousOn hf_cont
  have hD_robust : IsRobustSet D := isUpperRobustOn_iff.mp hf_robust c
  have hD_ne : D.Nonempty := ⟨x₀, hx₀, hfx₀_c⟩
  let U : Set α := interior D
  have hU_ne : U.Nonempty := hD_robust.interior_nonempty hD_ne
  have hU_meas : MeasurableSet U := isOpen_interior.measurableSet
  have hU_pos : 0 < μ U := isOpen_interior.measure_pos μ hU_ne
  have hUS : U ⊆ S := interior_subset.trans (sep_subset S _)
  let m₀ : ℝ≥0∞ := min (μ U) 1
  have hm₀_pos : 0 < m₀ := lt_min hU_pos zero_lt_one
  have hm₀_top : m₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hm₀_real_pos : 0 < m₀.toReal := ENNReal.toReal_pos hm₀_pos.ne' hm₀_top
  have hm₀_eq : ENNReal.ofReal m₀.toReal = m₀ := ENNReal.ofReal_toReal hm₀_top
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  intro B
  have hpow : Tendsto (fun t : ℝ ↦ (-c) ^ t) atTop atTop :=
    tendsto_rpow_atTop_of_base_gt_one (-c) h1_c
  let B' : NNReal := B + 1
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    hpow.eventually (eventually_ge_atTop ((B' : ℝ) / m₀.toReal))] with t ht hpow_ge
  have hlt_B : (B : ℝ≥0∞) < (B' : ℝ≥0∞) :=
    ENNReal.coe_lt_coe.mpr (lt_add_one B)
  have hle_mul : (B' : ℝ≥0∞) ≤ ENNReal.ofReal ((-c) ^ t) * μ U := by
    calc
      (B' : ℝ≥0∞) = ENNReal.ofReal ((B' : ℝ) / m₀.toReal * m₀.toReal) := by
        rw [div_mul_cancel₀ _ hm₀_real_pos.ne', ENNReal.ofReal_coe_nnreal]
      _ ≤ ENNReal.ofReal ((-c) ^ t * m₀.toReal) := by gcongr
      _ = ENNReal.ofReal ((-c) ^ t) * m₀ := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) t), hm₀_eq]
      _ ≤ ENNReal.ofReal ((-c) ^ t) * μ U := by gcongr; exact min_le_left _ _
  refine hlt_B.trans_le (hle_mul.trans ?_)
  calc
    ENNReal.ofReal ((-c) ^ t) * μ U = ∫⁻ _ in U, ENNReal.ofReal ((-c) ^ t) ∂μ :=
      (setLIntegral_const U _).symm
    _ ≤ ∫⁻ x in U, ENNReal.ofReal ((max 0 (-f x)) ^ t) ∂μ := by
      refine setLIntegral_mono' hU_meas fun x hxU ↦ ENNReal.ofReal_le_ofReal ?_
      have hxD : x ∈ D := interior_subset hxU
      have h0 : 0 ≤ -f x := neg_nonneg.mpr (hf_nonpos x hxD.1)
      rw [max_eq_right h0]
      exact Real.rpow_le_rpow (by linarith) (by linarith [hxD.2]) ht
    _ ≤ falkIntegral μ f S t := by
      rw [falkIntegral_apply]
      exact lintegral_mono_set hUS

/-- **Falk's divergence theorem on robust sets (Lebesgue integral)**: if `μ` is open-positive,
`S` is robust, `f` is continuous on `S` with `f < 0` on `S`, and `xBar ∈ S` with `f xBar = -1`
fails to minimize `f` globally on `S`, then `falkIntegral μ f S t → ⊤` as `t → +∞`. -/
theorem tendsto_falkIntegral_atTop_of_not_isMinOn {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [μ.IsOpenPosMeasure]
    {f : α → ℝ} {S : Set α} {xBar : α}
    (hS : IsRobustSet S) (hf_neg : ∀ x ∈ S, f x < 0) (hf_cont : ContinuousOn f S)
    (hxBar : xBar ∈ S) (hf_xBar : f xBar = -1) (hnot_min : ¬ IsMinOn f S xBar) :
    Tendsto (falkIntegral μ f S) atTop (𝓝 ⊤) :=
  tendsto_falkIntegral_atTop_of_not_isMinOn_of_nonpos hS (fun x hx ↦ (hf_neg x hx).le)
    hf_cont hxBar hf_xBar hnot_min

/-- **Falk's divergence theorem on compact robust sets (nonpositive version, Bochner integral)**:
if `μ` is open-positive and finite on compacts, `S` is compact and robust in a Hausdorff space,
`f` is continuous on `S` with `f ≤ 0`, and `xBar ∈ S` with `f xBar = -1` is not a global
minimizer, then `∫ x in S, (-f x) ^ t ∂μ → +∞` as `t → +∞`. -/
theorem tendsto_integral_falk_atTop_of_not_isMinOn_of_nonpos {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [T2Space α] {μ : Measure α}
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α} {xBar : α}
    (hS_comp : IsCompact S) (hS : IsRobustSet S) (hf_nonpos : ∀ x ∈ S, f x ≤ 0)
    (hf_cont : ContinuousOn f S) (hxBar : xBar ∈ S) (hf_xBar : f xBar = -1)
    (hnot_min : ¬ IsMinOn f S xBar) :
    Tendsto (fun t : ℝ ↦ ∫ x in S, (-f x) ^ t ∂μ) atTop atTop := by
  have hS_meas : MeasurableSet S := hS_comp.measurableSet
  have htend := tendsto_falkIntegral_atTop_of_not_isMinOn_of_nonpos (μ := μ)
    hS hf_nonpos hf_cont hxBar hf_xBar hnot_min
  have hofReal : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (∫ x in S, (-f x) ^ t ∂μ)) atTop (𝓝 ⊤) := by
    refine htend.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact falkIntegral_eq_ofReal_integral hS_meas hf_nonpos
      (integrableOn_neg_rpow_of_continuousOn hS_comp hf_cont ht)
  refine tendsto_atTop_of_tendsto_ofReal_nhds_top ?_ hofReal
  filter_upwards with t
  exact setIntegral_nonneg hS_meas fun x hx ↦ Real.rpow_nonneg (neg_nonneg.mpr (hf_nonpos x hx)) t

/-- **Falk's divergence theorem on compact robust sets (Bochner integral)**: if `μ` is
open-positive and finite on compacts, `S` is compact and robust in a Hausdorff space, `f` is
continuous on `S` with `f < 0`, and `xBar ∈ S` with `f xBar = -1` fails to minimize `f`
globally on `S`, then `∫ x in S, (-f x) ^ t ∂μ → +∞` as `t → +∞`. -/
theorem tendsto_integral_falk_atTop_of_not_isMinOn {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [T2Space α] {μ : Measure α}
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α} {xBar : α}
    (hS_comp : IsCompact S) (hS : IsRobustSet S) (hf_neg : ∀ x ∈ S, f x < 0)
    (hf_cont : ContinuousOn f S) (hxBar : xBar ∈ S) (hf_xBar : f xBar = -1)
    (hnot_min : ¬ IsMinOn f S xBar) :
    Tendsto (fun t : ℝ ↦ ∫ x in S, (-f x) ^ t ∂μ) atTop atTop :=
  tendsto_integral_falk_atTop_of_not_isMinOn_of_nonpos hS_comp hS (fun x hx ↦ (hf_neg x hx).le)
    hf_cont hxBar hf_xBar hnot_min

/-- **Full Falk characterization (nonpositive version, Lebesgue integral)**: on a compact robust
subset `S` of a Hausdorff space with an open-positive measure finite on compacts, for `f`
continuous and `≤ 0` on `S` with `f xBar = -1` at `xBar ∈ S`, `xBar` is a global minimizer on
`S` if and only if `falkIntegral μ f S t` converges to a finite limit as `t → +∞`. -/
theorem isMinOn_iff_tendsto_falkIntegral_of_nonpos {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [T2Space α] {μ : Measure α}
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α} {xBar : α}
    (hS_comp : IsCompact S) (hS : IsRobustSet S) (hf_nonpos : ∀ x ∈ S, f x ≤ 0)
    (hf_cont : ContinuousOn f S) (hxBar : xBar ∈ S) (hf_xBar : f xBar = -1) :
    IsMinOn f S xBar ↔ ∃ L : ℝ≥0∞, L < ⊤ ∧ Tendsto (falkIntegral μ f S) atTop (𝓝 L) := by
  constructor
  · intro hmin
    obtain ⟨htend, hfin⟩ := tendsto_falkIntegral_of_isMinOn_of_nonpos hS_comp.measurableSet
      (hS_comp.measure_lt_top (μ := μ)) (hf_cont.aestronglyMeasurable hS_comp.measurableSet)
      hf_nonpos hxBar hf_xBar hmin
    exact ⟨μ {x ∈ S | f x = -1}, hfin, htend⟩
  · rintro ⟨L, hL_top, htend⟩
    by_contra hnot
    have htop := tendsto_falkIntegral_atTop_of_not_isMinOn_of_nonpos (μ := μ)
      hS hf_nonpos hf_cont hxBar hf_xBar hnot
    have hEq : L = ⊤ := tendsto_nhds_unique htend htop
    exact hL_top.ne hEq

/-- **Full Falk characterization (Lebesgue integral)**: on a compact robust subset `S` of a
Hausdorff space with an open-positive measure finite on compacts, for `f` continuous and `< 0` on
`S` with `f xBar = -1` at `xBar ∈ S`, `xBar` is a global minimizer on `S` if and only if
`falkIntegral μ f S t` converges to a finite limit as `t → +∞`. -/
theorem isMinOn_iff_tendsto_falkIntegral {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [T2Space α] {μ : Measure α} [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α} {xBar : α}
    (hS_comp : IsCompact S) (hS : IsRobustSet S) (hf_neg : ∀ x ∈ S, f x < 0)
    (hf_cont : ContinuousOn f S) (hxBar : xBar ∈ S) (hf_xBar : f xBar = -1) :
    IsMinOn f S xBar ↔ ∃ L : ℝ≥0∞, L < ⊤ ∧ Tendsto (falkIntegral μ f S) atTop (𝓝 L) :=
  isMinOn_iff_tendsto_falkIntegral_of_nonpos hS_comp hS (fun x hx ↦ (hf_neg x hx).le)
    hf_cont hxBar hf_xBar

/-- **Exact-limit Falk characterization (Lebesgue integral)**: under the hypotheses of
`isMinOn_iff_tendsto_falkIntegral`, global minimality at `xBar` is equivalent to convergence of
`falkIntegral μ f S` to `μ {x ∈ S | f x = -1}`. -/
theorem isMinOn_iff_tendsto_falkIntegral_eq_measure {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [T2Space α] {μ : Measure α}
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α} {xBar : α}
    (hS_comp : IsCompact S) (hS : IsRobustSet S) (hf_neg : ∀ x ∈ S, f x < 0)
    (hf_cont : ContinuousOn f S) (hxBar : xBar ∈ S) (hf_xBar : f xBar = -1) :
    IsMinOn f S xBar ↔ Tendsto (falkIntegral μ f S) atTop (𝓝 (μ {x ∈ S | f x = -1})) := by
  constructor
  · intro hmin
    exact (tendsto_falkIntegral_of_isMinOn hS_comp.measurableSet (hS_comp.measure_lt_top (μ := μ))
      (hf_cont.aestronglyMeasurable hS_comp.measurableSet) hf_neg hxBar hf_xBar hmin).1
  · intro htend
    refine (isMinOn_iff_tendsto_falkIntegral (μ := μ)
      hS_comp hS hf_neg hf_cont hxBar hf_xBar).mpr ?_
    exact ⟨μ {x ∈ S | f x = -1},
      (measure_mono (sep_subset S _)).trans_lt (hS_comp.measure_lt_top (μ := μ)), htend⟩

/-- **Full Falk characterization (nonpositive version, Bochner integral)**: on a compact robust
subset `S` of a Hausdorff space with an open-positive measure finite on compacts, for `f`
continuous and `≤ 0` on `S` with `f xBar = -1` at `xBar ∈ S`, `xBar` is a global minimizer on
`S` if and only if `∫ x in S, (-f x) ^ t ∂μ` converges in `ℝ` as `t → +∞`. -/
theorem isMinOn_iff_tendsto_integral_falk_of_nonpos {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [T2Space α] {μ : Measure α}
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α} {xBar : α}
    (hS_comp : IsCompact S) (hS : IsRobustSet S) (hf_nonpos : ∀ x ∈ S, f x ≤ 0)
    (hf_cont : ContinuousOn f S) (hxBar : xBar ∈ S) (hf_xBar : f xBar = -1) :
    IsMinOn f S xBar ↔ ∃ L : ℝ, Tendsto (fun t : ℝ ↦ ∫ x in S, (-f x) ^ t ∂μ) atTop (𝓝 L) := by
  constructor
  · intro hmin
    exact ⟨μ.real {x ∈ S | f x = -1}, tendsto_integral_falk_of_isMinOn_of_nonpos
      hS_comp.measurableSet (hS_comp.measure_lt_top (μ := μ))
      (hf_cont.aestronglyMeasurable hS_comp.measurableSet) hf_nonpos hxBar hf_xBar hmin⟩
  · rintro ⟨L, htend⟩
    by_contra hnot
    have htop := tendsto_integral_falk_atTop_of_not_isMinOn_of_nonpos (μ := μ)
      hS_comp hS hf_nonpos hf_cont hxBar hf_xBar hnot
    exact not_tendsto_atTop_of_tendsto_nhds htend htop

/-- **Full Falk characterization (Bochner integral)**: on a compact robust subset `S` of a
Hausdorff space with an open-positive measure finite on compacts, for `f` continuous and `< 0` on
`S` with `f xBar = -1` at `xBar ∈ S`, `xBar` is a global minimizer on `S` if and only if
`∫ x in S, (-f x) ^ t ∂μ` converges in `ℝ` as `t → +∞`. -/
theorem isMinOn_iff_tendsto_integral_falk {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [T2Space α] {μ : Measure α} [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α} {xBar : α}
    (hS_comp : IsCompact S) (hS : IsRobustSet S) (hf_neg : ∀ x ∈ S, f x < 0)
    (hf_cont : ContinuousOn f S) (hxBar : xBar ∈ S) (hf_xBar : f xBar = -1) :
    IsMinOn f S xBar ↔ ∃ L : ℝ, Tendsto (fun t : ℝ ↦ ∫ x in S, (-f x) ^ t ∂μ) atTop (𝓝 L) :=
  isMinOn_iff_tendsto_integral_falk_of_nonpos hS_comp hS (fun x hx ↦ (hf_neg x hx).le)
    hf_cont hxBar hf_xBar

/-- **Exact-limit Falk characterization (Bochner integral)**: under the hypotheses of
`isMinOn_iff_tendsto_integral_falk`, global minimality at `xBar` is equivalent to convergence of
`∫ x in S, (-f x) ^ t ∂μ` to `μ.real {x ∈ S | f x = -1}`. -/
theorem isMinOn_iff_tendsto_integral_falk_eq_measureReal {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [T2Space α] {μ : Measure α}
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α} {xBar : α}
    (hS_comp : IsCompact S) (hS : IsRobustSet S) (hf_neg : ∀ x ∈ S, f x < 0)
    (hf_cont : ContinuousOn f S) (hxBar : xBar ∈ S) (hf_xBar : f xBar = -1) :
    IsMinOn f S xBar ↔
      Tendsto (fun t : ℝ ↦ ∫ x in S, (-f x) ^ t ∂μ) atTop (𝓝 (μ.real {x ∈ S | f x = -1})) := by
  constructor
  · intro hmin
    exact tendsto_integral_falk_of_isMinOn hS_comp.measurableSet (hS_comp.measure_lt_top (μ := μ))
      (hf_cont.aestronglyMeasurable hS_comp.measurableSet) hf_neg hxBar hf_xBar hmin
  · intro htend
    exact (isMinOn_iff_tendsto_integral_falk (μ := μ)
      hS_comp hS hf_neg hf_cont hxBar hf_xBar).mpr ⟨_, htend⟩

end Optimality

/-! ### Shifted-ratio reformulation -/

section ShiftedRatio

/-- Pure algebraic equivalence between global minimization of `f` at `xBar` on `S` and global
minimization of the normalized shifted ratio `x ↦ -((f x - M) / (f xBar - M))` whenever
`f x < M` on `S` and `xBar ∈ S`. -/
theorem isMinOn_iff_isMinOn_shiftedRatio {α : Type*} {f : α → ℝ} {S : Set α} {xBar : α}
    {M : ℝ} (hf_lt : ∀ x ∈ S, f x < M) (hxBar : xBar ∈ S) :
    IsMinOn f S xBar ↔ IsMinOn (fun x ↦ -((f x - M) / (f xBar - M))) S xBar := by
  have hden : f xBar - M < 0 := sub_neg.mpr (hf_lt xBar hxBar)
  simp only [isMinOn_iff, div_self hden.ne]
  constructor
  · intro hmin x hx
    have hle : f xBar - M ≤ f x - M := sub_le_sub_right (hmin x hx) M
    have hdiv : (f x - M) / (f xBar - M) ≤ 1 := (div_le_one_of_neg hden).mpr hle
    linarith
  · intro hmin x hx
    have hneg : -1 ≤ -((f x - M) / (f xBar - M)) := hmin x hx
    have hdiv : (f x - M) / (f xBar - M) ≤ 1 := by linarith
    rw [div_le_one_of_neg hden] at hdiv
    linarith

/-- **Shifted-ratio Falk optimality theorem (`List.TFAE`, Lebesgue integral)**: for `f` continuous
on a compact robust set `S` in a Hausdorff space with `μ` open-positive and finite on compacts,
if `f x < M` on `S` and `xBar ∈ S`, writing `fTilde x := f x - M`, the following are equivalent:
1. `IsMinOn f S xBar`;
2. `IsMinOn (fun x ↦ -(fTilde x / fTilde xBar)) S xBar`;
3. `∫⁻ x in S, ENNReal.ofReal ((fTilde x / fTilde xBar) ^ t) ∂μ` converges to a finite limit as
   `t → +∞`. -/
theorem isMinOn_iff_shiftedRatio_tendsto_falkIntegral {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [T2Space α] {μ : Measure α}
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α} {xBar : α}
    {M : ℝ} (hS_comp : IsCompact S) (hS : IsRobustSet S) (hf_lt : ∀ x ∈ S, f x < M)
    (hf_cont : ContinuousOn f S) (hxBar : xBar ∈ S) :
    let fTilde : α → ℝ := fun x ↦ f x - M
    List.TFAE
      [IsMinOn f S xBar,
       IsMinOn (fun x ↦ -(fTilde x / fTilde xBar)) S xBar,
       ∃ L : ℝ≥0∞, L < ⊤ ∧
         Tendsto (fun t : ℝ ↦ ∫⁻ x in S, ENNReal.ofReal ((fTilde x / fTilde xBar) ^ t) ∂μ)
           atTop (𝓝 L)] := by
  intro fTilde
  let g : α → ℝ := fun x ↦ -(fTilde x / fTilde xBar)
  have hden : fTilde xBar < 0 := sub_neg.mpr (hf_lt xBar hxBar)
  have hg_neg : ∀ x ∈ S, g x < 0 := fun x hx ↦
    neg_neg_iff_pos.mpr (div_pos_of_neg_of_neg (sub_neg.mpr (hf_lt x hx)) hden)
  have hg_cont : ContinuousOn g S :=
    ((hf_cont.sub continuousOn_const).div_const (fTilde xBar)).neg
  have hg_xBar : g xBar = -1 := by simp [g, div_self hden.ne]
  have hfalk_fun :
      (fun t : ℝ ↦ ∫⁻ x in S, ENNReal.ofReal ((fTilde x / fTilde xBar) ^ t) ∂μ) =
        falkIntegral μ g S := by
    ext t
    rw [falkIntegral_eq_lintegral_of_neg hS_comp.measurableSet hg_neg t]
    simp only [g, neg_neg]
  have h12 : IsMinOn f S xBar ↔ IsMinOn g S xBar :=
    isMinOn_iff_isMinOn_shiftedRatio hf_lt hxBar
  have h23 :
      IsMinOn g S xBar ↔
        ∃ L : ℝ≥0∞, L < ⊤ ∧
          Tendsto (fun t : ℝ ↦ ∫⁻ x in S, ENNReal.ofReal ((fTilde x / fTilde xBar) ^ t) ∂μ)
            atTop (𝓝 L) := by
    rw [hfalk_fun]
    exact isMinOn_iff_tendsto_falkIntegral (μ := μ) hS_comp hS hg_neg hg_cont hxBar hg_xBar
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_finish

/-- **Shifted-ratio Falk optimality theorem (`List.TFAE`, Bochner integral)**: Bochner real-valued
integral counterpart of `isMinOn_iff_shiftedRatio_tendsto_falkIntegral`. -/
theorem isMinOn_iff_shiftedRatio_tendsto_integral_falk {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [T2Space α] {μ : Measure α}
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α} {xBar : α}
    {M : ℝ} (hS_comp : IsCompact S) (hS : IsRobustSet S) (hf_lt : ∀ x ∈ S, f x < M)
    (hf_cont : ContinuousOn f S) (hxBar : xBar ∈ S) :
    let fTilde : α → ℝ := fun x ↦ f x - M
    List.TFAE
      [IsMinOn f S xBar,
       IsMinOn (fun x ↦ -(fTilde x / fTilde xBar)) S xBar,
       ∃ L : ℝ,
         Tendsto (fun t : ℝ ↦ ∫ x in S, (fTilde x / fTilde xBar) ^ t ∂μ) atTop (𝓝 L)] := by
  intro fTilde
  let g : α → ℝ := fun x ↦ -(fTilde x / fTilde xBar)
  have hden : fTilde xBar < 0 := sub_neg.mpr (hf_lt xBar hxBar)
  have hg_neg : ∀ x ∈ S, g x < 0 := fun x hx ↦
    neg_neg_iff_pos.mpr (div_pos_of_neg_of_neg (sub_neg.mpr (hf_lt x hx)) hden)
  have hg_cont : ContinuousOn g S :=
    ((hf_cont.sub continuousOn_const).div_const (fTilde xBar)).neg
  have hg_xBar : g xBar = -1 := by simp [g, div_self hden.ne]
  have hint_fun :
      (fun t : ℝ ↦ ∫ x in S, (fTilde x / fTilde xBar) ^ t ∂μ) =
        fun t : ℝ ↦ ∫ x in S, (-g x) ^ t ∂μ := by
    ext t
    simp only [g, neg_neg]
  have h12 : IsMinOn f S xBar ↔ IsMinOn g S xBar :=
    isMinOn_iff_isMinOn_shiftedRatio hf_lt hxBar
  have h23 :
      IsMinOn g S xBar ↔
        ∃ L : ℝ,
          Tendsto (fun t : ℝ ↦ ∫ x in S, (fTilde x / fTilde xBar) ^ t ∂μ) atTop (𝓝 L) := by
    rw [hint_fun]
    exact isMinOn_iff_tendsto_integral_falk (μ := μ) hS_comp hS hg_neg hg_cont hxBar hg_xBar
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_finish

end ShiftedRatio

/-! ### Sharpness counterexample on `ℝ` -/

section Counterexample

/-- **Sharpness counterexample on a non-robust compact domain with nonempty interior**: on `ℝ`
with Lebesgue `volume`, take `S := Set.Icc (0 : ℝ) 1 ∪ {2}`, `f x := -x ^ 2 + x - 1`, and
`xBar := 0`. Then `S` is compact and has nonempty interior yet is not robust, `f` is everywhere
strictly negative with `f 0 = -1`, both the Lebesgue and Bochner Falk integrals converge to `0` as
`t → +∞`, and yet `0` fails to minimize `f` on `S` (since `f 2 = -3 < -1`). -/
theorem falk_nonrobust_counterexample :
    let S : Set ℝ := Set.Icc (0 : ℝ) 1 ∪ {2}
    let f : ℝ → ℝ := fun x ↦ -x ^ 2 + x - 1
    IsCompact S ∧ (interior S).Nonempty ∧ ¬ IsRobustSet S ∧
      (∀ x, f x < 0) ∧ f 0 = -1 ∧
      Tendsto (falkIntegral volume f S) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ ∫ x in S, (-f x) ^ t) atTop (𝓝 0) ∧
      ¬ IsMinOn f S 0 := by
  intro S f
  have hS_comp : IsCompact S := isCompact_Icc.union isCompact_singleton
  have hint_ne : (interior S).Nonempty := by
    refine ⟨1 / 2, interior_mono subset_union_left ?_⟩
    rw [interior_Icc]
    exact ⟨by norm_num, by norm_num⟩
  have hnot_robust : ¬ IsRobustSet S := by
    intro hrob
    have hinter_sub : interior S ⊆ Set.Icc (0 : ℝ) 1 := by
      intro x hx
      by_contra hxIcc
      have hx_mem : x ∈ S := interior_subset hx
      rcases hx_mem with hx' | hx2
      · exact hxIcc hx'
      · have hx_eq : x = 2 := hx2
        subst hx_eq
        have hnhds : S ∈ 𝓝 (2 : ℝ) := mem_interior_iff_mem_nhds.mp hx
        have hopen : IsOpen (Set.Ioi (3 / 2 : ℝ)) := isOpen_Ioi
        have hnhds2 : ({2} : Set ℝ) ∈ 𝓝 (2 : ℝ) := by
          refine Filter.mem_of_superset (Filter.inter_mem hnhds (hopen.mem_nhds (by norm_num))) ?_
          rintro y ⟨hyS, hy_gt⟩
          rcases hyS with hyIcc | hy2
          · exfalso
            have hy_gt' : (3 / 2 : ℝ) < y := hy_gt
            linarith [hyIcc.2]
          · exact hy2
        have hinf := infinite_of_mem_nhds (2 : ℝ) hnhds2
        exact hinf (Set.finite_singleton 2)
    have hcl_sub : closure (interior S) ⊆ Set.Icc (0 : ℝ) 1 :=
      closure_minimal hinter_sub isClosed_Icc
    have h2_mem : (2 : ℝ) ∈ closure (interior S) :=
      isRobustSet_iff_subset_closure_interior.mp hrob (Or.inr rfl)
    have h2_Icc : (2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := hcl_sub h2_mem
    linarith [h2_Icc.2]
  have hf_neg : ∀ x, f x < 0 := fun x ↦ by
    dsimp [f]
    nlinarith [sq_nonneg (x - 1 / 2)]
  have hf_zero : f 0 = -1 := by norm_num [f]
  have hS_ae : (S : Set ℝ) =ᵐ[volume] Set.Icc (0 : ℝ) 1 := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · refine measure_mono_null (t := ({2} : Set ℝ)) (fun x hx ↦ ?_) Real.volume_singleton
      rcases hx with ⟨hxIcc | hx2, hxnot⟩
      · exact False.elim (hxnot hxIcc)
      · exact hx2
    · exact measure_mono_null (t := (∅ : Set ℝ)) (fun _ hx ↦ False.elim (hx.2 (Or.inl hx.1)))
        measure_empty
  have hrest_eq : volume.restrict S = volume.restrict (Set.Icc (0 : ℝ) 1) :=
    Measure.restrict_congr_set hS_ae
  have hIcc_meas : MeasurableSet (Set.Icc (0 : ℝ) 1) := measurableSet_Icc
  have hIcc_fin : volume (Set.Icc (0 : ℝ) 1) < ⊤ := by simp
  have hf_cont : Continuous f := by continuity
  have hmin_Icc : IsMinOn f (Set.Icc (0 : ℝ) 1) 0 := by
    intro x hx
    dsimp [f]
    nlinarith [hx.1, hx.2]
  have harg_null : volume {x ∈ Set.Icc (0 : ℝ) 1 | f x = -1} = 0 := by
    have hsub : {x ∈ Set.Icc (0 : ℝ) 1 | f x = -1} ⊆ ({0, 1} : Set ℝ) := by
      rintro x ⟨_, hfx⟩
      have hx01 : x * (1 - x) = 0 := by
        dsimp [f] at hfx
        linarith
      rcases mul_eq_zero.mp hx01 with rfl | h1x
      · simp
      · simp [show x = 1 by linarith]
    refine measure_mono_null hsub ?_
    rw [Set.insert_eq, measure_union_null Real.volume_singleton Real.volume_singleton]
  have h_lebesgue_Icc := tendsto_falkIntegral_of_isMinOn hIcc_meas hIcc_fin
    hf_cont.aestronglyMeasurable (fun x _ ↦ hf_neg x) ⟨le_rfl, zero_le_one⟩ hf_zero hmin_Icc
  have h_bochner_Icc := tendsto_integral_falk_of_isMinOn hIcc_meas hIcc_fin
    hf_cont.aestronglyMeasurable (fun x _ ↦ hf_neg x) ⟨le_rfl, zero_le_one⟩ hf_zero hmin_Icc
  have h_lebesgue : Tendsto (falkIntegral volume f S) atTop (𝓝 0) := by
    have hfalk_congr : falkIntegral volume f S = falkIntegral volume f (Set.Icc (0 : ℝ) 1) := by
      ext t
      simp only [falkIntegral_apply, hrest_eq]
    rw [hfalk_congr, ← harg_null]
    exact h_lebesgue_Icc.1
  have h_bochner : Tendsto (fun t : ℝ ↦ ∫ x in S, (-f x) ^ t) atTop (𝓝 0) := by
    have hlim_zero : volume.real {x ∈ Set.Icc (0 : ℝ) 1 | f x = -1} = 0 := by
      rw [Measure.real, harg_null, ENNReal.toReal_zero]
    rw [← hlim_zero]
    have hint_eq :
        (fun t : ℝ ↦ ∫ x in S, (-f x) ^ t) =
          (fun t : ℝ ↦ ∫ x in Set.Icc (0 : ℝ) 1, (-f x) ^ t) := by
      ext t
      rw [hrest_eq]
    rw [hint_eq]
    exact h_bochner_Icc
  have hnot_min : ¬ IsMinOn f S 0 := by
    intro hmin
    have h2 : f 0 ≤ f 2 := hmin (Or.inr rfl)
    norm_num [f] at h2
  exact ⟨hS_comp, hint_ne, hnot_robust, hf_neg, hf_zero, h_lebesgue, h_bochner, hnot_min⟩

end Counterexample

end PaperLib.Optimization.IntegralGlobal
