/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_1_1P1.DSequence
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.MeasureTheory.Group.TypeTags
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact

/-!
# Regular Points, Smoothening, and Lebesgue Differentiation for D'-Sequences

Given a D'-sequence `U : DPrimeSequence G μ` on a topological measurable group `G` and a function
`f : G → E` valued in a real normed space, a point `x : G` is a `DPrime` regular point if the set
averages `⨍ y in x • U.sets k, f y ∂μ` converge as `k → ∞`. The smoothening
`DPrimeSequence.smoothening U f x` (`U.smoothening f x`) equals this limit at regular points and
`0` elsewhere.

## Main declarations

* `MeasureTheory.IsDPrimeRegularPoint`: predicate asserting convergence of translate averages along
  a D'-sequence.
* `MeasureTheory.DPrimeSequence.smoothening`,
  `MeasureTheory.DPrimeSequence.smoothening_def`,
  `MeasureTheory.DPrimeSequence.smoothening_eq_limUnder`: canonical pointwise smoothening along
  a D'-sequence.
* `MeasureTheory.isDPrimeRegularPoint_congr`, `MeasureTheory.dPrimeSmoothening_congr`: everywhere
  invariance under almost-everywhere equality (crucial for restriction to null sets such as
  diagonals).
* `MeasureTheory.IsDPrimeRegularPoint.smul_of_continuousAt`,
  `MeasureTheory.isDPrimeRegularPoint_smul_iff_of_continuousAt`: continuous scalar multiplier rule
  at points where the maximal function is finite.
* `MeasureTheory.measurableSet_isDPrimeRegularPoint_of_measurable`,
  `MeasureTheory.measurable_dPrimeSmoothening`,
  `MeasureTheory.measurable_diag_dPrimeSmoothening`: Borel measurability of the regular locus,
  smoothening, and diagonal restriction of product-kernel smoothenings.
* `MeasureTheory.ae_tendsto_setAverage_norm_sub_dPrimeSequence`,
  `MeasureTheory.ae_tendsto_setAverage_dPrimeSequence`,
  `MeasureTheory.ae_isDPrimeRegularPoint_of_locallyIntegrable`,
  `MeasureTheory.dPrimeSmoothening_ae_eq_self`: Lebesgue differentiation theorem for D'-sequences
  on locally compact second-countable groups.
* `MeasureTheory.symmIntervalDPrimeSequence`: explicit symmetric D'-sequence benchmark on
  `Multiplicative ℝ`.

## Source correspondence

Formalizes regular points, smoothening, continuous multiplier rules, measurability (including
diagonal measurability), Lebesgue differentiation for D'-sequences, and concrete benchmark
witnesses on `Multiplicative ℝ`.
-/

public section

namespace MeasureTheory

open Filter Measure Set Topology
open scoped ENNReal Pointwise

section RegularPoint

variable {G E : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] {μ : Measure G}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A point `x : G` is a **D'-regular point** of `f : G → E` with respect to a D'-sequence
`U : DPrimeSequence G μ` if the averages `⨍ y in x • U.sets k, f y ∂μ` converge as `k → ∞`. -/
def IsDPrimeRegularPoint (U : DPrimeSequence G μ) (f : G → E) (x : G) : Prop :=
  ∃ v : E, Tendsto (fun k : ℕ ↦ ⨍ y in x • U.sets k, f y ∂μ) atTop (𝓝 v)

namespace DPrimeSequence

/-- The **D'-smoothening** of `f : G → E` along `U : DPrimeSequence G μ`: the limit of the
averages `⨍ y in x • U.sets k, f y ∂μ` at every regular point `x`, and `0` elsewhere. -/
noncomputable def smoothening (U : DPrimeSequence G μ) (f : G → E) (x : G) : E := by
  classical
  exact if IsDPrimeRegularPoint U f x
    then limUnder atTop (fun k : ℕ ↦ ⨍ y in x • U.sets k, f y ∂μ)
    else 0

/-- Definitional unfolding of `MeasureTheory.DPrimeSequence.smoothening`. -/
theorem smoothening_def (U : DPrimeSequence G μ) (f : G → E) (x : G) :
    U.smoothening f x =
      @ite E (IsDPrimeRegularPoint U f x) (Classical.propDecidable _)
        (limUnder atTop (fun k : ℕ ↦ ⨍ y in x • U.sets k, f y ∂μ)) 0 := by
  rfl

/-- At a D'-regular point `x`, `U.smoothening f x` equals `limUnder atTop` of the translate
averages. -/
theorem smoothening_eq_limUnder {U : DPrimeSequence G μ} {f : G → E} {x : G}
    (h : IsDPrimeRegularPoint U f x) :
    U.smoothening f x = limUnder atTop (fun k : ℕ ↦ ⨍ y in x • U.sets k, f y ∂μ) := by
  classical
  simp only [smoothening, h, ite_true]

end DPrimeSequence

/-- Characterization of `MeasureTheory.IsDPrimeRegularPoint`. -/
theorem isDPrimeRegularPoint_iff (U : DPrimeSequence G μ) (f : G → E) (x : G) :
    IsDPrimeRegularPoint U f x ↔
      ∃ v : E, Tendsto (fun k : ℕ ↦ ⨍ y in x • U.sets k, f y ∂μ) atTop (𝓝 v) :=
  Iff.rfl

theorem _root_.Filter.Tendsto.isDPrimeRegularPoint {U : DPrimeSequence G μ} {f : G → E} {x : G}
    {v : E} (h : Tendsto (fun k : ℕ ↦ ⨍ y in x • U.sets k, f y ∂μ) atTop (𝓝 v)) :
    IsDPrimeRegularPoint U f x :=
  ⟨v, h⟩

theorem _root_.Filter.Tendsto.dPrimeSmoothening_eq {U : DPrimeSequence G μ} {f : G → E} {x : G}
    {v : E} (h : Tendsto (fun k : ℕ ↦ ⨍ y in x • U.sets k, f y ∂μ) atTop (𝓝 v)) :
    U.smoothening f x = v := by
  classical
  have hreg : IsDPrimeRegularPoint U f x := ⟨v, h⟩
  simp only [DPrimeSequence.smoothening, hreg, ite_true]
  exact h.limUnder_eq

theorem IsDPrimeRegularPoint.tendsto_setAverage {U : DPrimeSequence G μ} {f : G → E} {x : G}
    (h : IsDPrimeRegularPoint U f x) :
    Tendsto (fun k : ℕ ↦ ⨍ y in x • U.sets k, f y ∂μ) atTop (𝓝 (U.smoothening f x)) := by
  obtain ⟨v, hv⟩ := h
  rwa [hv.dPrimeSmoothening_eq]

@[simp]
theorem dPrimeSmoothening_of_not_isDPrimeRegularPoint {U : DPrimeSequence G μ} {f : G → E}
    {x : G} (h : ¬ IsDPrimeRegularPoint U f x) :
    U.smoothening f x = 0 := by
  classical
  simp only [DPrimeSequence.smoothening_def, h, ite_false]

/-- Points of regularity depend only on the almost-everywhere equivalence class of `f`, at every
point `x : G`. -/
theorem isDPrimeRegularPoint_congr (U : DPrimeSequence G μ) {f g : G → E} (h : f =ᵐ[μ] g)
    (x : G) : IsDPrimeRegularPoint U f x ↔ IsDPrimeRegularPoint U g x := by
  have havg : (fun k : ℕ ↦ ⨍ y in x • U.sets k, f y ∂μ) =
      fun k : ℕ ↦ ⨍ y in x • U.sets k, g y ∂μ :=
    funext fun k ↦ average_congr (ae_restrict_of_ae h)
  simp only [IsDPrimeRegularPoint, havg]

/-- The D'-smoothening depends only on the almost-everywhere equivalence class of `f`, everywhere
on `G` (including on `μ`-null sets). -/
theorem dPrimeSmoothening_congr (U : DPrimeSequence G μ) {f g : G → E} (h : f =ᵐ[μ] g) :
    U.smoothening f = U.smoothening g := by
  classical
  ext x
  have havg : (fun k : ℕ ↦ ⨍ y in x • U.sets k, f y ∂μ) =
      fun k : ℕ ↦ ⨍ y in x • U.sets k, g y ∂μ :=
    funext fun k ↦ average_congr (ae_restrict_of_ae h)
  have hiff : IsDPrimeRegularPoint U f x ↔ IsDPrimeRegularPoint U g x :=
    isDPrimeRegularPoint_congr U h x
  by_cases hx : IsDPrimeRegularPoint U f x
  · have hxg : IsDPrimeRegularPoint U g x := hiff.1 hx
    simp only [DPrimeSequence.smoothening, hx, hxg, ite_true, havg]
  · have hxg : ¬ IsDPrimeRegularPoint U g x := fun hg ↦ hx (hiff.2 hg)
    rw [dPrimeSmoothening_of_not_isDPrimeRegularPoint hx,
      dPrimeSmoothening_of_not_isDPrimeRegularPoint hxg]

/-- Local neighborhood congruence for regular points under continuous multiplication. -/
theorem isDPrimeRegularPoint_congr_nhds [ContinuousMul G] (U : DPrimeSequence G μ) {f g : G → E}
    {x : G} {V : Set G} (hV : V ∈ 𝓝 x) (h : f =ᵐ[μ.restrict V] g) :
    IsDPrimeRegularPoint U f x ↔ IsDPrimeRegularPoint U g x := by
  have hev : (fun k : ℕ ↦ ⨍ y in x • U.sets k, f y ∂μ) =ᶠ[atTop]
      fun k : ℕ ↦ ⨍ y in x • U.sets k, g y ∂μ := by
    filter_upwards [U.eventually_smul_subset_nhds hV] with k hk
    exact average_congr (ae_restrict_of_ae_restrict_of_subset hk h)
  exact exists_congr fun _ ↦ tendsto_congr' hev

/-- Local neighborhood congruence for `DPrimeSequence.smoothening` under continuous multiplication.
-/
theorem dPrimeSmoothening_congr_nhds [ContinuousMul G] (U : DPrimeSequence G μ) {f g : G → E}
    {x : G} {V : Set G} (hV : V ∈ 𝓝 x) (h : f =ᵐ[μ.restrict V] g) :
    U.smoothening f x = U.smoothening g x := by
  classical
  by_cases hx : IsDPrimeRegularPoint U f x
  · have hlim := hx.tendsto_setAverage.congr' (by
      filter_upwards [U.eventually_smul_subset_nhds hV] with k hk
      exact average_congr (ae_restrict_of_ae_restrict_of_subset hk h))
    exact hlim.dPrimeSmoothening_eq.symm
  · have hxg : ¬ IsDPrimeRegularPoint U g x :=
      mt (isDPrimeRegularPoint_congr_nhds U hV h).2 hx
    rw [dPrimeSmoothening_of_not_isDPrimeRegularPoint hx,
      dPrimeSmoothening_of_not_isDPrimeRegularPoint hxg]

private lemma measurableSet_smul_of_constSMul [MeasurableConstSMul G G]
    (U : DPrimeSequence G μ) (x : G) (k : ℕ) : MeasurableSet (x • U.sets k) := by
  have heq : x • U.sets k = (x⁻¹ • ·) ⁻¹' U.sets k := by
    ext y; simp only [Set.mem_smul_set_iff_inv_smul_mem, mem_preimage]
  exact heq ▸ measurable_const_smul x⁻¹ (U.measurableSet_sets k)

section Continuity

variable [ContinuousMul G] [μ.IsMulLeftInvariant] [MeasurableConstSMul G G]

omit [NormedSpace ℝ E] in
/-- At a point of continuity where `f` is locally integrable at `𝓝 x`, the set averages of
`‖f y - f x‖` along `x • U.sets k` converge to `0`. -/
theorem _root_.ContinuousAt.tendsto_setAverage_norm_sub_dPrimeSequence
    {f : G → E} {x : G} (hf : ContinuousAt f x) (U : DPrimeSequence G μ)
    (hf_int : IntegrableAtFilter f (𝓝 x) μ) :
    Tendsto (fun k : ℕ ↦ ⨍ y in x • U.sets k, ‖f y - f x‖ ∂μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨W, hW_nhds, hW_int⟩ := hf_int
  have hball : {y : G | ‖f y - f x‖ < ε / 2} ∈ 𝓝 x := by
    have hlt : Tendsto (fun y ↦ ‖f y - f x‖) (𝓝 x) (𝓝 0) := by
      have hsub : Tendsto (fun y ↦ f y - f x) (𝓝 x) (𝓝 0) := by
        have ht := hf.tendsto.sub (tendsto_const_nhds (x := f x))
        rwa [sub_self] at ht
      simpa only [norm_zero] using hsub.norm
    exact hlt.eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨k₀, hk₀⟩ := (U.eventually_smul_subset_nhds (inter_mem hW_nhds hball)).exists
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have hsub : x • U.sets k ⊆ W ∩ {y : G | ‖f y - f x‖ < ε / 2} := by
    intro y hy
    rcases hy with ⟨u, hu, rfl⟩
    exact hk₀ ⟨u, U.antitone_sets hk hu, rfl⟩
  have hmeas_pos : μ (x • U.sets k) ≠ 0 := by
    rw [U.measure_smul x k]
    exact U.measure_ne_zero k
  have hmeas_top : μ (x • U.sets k) ≠ ⊤ := by
    rw [U.measure_smul x k]
    exact U.measure_ne_top k
  have hreal_pos : 0 < μ.real (x • U.sets k) := ENNReal.toReal_pos hmeas_pos hmeas_top
  have hint_norm : IntegrableOn (fun y ↦ ‖f y - f x‖) (x • U.sets k) μ :=
    ((hW_int.mono_set (hsub.trans inter_subset_left)).sub (integrableOn_const hmeas_top)).norm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (average_nonneg fun _ ↦ norm_nonneg _), setAverage_eq,
    smul_eq_mul, inv_mul_lt_iff₀ hreal_pos]
  calc ∫ y in x • U.sets k, ‖f y - f x‖ ∂μ
      ≤ ∫ _ in x • U.sets k, (ε / 2) ∂μ := by
        refine setIntegral_mono_on_ae hint_norm (integrableOn_const hmeas_top)
          (measurableSet_smul_of_constSMul U x k) ?_
        filter_upwards with y hy
        exact (hsub hy).2.le
    _ = (ε / 2) * μ.real (x • U.sets k) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ < μ.real (x • U.sets k) * ε := by
        rw [mul_comm (μ.real (x • U.sets k)) ε]
        exact mul_lt_mul_of_pos_right (half_lt_self hε) hreal_pos

variable [CompleteSpace E]

/-- At a point of continuity where `f` is locally integrable at `𝓝 x`, the set averages along
`x • U.sets k` converge to `f x`. -/
theorem _root_.ContinuousAt.tendsto_setAverage_dPrimeSequence
    {f : G → E} {x : G} (hf : ContinuousAt f x) (U : DPrimeSequence G μ)
    (hf_int : IntegrableAtFilter f (𝓝 x) μ) :
    Tendsto (fun k : ℕ ↦ ⨍ y in x • U.sets k, f y ∂μ) atTop (𝓝 (f x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
    (hf.tendsto_setAverage_norm_sub_dPrimeSequence U hf_int)
  obtain ⟨W, hW_nhds, hW_int⟩ := hf_int
  filter_upwards [U.eventually_smul_subset_nhds hW_nhds] with k hk
  have hmeas_pos : μ (x • U.sets k) ≠ 0 := by
    rw [U.measure_smul x k]
    exact U.measure_ne_zero k
  have hmeas_top : μ (x • U.sets k) ≠ ⊤ := by
    rw [U.measure_smul x k]
    exact U.measure_ne_top k
  have hf_on : IntegrableOn f (x • U.sets k) μ := hW_int.mono_set hk
  have hc_on : IntegrableOn (fun _ ↦ f x) (x • U.sets k) μ := integrableOn_const hmeas_top
  nth_rw 1 [← setAverage_const hmeas_pos hmeas_top (f x)]
  rw [← setAverage_sub hf_on hc_on, setAverage_eq, setAverage_eq, norm_smul,
    smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 measureReal_nonneg)]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
    (inv_nonneg.2 measureReal_nonneg)

/-- A point of continuity where `f` is integrable near `x` is D'-regular. -/
theorem _root_.ContinuousAt.isDPrimeRegularPoint {f : G → E} {x : G} (hf : ContinuousAt f x)
    (U : DPrimeSequence G μ) (hf_int : IntegrableAtFilter f (𝓝 x) μ) :
    IsDPrimeRegularPoint U f x :=
  (hf.tendsto_setAverage_dPrimeSequence U hf_int).isDPrimeRegularPoint

/-- At a point of continuity where `f` is integrable near `x`, `U.smoothening f x = f x`. -/
theorem _root_.ContinuousAt.dPrimeSmoothening_eq {f : G → E} {x : G} (hf : ContinuousAt f x)
    (U : DPrimeSequence G μ) (hf_int : IntegrableAtFilter f (𝓝 x) μ) :
    U.smoothening f x = f x :=
  (hf.tendsto_setAverage_dPrimeSequence U hf_int).dPrimeSmoothening_eq

/-- Under a locally finite measure on a locally compact space with open sets measurable, a
continuous function is fixed everywhere by `DPrimeSequence.smoothening`. -/
theorem _root_.Continuous.dPrimeSmoothening_eq [LocallyCompactSpace G]
    [OpensMeasurableSpace G] [IsLocallyFiniteMeasure μ] {f : G → E} (hf : Continuous f)
    (U : DPrimeSequence G μ) (x : G) :
    U.smoothening f x = f x := by
  have hf_int : IntegrableAtFilter f (𝓝 x) μ := by
    obtain ⟨V, hV_nhds, hV_fin⟩ := μ.finiteAt_nhds x
    obtain ⟨K, hKc, hKmem⟩ := exists_compact_mem_nhds x
    obtain ⟨W, hWK, hWo, hxW⟩ := mem_nhds_iff.1 (inter_mem hV_nhds hKmem)
    refine ⟨W, hWo.mem_nhds hxW, ?_⟩
    exact hf.continuousOn.integrableOn_of_subset_isCompact hKc hWo.measurableSet
      (hWK.trans inter_subset_right)
      ((measure_mono (hWK.trans inter_subset_left)).trans_lt hV_fin).ne
  exact hf.continuousAt.dPrimeSmoothening_eq U hf_int

end Continuity

section Linearity

/-- Sums of D'-regular points are D'-regular when both functions are eventually integrable on the
translates `x • U.sets k`. -/
theorem IsDPrimeRegularPoint.add {U : DPrimeSequence G μ} {f g : G → E} {x : G}
    (hf : IsDPrimeRegularPoint U f x) (hg : IsDPrimeRegularPoint U g x)
    (hf_int : ∀ᶠ k in atTop, IntegrableOn f (x • U.sets k) μ)
    (hg_int : ∀ᶠ k in atTop, IntegrableOn g (x • U.sets k) μ) :
    IsDPrimeRegularPoint U (f + g) x := by
  refine ⟨U.smoothening f x + U.smoothening g x,
    (hf.tendsto_setAverage.add hg.tendsto_setAverage).congr' ?_⟩
  filter_upwards [hf_int, hg_int] with k hfk hgk
  exact (setAverage_add hfk hgk).symm

/-- Additivity of `DPrimeSequence.smoothening` at D'-regular points where both summands are
eventually integrable on `x • U.sets k`. -/
theorem dPrimeSmoothening_add_of_regular {U : DPrimeSequence G μ} {f g : G → E} {x : G}
    (hf : IsDPrimeRegularPoint U f x) (hg : IsDPrimeRegularPoint U g x)
    (hf_int : ∀ᶠ k in atTop, IntegrableOn f (x • U.sets k) μ)
    (hg_int : ∀ᶠ k in atTop, IntegrableOn g (x • U.sets k) μ) :
    U.smoothening (f + g) x = U.smoothening f x + U.smoothening g x := by
  refine Tendsto.dPrimeSmoothening_eq ((hf.tendsto_setAverage.add hg.tendsto_setAverage).congr' ?_)
  filter_upwards [hf_int, hg_int] with k hfk hgk
  exact (setAverage_add hfk hgk).symm

/-- Differences of D'-regular points are D'-regular when both functions are eventually integrable
on the translates `x • U.sets k`. -/
theorem IsDPrimeRegularPoint.sub {U : DPrimeSequence G μ} {f g : G → E} {x : G}
    (hf : IsDPrimeRegularPoint U f x) (hg : IsDPrimeRegularPoint U g x)
    (hf_int : ∀ᶠ k in atTop, IntegrableOn f (x • U.sets k) μ)
    (hg_int : ∀ᶠ k in atTop, IntegrableOn g (x • U.sets k) μ) :
    IsDPrimeRegularPoint U (f - g) x := by
  refine ⟨U.smoothening f x - U.smoothening g x,
    (hf.tendsto_setAverage.sub hg.tendsto_setAverage).congr' ?_⟩
  filter_upwards [hf_int, hg_int] with k hfk hgk
  exact (setAverage_sub hfk hgk).symm

/-- Subtractivity of `DPrimeSequence.smoothening` at D'-regular points where both functions are
eventually integrable on `x • U.sets k`. -/
theorem dPrimeSmoothening_sub_of_regular {U : DPrimeSequence G μ} {f g : G → E} {x : G}
    (hf : IsDPrimeRegularPoint U f x) (hg : IsDPrimeRegularPoint U g x)
    (hf_int : ∀ᶠ k in atTop, IntegrableOn f (x • U.sets k) μ)
    (hg_int : ∀ᶠ k in atTop, IntegrableOn g (x • U.sets k) μ) :
    U.smoothening (f - g) x = U.smoothening f x - U.smoothening g x := by
  refine Tendsto.dPrimeSmoothening_eq ((hf.tendsto_setAverage.sub hg.tendsto_setAverage).congr' ?_)
  filter_upwards [hf_int, hg_int] with k hfk hgk
  exact (setAverage_sub hfk hgk).symm

/-- Constant scalar multiples preserve D'-regular points. -/
theorem IsDPrimeRegularPoint.const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] {U : DPrimeSequence G μ} {f : G → E} {x : G}
    (hf : IsDPrimeRegularPoint U f x) (c : 𝕜) :
    IsDPrimeRegularPoint U (c • f) x := by
  obtain ⟨v, hv⟩ := hf
  refine ⟨c • v, ?_⟩
  simpa only [average_eq, Pi.smul_apply, integral_smul, smul_comm (_ : ℝ) c] using hv.const_smul c

/-- Unconditional homogeneity of `DPrimeSequence.smoothening` under constant scalar multiplication.
-/
theorem dPrimeSmoothening_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (U : DPrimeSequence G μ) (c : 𝕜) (f : G → E) (x : G) :
    U.smoothening (c • f) x = c • U.smoothening f x := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_smul]
    exact ((tendsto_const_nhds (x := (0 : E))).congr fun k ↦ by
      simp [average_eq]).dPrimeSmoothening_eq
  by_cases hx : IsDPrimeRegularPoint U f x
  · refine Tendsto.dPrimeSmoothening_eq ?_
    simpa only [average_eq, Pi.smul_apply, integral_smul, smul_comm (_ : ℝ) c] using
      hx.tendsto_setAverage.const_smul c
  · have hcx : ¬ IsDPrimeRegularPoint U (c • f) x := fun h ↦ by
      have hinv := h.const_smul c⁻¹
      rw [inv_smul_smul₀ hc] at hinv
      exact hx hinv
    rw [dPrimeSmoothening_of_not_isDPrimeRegularPoint hx,
      dPrimeSmoothening_of_not_isDPrimeRegularPoint hcx, smul_zero]

end Linearity

section ContinuousMultiplier

variable [ContinuousMul G] [μ.IsMulLeftInvariant] [MeasurableConstSMul G G]

/-- **Continuous multiplier commutation lemma**: if `ρ : G → 𝕜` is continuous at `x` and
strongly measurable at `𝓝 x`, `f` is integrable near `x`, and the D-sequence maximal function
of `f` is finite at `x`, then the averages of `ρ • f` along `x • U.sets k` are asymptotically
equal to `ρ x` times the averages of `f`. -/
theorem tendsto_setAverage_smul_sub_smul_setAverage {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    (U : DPrimeSequence G μ) {ρ : G → 𝕜} {f : G → E} {x : G}
    (hρ : ContinuousAt ρ x) (hρ_meas : StronglyMeasurableAtFilter ρ (𝓝 x) μ)
    (hf_int : IntegrableAtFilter f (𝓝 x) μ)
    (hM : dSequenceMaximalFunction U.toDSequence f x < ⊤) :
    Tendsto (fun k : ℕ ↦
        (⨍ y in x • U.sets k, ρ y • f y ∂μ) - ρ x • (⨍ y in x • U.sets k, f y ∂μ))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨W, hW_nhds, hW_int⟩ := hf_int
  obtain ⟨V, hV_nhds, hV_meas⟩ := hρ_meas
  let M : ℝ := (dSequenceMaximalFunction U.toDSequence f x).toReal + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  let δ : ℝ := ε / (2 * M)
  have hδ : 0 < δ := div_pos hε (mul_pos two_pos hM_pos)
  have hball : {y : G | ‖ρ y - ρ x‖ < δ} ∈ 𝓝 x := by
    have hlt : Tendsto (fun y ↦ ‖ρ y - ρ x‖) (𝓝 x) (𝓝 0) := by
      have hsub : Tendsto (fun y ↦ ρ y - ρ x) (𝓝 x) (𝓝 0) := by
        have ht := hρ.tendsto.sub (tendsto_const_nhds (x := ρ x))
        rwa [sub_self] at ht
      simpa only [norm_zero] using hsub.norm
    exact hlt.eventually (gt_mem_nhds hδ)
  obtain ⟨k₀, hk₀⟩ :=
    (U.eventually_smul_subset_nhds (inter_mem hW_nhds (inter_mem hV_nhds hball))).exists
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have hsub : x • U.sets k ⊆ W ∩ (V ∩ {y : G | ‖ρ y - ρ x‖ < δ}) := by
    intro y hy
    rcases hy with ⟨u, hu, rfl⟩
    exact hk₀ ⟨u, U.antitone_sets hk hu, rfl⟩
  have hsub_W : x • U.sets k ⊆ W := hsub.trans inter_subset_left
  have hsub_V : x • U.sets k ⊆ V := hsub.trans (inter_subset_right.trans inter_subset_left)
  have hsub_ball : x • U.sets k ⊆ {y : G | ‖ρ y - ρ x‖ < δ} :=
    hsub.trans (inter_subset_right.trans inter_subset_right)
  have hmk : MeasurableSet (x • U.sets k) := measurableSet_smul_of_constSMul U x k
  have hmeas_pos : μ (x • U.sets k) ≠ 0 := by
    rw [U.measure_smul x k]; exact U.measure_ne_zero k
  have hmeas_top : μ (x • U.sets k) ≠ ⊤ := by
    rw [U.measure_smul x k]; exact U.measure_ne_top k
  have hreal_pos : 0 < μ.real (x • U.sets k) := ENNReal.toReal_pos hmeas_pos hmeas_top
  have hfk : IntegrableOn f (x • U.sets k) μ := hW_int.mono_set hsub_W
  have hρ_on : IntegrableOn (fun y ↦ ρ y • f y) (x • U.sets k) μ := by
    have hρ_bdd : ∀ᵐ y ∂μ.restrict (x • U.sets k), ‖ρ y‖ ≤ ‖ρ x‖ + δ := by
      filter_upwards [ae_restrict_mem hmk] with y hy
      have htri : ‖ρ y‖ ≤ ‖ρ y - ρ x‖ + ‖ρ x‖ := by
        simpa only [sub_add_cancel] using norm_add_le (ρ y - ρ x) (ρ x)
      have hy_lt : ‖ρ y - ρ x‖ < δ := hsub_ball hy
      linarith
    exact hfk.bdd_smul (‖ρ x‖ + δ) (hV_meas.mono_measure (Measure.restrict_mono hsub_V le_rfl))
      hρ_bdd
  have hρc_on : IntegrableOn (fun y ↦ ρ x • f y) (x • U.sets k) μ := hfk.smul (ρ x)
  have hdiff_eq : (⨍ y in x • U.sets k, ρ y • f y ∂μ) - ρ x • (⨍ y in x • U.sets k, f y ∂μ) =
      ⨍ y in x • U.sets k, (ρ y - ρ x) • f y ∂μ := by
    have hconst : ρ x • (⨍ y in x • U.sets k, f y ∂μ) = ⨍ y in x • U.sets k, ρ x • f y ∂μ := by
      rw [setAverage_eq, setAverage_eq, integral_smul, smul_comm (μ.real (x • U.sets k))⁻¹ (ρ x)]
    rw [hconst, ← setAverage_sub hρ_on hρc_on]
    congr 1
    ext y
    simp [sub_smul]
  rw [dist_zero_right, hdiff_eq, setAverage_eq, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 measureReal_nonneg)]
  have hle_norm : ‖∫ y in x • U.sets k, (ρ y - ρ x) • f y ∂μ‖ ≤
      δ * ∫ y in x • U.sets k, ‖f y‖ ∂μ := by
    calc ‖∫ y in x • U.sets k, (ρ y - ρ x) • f y ∂μ‖
        ≤ ∫ y in x • U.sets k, ‖(ρ y - ρ x) • f y‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in x • U.sets k, δ * ‖f y‖ ∂μ := by
          refine setIntegral_mono_on
            ((hρ_on.sub hρc_on).norm.congr (.of_forall fun y ↦ by simp [sub_smul]))
            (hfk.norm.const_mul δ) hmk fun y hy ↦ ?_
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (hsub_ball hy).le (norm_nonneg (f y))
      _ = δ * ∫ y in x • U.sets k, ‖f y‖ ∂μ := integral_const_mul δ _
  have hle_max : (μ.real (x • U.sets k))⁻¹ * ∫ y in x • U.sets k, ‖f y‖ ∂μ ≤ M := by
    have hla : ⨍⁻ y in x • U.sets k, ‖f y‖ₑ ∂μ ≤ dSequenceMaximalFunction U.toDSequence f x :=
      setLAverage_le_dSequenceMaximalFunction U.toDSequence f x k
    have hl_eq : ⨍⁻ y in x • U.sets k, ‖f y‖ₑ ∂μ =
        ENNReal.ofReal ((μ.real (x • U.sets k))⁻¹ * ∫ y in x • U.sets k, ‖f y‖ ∂μ) := by
      rw [setLAverage_eq, ENNReal.div_eq_inv_mul, ← ofReal_integral_norm_eq_lintegral_eNorm hfk,
        ENNReal.ofReal_mul (inv_nonneg.2 hreal_pos.le), ENNReal.ofReal_inv_of_pos hreal_pos,
        measureReal_def, ENNReal.ofReal_toReal hmeas_top]
    rw [hl_eq] at hla
    have htoReal : (μ.real (x • U.sets k))⁻¹ * ∫ y in x • U.sets k, ‖f y‖ ∂μ ≤
        (dSequenceMaximalFunction U.toDSequence f x).toReal := by
      have hle_toReal := ENNReal.toReal_mono hM.ne hla
      rwa [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 hreal_pos.le)
        (integral_nonneg fun _ ↦ norm_nonneg _))] at hle_toReal
    linarith [htoReal]
  calc (μ.real (x • U.sets k))⁻¹ * ‖∫ y in x • U.sets k, (ρ y - ρ x) • f y ∂μ‖
      ≤ (μ.real (x • U.sets k))⁻¹ * (δ * ∫ y in x • U.sets k, ‖f y‖ ∂μ) := by gcongr
    _ = δ * ((μ.real (x • U.sets k))⁻¹ * ∫ y in x • U.sets k, ‖f y‖ ∂μ) := by ring
    _ ≤ δ * M := by gcongr
    _ = ε / 2 := by dsimp [δ]; field_simp [hM_pos.ne']
    _ < ε := half_lt_self hε

/-- Continuous scalar multiplication preserves D'-regularity at points where `f` is locally
integrable and has finite D-sequence maximal function. -/
theorem IsDPrimeRegularPoint.smul_of_continuousAt {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    {U : DPrimeSequence G μ} {ρ : G → 𝕜} {f : G → E} {x : G}
    (hf : IsDPrimeRegularPoint U f x) (hρ : ContinuousAt ρ x)
    (hρ_meas : StronglyMeasurableAtFilter ρ (𝓝 x) μ) (hf_int : IntegrableAtFilter f (𝓝 x) μ)
    (hM : dSequenceMaximalFunction U.toDSequence f x < ⊤) :
    IsDPrimeRegularPoint U (ρ • f) x := by
  refine ⟨ρ x • U.smoothening f x, ?_⟩
  have hdiff := tendsto_setAverage_smul_sub_smul_setAverage U hρ hρ_meas hf_int hM
  have hlim : Tendsto (fun k : ℕ ↦ ρ x • (⨍ y in x • U.sets k, f y ∂μ)) atTop
      (𝓝 (ρ x • U.smoothening f x)) :=
    (tendsto_const_nhds.smul hf.tendsto_setAverage)
  have hsum := hdiff.add hlim
  simp only [zero_add, sub_add_cancel] at hsum
  exact hsum

/-- Continuous scalar multiplication formula for `DPrimeSequence.smoothening` at regular points
with finite maximal function. -/
theorem dPrimeSmoothening_smul_of_continuousAt {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    {U : DPrimeSequence G μ} {ρ : G → 𝕜} {f : G → E} {x : G}
    (hf : IsDPrimeRegularPoint U f x) (hρ : ContinuousAt ρ x)
    (hρ_meas : StronglyMeasurableAtFilter ρ (𝓝 x) μ) (hf_int : IntegrableAtFilter f (𝓝 x) μ)
    (hM : dSequenceMaximalFunction U.toDSequence f x < ⊤) :
    U.smoothening (ρ • f) x = ρ x • U.smoothening f x := by
  refine Tendsto.dPrimeSmoothening_eq ?_
  have hdiff := tendsto_setAverage_smul_sub_smul_setAverage U hρ hρ_meas hf_int hM
  have hlim : Tendsto (fun k : ℕ ↦ ρ x • (⨍ y in x • U.sets k, f y ∂μ)) atTop
      (𝓝 (ρ x • U.smoothening f x)) :=
    (tendsto_const_nhds.smul hf.tendsto_setAverage)
  have hsum := hdiff.add hlim
  simp only [zero_add, sub_add_cancel] at hsum
  exact hsum

/-- Equivalence of D'-regularity under multiplication by a nonvanishing continuous scalar function
at points where both `f` and `ρ • f` are integrable near `x` and have finite maximal functions. -/
theorem isDPrimeRegularPoint_smul_iff_of_continuousAt {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    (U : DPrimeSequence G μ) {ρ : G → 𝕜} {f : G → E} {x : G}
    (hρ : ContinuousAt ρ x) (hρ0 : ρ x ≠ 0)
    (hρ_meas : StronglyMeasurableAtFilter ρ (𝓝 x) μ)
    (hρinv_meas : StronglyMeasurableAtFilter (fun y ↦ (ρ y)⁻¹) (𝓝 x) μ)
    (hf_int : IntegrableAtFilter f (𝓝 x) μ)
    (hρf_int : IntegrableAtFilter (ρ • f) (𝓝 x) μ)
    (hM : dSequenceMaximalFunction U.toDSequence f x < ⊤)
    (hM_smul : dSequenceMaximalFunction U.toDSequence (ρ • f) x < ⊤) :
    IsDPrimeRegularPoint U (ρ • f) x ↔ IsDPrimeRegularPoint U f x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul_of_continuousAt hρ hρ_meas hf_int hM⟩
  have hinv_cont : ContinuousAt (fun y ↦ (ρ y)⁻¹) x := hρ.inv₀ hρ0
  have hreg := h.smul_of_continuousAt hinv_cont hρinv_meas hρf_int hM_smul
  have hne : {y : G | ρ y ≠ 0} ∈ 𝓝 x := hρ.eventually_ne hρ0
  have hev : (fun k : ℕ ↦ ⨍ y in x • U.sets k, (fun z ↦ (ρ z)⁻¹ • (ρ z • f z)) y ∂μ) =ᶠ[atTop]
      fun k : ℕ ↦ ⨍ y in x • U.sets k, f y ∂μ := by
    filter_upwards [U.eventually_smul_subset_nhds hne] with k hk
    exact setAverage_congr_fun (measurableSet_smul_of_constSMul U x k)
      (.of_forall fun y hy ↦ inv_smul_smul₀ (hk hy) (f y))
  exact (exists_congr fun _ ↦ tendsto_congr' hev).1 hreg

end ContinuousMultiplier

end RegularPoint

section Measurability

variable {G E : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [MeasurableMul₂ G] {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]

omit [SFinite μ] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  [CompleteSpace E] in
private lemma setAverage_smul_eq_integral_prod (U : DPrimeSequence G μ) (f₀ : G → E)
    (x : G) (k : ℕ) :
    ⨍ y in x • U.sets k, f₀ y ∂μ =
      (μ.real (U.sets k))⁻¹ •
        ∫ y, ((univ : Set G) ×ˢ U.sets k).indicator (fun p : G × G ↦ f₀ (p.1 * p.2)) (x, y) ∂μ := by
  rw [setAverage_eq, show μ.real (x • U.sets k) = μ.real (U.sets k) by
    simp only [measureReal_def, U.measure_smul x k]]
  congr 1
  rw [← integral_indicator (U.measurableSet_smul x k), ← integral_mul_left_eq_self _ x]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  by_cases hy : y ∈ U.sets k
  · have hxy : x * y ∈ x • U.sets k := ⟨y, hy, rfl⟩
    rw [Set.indicator_of_mem hxy, Set.indicator_of_mem (mk_mem_prod trivial hy)]
  · have hxy : x * y ∉ x • U.sets k := by
      rintro ⟨z, hz, hxz⟩
      exact hy (mul_left_cancel hxz ▸ hz)
    rw [Set.indicator_of_notMem hxy, Set.indicator_of_notMem (by simp [hy])]

omit [CompleteSpace E] in
private lemma measurable_setAverage_smul_of_measurable (U : DPrimeSequence G μ) {f₀ : G → E}
    (hf₀ : Measurable f₀) (k : ℕ) :
    Measurable fun x : G ↦ ⨍ y in x • U.sets k, f₀ y ∂μ := by
  have hcomp : Measurable fun p : G × G ↦
      ((univ : Set G) ×ˢ U.sets k).indicator (fun q : G × G ↦ f₀ (q.1 * q.2)) p :=
    (hf₀.comp measurable_mul).indicator (MeasurableSet.univ.prod (U.measurableSet_sets k))
  have hsm : StronglyMeasurable fun x : G ↦
      ∫ y, ((univ : Set G) ×ˢ U.sets k).indicator (fun q : G × G ↦ f₀ (q.1 * q.2)) (x, y) ∂μ :=
    hcomp.stronglyMeasurable.integral_prod_right'
  have hmeas_int : Measurable fun x : G ↦
      ∫ y, ((univ : Set G) ×ˢ U.sets k).indicator (fun q : G × G ↦ f₀ (q.1 * q.2)) (x, y) ∂μ :=
    hsm.measurable
  have hfun : (fun x : G ↦ ⨍ y in x • U.sets k, f₀ y ∂μ) = fun x : G ↦
      (μ.real (U.sets k))⁻¹ •
        ∫ y, ((univ : Set G) ×ˢ U.sets k).indicator (fun q : G × G ↦ f₀ (q.1 * q.2)) (x, y) ∂μ :=
    funext fun x ↦ setAverage_smul_eq_integral_prod U f₀ x k
  rw [hfun]
  exact hmeas_int.const_smul (μ.real (U.sets k))⁻¹

/-- For a Borel measurable function `f₀ : G → E`, the set of D'-regular points of `f₀` is Borel
measurable. -/
theorem measurableSet_isDPrimeRegularPoint_of_measurable (U : DPrimeSequence G μ) {f₀ : G → E}
    (hf₀ : Measurable f₀) :
    MeasurableSet {x : G | IsDPrimeRegularPoint U f₀ x} :=
  measurableSet_exists_tendsto fun k ↦ measurable_setAverage_smul_of_measurable U hf₀ k

/-- For any `AEStronglyMeasurable` function `f : G → E`, the set of D'-regular points of `f` is
Borel measurable. -/
theorem measurableSet_isDPrimeRegularPoint (U : DPrimeSequence G μ) {f : G → E}
    (hf : AEStronglyMeasurable f μ) :
    MeasurableSet {x : G | IsDPrimeRegularPoint U f x} := by
  have heq : {x : G | IsDPrimeRegularPoint U f x} =
      {x : G | IsDPrimeRegularPoint U (hf.mk f) x} :=
    Set.ext fun x ↦ isDPrimeRegularPoint_congr U hf.ae_eq_mk x
  exact heq ▸ measurableSet_isDPrimeRegularPoint_of_measurable U hf.stronglyMeasurable_mk.measurable

/-- For any `AEStronglyMeasurable` function `f : G → E`, the D'-smoothening `U.smoothening f`
is genuinely Borel measurable. -/
@[fun_prop]
theorem measurable_dPrimeSmoothening (U : DPrimeSequence G μ) {f : G → E}
    (hf : AEStronglyMeasurable f μ) :
    Measurable (U.smoothening f) := by
  classical
  let f₀ := hf.mk f
  have hf₀ : Measurable f₀ := hf.stronglyMeasurable_mk.measurable
  rw [dPrimeSmoothening_congr U hf.ae_eq_mk]
  have hsm : ∀ k : ℕ, StronglyMeasurable fun x ↦ ⨍ y in x • U.sets k, f₀ y ∂μ :=
    fun k ↦ (measurable_setAverage_smul_of_measurable U hf₀ k).stronglyMeasurable
  exact Measurable.ite (measurableSet_isDPrimeRegularPoint_of_measurable U hf₀)
    (StronglyMeasurable.limUnder hsm).measurable measurable_const

/-- For any `AEStronglyMeasurable` kernel `K : G × G → E` with respect to `μ.prod μ`, the
diagonal restriction `x ↦ U.prodSelf.smoothening K (x, x)` is Borel measurable on `G`. -/
@[fun_prop]
theorem measurable_diag_dPrimeSmoothening (U : DPrimeSequence G μ) {K : G × G → E}
    (hK : AEStronglyMeasurable K (μ.prod μ)) :
    Measurable fun x : G ↦ U.prodSelf.smoothening K (x, x) := by
  have hm2 : MeasurableMul₂ (G × G) :=
    ⟨((measurable_fst.comp measurable_fst).mul (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).mul (measurable_snd.comp measurable_snd))⟩
  exact (measurable_dPrimeSmoothening U.prodSelf hK).comp (measurable_id.prodMk measurable_id)

end Measurability

section LebesgueDifferentiation

variable {G E : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [IsLocallyFiniteMeasure μ] [μ.IsMulLeftInvariant]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma ae_tendsto_setAverage_norm_sub_of_integrable (U : DPrimeSequence G μ)
    {f : G → E} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun k : ℕ ↦ ⨍ y in x • U.sets k, ‖f y - f x‖ ∂μ) atTop (𝓝 0) := by
  have h_le_zero : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
      μ {x : G | ENNReal.ofReal ε <
        limsup (fun k : ℕ ↦ ENNReal.ofReal (⨍ y in x • U.sets k, ‖f y - f x‖ ∂μ)) atTop} ≤
        ENNReal.ofReal δ := by
    intro ε hε δ hδ
    let η : ℝ := ε * δ / (8 * (U.doublingConst + 1))
    have hη_pos : 0 < η := by
      have hden : 0 < 8 * (U.doublingConst + 1) := by linarith [U.doublingConst_pos]
      exact div_pos (mul_pos hε hδ) hden
    obtain ⟨g, -, hg_err, hgc, hg_memLp⟩ :=
      (memLp_one_iff_integrable.2 hf).exists_hasCompactSupport_eLpNorm_sub_le_of_locallyCompactSpace
        ENNReal.one_ne_top (ENNReal.ofReal_pos.2 hη_pos).ne'
    have hg_int : Integrable g μ := memLp_one_iff_integrable.1 hg_memLp
    have hdiff_int : Integrable (f - g) μ := hf.sub hg_int
    have hlint_diff : ∫⁻ y, ‖f y - g y‖ₑ ∂μ ≤ ENNReal.ofReal η := by
      simpa only [Pi.sub_apply, eLpNorm_one_eq_lintegral_eNorm hdiff_int.aestronglyMeasurable]
        using hg_err
    have hg_tendsto : ∀ x : G,
        Tendsto (fun k : ℕ ↦ ⨍ y in x • U.sets k, ‖g y - g x‖ ∂μ) atTop (𝓝 0) :=
      fun x ↦ hgc.continuousAt.tendsto_setAverage_norm_sub_dPrimeSequence U
        (hgc.locallyIntegrable x)
    let S₁ : Set G :=
      {x : G | ENNReal.ofReal (ε / 4) < dSequenceMaximalFunction U.toDSequence (f - g) x}
    let S₂ : Set G := {x : G | ENNReal.ofReal (ε / 4) ≤ ‖f x - g x‖ₑ}
    have hsub :
        {x : G | ENNReal.ofReal ε <
          limsup (fun k : ℕ ↦ ENNReal.ofReal (⨍ y in x • U.sets k, ‖f y - f x‖ ∂μ)) atTop} ⊆
          S₁ ∪ S₂ := by
      intro x hx
      rw [Set.mem_ofPred_eq] at hx
      by_contra hnot
      rw [mem_union, not_or] at hnot
      have hMx : dSequenceMaximalFunction U.toDSequence (f - g) x ≤ ENNReal.ofReal (ε / 4) := by
        simpa [S₁, Set.mem_ofPred_eq, not_lt] using hnot.1
      have hfx_lt : ‖f x - g x‖ₑ < ENNReal.ofReal (ε / 4) := by
        simpa [S₂, Set.mem_ofPred_eq, not_le] using hnot.2
      have h_ev : ∀ᶠ k in atTop, ⨍ y in x • U.sets k, ‖g y - g x‖ ∂μ < ε / 4 :=
        (hg_tendsto x).eventually (gt_mem_nhds (by linarith))
      have h_le : ∀ᶠ k in atTop,
          ENNReal.ofReal (⨍ y in x • U.sets k, ‖f y - f x‖ ∂μ) ≤
            ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) := by
        filter_upwards [h_ev] with k hk
        have hmeas_pos : μ (x • U.sets k) ≠ 0 := by
          rw [U.measure_smul x k]; exact U.measure_ne_zero k
        have hmeas_top : μ (x • U.sets k) ≠ ⊤ := by
          rw [U.measure_smul x k]; exact U.measure_ne_top k
        have hreal_pos : 0 < μ.real (x • U.sets k) := ENNReal.toReal_pos hmeas_pos hmeas_top
        have hfg_int_on : IntegrableOn (fun y ↦ f y - g y) (x • U.sets k) μ :=
          hdiff_int.integrableOn
        have hfg_on : IntegrableOn (fun y ↦ ‖f y - g y‖) (x • U.sets k) μ := hfg_int_on.norm
        have hfx_on : IntegrableOn (fun y ↦ ‖f y - f x‖) (x • U.sets k) μ :=
          (hf.integrableOn.sub (integrableOn_const hmeas_top)).norm
        have hgx_on : IntegrableOn (fun y ↦ ‖g y - g x‖) (x • U.sets k) μ :=
          (hg_int.integrableOn.sub (integrableOn_const hmeas_top)).norm
        have hconst_on : IntegrableOn (fun _ ↦ ‖g x - f x‖) (x • U.sets k) μ :=
          integrableOn_const hmeas_top
        have htri_int : ∫ y in x • U.sets k, ‖f y - f x‖ ∂μ ≤
            (∫ y in x • U.sets k, ‖f y - g y‖ ∂μ) + (∫ y in x • U.sets k, ‖g y - g x‖ ∂μ) +
              μ.real (x • U.sets k) * ‖g x - f x‖ := by
          calc ∫ y in x • U.sets k, ‖f y - f x‖ ∂μ
              ≤ ∫ y in x • U.sets k, (‖f y - g y‖ + ‖g y - g x‖ + ‖g x - f x‖) ∂μ := by
                refine setIntegral_mono_on hfx_on ((hfg_on.add hgx_on).add hconst_on)
                  (U.measurableSet_smul x k) fun y _ ↦ ?_
                linarith [norm_sub_le_norm_sub_add_norm_sub (f y) (g y) (f x),
                  norm_sub_le_norm_sub_add_norm_sub (g y) (g x) (f x)]
            _ = (∫ y in x • U.sets k, ‖f y - g y‖ ∂μ) + (∫ y in x • U.sets k, ‖g y - g x‖ ∂μ) +
                  μ.real (x • U.sets k) * ‖g x - f x‖ := by
                have hadd1 := integral_add (μ := μ.restrict (x • U.sets k))
                  (hfg_on.add hgx_on) hconst_on
                have hadd2 := integral_add (μ := μ.restrict (x • U.sets k)) hfg_on hgx_on
                have hc : ∫ _ in x • U.sets k, ‖g x - f x‖ ∂μ =
                    μ.real (x • U.sets k) * ‖g x - f x‖ := by rw [setIntegral_const, smul_eq_mul]
                rw [← hc]
                simpa only [Pi.add_apply] using hadd1.trans (congrArg (· + _) hadd2)
        have havg_le : ⨍ y in x • U.sets k, ‖f y - f x‖ ∂μ ≤
            (⨍ y in x • U.sets k, ‖f y - g y‖ ∂μ) + (⨍ y in x • U.sets k, ‖g y - g x‖ ∂μ) +
              ‖g x - f x‖ := by
          rw [setAverage_eq, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, smul_eq_mul]
          calc (μ.real (x • U.sets k))⁻¹ * ∫ y in x • U.sets k, ‖f y - f x‖ ∂μ
              ≤ (μ.real (x • U.sets k))⁻¹ *
                  ((∫ y in x • U.sets k, ‖f y - g y‖ ∂μ) + (∫ y in x • U.sets k, ‖g y - g x‖ ∂μ) +
                    μ.real (x • U.sets k) * ‖g x - f x‖) :=
                mul_le_mul_of_nonneg_left htri_int (inv_nonneg.2 hreal_pos.le)
            _ = (μ.real (x • U.sets k))⁻¹ * ∫ y in x • U.sets k, ‖f y - g y‖ ∂μ +
                  (μ.real (x • U.sets k))⁻¹ * ∫ y in x • U.sets k, ‖g y - g x‖ ∂μ +
                  ‖g x - f x‖ := by field_simp [hreal_pos.ne']
        have h1_enn : ENNReal.ofReal (⨍ y in x • U.sets k, ‖f y - g y‖ ∂μ) ≤
            ENNReal.ofReal (ε / 4) := by
          have h_eq : ENNReal.ofReal (⨍ y in x • U.sets k, ‖f y - g y‖ ∂μ) =
              ⨍⁻ y in x • U.sets k, ‖f y - g y‖ₑ ∂μ := by
            rw [setAverage_eq, setLAverage_eq, ENNReal.div_eq_inv_mul, smul_eq_mul,
              ← ofReal_integral_norm_eq_lintegral_eNorm hfg_int_on,
              ENNReal.ofReal_mul (inv_nonneg.2 hreal_pos.le),
              ENNReal.ofReal_inv_of_pos hreal_pos, measureReal_def, ENNReal.ofReal_toReal hmeas_top]
          exact h_eq ▸ (setLAverage_le_dSequenceMaximalFunction U.toDSequence (f - g) x k).trans hMx
        have h3_enn : ENNReal.ofReal ‖g x - f x‖ ≤ ENNReal.ofReal (ε / 4) := by
          simpa only [← ofReal_norm, norm_sub_rev] using hfx_lt.le
        have h12 : ENNReal.ofReal ((⨍ y in x • U.sets k, ‖f y - g y‖ ∂μ) +
              (⨍ y in x • U.sets k, ‖g y - g x‖ ∂μ)) ≤
            ENNReal.ofReal (⨍ y in x • U.sets k, ‖f y - g y‖ ∂μ) +
              ENNReal.ofReal (⨍ y in x • U.sets k, ‖g y - g x‖ ∂μ) := ENNReal.ofReal_add_le
        have h123 : ENNReal.ofReal ((⨍ y in x • U.sets k, ‖f y - g y‖ ∂μ) +
              (⨍ y in x • U.sets k, ‖g y - g x‖ ∂μ) + ‖g x - f x‖) ≤
            ENNReal.ofReal (⨍ y in x • U.sets k, ‖f y - g y‖ ∂μ) +
              ENNReal.ofReal (⨍ y in x • U.sets k, ‖g y - g x‖ ∂μ) + ENNReal.ofReal ‖g x - f x‖ :=
          ENNReal.ofReal_add_le.trans (add_le_add_left h12 _)
        exact (ENNReal.ofReal_le_ofReal havg_le).trans <| h123.trans <|
          add_le_add (add_le_add h1_enn (ENNReal.ofReal_le_ofReal hk.le)) h3_enn
      have hlimsup_le :
          limsup (fun k : ℕ ↦ ENNReal.ofReal (⨍ y in x • U.sets k, ‖f y - f x‖ ∂μ)) atTop ≤
            ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) :=
        limsup_le_of_le (by isBoundedDefault) h_le
      have hsum_lt : ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) <
          ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith),
          ← ENNReal.ofReal_add (by linarith) (by linarith)]
        exact (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)
      exact (hx.trans_le hlimsup_le).not_ge hsum_lt.le
    have hS₁ : μ S₁ ≤ ENNReal.ofReal (δ / 2) := by
      have hweak := mul_measure_lt_dSequenceMaximalFunction_le U.toDSequence (f - g)
        (ENNReal.ofReal (ε / 4))
      have hdiv : μ S₁ ≤ (ENNReal.ofReal U.doublingConst * ∫⁻ y, ‖f y - g y‖ₑ ∂μ) /
          ENNReal.ofReal (ε / 4) :=
        (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 (by linarith)).ne')
          (Or.inl ENNReal.ofReal_ne_top)).2 (by rw [mul_comm]; exact hweak)
      refine hdiv.trans ((ENNReal.div_le_div_right (mul_le_mul_right hlint_diff _) _).trans ?_)
      rw [← ENNReal.ofReal_mul U.doublingConst_pos.le,
        ← ENNReal.ofReal_div_of_pos (by linarith : 0 < ε / 4)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hC1 : 0 < U.doublingConst + 1 := by linarith [U.doublingConst_pos]
      calc U.doublingConst * η / (ε / 4)
          = (U.doublingConst / (U.doublingConst + 1)) * (δ / 2) := by
            dsimp [η]; field_simp [hε.ne', hC1.ne']; ring
        _ ≤ 1 * (δ / 2) := by gcongr; exact (div_le_one hC1).2 (by linarith)
        _ = δ / 2 := one_mul (δ / 2)
    have hS₂ : μ S₂ ≤ ENNReal.ofReal (δ / 2) := by
      have hmarkov := meas_ge_le_lintegral_div hdiff_int.aestronglyMeasurable.eNorm
        (ENNReal.ofReal_pos.2 (by linarith : 0 < ε / 4)).ne' ENNReal.ofReal_ne_top
      refine hmarkov.trans ((ENNReal.div_le_div_right hlint_diff _).trans ?_)
      rw [← ENNReal.ofReal_div_of_pos (by linarith : 0 < ε / 4)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hC1 : 0 < U.doublingConst + 1 := by linarith [U.doublingConst_pos]
      calc η / (ε / 4)
          = (1 / (U.doublingConst + 1)) * (δ / 2) := by
            dsimp [η]; field_simp [hε.ne', hC1.ne']; ring
        _ ≤ 1 * (δ / 2) := by
            gcongr; exact div_le_one_of_le₀ (by linarith [U.doublingConst_pos]) hC1.le
        _ = δ / 2 := one_mul (δ / 2)
    calc μ {x : G | ENNReal.ofReal ε <
          limsup (fun k : ℕ ↦ ENNReal.ofReal (⨍ y in x • U.sets k, ‖f y - f x‖ ∂μ)) atTop}
        ≤ μ (S₁ ∪ S₂) := measure_mono hsub
      _ ≤ μ S₁ + μ S₂ := measure_union_le S₁ S₂
      _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add hS₁ hS₂
      _ = ENNReal.ofReal δ := by rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]
  have h_zero : ∀ ε : ℝ, 0 < ε →
      μ {x : G | ENNReal.ofReal ε <
        limsup (fun k : ℕ ↦ ENNReal.ofReal (⨍ y in x • U.sets k, ‖f y - f x‖ ∂μ)) atTop} = 0 :=
    fun ε hε ↦ le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ by
      rw [zero_add]; exact (h_le_zero ε hε (δ : ℝ) hδ).trans ENNReal.ofReal_coe_nnreal.le) bot_le
  have h_ae : ∀ᵐ x ∂μ,
      limsup (fun k : ℕ ↦ ENNReal.ofReal (⨍ y in x • U.sets k, ‖f y - f x‖ ∂μ)) atTop = 0 := by
    have hnat (n : ℕ) : ∀ᵐ x ∂μ,
        limsup (fun k : ℕ ↦ ENNReal.ofReal (⨍ y in x • U.sets k, ‖f y - f x‖ ∂μ)) atTop ≤
          ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
      rw [ae_iff]; simp only [not_le]; exact h_zero (1 / (n + 1 : ℝ)) (by positivity)
    filter_upwards [ae_all_iff.2 hnat] with x hx
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_) bot_le
    rw [zero_add]
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ from hδ)
    exact (hx n).trans ((ENNReal.ofReal_le_ofReal hn.le).trans ENNReal.ofReal_coe_nnreal.le)
  filter_upwards [h_ae] with x hx
  have h_real := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_of_le_liminf_of_limsup_le (α := ℝ≥0∞) bot_le hx.le)
  simp only [ENNReal.toReal_zero] at h_real
  exact h_real.congr fun k ↦ ENNReal.toReal_ofReal (average_nonneg fun _ ↦ norm_nonneg _)

omit [CompleteSpace E] in
/-- **Lebesgue differentiation theorem for D'-sequences** (`‖f y - f x‖` form): for any locally
integrable function `f : G → E`, at `μ`-almost every point `x : G`, the translate averages of
`‖f y - f x‖` along `x • U.sets k` converge to `0`. -/
theorem ae_tendsto_setAverage_norm_sub_dPrimeSequence (U : DPrimeSequence G μ) {f : G → E}
    (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun k : ℕ ↦ ⨍ y in x • U.sets k, ‖f y - f x‖ ∂μ) atTop (𝓝 0) := by
  obtain ⟨u, u_open, u_univ, hu⟩ := hf.exists_nat_integrableOn
  have h_piece (n : ℕ) : ∀ᵐ x ∂μ,
      Tendsto (fun k : ℕ ↦ ⨍ y in x • U.sets k,
        ‖(u n).indicator f y - (u n).indicator f x‖ ∂μ) atTop (𝓝 0) :=
    ae_tendsto_setAverage_norm_sub_of_integrable U
      ((integrable_indicator_iff (u_open n).measurableSet).2 (hu n))
  filter_upwards [ae_all_iff.2 h_piece] with x hx
  obtain ⟨n, hn⟩ : ∃ n, x ∈ u n := by simpa only [← u_univ, mem_iUnion] using mem_univ x
  refine (hx n).congr' ?_
  filter_upwards [U.eventually_smul_subset_nhds ((u_open n).mem_nhds hn)] with k hk
  refine setAverage_congr_fun (U.measurableSet_smul x k) (.of_forall fun y hy ↦ ?_)
  rw [indicator_of_mem (hk hy), indicator_of_mem hn]

/-- **Lebesgue differentiation theorem for D'-sequences**: for any locally integrable function
`f : G → E`, at `μ`-almost every point `x : G`, the translate averages `⨍ y in x • U.sets k, f y ∂μ`
converge to `f x`. -/
theorem ae_tendsto_setAverage_dPrimeSequence (U : DPrimeSequence G μ) {f : G → E}
    (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun k : ℕ ↦ ⨍ y in x • U.sets k, f y ∂μ) atTop (𝓝 (f x)) := by
  filter_upwards [ae_tendsto_setAverage_norm_sub_dPrimeSequence U hf] with x hx
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hx
  obtain ⟨W, hW_nhds, hW_int⟩ := hf x
  filter_upwards [U.eventually_smul_subset_nhds hW_nhds] with k hk
  have hmeas_pos : μ (x • U.sets k) ≠ 0 := by rw [U.measure_smul x k]; exact U.measure_ne_zero k
  have hmeas_top : μ (x • U.sets k) ≠ ⊤ := by rw [U.measure_smul x k]; exact U.measure_ne_top k
  nth_rw 1 [← setAverage_const hmeas_pos hmeas_top (f x)]
  rw [← setAverage_sub (hW_int.mono_set hk) (integrableOn_const hmeas_top),
    setAverage_eq, setAverage_eq, norm_smul, smul_eq_mul,
    Real.norm_of_nonneg (inv_nonneg.2 measureReal_nonneg)]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
    (inv_nonneg.2 measureReal_nonneg)

/-- Almost every point of a locally integrable function `f : G → E` is D'-regular. -/
theorem ae_isDPrimeRegularPoint_of_locallyIntegrable (U : DPrimeSequence G μ) {f : G → E}
    (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, IsDPrimeRegularPoint U f x :=
  (ae_tendsto_setAverage_dPrimeSequence U hf).mono fun _ hx ↦ hx.isDPrimeRegularPoint

/-- Every locally integrable function `f : G → E` agrees `μ`-almost everywhere with its
D'-smoothening `U.smoothening f`. -/
theorem dPrimeSmoothening_ae_eq_self (U : DPrimeSequence G μ) {f : G → E}
    (hf : LocallyIntegrable f μ) :
    U.smoothening f =ᵐ[μ] f :=
  (ae_tendsto_setAverage_dPrimeSequence U hf).mono fun _ hx ↦ hx.dPrimeSmoothening_eq

end LebesgueDifferentiation

section Benchmark

/-- Canonical Haar measure on `Multiplicative ℝ`, obtained by transporting Lebesgue measure on `ℝ`
along `Multiplicative.ofAdd`. -/
noncomputable def multLebesgueVolume : Measure (Multiplicative ℝ) :=
  Measure.map Multiplicative.ofAdd (volume : Measure ℝ)

private lemma measurable_ofAdd_real : Measurable (Multiplicative.ofAdd : ℝ → Multiplicative ℝ) :=
  continuous_ofAdd.measurable

private lemma measurable_toAdd_real : Measurable (Multiplicative.toAdd : Multiplicative ℝ → ℝ) :=
  continuous_toAdd.measurable

/-- Transporting Lebesgue measure along `Multiplicative.ofAdd` agrees with `volume` on
`Multiplicative ℝ`. -/
theorem multLebesgueVolume_eq_volume : multLebesgueVolume = (volume : Measure ℝ) := by
  ext s hs
  rw [multLebesgueVolume, Measure.map_apply measurable_ofAdd_real hs]
  rfl

/-- Left translation invariance of `MeasureTheory.multLebesgueVolume`. -/
instance instIsMulLeftInvariantMultLebesgueVolume :
    multLebesgueVolume.IsMulLeftInvariant := by
  rw [multLebesgueVolume_eq_volume]
  exact TauCeti.instIsMulLeftInvariantMultiplicative (volume : Measure ℝ)

/-- Local finiteness of `MeasureTheory.multLebesgueVolume`. -/
instance instIsLocallyFiniteMeasureMultLebesgueVolume :
    IsLocallyFiniteMeasure multLebesgueVolume := by
  rw [multLebesgueVolume_eq_volume]
  have hfc : IsFiniteMeasureOnCompacts (α := Multiplicative ℝ) (volume : Measure ℝ) :=
    TauCeti.instIsFiniteMeasureOnCompactsMultiplicative (volume : Measure ℝ)
  exact @MeasureTheory.isLocallyFiniteMeasure_of_isFiniteMeasureOnCompacts
    (Multiplicative ℝ) _ _ _ _ hfc

private lemma preimage_toAdd_Icc (a b : ℝ) :
    Multiplicative.ofAdd '' Icc a b = Multiplicative.toAdd ⁻¹' Icc a b := by
  ext x; simp [mem_preimage]

/-- Explicit symmetric `DPrimeSequence` on `Multiplicative ℝ` consisting of the image of symmetric
closed intervals `[-(1 / (k + 1)), 1 / (k + 1)]`. -/
noncomputable def symmIntervalDPrimeSequence :
    DPrimeSequence (Multiplicative ℝ) multLebesgueVolume where
  sets k := Multiplicative.ofAdd '' Icc (-(1 / (k + 1 : ℝ))) (1 / (k + 1 : ℝ))
  measurableSet_sets k := by
    rw [preimage_toAdd_Icc]
    exact measurable_toAdd_real measurableSet_Icc
  antitone_sets k l hkl := by
    have hk : (0 : ℝ) < k + 1 := by positivity
    have hl : (k : ℝ) + 1 ≤ l + 1 := by exact_mod_cast Nat.add_le_add_right hkl 1
    exact Set.image_mono (Icc_subset_Icc (neg_le_neg (one_div_le_one_div_of_le hk hl))
      (one_div_le_one_div_of_le hk hl))
  measure_pos k := by
    rw [multLebesgueVolume_eq_volume, preimage_toAdd_Icc]
    change 0 < (volume : Measure ℝ) (Icc (-(1 / (k + 1 : ℝ))) (1 / (k + 1 : ℝ)))
    rw [Real.volume_Icc, ENNReal.ofReal_pos]
    have hkpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
    linarith
  measure_ne_top k := by
    rw [multLebesgueVolume_eq_volume, preimage_toAdd_Icc]
    change (volume : Measure ℝ) (Icc (-(1 / (k + 1 : ℝ))) (1 / (k + 1 : ℝ))) ≠ ⊤
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  doublingConst := 2
  doublingConst_pos := by norm_num
  measure_mul_inv_le k := by
    let r : ℝ := 1 / (k + 1 : ℝ)
    have hset : Multiplicative.ofAdd '' Icc (-r) r * (Multiplicative.ofAdd '' Icc (-r) r)⁻¹ =
        Multiplicative.ofAdd '' Icc (-(2 * r)) (2 * r) := by
      ext z
      constructor
      · rintro ⟨a, ⟨x, hx, rfl⟩, b, ⟨y, hy, hyb⟩, hzw⟩
        have hy_eq : b = Multiplicative.ofAdd (-y) := by rw [← inv_inv b, ← hyb]; rfl
        refine ⟨x - y, ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩, ?_⟩
        rw [← hzw, hy_eq]
        change Multiplicative.ofAdd (x - y) = Multiplicative.ofAdd (x + -y)
        rw [sub_eq_add_neg]
      · rintro ⟨t, ht, rfl⟩
        refine ⟨Multiplicative.ofAdd (t / 2), ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
          rfl⟩, (Multiplicative.ofAdd (-(t / 2)))⁻¹,
          ⟨-(t / 2), ⟨by linarith [ht.2], by linarith [ht.1]⟩, (inv_inv _).symm⟩, ?_⟩
        change Multiplicative.ofAdd (t / 2 + -(-(t / 2))) = Multiplicative.ofAdd t
        ring_nf
    have hvol (s : ℝ) : multLebesgueVolume (Multiplicative.ofAdd '' Icc (-s) s) =
        ENNReal.ofReal (s - -s) := by
      rw [multLebesgueVolume_eq_volume, preimage_toAdd_Icc]
      exact Real.volume_Icc
    have hset' : Multiplicative.ofAdd '' Icc (-(1 / (k + 1 : ℝ))) (1 / (k + 1 : ℝ)) *
        (Multiplicative.ofAdd '' Icc (-(1 / (k + 1 : ℝ))) (1 / (k + 1 : ℝ)))⁻¹ =
        Multiplicative.ofAdd '' Icc (-(2 * r)) (2 * r) := hset
    rw [hset', hvol (2 * r), hvol r, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    ring_nf; exact le_rfl
  eventually_subset_nhds_one V hV := by
    have hV_real : Multiplicative.ofAdd ⁻¹' V ∈ 𝓝 (0 : ℝ) := by
      have hV' : V ∈ Filter.map Multiplicative.ofAdd (𝓝 (0 : ℝ)) := by
        simpa only [← nhds_ofAdd, ofAdd_zero] using hV
      exact hV'
    obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.1 hV_real
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ⟨k, fun y hy ↦ ?_⟩
    obtain ⟨t, ht, hty⟩ := hy
    have hmem : t ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact (abs_le.2 ⟨ht.1, ht.2⟩).trans_lt hk
    exact hty ▸ hε_sub hmem

/-- The `k`-th set of `MeasureTheory.symmIntervalDPrimeSequence`. -/
@[simp]
theorem symmIntervalDPrimeSequence_sets (k : ℕ) :
    symmIntervalDPrimeSequence.sets k =
      Multiplicative.ofAdd '' Icc (-(1 / (k + 1 : ℝ))) (1 / (k + 1 : ℝ)) := by
  rfl

/-- The doubling constant of `MeasureTheory.symmIntervalDPrimeSequence` is `2`. -/
@[simp]
theorem symmIntervalDPrimeSequence_doublingConst :
    symmIntervalDPrimeSequence.doublingConst = 2 := by
  rfl

/-- `symmIntervalDPrimeSequence` is symmetric. -/
theorem symmIntervalDPrimeSequence_isSymmetric :
    ∀ k, (symmIntervalDPrimeSequence.sets k)⁻¹ = symmIntervalDPrimeSequence.sets k := by
  intro k; ext x
  simp only [symmIntervalDPrimeSequence_sets, Set.mem_inv, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨t, ⟨ht1, ht2⟩, htx⟩
    refine ⟨-t, ⟨by linarith, by linarith⟩, ?_⟩
    rw [← inv_inv x, ← htx]; rfl
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    exact ⟨-t, ⟨by linarith, by linarith⟩, rfl⟩

/-- `symmIntervalDPrimeSequence.smoothening` fixes every continuous function everywhere on
`Multiplicative ℝ`. -/
theorem dPrimeSmoothening_symmInterval_eq_of_continuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : Multiplicative ℝ → E} (hf : Continuous f)
    (x : Multiplicative ℝ) :
    symmIntervalDPrimeSequence.smoothening f x = f x :=
  hf.dPrimeSmoothening_eq symmIntervalDPrimeSequence x

/-- `symmIntervalDPrimeSequence.smoothening` vanishes everywhere on the singleton indicator
`({1} : Set (Multiplicative ℝ)).indicator 1` (including at `1`). -/
theorem dPrimeSmoothening_symmInterval_indicator_singleton_eq_zero (x : Multiplicative ℝ) :
    symmIntervalDPrimeSequence.smoothening
      (({1} : Set (Multiplicative ℝ)).indicator (1 : Multiplicative ℝ → ℝ)) x = 0 := by
  have hae : (({1} : Set (Multiplicative ℝ)).indicator (1 : Multiplicative ℝ → ℝ)) =ᵐ[
      multLebesgueVolume] (0 : Multiplicative ℝ → ℝ) := by
    rw [EventuallyEq, ae_iff]
    have hsub : {y : Multiplicative ℝ |
        ({1} : Set (Multiplicative ℝ)).indicator (1 : Multiplicative ℝ → ℝ) y ≠ 0} ⊆ {1} :=
      fun y hy ↦ by_contra fun hy1 ↦ hy (Set.indicator_of_notMem hy1 _)
    have hnull : multLebesgueVolume ({1} : Set (Multiplicative ℝ)) = 0 := by
      rw [multLebesgueVolume_eq_volume]; exact measure_singleton (0 : ℝ)
    exact measure_mono_null hsub hnull
  rw [dPrimeSmoothening_congr symmIntervalDPrimeSequence hae]
  exact (continuous_const (y := (0 : ℝ))).dPrimeSmoothening_eq symmIntervalDPrimeSequence x

end Benchmark

end MeasureTheory
