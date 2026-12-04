module

public import PaperLib.Combinatorics.SimpleGraph.LocalLimit.MarkedFiniteGraph
public import PaperLib.Probability.FunctionalLimit.MetricApproximation
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import TauCeti.MeasureTheory.Integral.Bind

/-!
# Local Weak Convergence of Marked Finite Graphs

Defines local weak convergence in distribution (`SimpleGraph.TendstoLocalWeakDist`), in
probability (`SimpleGraph.TendstoLocalWeakProb`), and almost surely
(`SimpleGraph.TendstoLocalWeakAE`) for sequences of finite marked graphs toward a random rooted
marked graph in `SimpleGraph.LocalLimit.MarkedRootedGraphClass X` under standard Lean axioms.
Establishes
functoriality under continuous mark pushforwards, the almost-sure / in-probability /
distributional implication hierarchy, the annealed empirical-law and unit bounded-Lipschitz
($\mathrm{BL}_1$) characterizations, Billingsley's metric approximation criterion, the
without-replacement distinct-pair characterization, Varadarajan's countable determining class and
Cantor diagonal subsequence extraction, and the deterministic cycle-to-line convergence witness.

## Main declarations

* `SimpleGraph.TendstoLocalWeakDist`, `SimpleGraph.tendstoLocalWeakDist_def`,
  `SimpleGraph.TendstoLocalWeakProb`, `SimpleGraph.tendstoLocalWeakProb_def`,
  `SimpleGraph.TendstoLocalWeakAE`, `SimpleGraph.tendstoLocalWeakAE_def`,
  `SimpleGraph.TendstoLocalWeakDist.mapMarks`,
  `SimpleGraph.TendstoLocalWeakProb.mapMarks`, `SimpleGraph.TendstoLocalWeakAE.mapMarks`,
  `SimpleGraph.TendstoLocalWeakAE.tendstoLocalWeakProb`,
  `SimpleGraph.TendstoLocalWeakProb.tendstoLocalWeakDist`,
  `SimpleGraph.tendstoLocalWeakAE_const_iff`, `SimpleGraph.tendstoLocalWeakProb_const_iff`,
  `SimpleGraph.tendstoLocalWeakDist_const_iff`,
  `SimpleGraph.isProbabilityMeasure_bind_empiricalMeasure`,
  `SimpleGraph.annealedEmpiricalLaw`, `SimpleGraph.coe_annealedEmpiricalLaw`,
  `SimpleGraph.limitGraphLaw`, `SimpleGraph.coe_limitGraphLaw`,
  `SimpleGraph.tendstoLocalWeakDist_iff_tendsto_annealed`,
  `SimpleGraph.tendstoLocalWeakDist_iff_forall_isBoundedLipschitzOne`,
  `SimpleGraph.tendstoLocalWeakDist_of_forall_pos_approx`.
* `SimpleGraph.tendstoLocalWeakProb_iff_mul_empiricalAverage`,
  `SimpleGraph.tendstoLocalWeakProb_iff_distinctPair`,
  `SimpleGraph.varadarajanDeterminingSeq`,
  `SimpleGraph.varadarajanDeterminingSeq_isBoundedLipschitzOne`,
  `SimpleGraph.tendsto_probabilityMeasure_iff_forall_varadarajan`,
  `SimpleGraph.exists_subseq_tendstoLocalWeakAE_of_tendstoLocalWeakProb`,
  `SimpleGraph.tendstoLocalWeakProb_iff_distinctPair_isBoundedLipschitzOne`.
* `SimpleGraph.ball_rootedComponent_cycleGraph_eq`,
  `SimpleGraph.tendstoLocalWeak_cycleGraph_intLineGraph`.
-/

public section

universe u w

open Filter Set MeasureTheory BoundedContinuousFunction
open scoped ENNReal NNReal Topology

namespace SimpleGraph

open LocalLimit

/-! ### 1. Local Weak Convergence, BL_1 Equivalence, Distinct Pairs, Varadarajan, and Witnesses -/

section LocalWeakConvergence

/-- Local weak convergence in distribution: for every bounded continuous `h`, the expected
empirical average `∫ ω, (G n ω).empiricalAverage h ∂Q` converges to `∫ ω', h (L ω') ∂Q'`. -/
def TendstoLocalWeakDist {X : Type u} [PseudoMetricSpace X]
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (G : ℕ → Ω → MarkedFiniteGraphClass X)
    {Ω' : Type*} [MeasurableSpace Ω'] (Q' : Measure Ω') (L : Ω' → MarkedRootedGraphClass X) :
    Prop :=
  ∀ h : MarkedRootedGraphClass X →ᵇ ℝ,
    Filter.Tendsto (fun n ↦ ∫ ω, (G n ω).empiricalAverage h ∂Q) Filter.atTop
      (nhds (∫ ω', h (L ω') ∂Q'))

/-- Definitional unfolding of `TendstoLocalWeakDist`. -/
theorem tendstoLocalWeakDist_def {X : Type u} [PseudoMetricSpace X]
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (G : ℕ → Ω → MarkedFiniteGraphClass X)
    {Ω' : Type*} [MeasurableSpace Ω'] (Q' : Measure Ω') (L : Ω' → MarkedRootedGraphClass X) :
    TendstoLocalWeakDist Q G Q' L =
      (∀ h : MarkedRootedGraphClass X →ᵇ ℝ,
        Filter.Tendsto (fun n ↦ ∫ ω, (G n ω).empiricalAverage h ∂Q) Filter.atTop
          (nhds (∫ ω', h (L ω') ∂Q'))) := by rfl

/-- Local weak convergence in probability: for every bounded continuous `h`,
`(G n ω).empiricalAverage h` converges in `Q`-measure to `∫ ω', h (L ω') ∂Q'`. -/
def TendstoLocalWeakProb {X : Type u} [PseudoMetricSpace X]
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (G : ℕ → Ω → MarkedFiniteGraphClass X)
    {Ω' : Type*} [MeasurableSpace Ω'] (Q' : Measure Ω') (L : Ω' → MarkedRootedGraphClass X) :
    Prop :=
  ∀ h : MarkedRootedGraphClass X →ᵇ ℝ,
    MeasureTheory.TendstoInMeasure Q (fun n ω ↦ (G n ω).empiricalAverage h) Filter.atTop
      (fun _ ↦ ∫ ω', h (L ω') ∂Q')

/-- Definitional unfolding of `TendstoLocalWeakProb`. -/
theorem tendstoLocalWeakProb_def {X : Type u} [PseudoMetricSpace X]
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (G : ℕ → Ω → MarkedFiniteGraphClass X)
    {Ω' : Type*} [MeasurableSpace Ω'] (Q' : Measure Ω') (L : Ω' → MarkedRootedGraphClass X) :
    TendstoLocalWeakProb Q G Q' L =
      (∀ h : MarkedRootedGraphClass X →ᵇ ℝ,
        MeasureTheory.TendstoInMeasure Q (fun n ω ↦ (G n ω).empiricalAverage h) Filter.atTop
          (fun _ ↦ ∫ ω', h (L ω') ∂Q')) := by rfl

/-- Almost sure local weak convergence: for every bounded continuous `h`, for `Q`-a.e. `ω`,
`(G n ω).empiricalAverage h → ∫ ω', h (L ω') ∂Q'`. -/
def TendstoLocalWeakAE {X : Type u} [PseudoMetricSpace X]
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (G : ℕ → Ω → MarkedFiniteGraphClass X)
    {Ω' : Type*} [MeasurableSpace Ω'] (Q' : Measure Ω') (L : Ω' → MarkedRootedGraphClass X) :
    Prop :=
  ∀ h : MarkedRootedGraphClass X →ᵇ ℝ,
    ∀ᵐ ω ∂Q, Filter.Tendsto (fun n ↦ (G n ω).empiricalAverage h) Filter.atTop
      (nhds (∫ ω', h (L ω') ∂Q'))

/-- Definitional unfolding of `TendstoLocalWeakAE`. -/
theorem tendstoLocalWeakAE_def {X : Type u} [PseudoMetricSpace X]
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (G : ℕ → Ω → MarkedFiniteGraphClass X)
    {Ω' : Type*} [MeasurableSpace Ω'] (Q' : Measure Ω') (L : Ω' → MarkedRootedGraphClass X) :
    TendstoLocalWeakAE Q G Q' L =
      (∀ h : MarkedRootedGraphClass X →ᵇ ℝ,
        ∀ᵐ ω ∂Q, Filter.Tendsto (fun n ↦ (G n ω).empiricalAverage h) Filter.atTop
          (nhds (∫ ω', h (L ω') ∂Q'))) := by rfl

private noncomputable def bcfMapMarks {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y} (hf : Continuous f)
    (h : MarkedRootedGraphClass Y →ᵇ ℝ) : MarkedRootedGraphClass X →ᵇ ℝ :=
  h.compContinuous ⟨MarkedRootedGraphClass.mapMarks f,
    MarkedRootedGraphClass.continuous_mapMarks hf⟩

/-- Functoriality of `TendstoLocalWeakDist` under continuous mark maps `f : X → Y`. -/
theorem TendstoLocalWeakDist.mapMarks {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y} (hf : Continuous f)
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {G : ℕ → Ω → MarkedFiniteGraphClass X}
    {Ω' : Type*} [MeasurableSpace Ω'] {Q' : Measure Ω'} {L : Ω' → MarkedRootedGraphClass X}
    (hconv : TendstoLocalWeakDist Q G Q' L) :
    TendstoLocalWeakDist Q (fun n ω ↦ (G n ω).mapMarks f) Q'
      (fun ω' ↦ (L ω').mapMarks f) := fun h ↦ by
  have ht := hconv (bcfMapMarks hf h)
  change Filter.Tendsto (fun n ↦ ∫ ω, (G n ω).empiricalAverage
      (h ∘ MarkedRootedGraphClass.mapMarks f) ∂Q) Filter.atTop
    (nhds (∫ ω', h ((L ω').mapMarks f) ∂Q')) at ht
  simpa only [MarkedFiniteGraphClass.empiricalAverage_comp_mapMarks] using ht

/-- Functoriality of `TendstoLocalWeakProb` under continuous mark maps `f : X → Y`. -/
theorem TendstoLocalWeakProb.mapMarks {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y} (hf : Continuous f)
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {G : ℕ → Ω → MarkedFiniteGraphClass X}
    {Ω' : Type*} [MeasurableSpace Ω'] {Q' : Measure Ω'} {L : Ω' → MarkedRootedGraphClass X}
    (hconv : TendstoLocalWeakProb Q G Q' L) :
    TendstoLocalWeakProb Q (fun n ω ↦ (G n ω).mapMarks f) Q'
      (fun ω' ↦ (L ω').mapMarks f) := fun h ↦ by
  have ht := hconv (bcfMapMarks hf h)
  change MeasureTheory.TendstoInMeasure Q (fun n ω ↦ (G n ω).empiricalAverage
      (h ∘ MarkedRootedGraphClass.mapMarks f)) Filter.atTop
    (fun _ ↦ ∫ ω', h ((L ω').mapMarks f) ∂Q') at ht
  simpa only [MarkedFiniteGraphClass.empiricalAverage_comp_mapMarks] using ht

/-- Functoriality of `TendstoLocalWeakAE` under continuous mark maps `f : X → Y`. -/
theorem TendstoLocalWeakAE.mapMarks {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y} (hf : Continuous f)
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {G : ℕ → Ω → MarkedFiniteGraphClass X}
    {Ω' : Type*} [MeasurableSpace Ω'] {Q' : Measure Ω'} {L : Ω' → MarkedRootedGraphClass X}
    (hconv : TendstoLocalWeakAE Q G Q' L) :
    TendstoLocalWeakAE Q (fun n ω ↦ (G n ω).mapMarks f) Q'
      (fun ω' ↦ (L ω').mapMarks f) := fun h ↦ by
  have ht := hconv (bcfMapMarks hf h)
  change ∀ᵐ ω ∂Q, Filter.Tendsto (fun n ↦ (G n ω).empiricalAverage
      (h ∘ MarkedRootedGraphClass.mapMarks f)) Filter.atTop
    (nhds (∫ ω', h ((L ω').mapMarks f) ∂Q')) at ht
  simpa only [MarkedFiniteGraphClass.empiricalAverage_comp_mapMarks] using ht

private lemma aemeasurable_empiricalAverage {X : Type u} [PseudoMetricSpace X]
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {G : Ω → MarkedFiniteGraphClass X}
    (hG : AEMeasurable G Q) (h : MarkedRootedGraphClass X →ᵇ ℝ) :
    AEStronglyMeasurable (fun ω ↦ (G ω).empiricalAverage h) Q :=
  ((MarkedFiniteGraphClass.continuous_empiricalAverage h.continuous).aestronglyMeasurable
    ).comp_aemeasurable hG

private lemma integrable_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsFiniteMeasure Q] {Y : Ω → ℝ} (hY : AEStronglyMeasurable Y Q)
    {B : ℝ} (hB : ∀ ω, |Y ω| ≤ B) : Integrable Y Q :=
  Integrable.of_bound hY B
    (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hB ω)

private lemma integrable_empiricalAverage {X : Type u} [PseudoMetricSpace X]
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsFiniteMeasure Q]
    {G : Ω → MarkedFiniteGraphClass X} (hG : AEMeasurable G Q)
    (h : MarkedRootedGraphClass X →ᵇ ℝ) : Integrable (fun ω ↦ (G ω).empiricalAverage h) Q :=
  integrable_of_abs_le (aemeasurable_empiricalAverage hG h) fun ω ↦
    MarkedFiniteGraphClass.abs_empiricalAverage_le h
      (fun q ↦ by simpa [Real.norm_eq_abs] using h.norm_coe_le_norm q) (G ω)

/-- Almost sure local weak convergence implies local weak convergence in probability on a finite
measure space. -/
theorem TendstoLocalWeakAE.tendstoLocalWeakProb {X : Type u} [PseudoMetricSpace X]
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsFiniteMeasure Q]
    {G : ℕ → Ω → MarkedFiniteGraphClass X} (hG : ∀ n, AEMeasurable (G n) Q)
    {Ω' : Type*} [MeasurableSpace Ω'] {Q' : Measure Ω'} {L : Ω' → MarkedRootedGraphClass X}
    (hconv : TendstoLocalWeakAE Q G Q' L) : TendstoLocalWeakProb Q G Q' L := fun h ↦
  tendstoInMeasure_of_tendsto_ae (fun n ↦ aemeasurable_empiricalAverage (hG n) h) (hconv h)

private lemma abs_integral_tail_lt {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {S : Set Ω} (hS : MeasurableSet S) {Y : Ω → ℝ} (hY : Integrable Y Q)
    {ε B : ℝ} (hε : 0 < ε) (hB : 0 ≤ B)
    (hpt : ∀ᵐ ω ∂Q, |Y ω| ≤ ε / 2 + S.indicator (fun _ ↦ 2 * B) ω)
    (hQS : Q.real S ≤ ε / (4 * (B + 1))) : |∫ ω, Y ω ∂Q| < ε := by
  have hmono := integral_mono_ae hY.abs
    ((integrable_const (ε / 2)).add ((integrable_const (2 * B)).indicator hS)) hpt
  have hrhs : ∫ ω, ((fun _ ↦ ε / 2) + S.indicator fun _ ↦ 2 * B : Ω → ℝ) ω ∂Q =
      ε / 2 + Q.real S * (2 * B) := by
    change ∫ ω, (ε / 2 + S.indicator (fun _ ↦ 2 * B) ω) ∂Q = _
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hS),
      integral_const, integral_indicator hS, setIntegral_const, smul_eq_mul, smul_eq_mul,
      probReal_univ, one_mul]
  have hbd2 : Q.real S * (2 * B) < ε / 2 := by
    have hlt : (2 * B) / (4 * (B + 1)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    calc Q.real S * (2 * B) ≤ (ε / (4 * (B + 1))) * (2 * B) :=
          mul_le_mul_of_nonneg_right hQS (by positivity)
      _ = ε * ((2 * B) / (4 * (B + 1))) := by ring
      _ < ε * (1 / 2) := mul_lt_mul_of_pos_left hlt hε
      _ = ε / 2 := by ring
  exact (abs_integral_le_integral_abs).trans_lt ((hmono.trans_eq hrhs).trans_lt (by linarith))

private lemma tendsto_integral_of_tendstoInMeasure_bdd {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {Y : ℕ → Ω → ℝ} {c B : ℝ}
    (hY_meas : ∀ n, AEStronglyMeasurable (Y n) Q) (hB : ∀ n ω, |Y n ω| ≤ B)
    (hc : |c| ≤ B) (hmeas : TendstoInMeasure Q Y Filter.atTop (fun _ ↦ c)) :
    Filter.Tendsto (fun n ↦ ∫ ω, Y n ω ∂Q) Filter.atTop (nhds c) := by
  have hB0 : 0 ≤ B := (abs_nonneg c).trans hc
  have hY_int : ∀ n, Integrable (Y n) Q := fun n ↦ integrable_of_abs_le (hY_meas n) (hB n)
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp
    ((tendstoInMeasure_iff_dist.mp hmeas) (ε / 2) (half_pos hε))
    (ENNReal.ofReal (ε / (4 * (B + 1)))) (ENNReal.ofReal_pos.mpr (by positivity))
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  let Y' := (hY_meas n).mk (Y n)
  have hY'_meas : Measurable Y' := (hY_meas n).stronglyMeasurable_mk.measurable
  have hY'_ae : Y n =ᵐ[Q] Y' := (hY_meas n).ae_eq_mk
  let S : Set Ω := {ω | ε / 2 ≤ |Y' ω - c|}
  have hS : MeasurableSet S := measurableSet_le measurable_const
    (continuous_abs.measurable.comp (hY'_meas.sub measurable_const))
  have hsub : ∫ ω, Y n ω ∂Q - c = ∫ ω, (Y' ω - c) ∂Q := by
    rw [integral_congr_ae hY'_ae, integral_sub ((hY_int n).congr hY'_ae) (integrable_const c),
      integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hpt : ∀ᵐ ω ∂Q, |Y' ω - c| ≤ ε / 2 + S.indicator (fun _ ↦ 2 * B) ω := by
    filter_upwards [hY'_ae.symm] with ω hω
    by_cases hmem : ω ∈ S
    · rw [Set.indicator_of_mem hmem]
      have h1 : |Y' ω - c| ≤ |Y' ω| + |c| := abs_sub _ _
      rw [hω] at h1 ⊢; linarith [hB n ω, hc, half_pos hε]
    · rw [Set.indicator_of_notMem hmem, add_zero]
      exact (not_le.mp (show ¬ ε / 2 ≤ |Y' ω - c| from hmem)).le
  have hEq : Q S = Q {ω | ε / 2 ≤ Dist.dist (Y n ω) c} := measure_congr (by
    filter_upwards [hY'_ae] with ω hω
    change ε / 2 ≤ |Y' ω - c| ↔ ε / 2 ≤ Dist.dist (Y n ω) c; rw [← hω, Real.dist_eq])
  have hQS : Q.real S ≤ ε / (4 * (B + 1)) := by
    rw [measureReal_def, hEq]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hN n hn)
  rw [Real.dist_eq, hsub]
  exact abs_integral_tail_lt hS ((hY_int n).congr hY'_ae |>.sub (integrable_const c))
    hε hB0 hpt hQS

private lemma abs_integral_bcf_le_norm {X : Type u} [PseudoMetricSpace X]
    {Ω' : Type*} [MeasurableSpace Ω'] (Q' : Measure Ω') [IsProbabilityMeasure Q']
    (L : Ω' → MarkedRootedGraphClass X) (h : MarkedRootedGraphClass X →ᵇ ℝ) :
    |∫ ω', h (L ω') ∂Q'| ≤ ‖h‖ := by
  by_cases hint : Integrable (fun ω' ↦ h (L ω')) Q'
  · calc |∫ ω', h (L ω') ∂Q'| = ‖∫ ω', h (L ω') ∂Q'‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ ω', ‖h (L ω')‖ ∂Q' := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Ω', ‖h‖ ∂Q' :=
          integral_mono hint.norm (integrable_const _) fun ω' ↦ h.norm_coe_le_norm (L ω')
      _ = ‖h‖ := by simp [probReal_univ]
  · rw [integral_undef hint, abs_zero]; exact norm_nonneg h

/-- Local weak convergence in probability implies local weak convergence in distribution on a
probability space. -/
theorem TendstoLocalWeakProb.tendstoLocalWeakDist {X : Type u} [PseudoMetricSpace X]
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {G : ℕ → Ω → MarkedFiniteGraphClass X} (hG : ∀ n, AEMeasurable (G n) Q)
    {Ω' : Type*} [MeasurableSpace Ω'] {Q' : Measure Ω'} [IsProbabilityMeasure Q']
    {L : Ω' → MarkedRootedGraphClass X} (hconv : TendstoLocalWeakProb Q G Q' L) :
    TendstoLocalWeakDist Q G Q' L := fun h ↦
  tendsto_integral_of_tendstoInMeasure_bdd (fun n ↦ aemeasurable_empiricalAverage (hG n) h)
    (fun n ω ↦ MarkedFiniteGraphClass.abs_empiricalAverage_le h
      (fun q ↦ by simpa [Real.norm_eq_abs] using h.norm_coe_le_norm q) _)
    (abs_integral_bcf_le_norm Q' L h) (hconv h)

/-- On deterministic sequences and a deterministic limit `q₀`, almost sure local weak convergence
is equivalent to deterministic convergence of empirical averages. -/
theorem tendstoLocalWeakAE_const_iff {X : Type u} [PseudoMetricSpace X]
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (g : ℕ → MarkedFiniteGraphClass X)
    {Ω' : Type*} [MeasurableSpace Ω'] (Q' : Measure Ω') [IsProbabilityMeasure Q']
    (q₀ : MarkedRootedGraphClass X) :
    TendstoLocalWeakAE Q (fun n _ ↦ g n) Q' (fun _ ↦ q₀) ↔
      ∀ h : MarkedRootedGraphClass X →ᵇ ℝ,
        Filter.Tendsto (fun n ↦ (g n).empiricalAverage h) Filter.atTop (nhds (h q₀)) := by
  simp only [TendstoLocalWeakAE, integral_const, smul_eq_mul, probReal_univ, one_mul,
    eventually_const]

/-- On deterministic sequences and a deterministic limit `q₀`, local weak convergence in
probability is equivalent to deterministic convergence of empirical averages. -/
theorem tendstoLocalWeakProb_const_iff {X : Type u} [PseudoMetricSpace X]
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (g : ℕ → MarkedFiniteGraphClass X)
    {Ω' : Type*} [MeasurableSpace Ω'] (Q' : Measure Ω') [IsProbabilityMeasure Q']
    (q₀ : MarkedRootedGraphClass X) :
    TendstoLocalWeakProb Q (fun n _ ↦ g n) Q' (fun _ ↦ q₀) ↔
      ∀ h : MarkedRootedGraphClass X →ᵇ ℝ,
        Filter.Tendsto (fun n ↦ (g n).empiricalAverage h) Filter.atTop (nhds (h q₀)) := by
  constructor
  · intro hconv h; rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp
      ((tendstoInMeasure_iff_dist.mp (hconv h)) (ε / 2) (half_pos hε)) (1 / 2) (by norm_num)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    by_contra hge
    have hge' : ε / 2 ≤ Dist.dist ((g n).empiricalAverage h) (∫ _ : Ω', h q₀ ∂Q') := by
      have h1 := not_lt.mp hge
      simp only [integral_const, smul_eq_mul, probReal_univ, one_mul]; linarith
    have huniv : {ω : Ω | ε / 2 ≤ Dist.dist ((g n).empiricalAverage h) (∫ _ : Ω', h q₀ ∂Q')} =
        Set.univ := Set.eq_univ_of_forall fun _ ↦ hge'
    have h1 := hN n hn; rw [huniv, measure_univ] at h1; norm_num at h1
  · intro hconv h
    refine tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
      (Filter.Eventually.of_forall fun _ ↦ ?_)
    simpa only [integral_const, smul_eq_mul, probReal_univ, one_mul] using hconv h

/-- On deterministic sequences and a deterministic limit `q₀`, local weak convergence in
distribution is equivalent to deterministic convergence of empirical averages. -/
theorem tendstoLocalWeakDist_const_iff {X : Type u} [PseudoMetricSpace X]
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (g : ℕ → MarkedFiniteGraphClass X)
    {Ω' : Type*} [MeasurableSpace Ω'] (Q' : Measure Ω') [IsProbabilityMeasure Q']
    (q₀ : MarkedRootedGraphClass X) :
    TendstoLocalWeakDist Q (fun n _ ↦ g n) Q' (fun _ ↦ q₀) ↔
      ∀ h : MarkedRootedGraphClass X →ᵇ ℝ,
        Filter.Tendsto (fun n ↦ (g n).empiricalAverage h) Filter.atTop (nhds (h q₀)) := by
  simp only [TendstoLocalWeakDist, integral_const, smul_eq_mul, probReal_univ, one_mul]

/-- The annealed empirical law `Q.bind (fun ω ↦ (G ω).empiricalMeasure)` is a probability measure
whenever `Q` is a probability measure and `G` is `Q`-a.e. measurable. -/
theorem isProbabilityMeasure_bind_empiricalMeasure {X : Type u} [PseudoMetricSpace X]
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {G : Ω → MarkedFiniteGraphClass X} (hG : AEMeasurable G Q) :
    IsProbabilityMeasure (Q.bind fun ω ↦ (G ω).empiricalMeasure) := by
  refine ⟨?_⟩
  rw [Measure.bind_apply MeasurableSet.univ (f := fun ω ↦ (G ω).empiricalMeasure)
    (MarkedFiniteGraphClass.measurable_empiricalMeasure.comp_aemeasurable hG)]
  simp only [measure_univ, lintegral_one]

private lemma integral_bind_empiricalMeasure {X : Type u} [PseudoMetricSpace X]
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {G : Ω → MarkedFiniteGraphClass X} (hG : AEMeasurable G Q)
    (h : MarkedRootedGraphClass X →ᵇ ℝ) :
    ∫ q, h q ∂(Q.bind fun ω ↦ (G ω).empiricalMeasure) = ∫ ω, (G ω).empiricalAverage h ∂Q := by
  have _ := isProbabilityMeasure_bind_empiricalMeasure hG
  have hint : Integrable h (Q.bind fun ω ↦ (G ω).empiricalMeasure) :=
    integrable_of_abs_le h.continuous.aestronglyMeasurable fun q ↦
      by simpa [Real.norm_eq_abs] using h.norm_coe_le_norm q
  rw [Measure.integral_bind (K := fun ω ↦ (G ω).empiricalMeasure)
    (MarkedFiniteGraphClass.measurable_empiricalMeasure.comp_aemeasurable hG) hint]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
    (G ω).integral_empiricalMeasure h.continuous)

/-- Annealed empirical law `Q.bind (fun ω ↦ (G ω).empiricalMeasure)` as a
`ProbabilityMeasure (MarkedRootedGraphClass X)`. -/
noncomputable def annealedEmpiricalLaw {X : Type u} [PseudoMetricSpace X]
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    {G : Ω → MarkedFiniteGraphClass X} (hG : AEMeasurable G Q) :
    ProbabilityMeasure (MarkedRootedGraphClass X) :=
  ⟨Q.bind fun ω ↦ (G ω).empiricalMeasure, isProbabilityMeasure_bind_empiricalMeasure hG⟩

@[simp]
theorem coe_annealedEmpiricalLaw {X : Type u} [PseudoMetricSpace X]
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    {G : Ω → MarkedFiniteGraphClass X} (hG : AEMeasurable G Q) :
    (annealedEmpiricalLaw Q hG : Measure (MarkedRootedGraphClass X)) =
      Q.bind (fun ω ↦ (G ω).empiricalMeasure) := by rfl

/-- Law `Q'.map L` of a measurable limiting rooted graph as a
`ProbabilityMeasure (MarkedRootedGraphClass X)`. -/
noncomputable def limitGraphLaw {X : Type u} [PseudoMetricSpace X]
    {Ω' : Type*} [MeasurableSpace Ω'] (Q' : Measure Ω') [IsProbabilityMeasure Q']
    {L : Ω' → MarkedRootedGraphClass X} (hL : AEMeasurable L Q') :
    ProbabilityMeasure (MarkedRootedGraphClass X) :=
  ⟨Q'.map L, (Measure.isProbabilityMeasure_map_iff hL).mpr inferInstance⟩

@[simp]
theorem coe_limitGraphLaw {X : Type u} [PseudoMetricSpace X]
    {Ω' : Type*} [MeasurableSpace Ω'] (Q' : Measure Ω') [IsProbabilityMeasure Q']
    {L : Ω' → MarkedRootedGraphClass X} (hL : AEMeasurable L Q') :
    (limitGraphLaw Q' hL : Measure (MarkedRootedGraphClass X)) = Q'.map L := by rfl

/-- Annealed empirical-law characterization: `TendstoLocalWeakDist Q G Q' L` holds if and only if
the annealed empirical probability measures `Q.bind (fun ω ↦ (G n ω).empiricalMeasure)` converge
weakly in `ProbabilityMeasure (MarkedRootedGraphClass X)` to `Q'.map L`. -/
theorem tendstoLocalWeakDist_iff_tendsto_annealed {X : Type u} [PseudoMetricSpace X]
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {G : ℕ → Ω → MarkedFiniteGraphClass X} (hG : ∀ n, AEMeasurable (G n) Q)
    {Ω' : Type*} [MeasurableSpace Ω'] {Q' : Measure Ω'} [IsProbabilityMeasure Q']
    {L : Ω' → MarkedRootedGraphClass X} (hL : AEMeasurable L Q') :
    TendstoLocalWeakDist Q G Q' L ↔
      Filter.Tendsto (fun n ↦ annealedEmpiricalLaw Q (hG n)) Filter.atTop
        (nhds (limitGraphLaw Q' hL)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  refine forall_congr' fun h ↦ ?_
  change _ ↔ Filter.Tendsto (fun n ↦ ∫ q, h q ∂(Q.bind fun ω ↦ (G n ω).empiricalMeasure))
    Filter.atTop (nhds (∫ q, h q ∂(Q'.map L)))
  simp_rw [integral_bind_empiricalMeasure (hG _) h,
    integral_map hL h.continuous.aestronglyMeasurable]

/-- **Unit Bounded-Lipschitz ($\mathrm{BL}_1$) Characterization of `TendstoLocalWeakDist`**:
`TendstoLocalWeakDist Q G Q' L` holds if and only if the expected empirical averages converge for
all test functions `f` satisfying `IsBoundedLipschitzOne f`. -/
theorem tendstoLocalWeakDist_iff_forall_isBoundedLipschitzOne {X : Type u} [PseudoMetricSpace X]
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {G : ℕ → Ω → MarkedFiniteGraphClass X} (hG : ∀ n, AEMeasurable (G n) Q)
    {Ω' : Type*} [MeasurableSpace Ω'] {Q' : Measure Ω'} [IsProbabilityMeasure Q']
    {L : Ω' → MarkedRootedGraphClass X} (hL : AEMeasurable L Q') :
    TendstoLocalWeakDist Q G Q' L ↔
      ∀ f : MarkedRootedGraphClass X → ℝ, IsBoundedLipschitzOne f →
        Filter.Tendsto (fun n ↦ ∫ ω, (G n ω).empiricalAverage f ∂Q) Filter.atTop
          (nhds (∫ ω', f (L ω') ∂Q')) := by
  rw [tendstoLocalWeakDist_iff_tendsto_annealed hG hL,
    tendsto_probabilityMeasure_iff_forall_isBoundedLipschitzOne]
  refine forall₂_congr fun f hf ↦ ?_
  have h1 : ∀ n, ∫ q, f q ∂(annealedEmpiricalLaw Q (hG n) : Measure _) =
      ∫ ω, (G n ω).empiricalAverage f ∂Q := fun n ↦ by
    change ∫ q, hf.toBoundedContinuousFunction q ∂(Q.bind fun ω ↦ (G n ω).empiricalMeasure) =
      ∫ ω, (G n ω).empiricalAverage hf.toBoundedContinuousFunction ∂Q
    exact integral_bind_empiricalMeasure (hG n) hf.toBoundedContinuousFunction
  have h2 : ∫ q, f q ∂(limitGraphLaw Q' hL : Measure _) = ∫ ω', f (L ω') ∂Q' :=
    integral_map hL hf.2.continuous.aestronglyMeasurable
  simp only [h1, h2]

private lemma abs_empiricalAverage_sub_le_dist {X : Type u} [PseudoMetricSpace X]
    {f : MarkedRootedGraphClass X → ℝ} (hf : IsBoundedLipschitzOne f)
    {g₁ g₂ : MarkedFiniteGraphClass X} {ε : ℝ} (hd : Dist.dist g₁ g₂ < min ε 1) :
    |g₁.empiricalAverage f - g₂.empiricalAverage f| ≤ ε := by
  induction g₁ using MarkedFiniteGraphClass.ind with | _ V₁ G₁ x₁ =>
    induction g₂ using MarkedFiniteGraphClass.ind with | _ V₂ G₂ x₂ =>
      obtain ⟨φ, hφ⟩ := (MarkedFiniteGraphClass.dist_lt_one_iff (min_le_right ε 1)).mp hd
      rw [MarkedFiniteGraphClass.mk_eq_comp_symm x₁ φ, MarkedFiniteGraphClass.empiricalAverage_mk,
        MarkedFiniteGraphClass.empiricalAverage_mk, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))]
      calc (Fintype.card V₂ : ℝ)⁻¹ *
            |∑ v : V₂, (f (G₂.markedComponent (fun w ↦ x₁ (φ.symm w)) v) -
              f (G₂.markedComponent x₂ v))|
          ≤ (Fintype.card V₂ : ℝ)⁻¹ * ∑ v : V₂,
              |f (G₂.markedComponent (fun w ↦ x₁ (φ.symm w)) v) - f (G₂.markedComponent x₂ v)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (Fintype.card V₂ : ℝ)⁻¹ * ∑ _ : V₂, ε := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ ?_) (by positivity)
            have hlip : Dist.dist (f (G₂.markedComponent (fun w ↦ x₁ (φ.symm w)) v))
                (f (G₂.markedComponent x₂ v)) ≤
                1 * Dist.dist (G₂.markedComponent (fun w ↦ x₁ (φ.symm w)) v)
                  (G₂.markedComponent x₂ v) := by simpa using hf.2.dist_le_mul _ _
            have hd_comp : Dist.dist (G₂.markedComponent (fun w ↦ x₁ (φ.symm w)) v)
                (G₂.markedComponent x₂ v) ≤ ε := by
              rw [markedComponent_def, markedComponent_def]
              refine MarkedRootedGraphClass.dist_mk_le_of_forall_dist_le _ _ _ _ _ fun u ↦ ?_
              have h1 := hφ (φ.symm u.1); rw [RelIso.apply_symm_apply] at h1
              exact (h1.trans_le (min_le_left ε 1)).le
            rw [← Real.dist_eq]; linarith
        _ = ε := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'), one_mul]

/-- **Uniform Metric Approximation Criterion for `TendstoLocalWeakDist`**: if for every `ε > 0`
there exist measurable approximations `Gε` and `Lε` converging locally weakly in distribution such
that eventually `∀ᵐ ω ∂Q, dist (G n ω) (Gε n ω) < min ε 1` and `∀ᵐ ω' ∂Q', dist (L ω') (Lε ω')
≤ ε`, then `TendstoLocalWeakDist Q G Q' L`. -/
theorem tendstoLocalWeakDist_of_forall_pos_approx {X : Type u} [PseudoMetricSpace X]
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {G : ℕ → Ω → MarkedFiniteGraphClass X} (hG : ∀ n, AEMeasurable (G n) Q)
    {Ω' : Type*} [MeasurableSpace Ω'] {Q' : Measure Ω'} [IsProbabilityMeasure Q']
    {L : Ω' → MarkedRootedGraphClass X} (hL : AEMeasurable L Q')
    (happrox : ∀ ε : ℝ, 0 < ε →
      ∃ (Gε : ℕ → Ω → MarkedFiniteGraphClass X) (Lε : Ω' → MarkedRootedGraphClass X),
        (∀ n, AEMeasurable (Gε n) Q) ∧ AEMeasurable Lε Q' ∧
        (∀ᶠ n in Filter.atTop, ∀ᵐ ω ∂Q, Dist.dist (G n ω) (Gε n ω) < min ε 1) ∧
        (∀ᵐ ω' ∂Q', Dist.dist (L ω') (Lε ω') ≤ ε) ∧
        TendstoLocalWeakDist Q Gε Q' Lε) :
    TendstoLocalWeakDist Q G Q' L := by
  refine (tendstoLocalWeakDist_iff_forall_isBoundedLipschitzOne hG hL).mpr fun f hf ↦ ?_
  rw [Metric.tendsto_nhds]; intro δ hδ; let ε : ℝ := δ / 4; have hε : 0 < ε := by positivity
  obtain ⟨Gε, Lε, hGε, hLε, hdG, hdL, hconv⟩ := happrox ε hε
  have hconv_f := (Metric.tendsto_nhds.mp
    ((tendstoLocalWeakDist_iff_forall_isBoundedLipschitzOne hGε hLε).mp hconv f hf)) ε hε
  have hL_int : Integrable (fun ω' ↦ f (L ω')) Q' :=
    integrable_of_abs_le (hf.2.continuous.aestronglyMeasurable.comp_aemeasurable hL)
      fun ω' ↦ hf.1 _
  have hLε_int : Integrable (fun ω' ↦ f (Lε ω')) Q' :=
    integrable_of_abs_le (hf.2.continuous.aestronglyMeasurable.comp_aemeasurable hLε)
      fun ω' ↦ hf.1 _
  have hlim_bd : Dist.dist (∫ ω', f (Lε ω') ∂Q') (∫ ω', f (L ω') ∂Q') ≤ ε := by
    rw [Real.dist_eq, abs_sub_comm, ← integral_sub hL_int hLε_int]
    refine (abs_integral_le_integral_abs).trans ((integral_mono_ae (hL_int.sub hLε_int).abs
      (integrable_const ε) ?_).trans_eq (by simp [probReal_univ]))
    filter_upwards [hdL] with ω' hω'
    have hlip : Dist.dist (f (L ω')) (f (Lε ω')) ≤ 1 * Dist.dist (L ω') (Lε ω') := by
      simpa using hf.2.dist_le_mul _ _
    change |f (L ω') - f (Lε ω')| ≤ ε
    rw [← Real.dist_eq]; linarith
  filter_upwards [hdG, hconv_f] with n hnG hcn
  have heq_fn : ∀ (H : Ω → MarkedFiniteGraphClass X),
      (fun ω ↦ H ω |>.empiricalAverage ⇑hf.toBoundedContinuousFunction) =
        fun ω ↦ (H ω).empiricalAverage f := fun _ ↦
    funext fun ω ↦ congrArg (fun g ↦ MarkedFiniteGraphClass.empiricalAverage g _)
      (funext hf.coe_toBoundedContinuousFunction)
  have hG_int : Integrable (fun ω ↦ (G n ω).empiricalAverage f) Q := by
    rw [← heq_fn (G n)]; exact integrable_empiricalAverage (hG n) hf.toBoundedContinuousFunction
  have hGε_int : Integrable (fun ω ↦ (Gε n ω).empiricalAverage f) Q := by
    rw [← heq_fn (Gε n)]; exact integrable_empiricalAverage (hGε n) hf.toBoundedContinuousFunction
  have hn_bd : Dist.dist (∫ ω, (G n ω).empiricalAverage f ∂Q)
      (∫ ω, (Gε n ω).empiricalAverage f ∂Q) ≤ ε := by
    rw [Real.dist_eq, ← integral_sub hG_int hGε_int]
    refine (abs_integral_le_integral_abs).trans ((integral_mono_ae (hG_int.sub hGε_int).abs
      (integrable_const ε) ?_).trans_eq (by simp [probReal_univ]))
    filter_upwards [hnG] with ω hω; exact abs_empiricalAverage_sub_le_dist hf hω
  have htri := dist_triangle4 (∫ ω, (G n ω).empiricalAverage f ∂Q)
    (∫ ω, (Gε n ω).empiricalAverage f ∂Q) (∫ ω', f (Lε ω') ∂Q') (∫ ω', f (L ω') ∂Q')
  change Dist.dist (∫ ω, (G n ω).empiricalAverage f ∂Q) (∫ ω', f (L ω') ∂Q') < δ
  dsimp [ε] at hn_bd hcn hlim_bd; linarith

private lemma tendstoInMeasure_const_iff_sq_integral {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {Y : ℕ → Ω → ℝ} {c B : ℝ}
    (hY : ∀ n, AEStronglyMeasurable (Y n) Q) (hB : ∀ n ω, |Y n ω| ≤ B) (hc : |c| ≤ B) :
    TendstoInMeasure Q Y Filter.atTop (fun _ ↦ c) ↔
      Filter.Tendsto (fun n ↦ ∫ ω, (Y n ω - c) ^ 2 ∂Q) Filter.atTop (nhds 0) := by
  have hsq_bd : ∀ n ω, |(Y n ω - c) ^ 2| ≤ (2 * B) ^ 2 := fun n ω ↦ by
    rw [abs_sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith [hB n ω, hc])) 2
  have hsq_int : ∀ n, Integrable (fun ω ↦ (Y n ω - c) ^ 2) Q := fun n ↦
    integrable_of_abs_le (((hY n).sub stronglyMeasurable_const.aestronglyMeasurable).pow 2)
      (hsq_bd n)
  constructor
  · intro hm
    refine tendsto_integral_of_tendstoInMeasure_bdd
      (fun n ↦ ((hY n).sub stronglyMeasurable_const.aestronglyMeasurable).pow 2) hsq_bd
      (by rw [abs_zero]; positivity) ?_
    rw [tendstoInMeasure_iff_dist]; intro ε hε
    have hm1 := (tendstoInMeasure_iff_dist.mp hm) (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm1
      (fun _ ↦ by positivity) fun n ↦ measure_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_sq] at hω ⊢
    by_contra hlt; push Not at hlt
    have : (Y n ω - c) ^ 2 < ε := by
      rw [← sq_abs]
      calc |Y n ω - c| ^ 2 < (Real.sqrt ε) ^ 2 := pow_lt_pow_left₀ hlt (abs_nonneg _) (by decide)
        _ = ε := Real.sq_sqrt hε.le
    linarith
  · intro hsq
    rw [tendstoInMeasure_iff_dist]; intro ε hε; rw [ENNReal.tendsto_atTop_zero]; intro δ hδ
    by_cases hδtop : δ = ∞
    · exact ⟨0, fun _ _ ↦ hδtop ▸ le_top⟩
    let δr : ℝ := min 1 (δ.toReal / 2)
    have hδr : 0 < δr := lt_min zero_lt_one (half_pos (ENNReal.toReal_pos hδ.ne' hδtop))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((Metric.tendsto_nhds.mp hsq) (ε ^ 2 * δr) (mul_pos (sq_pos_of_pos hε) hδr))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hmark := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) (hsq_int n) (ε ^ 2)
    have hset : {ω | ε ≤ Dist.dist (Y n ω) c} ⊆ {ω | ε ^ 2 ≤ (Y n ω - c) ^ 2} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
      calc ε ^ 2 ≤ |Y n ω - c| ^ 2 := pow_le_pow_left₀ hε.le hω 2
        _ = (Y n ω - c) ^ 2 := sq_abs _
    have hint_lt : ∫ ω, (Y n ω - c) ^ 2 ∂Q < ε ^ 2 * δr := by
      have h1 := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at h1
    have hreal_le : Q.real {ω | ε ≤ Dist.dist (Y n ω) c} ≤ δr := by
      have h1 : ε ^ 2 * Q.real {ω | ε ≤ Dist.dist (Y n ω) c} < ε ^ 2 * δr :=
        ((mul_le_mul_of_nonneg_left (measureReal_mono hset) (sq_nonneg ε)).trans hmark).trans_lt
          hint_lt
      exact ((mul_lt_mul_iff_right₀ (sq_pos_of_pos hε)).mp h1).le
    rw [← ENNReal.ofReal_toReal (measure_ne_top Q _), ← measureReal_def]
    exact (ENNReal.ofReal_le_ofReal (hreal_le.trans (min_le_right _ _))).trans
      ((ENNReal.ofReal_le_ofReal (half_le_self ENNReal.toReal_nonneg)).trans_eq
        (ENNReal.ofReal_toReal hδtop))

private lemma tendsto_sq_sub_zero_of_moments {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {Y : ℕ → Ω → ℝ} {c B : ℝ}
    (hY : ∀ n, AEStronglyMeasurable (Y n) Q) (hB : ∀ n ω, |Y n ω| ≤ B)
    (hm1 : Filter.Tendsto (fun n ↦ ∫ ω, Y n ω ∂Q) Filter.atTop (nhds c))
    (hm2 : Filter.Tendsto (fun n ↦ ∫ ω, Y n ω ^ 2 ∂Q) Filter.atTop (nhds (c ^ 2))) :
    Filter.Tendsto (fun n ↦ ∫ ω, (Y n ω - c) ^ 2 ∂Q) Filter.atTop (nhds 0) := by
  have hcomb := (hm2.sub (hm1.const_mul (2 * c))).add (tendsto_const_nhds (x := c ^ 2))
  rw [show c ^ 2 - 2 * c * c + c ^ 2 = 0 by ring] at hcomb
  refine hcomb.congr fun n ↦ ?_
  have hi1 := integrable_of_abs_le (hY n) (hB n)
  have hi2 : Integrable (fun ω ↦ Y n ω ^ 2) Q :=
    integrable_of_abs_le ((hY n).pow 2) fun ω ↦ by
      rw [abs_sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB n ω) 2
  have h1 := integral_sub hi2 (hi1.const_mul (2 * c))
  have h2 := integral_add (hi2.sub (hi1.const_mul (2 * c))) (integrable_const (c ^ 2))
  simp only [Pi.sub_apply, integral_const_mul, integral_const, smul_eq_mul, probReal_univ,
    one_mul] at h1 h2
  rw [← h1, ← h2]; exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)

/-- **Product-Expectation Characterization of `TendstoLocalWeakProb` (Lacker–Ramanan–Wu
Lemma 2.8)**: `TendstoLocalWeakProb Q G Q' L` holds iff for all bounded continuous `f₁, f₂`,
`∫ ω, (G n ω).empiricalAverage f₁ * (G n ω).empiricalAverage f₂ ∂Q` converges to
`(∫ ω', f₁ (L ω') ∂Q') * (∫ ω', f₂ (L ω') ∂Q')`. -/
theorem tendstoLocalWeakProb_iff_mul_empiricalAverage {X : Type u} [PseudoMetricSpace X]
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {G : ℕ → Ω → MarkedFiniteGraphClass X} (hG : ∀ n, AEMeasurable (G n) Q)
    {Ω' : Type*} [MeasurableSpace Ω'] {Q' : Measure Ω'} [IsProbabilityMeasure Q']
    {L : Ω' → MarkedRootedGraphClass X} :
    TendstoLocalWeakProb Q G Q' L ↔
      ∀ f₁ f₂ : MarkedRootedGraphClass X →ᵇ ℝ,
        Filter.Tendsto
          (fun n ↦ ∫ ω, (G n ω).empiricalAverage f₁ * (G n ω).empiricalAverage f₂ ∂Q)
          Filter.atTop (nhds ((∫ ω', f₁ (L ω') ∂Q') * (∫ ω', f₂ (L ω') ∂Q'))) := by
  have hbd : ∀ (f : MarkedRootedGraphClass X →ᵇ ℝ) g,
      |MarkedFiniteGraphClass.empiricalAverage f g| ≤ ‖f‖ := fun f g ↦
    MarkedFiniteGraphClass.abs_empiricalAverage_le f
      (fun q ↦ by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm q) g
  constructor
  · intro hprob f₁ f₂
    have hf₁_int := fun n ↦ integrable_empiricalAverage (hG n) f₁
    have hf₂_int := fun n ↦ integrable_empiricalAverage (hG n) f₂
    have hprod_int : ∀ n,
        Integrable (fun ω ↦ (G n ω).empiricalAverage f₁ * (G n ω).empiricalAverage f₂) Q :=
      fun n ↦ integrable_of_abs_le
        ((aemeasurable_empiricalAverage (hG n) f₁).mul (aemeasurable_empiricalAverage (hG n) f₂))
        fun ω ↦ by
          rw [abs_mul]; exact mul_le_mul (hbd f₁ _) (hbd f₂ _) (abs_nonneg _) (norm_nonneg _)
    let c₁ : ℝ := ∫ ω', f₁ (L ω') ∂Q'
    have hL₁ : |c₁| ≤ ‖f₁‖ := abs_integral_bcf_le_norm Q' L f₁
    have hm_abs : Filter.Tendsto (fun n ↦ ∫ ω, |(G n ω).empiricalAverage f₁ - c₁| ∂Q)
        Filter.atTop (nhds 0) := by
      refine tendsto_integral_of_tendstoInMeasure_bdd (B := 2 * ‖f₁‖)
        (fun n ↦ continuous_abs.comp_aestronglyMeasurable
          ((aemeasurable_empiricalAverage (hG n) f₁).sub
            stronglyMeasurable_const.aestronglyMeasurable))
        (fun n ω ↦ by rw [abs_abs]; exact (abs_sub _ _).trans (by linarith [hbd f₁ (G n ω), hL₁]))
        (by rw [abs_zero]; positivity) ?_
      rw [tendstoInMeasure_iff_dist]; intro ε hε
      simpa only [Real.dist_eq, sub_zero, abs_abs] using
        (tendstoInMeasure_iff_dist.mp (hprob f₁)) ε hε
    have hdiff_int : ∀ n,
        Integrable (fun ω ↦ ((G n ω).empiricalAverage f₁ - c₁) * (G n ω).empiricalAverage f₂)
          Q := fun n ↦ by
      rw [show (fun ω ↦ ((G n ω).empiricalAverage f₁ - c₁) * (G n ω).empiricalAverage f₂) =
        fun ω ↦ (G n ω).empiricalAverage f₁ * (G n ω).empiricalAverage f₂ -
          c₁ * (G n ω).empiricalAverage f₂ by funext ω; ring]
      exact (hprod_int n).sub ((hf₂_int n).const_mul c₁)
    have hdiff_tend : Filter.Tendsto
        (fun n ↦ ∫ ω, ((G n ω).empiricalAverage f₁ - c₁) * (G n ω).empiricalAverage f₂ ∂Q)
        Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      rcases eq_or_lt_of_le (norm_nonneg f₂) with hf₂0 | hf₂_pos
      · refine Filter.Eventually.of_forall fun n ↦ ?_
        have hz : ∀ ω, ((G n ω).empiricalAverage f₁ - c₁) * (G n ω).empiricalAverage f₂ = 0 :=
          fun ω ↦ by
            have h2 := hbd f₂ (G n ω); rw [← hf₂0, abs_le] at h2
            rw [show (G n ω).empiricalAverage f₂ = 0 by linarith, mul_zero]
        simp [hz, hε]
      · filter_upwards [(Metric.tendsto_nhds.mp hm_abs) (ε / ‖f₂‖) (div_pos hε hf₂_pos)]
          with n hn
        rw [Real.dist_eq, sub_zero] at hn ⊢
        have hle := integral_mono (hdiff_int n).abs
          (((hf₁_int n).sub (integrable_const c₁)).abs.mul_const ‖f₂‖) fun ω ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbd f₂ (G n ω)) (abs_nonneg _)
        rw [integral_mul_const] at hle
        rw [abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hn
        have hlt1 : (∫ ω, |(G n ω).empiricalAverage f₁ - c₁| ∂Q) * ‖f₂‖ < ε :=
          (mul_lt_mul_of_pos_right hn hf₂_pos).trans_eq (div_mul_cancel₀ _ hf₂_pos.ne')
        exact (abs_integral_le_integral_abs).trans_lt (hle.trans_lt hlt1)
    have hsum := hdiff_tend.add (((hprob.tendstoLocalWeakDist hG) f₂).const_mul c₁)
    have heq_fn : (fun n ↦ (∫ ω, ((G n ω).empiricalAverage f₁ - c₁) *
        (G n ω).empiricalAverage f₂ ∂Q) + c₁ * ∫ ω, (G n ω).empiricalAverage f₂ ∂Q) =
        fun n ↦ ∫ ω, (G n ω).empiricalAverage f₁ * (G n ω).empiricalAverage f₂ ∂Q :=
      funext fun n ↦ by
        rw [← integral_const_mul, ← integral_add (hdiff_int n) ((hf₂_int n).const_mul c₁)]
        exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
    rw [heq_fn, zero_add] at hsum; exact hsum
  · intro hmul h
    let c : ℝ := ∫ ω', h (L ω') ∂Q'
    refine (tendstoInMeasure_const_iff_sq_integral
      (fun n ↦ aemeasurable_empiricalAverage (hG n) h) (fun n ω ↦ hbd h (G n ω))
      (abs_integral_bcf_le_norm Q' L h)).mpr (tendsto_sq_sub_zero_of_moments
        (fun n ↦ aemeasurable_empiricalAverage (hG n) h) (fun n ω ↦ hbd h (G n ω)) ?_ ?_)
    · simpa only [MarkedFiniteGraphClass.empiricalAverage_const, mul_one,
        BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, probReal_univ,
        one_mul] using hmul h (BoundedContinuousFunction.const _ 1)
    · simpa only [sq] using hmul h h

private lemma tendsto_integral_distinctPair_sub_mul_zero {X : Type u} [PseudoMetricSpace X]
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {G : ℕ → Ω → MarkedFiniteGraphClass X} (hG : ∀ n, AEMeasurable (G n) Q)
    (hcard : ∀ K : ℕ, Filter.Tendsto (fun n ↦ Q {ω | (G n ω).card ≤ K}) Filter.atTop (nhds 0))
    (f₁ f₂ : MarkedRootedGraphClass X →ᵇ ℝ) :
    Filter.Tendsto (fun n ↦ (∫ ω, (G n ω).distinctPairAverage f₁ f₂ ∂Q) -
        (∫ ω, (G n ω).empiricalAverage f₁ * (G n ω).empiricalAverage f₂ ∂Q))
      Filter.atTop (nhds 0) := by
  have hbd_dp : ∀ g : MarkedFiniteGraphClass X, |g.distinctPairAverage f₁ f₂| ≤ ‖f₁‖ * ‖f₂‖ :=
    MarkedFiniteGraphClass.abs_distinctPairAverage_le f₁ f₂ (norm_nonneg _) (norm_nonneg _)
      (fun q ↦ by simpa [Real.norm_eq_abs] using f₁.norm_coe_le_norm q)
      (fun q ↦ by simpa [Real.norm_eq_abs] using f₂.norm_coe_le_norm q)
  have hbd_mul : ∀ g : MarkedFiniteGraphClass X,
      |g.empiricalAverage f₁ * g.empiricalAverage f₂| ≤ ‖f₁‖ * ‖f₂‖ := fun g ↦ by
    rw [abs_mul]
    exact mul_le_mul
      (MarkedFiniteGraphClass.abs_empiricalAverage_le f₁
        (fun q ↦ by simpa [Real.norm_eq_abs] using f₁.norm_coe_le_norm q) g)
      (MarkedFiniteGraphClass.abs_empiricalAverage_le f₂
        (fun q ↦ by simpa [Real.norm_eq_abs] using f₂.norm_coe_le_norm q) g)
      (abs_nonneg _) (norm_nonneg _)
  have heq_sub : ∀ n, Integrable (fun ω ↦ (G n ω).distinctPairAverage f₁ f₂) Q := fun n ↦
    integrable_of_abs_le
      (((MarkedFiniteGraphClass.continuous_distinctPairAverage f₁ f₂).aestronglyMeasurable
        ).comp_aemeasurable (hG n)) fun ω ↦ hbd_dp (G n ω)
  have heq_mul : ∀ n, Integrable (fun ω ↦
      (G n ω).empiricalAverage f₁ * (G n ω).empiricalAverage f₂) Q := fun n ↦
    integrable_of_abs_le
      ((aemeasurable_empiricalAverage (hG n) f₁).mul (aemeasurable_empiricalAverage (hG n) f₂))
      fun ω ↦ hbd_mul (G n ω)
  have hsplit : (fun n ↦ (∫ ω, (G n ω).distinctPairAverage f₁ f₂ ∂Q) -
      (∫ ω, (G n ω).empiricalAverage f₁ * (G n ω).empiricalAverage f₂ ∂Q)) =
      fun n ↦ ∫ ω, ((G n ω).distinctPairAverage f₁ f₂ -
        (G n ω).empiricalAverage f₁ * (G n ω).empiricalAverage f₂) ∂Q :=
    funext fun n ↦ (integral_sub (heq_sub n) (heq_mul n)).symm
  rw [hsplit, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (4 * ‖f₁‖ * ‖f₂‖ / ε)
  let K' := max 1 K
  obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp (hcard K')
    (ENNReal.ofReal (ε / (4 * (‖f₁‖ * ‖f₂‖ + 1)))) (ENNReal.ofReal_pos.mpr (by positivity))
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  let Gn' := (hG n).mk (G n); have hGn'_ae : G n =ᵐ[Q] Gn' := (hG n).ae_eq_mk
  let S : Set Ω := {ω | (Gn' ω).card ≤ K'}
  have hS : MeasurableSet S :=
    (MarkedFiniteGraphClass.continuous_card.measurable.comp (hG n).measurable_mk)
      (measurableSet_le measurable_id measurable_const)
  have hQS : Q.real S ≤ ε / (4 * (‖f₁‖ * ‖f₂‖ + 1)) := by
    have hEq : Q S = Q {ω | (G n ω).card ≤ K'} :=
      measure_congr (by filter_upwards [hGn'_ae] with ω hω; simp [S, hω])
    have hNn := hN n hn; rw [← hEq] at hNn
    rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hNn
  have hpt : ∀ᵐ ω ∂Q, |(G n ω).distinctPairAverage f₁ f₂ -
      (G n ω).empiricalAverage f₁ * (G n ω).empiricalAverage f₂| ≤
      ε / 2 + S.indicator (fun _ ↦ 2 * (‖f₁‖ * ‖f₂‖)) ω := by
    filter_upwards [hGn'_ae] with ω hω
    by_cases hmem : ω ∈ S
    · rw [Set.indicator_of_mem hmem]
      have := (abs_sub _ _).trans (add_le_add (hbd_dp (G n ω)) (hbd_mul (G n ω)))
      linarith [half_pos hε]
    · rw [Set.indicator_of_notMem hmem, add_zero]
      have hgt : K' < (G n ω).card := by rw [hω]; exact not_le.mp hmem
      have hle := MarkedFiniteGraphClass.abs_distinctPairAverage_sub_mul_empiricalAverage_le
        f₁ f₂ (fun q ↦ by simpa [Real.norm_eq_abs] using f₁.norm_coe_le_norm q)
        (fun q ↦ by simpa [Real.norm_eq_abs] using f₂.norm_coe_le_norm q) (G n ω) (by omega)
      have hcard_pos : (0 : ℝ) < (G n ω).card := Nat.cast_pos.mpr (by omega)
      have h1 : 4 * ‖f₁‖ * ‖f₂‖ < (G n ω).card * ε :=
        (div_lt_iff₀ hε).mp (hK.trans_le (Nat.cast_le.mpr (le_trans (le_max_right 1 K) hgt.le)))
      exact hle.trans ((div_lt_iff₀ hcard_pos).mpr (by linarith)).le
  exact abs_integral_tail_lt hS ((heq_sub n).sub (heq_mul n)) hε
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hpt hQS

/-- **Distinct-Pair Characterization of `TendstoLocalWeakProb` (Lacker–Ramanan–Wu Lemma 2.8)**:
if `∀ K, Q {ω | (G n ω).card ≤ K} → 0`, then `TendstoLocalWeakProb Q G Q' L` holds iff for all
bounded continuous `f₁, f₂`, `∫ ω, (G n ω).distinctPairAverage f₁ f₂ ∂Q` converges to
`(∫ ω', f₁ (L ω') ∂Q') * (∫ ω', f₂ (L ω') ∂Q')`. -/
theorem tendstoLocalWeakProb_iff_distinctPair {X : Type u} [PseudoMetricSpace X]
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {G : ℕ → Ω → MarkedFiniteGraphClass X} (hG : ∀ n, AEMeasurable (G n) Q)
    (hcard : ∀ K : ℕ, Filter.Tendsto (fun n ↦ Q {ω | (G n ω).card ≤ K}) Filter.atTop (nhds 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {Q' : Measure Ω'} [IsProbabilityMeasure Q']
    {L : Ω' → MarkedRootedGraphClass X} :
    TendstoLocalWeakProb Q G Q' L ↔
      ∀ f₁ f₂ : MarkedRootedGraphClass X →ᵇ ℝ,
        Filter.Tendsto (fun n ↦ ∫ ω, (G n ω).distinctPairAverage f₁ f₂ ∂Q) Filter.atTop
          (nhds ((∫ ω', f₁ (L ω') ∂Q') * (∫ ω', f₂ (L ω') ∂Q'))) := by
  rw [tendstoLocalWeakProb_iff_mul_empiricalAverage hG]
  refine forall₂_congr fun f₁ f₂ ↦ ?_
  have hdiff := tendsto_integral_distinctPair_sub_mul_zero hG hcard f₁ f₂
  exact ⟨fun h ↦ by simpa only [sub_add_cancel, zero_add] using hdiff.add h,
    fun h ↦ by simpa only [sub_sub_self, sub_zero] using h.sub hdiff⟩

/-! #### Varadarajan Countable Determining Class, Diagonal Subsequence, and Cycle Witness -/

private noncomputable def tentBall {E : Type*} [PseudoMetricSpace E]
    (d : ℕ → E) (i k : ℕ) (x : E) : ℝ :=
  min 1 (max 0 (1 - (k + 1 : ℝ) * Dist.dist x (d i)))

private lemma tentBall_lipschitz {E : Type*} [PseudoMetricSpace E] (d : ℕ → E) (i k : ℕ) :
    LipschitzWith (k + 1 : ℝ≥0) (tentBall d i k) := by
  have h1 : LipschitzWith (k + 1 : ℝ≥0) (fun z : E ↦ 1 - (k + 1 : ℝ) * Dist.dist z (d i)) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [Real.dist_eq, show (1 - (k + 1 : ℝ) * Dist.dist a (d i)) -
        (1 - (k + 1 : ℝ) * Dist.dist b (d i)) =
        -((k + 1 : ℝ) * (Dist.dist a (d i) - Dist.dist b (d i))) by ring,
        abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k + 1 : ℝ))]
      exact_mod_cast mul_le_mul_of_nonneg_left (abs_dist_sub_le a b (d i)) (by positivity)
  have h2 : LipschitzWith (k + 1 : ℝ≥0)
      (fun x ↦ min 1 (max 0 (1 - (k + 1 : ℝ) * Dist.dist x (d i)))) :=
    by simpa using (LipschitzWith.const 1).min ((LipschitzWith.const 0).max h1)
  exact h2

private noncomputable def tentList {E : Type*} [PseudoMetricSpace E]
    (d : ℕ → E) (L : List (ℕ × ℕ)) (x : E) : ℝ :=
  L.foldr (fun p acc ↦ max (tentBall d p.1 p.2 x) acc) 0

private lemma tentList_nonneg {E : Type*} [PseudoMetricSpace E] (d : ℕ → E)
    (L : List (ℕ × ℕ)) (x : E) : 0 ≤ tentList d L x := by
  induction L with
  | nil => exact le_rfl
  | cons _ _ ih => exact le_max_of_le_right ih

private lemma tentList_le_one {E : Type*} [PseudoMetricSpace E] (d : ℕ → E)
    (L : List (ℕ × ℕ)) (x : E) : tentList d L x ≤ 1 := by
  induction L with
  | nil => exact zero_le_one
  | cons p _ ih => exact max_le (min_le_left _ _) ih

private noncomputable def tentListLip (L : List (ℕ × ℕ)) : ℕ :=
  1 + L.foldr (fun p acc ↦ max (p.2 + 1) acc) 0

private lemma tentList_lipschitz {E : Type*} [PseudoMetricSpace E] (d : ℕ → E)
    (L : List (ℕ × ℕ)) : LipschitzWith (tentListLip L : ℝ≥0) (tentList d L) := by
  induction L with
  | nil => exact (LipschitzWith.const 0).weaken (by simp [tentListLip])
  | cons p ps ih =>
    have hp : LipschitzWith (tentListLip (p :: ps) : ℝ≥0) (tentBall d p.1 p.2) :=
      (tentBall_lipschitz d p.1 p.2).weaken (by
        exact_mod_cast (show p.2 + 1 ≤ tentListLip (p :: ps) by
          unfold tentListLip; simp only [List.foldr_cons]; omega))
    have hps : LipschitzWith (tentListLip (p :: ps) : ℝ≥0) (tentList d ps) :=
      ih.weaken (by
        exact_mod_cast (show tentListLip ps ≤ tentListLip (p :: ps) by
          unfold tentListLip; simp only [List.foldr_cons]; omega))
    change LipschitzWith (tentListLip (p :: ps) : ℝ≥0)
      (fun x ↦ max (tentBall d p.1 p.2 x) (tentList d ps x))
    simpa only [max_self] using hp.max hps

private lemma mem_tentList_le {E : Type*} [PseudoMetricSpace E] (d : ℕ → E)
    {L : List (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ L) (x : E) :
    tentBall d p.1 p.2 x ≤ tentList d L x := by
  induction L with
  | nil => simp at hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

private lemma tentList_mono_subset {E : Type*} [PseudoMetricSpace E] (d : ℕ → E)
    {L₁ L₂ : List (ℕ × ℕ)} (hsub : ∀ p ∈ L₁, p ∈ L₂) (x : E) :
    tentList d L₁ x ≤ tentList d L₂ x := by
  induction L₁ with
  | nil => exact tentList_nonneg d L₂ x
  | cons q qs ih =>
    exact max_le (mem_tentList_le d (hsub q (List.mem_cons_self ..)) x)
      (ih fun p hp ↦ hsub p (List.mem_cons_of_mem q hp))

private noncomputable def tentListBL1 {E : Type*} [PseudoMetricSpace E]
    (d : ℕ → E) (L : List (ℕ × ℕ)) : E →ᵇ ℝ :=
  let c : ℝ := (tentListLip L : ℝ)⁻¹
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ c * tentList d L x)
    ((tentList_lipschitz d L).continuous.const_mul c) 1 fun x ↦ by
      have hK : (1 : ℝ) ≤ (tentListLip L : ℝ) := by simp [tentListLip]
      have hK0 : (0 : ℝ) < (tentListLip L : ℝ) := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hK0),
        abs_of_nonneg (tentList_nonneg d L x)]
      exact (mul_le_mul_of_nonneg_left (tentList_le_one d L x) (by positivity)).trans
        (by rw [mul_one, inv_le_one_iff₀]; exact Or.inr hK)

private lemma tentListBL1_isBoundedLipschitzOne {E : Type*} [PseudoMetricSpace E]
    (d : ℕ → E) (L : List (ℕ × ℕ)) : IsBoundedLipschitzOne (tentListBL1 d L) := by
  refine ⟨fun x ↦ ?_, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  · have hle : ∀ x : E, ‖(tentListLip L : ℝ)⁻¹ * tentList d L x‖ ≤ 1 := fun x ↦ by
      have hK : (1 : ℝ) ≤ (tentListLip L : ℝ) := by simp only [tentListLip]; norm_cast; omega
      have hK0 : (0 : ℝ) < (tentListLip L : ℝ) := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hK0),
        abs_of_nonneg (tentList_nonneg d L x)]
      exact (mul_le_mul_of_nonneg_left (tentList_le_one d L x) (by positivity)).trans
        (by rw [mul_one, inv_le_one_iff₀]; exact Or.inr hK)
    simpa [Real.norm_eq_abs] using (tentListBL1 d L).norm_coe_le_norm x |>.trans
      (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ zero_le_one hle)
  · have hK0 : (0 : ℝ) < (tentListLip L : ℝ) := by simp only [tentListLip]; positivity
    have hlip := (tentList_lipschitz d L).dist_le_mul x y
    simp only [tentListBL1, BoundedContinuousFunction.coe_ofNormedAddCommGroup, NNReal.coe_one,
      one_mul, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hK0)]
    calc (tentListLip L : ℝ)⁻¹ * |tentList d L x - tentList d L y|
        ≤ (tentListLip L : ℝ)⁻¹ * ((tentListLip L : ℝ) * Dist.dist x y) :=
          mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hlip) (by positivity)
      _ = Dist.dist x y := inv_mul_cancel_left₀ hK0.ne' _

/-- Countable Varadarajan determining sequence of `IsBoundedLipschitzOne` observables on a
separable `MarkedRootedGraphClass X`. -/
noncomputable def varadarajanDeterminingSeq (X : Type u) [PseudoMetricSpace X]
    [TopologicalSpace.SeparableSpace (MarkedRootedGraphClass X)] (m : ℕ) :
    MarkedRootedGraphClass X →ᵇ ℝ :=
  let _ := Classical.dec
  if hne : Nonempty (MarkedRootedGraphClass X) then
    let _ := hne
    tentListBL1 (TopologicalSpace.denseSeq (MarkedRootedGraphClass X))
      ((Encodable.decode₂ (List (ℕ × ℕ)) m).getD [])
  else 0

/-- Every function in `varadarajanDeterminingSeq X` satisfies `IsBoundedLipschitzOne`. -/
theorem varadarajanDeterminingSeq_isBoundedLipschitzOne (X : Type u) [PseudoMetricSpace X]
    [TopologicalSpace.SeparableSpace (MarkedRootedGraphClass X)] (m : ℕ) :
    IsBoundedLipschitzOne (varadarajanDeterminingSeq X m) := by
  classical
  unfold varadarajanDeterminingSeq
  split_ifs with hne
  · exact tentListBL1_isBoundedLipschitzOne _ _
  · exact ⟨fun _ ↦ by norm_num, (LipschitzWith.const 0).weaken zero_le_one⟩

/-- **Varadarajan Countable Determining Class Theorem**: on a separable
`MarkedRootedGraphClass X`, a sequence of probability measures `ν n` converges weakly to `μ` iff
expectations converge along `varadarajanDeterminingSeq X`. -/
theorem tendsto_probabilityMeasure_iff_forall_varadarajan {X : Type u} [PseudoMetricSpace X]
    [TopologicalSpace.SeparableSpace (MarkedRootedGraphClass X)]
    {ν : ℕ → ProbabilityMeasure (MarkedRootedGraphClass X)}
    {μ : ProbabilityMeasure (MarkedRootedGraphClass X)} :
    Filter.Tendsto ν Filter.atTop (nhds μ) ↔
      ∀ m : ℕ, Filter.Tendsto
        (fun n ↦ ∫ q, varadarajanDeterminingSeq X m q ∂(ν n : Measure _))
        Filter.atTop
        (nhds (∫ q, varadarajanDeterminingSeq X m q ∂(μ : Measure _))) := by
  constructor
  · intro h m; exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h) _
  · intro hvar
    classical
    have hne : Nonempty (MarkedRootedGraphClass X) := by
      by_contra hE; rw [not_nonempty_iff] at hE
      have h1 : (μ : Measure (MarkedRootedGraphClass X)) Set.univ = 1 := measure_univ
      rw [Set.eq_empty_of_isEmpty (Set.univ : Set _), measure_empty] at h1
      exact zero_ne_one h1
    let _ := hne
    let d := TopologicalSpace.denseSeq (MarkedRootedGraphClass X)
    have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq _
    have hlist_conv : ∀ L : List (ℕ × ℕ), Filter.Tendsto
        (fun n ↦ ∫ q, tentList d L q ∂(ν n : Measure _)) Filter.atTop
        (nhds (∫ q, tentList d L q ∂(μ : Measure _))) := fun L ↦ by
      obtain ⟨m, hm⟩ : ∃ m, (Encodable.decode₂ (List (ℕ × ℕ)) m).getD [] = L :=
        ⟨Encodable.encode L, by simp [Encodable.decode₂_encode]⟩
      have heq_fn : ∀ ρ : ProbabilityMeasure (MarkedRootedGraphClass X),
          (tentListLip L : ℝ) * ∫ q, varadarajanDeterminingSeq X m q ∂(ρ : Measure _) =
            ∫ q, tentList d L q ∂(ρ : Measure _) := fun ρ ↦ by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
        simp only [varadarajanDeterminingSeq, hne, ↓reduceDIte, hm, tentListBL1,
          BoundedContinuousFunction.coe_ofNormedAddCommGroup]
        exact mul_inv_cancel_left₀ (by simp only [tentListLip]; positivity) _
      simpa only [heq_fn] using (hvar m).const_mul (tentListLip L : ℝ)
    refine tendsto_of_forall_isOpen_le_liminf' fun U hU ↦ ?_
    let subList : ℕ → List (ℕ × ℕ) := fun N ↦
      ((List.range N).map Nat.unpair).filter fun p ↦ Metric.ball (d p.1) ((p.2 + 1 : ℝ)⁻¹) ⊆ U
    let fN : ℕ → MarkedRootedGraphClass X → ℝ := fun N q ↦ tentList d (subList N) q
    have hfN_nn : ∀ N q, 0 ≤ fN N q := fun N q ↦ tentList_nonneg d (subList N) q
    have hfN_le1 : ∀ N q, fN N q ≤ 1 := fun N q ↦ tentList_le_one d (subList N) q
    have hfN_zero : ∀ N q, q ∉ U → fN N q = 0 := fun N q hqU ↦ by
      have hmem : ∀ p ∈ subList N, tentBall d p.1 p.2 q = 0 := fun p hp ↦ by
        simp only [subList, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq] at hp
        have hnot : q ∉ Metric.ball (d p.1) ((p.2 + 1 : ℝ)⁻¹) := fun hm ↦ hqU (hp.2 hm)
        rw [Metric.mem_ball, not_lt] at hnot
        have hmul : 1 ≤ (p.2 + 1 : ℝ) * Dist.dist q (d p.1) := by
          calc 1 = (p.2 + 1 : ℝ) * (p.2 + 1 : ℝ)⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
            _ ≤ (p.2 + 1 : ℝ) * Dist.dist q (d p.1) :=
                mul_le_mul_of_nonneg_left hnot (by positivity)
        have hle : 1 - (p.2 + 1 : ℝ) * Dist.dist q (d p.1) ≤ 0 := by linarith
        simp only [tentBall, max_eq_left hle, min_eq_right zero_le_one]
      dsimp only [fN, tentList]; generalize subList N = ps at hmem
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        rw [List.foldr_cons, hmem p (List.mem_cons_self ..),
          ih fun r hr ↦ hmem r (List.mem_cons_of_mem p hr), max_self]
    have hfN_le_ind : ∀ N q, ENNReal.ofReal (fN N q) ≤ U.indicator 1 q := fun N q ↦ by
      by_cases hqU : q ∈ U
      · rw [Set.indicator_of_mem hqU, Pi.one_apply, ENNReal.ofReal_le_one]; exact hfN_le1 N q
      · rw [Set.indicator_of_notMem hqU, hfN_zero N q hqU, ENNReal.ofReal_zero]
    have hfN_mono : ∀ N₁ N₂, N₁ ≤ N₂ → ∀ q, fN N₁ q ≤ fN N₂ q := fun N₁ N₂ hN q ↦
      tentList_mono_subset d (fun p hp ↦ by
        simp only [subList, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
          at hp ⊢
        obtain ⟨⟨j, hj, rfl⟩, hsub⟩ := hp; exact ⟨⟨j, hj.trans_le hN, rfl⟩, hsub⟩) q
    have hfN_lim : ∀ q ∈ U, Filter.Tendsto (fun N ↦ fN N q) Filter.atTop (nhds 1) :=
      fun q hqU ↦ by
        rw [Metric.tendsto_nhds]; intro ε hε
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU q hqU
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hr)
        have hkpos : (0 : ℝ) < k + 1 := by positivity
        obtain ⟨i, hi⟩ := hd.exists_dist_lt q (lt_min (mul_pos hε (inv_pos.mpr hkpos))
          (inv_pos.mpr hkpos))
        have hsub_ball : Metric.ball (d i) ((k + 1 : ℝ)⁻¹) ⊆ U := fun y hy ↦ by
          refine hball ?_; rw [Metric.mem_ball] at hy ⊢
          have htri := dist_triangle y (d i) q
          have hdiq : Dist.dist (d i) q < (k + 1 : ℝ)⁻¹ := by
            rw [_root_.dist_comm]; exact hi.trans_le (min_le_right _ _)
          have hk_lt : (k + 1 : ℝ)⁻¹ < r / 2 := by simpa [one_div] using hk
          linarith
        refine Filter.eventually_atTop.mpr ⟨Nat.pair i k + 1, fun N hN ↦ ?_⟩
        have hmem : (i, k) ∈ subList N := by
          simp only [subList, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
          exact ⟨⟨Nat.pair i k, by omega, Nat.unpair_pair i k⟩, hsub_ball⟩
        have h1 : (k + 1 : ℝ) * Dist.dist q (d i) < ε := by
          have hdi : Dist.dist q (d i) < ε * (k + 1 : ℝ)⁻¹ := hi.trans_le (min_le_left _ _)
          calc (k + 1 : ℝ) * Dist.dist q (d i)
              < (k + 1 : ℝ) * (ε * (k + 1 : ℝ)⁻¹) := mul_lt_mul_of_pos_left hdi hkpos
            _ = ε := by rw [← mul_assoc, mul_comm (k + 1 : ℝ) ε, mul_assoc,
                mul_inv_cancel₀ hkpos.ne', mul_one]
        have hfN_ge : 1 - ε < fN N q :=
          (lt_min (by linarith) (lt_max_of_lt_right (by linarith))).trans_le
            (mem_tentList_le d hmem q)
        have hfN_le := hfN_le1 N q
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have hfN_int : ∀ (N : ℕ) (ρ : ProbabilityMeasure (MarkedRootedGraphClass X)),
        Integrable (fN N) (ρ : Measure _) := fun N _ ↦
      integrable_of_abs_le ((tentList_lipschitz d (subList N)).continuous.aestronglyMeasurable)
        fun q ↦ by rw [abs_of_nonneg (hfN_nn N q)]; exact hfN_le1 N q
    have hstep_N : ∀ N : ℕ, ENNReal.ofReal (∫ q, fN N q ∂(μ : Measure _)) ≤
        Filter.liminf (fun n ↦ (ν n : Measure _) U) Filter.atTop := fun N ↦ by
      have hle_n : ∀ n, ENNReal.ofReal (∫ q, fN N q ∂(ν n : Measure _)) ≤ (ν n : Measure _) U :=
        fun n ↦ by
          rw [ofReal_integral_eq_lintegral_ofReal (hfN_int N (ν n))
            (Filter.Eventually.of_forall (hfN_nn N))]
          exact (lintegral_mono (hfN_le_ind N)).trans_eq (lintegral_indicator_one hU.measurableSet)
      have htend := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hlist_conv (subList N))
      rw [← htend.liminf_eq]; exact Filter.liminf_le_liminf (Filter.Eventually.of_forall hle_n)
    have hl_lim : Filter.Tendsto (fun N ↦ ENNReal.ofReal (∫ q, fN N q ∂(μ : Measure _)))
        Filter.atTop (nhds ((μ : Measure _) U)) := by
      have heq_lint : (fun N ↦ ENNReal.ofReal (∫ q, fN N q ∂(μ : Measure _))) =
          fun N ↦ ∫⁻ q, ENNReal.ofReal (fN N q) ∂(μ : Measure _) := funext fun N ↦
        ofReal_integral_eq_lintegral_ofReal (hfN_int N μ) (Filter.Eventually.of_forall (hfN_nn N))
      rw [heq_lint, ← lintegral_indicator_one hU.measurableSet]
      refine lintegral_tendsto_of_tendsto_of_monotone
        (fun N ↦ ((tentList_lipschitz d (subList N)).continuous.measurable.ennreal_ofReal
          ).aemeasurable)
        (Filter.Eventually.of_forall fun q _ _ hle ↦ ENNReal.ofReal_le_ofReal (hfN_mono _ _ hle q))
        (Filter.Eventually.of_forall fun q ↦ ?_)
      by_cases hqU : q ∈ U
      · rw [Set.indicator_of_mem hqU, Pi.one_apply, ← ENNReal.ofReal_one]
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hfN_lim q hqU)
      · rw [Set.indicator_of_notMem hqU]
        simp only [hfN_zero _ q hqU, ENNReal.ofReal_zero, tendsto_const_nhds]
    exact le_of_tendsto hl_lim (Filter.Eventually.of_forall hstep_N)

private lemma exists_subseq_tendstoLocalWeakAE_of_varadarajan {X : Type u} [PseudoMetricSpace X]
    [TopologicalSpace.SeparableSpace (MarkedRootedGraphClass X)]
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {G : ℕ → Ω → MarkedFiniteGraphClass X}
    {Ω' : Type*} [MeasurableSpace Ω'] {Q' : Measure Ω'} [IsProbabilityMeasure Q']
    {L : Ω' → MarkedRootedGraphClass X} (hL : AEMeasurable L Q')
    (hvar : ∀ m : ℕ, TendstoInMeasure Q
      (fun n ω ↦ (G n ω).empiricalAverage (varadarajanDeterminingSeq X m)) Filter.atTop
      (fun _ ↦ ∫ ω', varadarajanDeterminingSeq X m (L ω') ∂Q')) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      (∀ᵐ ω ∂Q, ∀ h : MarkedRootedGraphClass X →ᵇ ℝ,
        Filter.Tendsto (fun j ↦ (G (ns j) ω).empiricalAverage h) Filter.atTop
          (nhds (∫ ω', h (L ω') ∂Q'))) ∧
      TendstoLocalWeakAE Q (fun j ↦ G (ns j)) Q' L := by
  let H := varadarajanDeterminingSeq X; let c : ℕ → ℝ := fun m ↦ ∫ ω', H m (L ω') ∂Q'
  have hev : ∀ k : ℕ, ∀ᶠ n in Filter.atTop, ∀ m ≤ k,
      Q {ω | (k + 1 : ℝ)⁻¹ ≤ Dist.dist ((G n ω).empiricalAverage (H m)) (c m)} ≤
        (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := fun k ↦ by
    have hfin : ∀ m ∈ Finset.range (k + 1), ∀ᶠ n in Filter.atTop,
        Q {ω | (k + 1 : ℝ)⁻¹ ≤ Dist.dist ((G n ω).empiricalAverage (H m)) (c m)} ≤
          (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := fun m _ ↦
      Filter.eventually_atTop.mpr (ENNReal.tendsto_atTop_zero.mp
        ((tendstoInMeasure_iff_dist.mp (hvar m)) (k + 1 : ℝ)⁻¹ (by positivity))
        ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) (ENNReal.pow_pos (by norm_num) _))
    filter_upwards [(Filter.eventually_all_finset (Finset.range (k + 1))).mpr hfin] with n hn m hm
    exact hn m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  obtain ⟨ns, hns_mono, hns⟩ := Filter.extraction_forall_of_eventually hev
  have hae_m : ∀ m : ℕ, ∀ᵐ ω ∂Q, Filter.Tendsto
      (fun j ↦ (G (ns j) ω).empiricalAverage (H m)) Filter.atTop (nhds (c m)) := fun m ↦ by
    let A : ℕ → Set Ω := fun j ↦
      {ω | (j + 1 : ℝ)⁻¹ ≤ Dist.dist ((G (ns j) ω).empiricalAverage (H m)) (c m)}
    have hlimsup : Q (Filter.limsup A Filter.atTop) = 0 := by
      rw [← Filter.limsup_nat_add A m]
      refine measure_limsup_atTop_eq_zero ?_
      have hle : ∑' k : ℕ, Q (A (k + m)) ≤ ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k :=
        tsum_le_tsum fun k ↦ (hns (k + m) m (Nat.le_add_left m k)).trans
          (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega))
      refine ne_top_of_le_ne_top ?_ hle; rw [ENNReal.tsum_geometric]; norm_num
    have h0 : ∀ᵐ ω ∂Q, ω ∉ Filter.limsup A Filter.atTop := by
      rw [MeasureTheory.ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hlimsup
    filter_upwards [h0] with ω hω
    rw [Filter.limsup_eq_iInf_iSup_of_nat', Set.iInf_eq_iInter, Set.mem_iInter, not_forall] at hω
    obtain ⟨N, hN⟩ := hω; rw [Set.iSup_eq_iUnion, Set.mem_iUnion, not_exists] at hN
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero'
      (Filter.Eventually.of_forall fun _ ↦ dist_nonneg) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat)
    refine Filter.eventually_atTop.mpr ⟨N, fun j hj ↦ ?_⟩
    have hj' := hN (j - N); rw [Nat.sub_add_cancel hj] at hj'
    rw [one_div]; exact (not_le.mp hj').le
  have hae_all : ∀ᵐ ω ∂Q, ∀ h : MarkedRootedGraphClass X →ᵇ ℝ, Filter.Tendsto
      (fun j ↦ (G (ns j) ω).empiricalAverage h) Filter.atTop (nhds (∫ ω', h (L ω') ∂Q')) := by
    filter_upwards [ae_all_iff.mpr hae_m] with ω hω
    let ν : ℕ → ProbabilityMeasure (MarkedRootedGraphClass X) := fun j ↦
      ⟨(G (ns j) ω).empiricalMeasure, inferInstance⟩
    let μ : ProbabilityMeasure (MarkedRootedGraphClass X) :=
      ⟨Q'.map L, (Measure.isProbabilityMeasure_map_iff hL).mpr inferInstance⟩
    have hν : Filter.Tendsto ν Filter.atTop (nhds μ) := by
      refine tendsto_probabilityMeasure_iff_forall_varadarajan.mpr fun m ↦ ?_
      have heq_n : (fun j ↦ ∫ q, H m q ∂(ν j : Measure _)) =
          fun j ↦ (G (ns j) ω).empiricalAverage (H m) :=
        funext fun j ↦ (G (ns j) ω).integral_empiricalMeasure (H m).continuous
      have hμ_eq : ∫ q, H m q ∂(μ : Measure _) = ∫ ω', H m (L ω') ∂Q' :=
        integral_map hL (H m).continuous.aestronglyMeasurable
      rw [heq_n, hμ_eq]; exact hω m
    intro h
    have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν) h
    have heq_n : (fun j ↦ ∫ q, h q ∂(ν j : Measure _)) =
        fun j ↦ (G (ns j) ω).empiricalAverage h :=
      funext fun j ↦ (G (ns j) ω).integral_empiricalMeasure h.continuous
    have hμ_eq : ∫ q, h q ∂(μ : Measure _) = ∫ ω', h (L ω') ∂Q' :=
      integral_map hL h.continuous.aestronglyMeasurable
    rwa [heq_n, hμ_eq] at ht
  exact ⟨ns, hns_mono, hae_all, fun h ↦ hae_all.mono fun _ hω ↦ hω h⟩

/-- **Cantor Diagonal A.S. Subsequence from Local Weak Convergence in Probability**: under
`[TopologicalSpace.SeparableSpace (MarkedRootedGraphClass X)]`, any sequence converging locally
weakly in probability admits a strictly increasing subsequence converging almost surely. -/
theorem exists_subseq_tendstoLocalWeakAE_of_tendstoLocalWeakProb {X : Type u} [PseudoMetricSpace X]
    [TopologicalSpace.SeparableSpace (MarkedRootedGraphClass X)]
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {G : ℕ → Ω → MarkedFiniteGraphClass X}
    {Ω' : Type*} [MeasurableSpace Ω'] {Q' : Measure Ω'} [IsProbabilityMeasure Q']
    {L : Ω' → MarkedRootedGraphClass X} (hL : AEMeasurable L Q')
    (hprob : TendstoLocalWeakProb Q G Q' L) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      (∀ᵐ ω ∂Q, ∀ h : MarkedRootedGraphClass X →ᵇ ℝ,
        Filter.Tendsto (fun j ↦ (G (ns j) ω).empiricalAverage h) Filter.atTop
          (nhds (∫ ω', h (L ω') ∂Q'))) ∧
      TendstoLocalWeakAE Q (fun j ↦ G (ns j)) Q' L :=
  exists_subseq_tendstoLocalWeakAE_of_varadarajan hL fun m ↦ hprob (varadarajanDeterminingSeq X m)

/-- **Distinct-Pair $\mathrm{BL}_1$ Characterization of `TendstoLocalWeakProb`**: under
`[TopologicalSpace.SeparableSpace (MarkedRootedGraphClass X)]` and diverging graph sizes,
`TendstoLocalWeakProb Q G Q' L` holds iff the distinct-pair expectation factorization holds for
all `f₁, f₂` satisfying `IsBoundedLipschitzOne`. -/
theorem tendstoLocalWeakProb_iff_distinctPair_isBoundedLipschitzOne {X : Type u}
    [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace (MarkedRootedGraphClass X)]
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {G : ℕ → Ω → MarkedFiniteGraphClass X} (hG : ∀ n, AEMeasurable (G n) Q)
    (hcard : ∀ K : ℕ, Filter.Tendsto (fun n ↦ Q {ω | (G n ω).card ≤ K}) Filter.atTop (nhds 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {Q' : Measure Ω'} [IsProbabilityMeasure Q']
    {L : Ω' → MarkedRootedGraphClass X} (hL : AEMeasurable L Q') :
    TendstoLocalWeakProb Q G Q' L ↔
      ∀ f₁ f₂ : MarkedRootedGraphClass X → ℝ,
        IsBoundedLipschitzOne f₁ → IsBoundedLipschitzOne f₂ →
        Filter.Tendsto (fun n ↦ ∫ ω, (G n ω).distinctPairAverage f₁ f₂ ∂Q) Filter.atTop
          (nhds ((∫ ω', f₁ (L ω') ∂Q') * (∫ ω', f₂ (L ω') ∂Q'))) := by
  constructor
  · intro hprob f₁ f₂ hf₁ hf₂
    have h1 := (tendstoLocalWeakProb_iff_distinctPair hG hcard).mp hprob
      hf₁.toBoundedContinuousFunction hf₂.toBoundedContinuousFunction
    have heq₁ : ⇑hf₁.toBoundedContinuousFunction = f₁ :=
      funext hf₁.coe_toBoundedContinuousFunction
    have heq₂ : ⇑hf₂.toBoundedContinuousFunction = f₂ :=
      funext hf₂.coe_toBoundedContinuousFunction
    rwa [heq₁, heq₂] at h1
  · intro hBL
    have hmul_bl : ∀ f₁ f₂ : MarkedRootedGraphClass X → ℝ,
        IsBoundedLipschitzOne f₁ → IsBoundedLipschitzOne f₂ →
        Filter.Tendsto
          (fun n ↦ ∫ ω, (G n ω).empiricalAverage f₁ * (G n ω).empiricalAverage f₂ ∂Q)
          Filter.atTop (nhds ((∫ ω', f₁ (L ω') ∂Q') * (∫ ω', f₂ (L ω') ∂Q'))) := by
      intro f₁ f₂ hf₁ hf₂
      have hdiff := tendsto_integral_distinctPair_sub_mul_zero hG hcard
        hf₁.toBoundedContinuousFunction hf₂.toBoundedContinuousFunction
      have heq₁ : ⇑hf₁.toBoundedContinuousFunction = f₁ :=
        funext hf₁.coe_toBoundedContinuousFunction
      have heq₂ : ⇑hf₂.toBoundedContinuousFunction = f₂ :=
        funext hf₂.coe_toBoundedContinuousFunction
      rw [heq₁, heq₂] at hdiff
      simpa only [sub_sub_self, sub_zero] using (hBL f₁ f₂ hf₁ hf₂).sub hdiff
    have hconst1 : IsBoundedLipschitzOne (fun _ : MarkedRootedGraphClass X ↦ (1 : ℝ)) :=
      ⟨fun _ ↦ by norm_num, (LipschitzWith.const 1).weaken zero_le_one⟩
    have hvar_in_meas : ∀ m : ℕ, TendstoInMeasure Q
        (fun n ω ↦ (G n ω).empiricalAverage (varadarajanDeterminingSeq X m)) Filter.atTop
        (fun _ ↦ ∫ ω', varadarajanDeterminingSeq X m (L ω') ∂Q') := fun m ↦ by
      let f := varadarajanDeterminingSeq X m
      have hf := varadarajanDeterminingSeq_isBoundedLipschitzOne X m
      have hbd_f : ∀ n ω, |(G n ω).empiricalAverage f| ≤ ‖f‖ := fun n ω ↦
        MarkedFiniteGraphClass.abs_empiricalAverage_le f
          (fun q ↦ by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm q) _
      refine (tendstoInMeasure_const_iff_sq_integral
        (fun n ↦ aemeasurable_empiricalAverage (hG n) f) hbd_f
        (abs_integral_bcf_le_norm Q' L f)).mpr (tendsto_sq_sub_zero_of_moments
          (fun n ↦ aemeasurable_empiricalAverage (hG n) f) hbd_f ?_ ?_)
      · simpa only [MarkedFiniteGraphClass.empiricalAverage_const, mul_one,
          integral_const, smul_eq_mul, probReal_univ, one_mul] using
          hmul_bl f (fun _ ↦ 1) hf hconst1
      · simpa only [sq] using hmul_bl f f hf hf
    intro h
    by_contra hnot
    rw [tendstoInMeasure_iff_dist] at hnot; push Not at hnot
    obtain ⟨ε, hε, hntend⟩ := hnot; rw [ENNReal.tendsto_atTop_zero] at hntend; push Not at hntend
    obtain ⟨δ, hδ, hfreq⟩ := hntend
    obtain ⟨ms, hms_mono, hms⟩ :=
      Filter.extraction_of_frequently_atTop (Filter.frequently_atTop.mpr hfreq)
    have hvar_sub : ∀ m : ℕ, TendstoInMeasure Q
        (fun j ω ↦ (G (ms j) ω).empiricalAverage (varadarajanDeterminingSeq X m)) Filter.atTop
        (fun _ ↦ ∫ ω', varadarajanDeterminingSeq X m (L ω') ∂Q') := fun m ↦ by
      rw [tendstoInMeasure_iff_dist]; intro r hr
      exact (tendstoInMeasure_iff_dist.mp (hvar_in_meas m) r hr).comp hms_mono.tendsto_atTop
    obtain ⟨ns, _, _, hsub_ae⟩ := exists_subseq_tendstoLocalWeakAE_of_varadarajan hL hvar_sub
    have hlt_ev := (ENNReal.tendsto_atTop_zero.mp ((tendstoInMeasure_iff_dist.mp
      ((hsub_ae.tendstoLocalWeakProb (fun j ↦ hG (ms (ns j)))) h)) ε hε)) δ hδ
    obtain ⟨N, hN⟩ := hlt_ev
    exact (lt_of_le_of_lt (hN N le_rfl) (hms (ns N))).false

/-! #### Cycle Graph to Integer Line Graph Witness -/

private def intToFin {n : ℕ} (k : ℤ) : Fin (n + 3) :=
  ⟨Int.toNat (k % (↑n + 3 : ℤ)), by
    have _ : 0 ≤ k % (↑n + 3 : ℤ) := Int.emod_nonneg k (by positivity)
    have _ : k % (↑n + 3 : ℤ) < (↑n + 3 : ℤ) := Int.emod_lt_of_pos k (by positivity)
    omega⟩

private lemma intToFin_zero (n : ℕ) : intToFin (n := n) 0 = 0 := by ext; simp [intToFin]

private lemma intToFin_add {n : ℕ} (a b : ℤ) :
    intToFin (n := n) (a + b) = intToFin a + intToFin b := by
  ext; simp only [intToFin, Fin.val_add]
  have ha := Int.emod_nonneg a (by positivity : (↑n + 3 : ℤ) ≠ 0)
  have hb := Int.emod_nonneg b (by positivity : (↑n + 3 : ℤ) ≠ 0)
  have hab := Int.emod_nonneg (a + b) (by positivity : (↑n + 3 : ℤ) ≠ 0)
  zify; rw [Int.toNat_of_nonneg hab, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]
  exact Int.add_emod a b (↑n + 3)

private lemma intToFin_sub {n : ℕ} (a b : ℤ) :
    intToFin (n := n) (a - b) = intToFin a - intToFin b :=
  eq_sub_of_add_eq (by rw [← intToFin_add, sub_add_cancel])

private lemma intToFin_one (n : ℕ) : intToFin (n := n) 1 = 1 := by
  ext; simp only [intToFin, Fin.val_one']
  rw [Int.emod_eq_of_lt (by positivity) (by omega)]; rfl

private lemma intToFin_eq_zero_iff {n : ℕ} (a : ℤ) :
    intToFin (n := n) a = 0 ↔ (↑n + 3 : ℤ) ∣ a := by
  rw [Fin.ext_iff, Fin.val_zero]
  have ha := Int.emod_nonneg a (by positivity : (↑n + 3 : ℤ) ≠ 0)
  exact ⟨fun h ↦ Int.dvd_of_emod_eq_zero
      (by rw [← Int.toNat_of_nonneg ha]; exact congrArg Nat.cast h),
    fun h ↦ by simp only [intToFin, Int.emod_eq_zero_of_dvd h]; rfl⟩

private lemma cycleGraph_walk_lift {n : ℕ} {v u : Fin (n + 3)}
    (p : (cycleGraph (n + 3)).Walk v u) :
    ∃ k : ℤ, k.natAbs ≤ p.length ∧ v + intToFin k = u := by
  induction p with
  | nil => exact ⟨0, by simp, by simp [intToFin_zero]⟩
  | @cons a b c hab rest ih =>
    obtain ⟨k, hk, hsum⟩ := ih
    rw [cycleGraph_adj] at hab
    have hlen : (Walk.cons hab rest).length = rest.length + 1 := rfl
    rw [hlen]
    rcases hab with h | h
    · refine ⟨k - 1, by omega, ?_⟩
      have hba : a = b + 1 := by rw [eq_add_of_sub_eq h]; exact add_comm 1 b
      rw [← hsum, hba, intToFin_sub, intToFin_one]; abel
    · refine ⟨k + 1, by omega, ?_⟩
      have hba : b = a + 1 := by rw [eq_add_of_sub_eq h]; exact add_comm 1 a
      rw [← hsum, hba, intToFin_add, intToFin_one]; abel

/-- For `2 * r + 2 ≤ n + 3` and every vertex `v` of `cycleGraph (n + 3)`, the closed `r`-ball
around `v` in `cycleGraph (n + 3)` coincides with the closed `r`-ball around `0` in
`SimpleGraph.intLineGraph`. -/
theorem ball_rootedComponent_cycleGraph_eq {n r : ℕ} (hr : 2 * r + 2 ≤ n + 3) (v : Fin (n + 3)) :
    ((cycleGraph (n + 3)).rootedComponent v).ball r =
      (CountableRootedGraphClass.mk intLineGraph connected_intLineGraph 0).ball r := by
  rw [rootedComponent_def, ball_markedComponent, CountableRootedGraphClass.mk_def,
    MarkedRootedGraphClass.ball_mk, MarkedRootedGraphClass.mk_eq_iff]
  let f : intLineGraph →g cycleGraph (n + 3) :=
    { toFun := fun k ↦ v + intToFin k
      map_rel' := @fun a b hab ↦ by
        rw [intLineGraph_adj, abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hab
        rw [cycleGraph_adj]
        rcases hab with h | h
        · left; rw [show a = b + 1 by omega, intToFin_add, intToFin_one]; abel
        · right; rw [show b = a + 1 by omega, intToFin_add, intToFin_one]; abel }
  have hf_mem : ∀ u : intLineGraph.metricBall 0 r,
      f u.1 ∈ (cycleGraph (n + 3)).metricBall v r := fun u ↦ by
    rw [mem_metricBall_iff]
    have h0 : f 0 = v := by simp [f, intToFin_zero]
    calc (cycleGraph (n + 3)).edist v (f u.1)
        = (cycleGraph (n + 3)).edist (f 0) (f u.1) := by rw [h0]
      _ ≤ intLineGraph.edist 0 u.1 := f.edist_le 0 u.1
      _ ≤ (r : ℕ∞) := mem_metricBall_iff.mp u.2
  have hnatAbs_le : ∀ u : intLineGraph.metricBall 0 r, u.1.natAbs ≤ r := fun u ↦ by
    have hu := mem_metricBall_iff.mp u.2
    rw [edist_intLineGraph, zero_sub, Int.natAbs_neg, Nat.cast_le] at hu; exact hu
  have hex_lift : ∀ w : (cycleGraph (n + 3)).metricBall v r,
      ∃ u : intLineGraph.metricBall 0 r, f u.1 = w.1 := fun w ↦ by
    obtain ⟨p, hp⟩ := mem_metricBall_iff_exists_walk.mp w.2
    obtain ⟨k, hk, heq⟩ := cycleGraph_walk_lift p
    refine ⟨⟨k, mem_metricBall_iff.mpr ?_⟩, heq⟩
    rw [edist_intLineGraph, zero_sub, Int.natAbs_neg, Nat.cast_le]; exact hk.trans hp
  let invF : (cycleGraph (n + 3)).metricBall v r → intLineGraph.metricBall 0 r :=
    fun w ↦ (hex_lift w).choose
  have hfin_int : ∀ a : ℤ, intToFin (n := n) a = 0 → a.natAbs ≤ 2 * r + 1 → a = 0 :=
    fun a hab ha ↦ by
      rw [intToFin_eq_zero_iff] at hab
      by_contra ha0; have hle := Int.natAbs_le_of_dvd_ne_zero hab ha0; omega
  have hleft : ∀ u : intLineGraph.metricBall 0 r, invF ⟨f u.1, hf_mem u⟩ = u := fun u ↦ by
    have hspec := (hex_lift ⟨f u.1, hf_mem u⟩).choose_spec
    have hdiff : intToFin (n := n) ((invF ⟨f u.1, hf_mem u⟩).1 - u.1) = 0 := by
      have h1 : v + intToFin (invF ⟨f u.1, hf_mem u⟩).1 = v + intToFin u.1 := hspec
      rw [intToFin_sub, add_left_cancel h1, sub_self]
    have hle : ((invF ⟨f u.1, hf_mem u⟩).1 - u.1).natAbs ≤ 2 * r + 1 := by
      have := hnatAbs_le (invF ⟨f u.1, hf_mem u⟩); have := hnatAbs_le u; omega
    exact Subtype.ext (sub_eq_zero.mp (hfin_int _ hdiff hle))
  refine ⟨{ toFun := fun w ↦ ⟨(invF w).1, (invF w).2⟩
            invFun := fun u ↦ ⟨f u.1, hf_mem u⟩
            left_inv := fun w ↦ Subtype.ext (hex_lift w).choose_spec
            right_inv := hleft
            map_rel_iff' := @fun w₁ w₂ ↦ by
              change intLineGraph.Adj (invF w₁).1 (invF w₂).1 ↔
                (cycleGraph (n + 3)).Adj w₁.1 w₂.1
              constructor
              · intro hadj; have hadj' := f.map_rel hadj
                rwa [(hex_lift w₁).choose_spec, (hex_lift w₂).choose_spec] at hadj'
              · intro hadj
                rw [← (hex_lift w₁).choose_spec, ← (hex_lift w₂).choose_spec] at hadj
                change (cycleGraph (n + 3)).Adj (f (invF w₁).1) (f (invF w₂).1) at hadj
                rw [cycleGraph_adj] at hadj
                have ha1 := hnatAbs_le (invF w₁); have ha2 := hnatAbs_le (invF w₂)
                rw [intLineGraph_adj, abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
                rcases hadj with h | h
                · left
                  have h' : intToFin (n := n) ((invF w₁).1 - (invF w₂).1 - 1) = 0 := by
                    rw [intToFin_sub, intToFin_sub, intToFin_one]
                    have h1 : intToFin (n := n) (invF w₁).1 - intToFin (n := n) (invF w₂).1 =
                        1 := by
                      change (v + intToFin (invF w₁).1) - (v + intToFin (invF w₂).1) = 1 at h
                      abel_nf at h ⊢; exact h
                    rw [h1, sub_self]
                  exact sub_eq_zero.mp (hfin_int _ h' (by omega))
                · right
                  have h' : intToFin (n := n) ((invF w₁).1 - (invF w₂).1 - (-1)) = 0 := by
                    rw [intToFin_sub, intToFin_sub,
                      show intToFin (n := n) (-1) = -1 by
                        rw [show (-1 : ℤ) = 0 - 1 by ring, intToFin_sub, intToFin_zero,
                          intToFin_one, zero_sub]]
                    have h1 : intToFin (n := n) (invF w₂).1 - intToFin (n := n) (invF w₁).1 =
                        1 := by
                      change (v + intToFin (invF w₂).1) - (v + intToFin (invF w₁).1) = 1 at h
                      abel_nf at h ⊢; exact h
                    have h2 : intToFin (n := n) (invF w₁).1 - intToFin (n := n) (invF w₂).1 =
                        -1 := by
                      rw [← h1]; abel
                    rw [h2, sub_self]
                  exact sub_eq_zero.mp (hfin_int _ h' (by omega)) },
    by
      have h0 : invF ⟨v, (cycleGraph (n + 3)).self_mem_metricBall v r⟩ =
          ⟨0, intLineGraph.self_mem_metricBall 0 r⟩ := by
        simpa only [show f 0 = v by simp [f, intToFin_zero]] using
          hleft ⟨0, intLineGraph.self_mem_metricBall 0 r⟩
      exact h0, fun _ ↦ rfl⟩

/-- **Cycle-to-Line Local Weak Convergence Witness**: the deterministic sequence of finite cycles
`FiniteGraphClass.mk (cycleGraph (n + 3))` converges locally weakly (almost surely, in
probability, and in distribution) to the rooted integer line graph `CountableRootedGraphClass.mk
intLineGraph connected_intLineGraph 0`. -/
theorem tendstoLocalWeak_cycleGraph_intLineGraph
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    {Ω' : Type*} [MeasurableSpace Ω'] (Q' : Measure Ω') [IsProbabilityMeasure Q'] :
    let C : ℕ → FiniteGraphClass := fun n ↦ FiniteGraphClass.mk (cycleGraph (n + 3))
    let Z₀ : CountableRootedGraphClass :=
      CountableRootedGraphClass.mk intLineGraph connected_intLineGraph 0
    TendstoLocalWeakAE Q (fun n _ ↦ C n) Q' (fun _ ↦ Z₀) ∧
      TendstoLocalWeakProb Q (fun n _ ↦ C n) Q' (fun _ ↦ Z₀) ∧
      TendstoLocalWeakDist Q (fun n _ ↦ C n) Q' (fun _ ↦ Z₀) := by
  intro C Z₀
  have hdet : ∀ h : CountableRootedGraphClass →ᵇ ℝ,
      Filter.Tendsto (fun n ↦ (C n).empiricalAverage h) Filter.atTop (nhds (h Z₀)) := fun h ↦ by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (h.continuous.continuousAt (x := Z₀)) ε hε
    obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (2 : ℝ)⁻¹ < 1)
    refine Filter.eventually_atTop.mpr ⟨2 * r, fun n hn ↦ ?_⟩
    dsimp only [C]
    rw [FiniteGraphClass.mk_def, MarkedFiniteGraphClass.empiricalAverage_mk]
    have hcomp_dist : ∀ v : Fin (n + 3),
        Dist.dist ((cycleGraph (n + 3)).markedComponent (fun _ ↦ ()) v) Z₀ < δ := fun v ↦ by
      rw [← rootedComponent_def]
      have hbeq : ((cycleGraph (n + 3)).rootedComponent v).ball r = Z₀.ball r :=
        ball_rootedComponent_cycleGraph_eq (by omega) v
      have hdist : Dist.dist ((cycleGraph (n + 3)).rootedComponent v) Z₀ ≤ (2 : ℝ)⁻¹ ^ r := by
        rw [CountableRootedGraphClass.dist_eq_iInf]
        simpa using ciInf_le
          (f := fun k : {k : ℕ // ((cycleGraph (n + 3)).rootedComponent v).ball k = Z₀.ball k} ↦
            (2 : ℝ)⁻¹ ^ (k.1 : ℕ)) ⟨0, by rintro _ ⟨_, rfl⟩; positivity⟩ ⟨r, hbeq⟩
      exact hdist.trans_lt hr
    let N : ℝ := Fintype.card (Fin (n + 3))
    have hN : 0 < N := by dsimp only [N]; rw [Fintype.card_fin]; positivity
    rw [Real.dist_eq, show (N⁻¹ * ∑ v : Fin (n + 3),
        h ((cycleGraph (n + 3)).markedComponent (fun _ ↦ ()) v)) - h Z₀ =
        N⁻¹ * ∑ v : Fin (n + 3),
          (h ((cycleGraph (n + 3)).markedComponent (fun _ ↦ ()) v) - h Z₀) by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub,
        ← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul], abs_mul, abs_of_pos (inv_pos.mpr hN)]
    calc N⁻¹ * |∑ v : Fin (n + 3),
            (h ((cycleGraph (n + 3)).markedComponent (fun _ ↦ ()) v) - h Z₀)|
        ≤ N⁻¹ * ∑ v : Fin (n + 3),
            |h ((cycleGraph (n + 3)).markedComponent (fun _ ↦ ()) v) - h Z₀| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ < N⁻¹ * ∑ _ : Fin (n + 3), ε :=
          mul_lt_mul_of_pos_left (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
            fun v _ ↦ by simpa [Real.dist_eq] using hball (hcomp_dist v)) (inv_pos.mpr hN)
      _ = ε := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
          rw [← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]
  exact ⟨(tendstoLocalWeakAE_const_iff Q C Q' Z₀).mpr hdet,
    (tendstoLocalWeakProb_const_iff Q C Q' Z₀).mpr hdet,
    (tendstoLocalWeakDist_const_iff Q C Q' Z₀).mpr hdet⟩

end LocalWeakConvergence

end SimpleGraph

end
