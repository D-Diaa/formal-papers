module

public import PaperLib.Probability.Coupling.MonotoneCoupling
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.MeasureTheory.Constructions.SuslinProbability
import PaperLib.Topology.Order.Nachbin
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.MeasureTheory.MeasurableSpace.Selection
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.OptimalTransport.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Duality.LowerSemicontinuous
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic

/-!
# Polish-Space Monotone Couplings, Strassen's Theorem, and Monotone Markov Kernels

First-order stochastic dominance and monotone couplings on preordered and partially ordered Polish
Borel spaces `(S, ≤)` with `OrderClosedTopology S`: order-graph measurability, `[0, 1]`-test
measure domination, Strassen's maximal order coupling and `upperSetDiscrepancy` identities,
Kamae–Krengel–O'Brien weak-limit closure, partial-order antisymmetry, composition-product and
Markov-chain path-law monotonicity, Machida–Shibakov's bivariate Markov coupling kernel, and
non-Dirac witnesses on `ℝ`.

## Main declarations

* `ProbabilityTheory.orderGraph`, `ProbabilityTheory.isClosed_orderGraph`,
  `ProbabilityTheory.measurableSet_orderGraph`,
  `ProbabilityTheory.lowerSemicontinuous_indicator_compl_orderGraph`.
* `ProbabilityTheory.measure_le_of_forall_integral_le_continuous_Icc`,
  `ProbabilityTheory.le_of_tendsto_finiteMeasure_of_le`,
  `ProbabilityTheory.le_of_tendsto_finiteMeasure_of_le_const`.
* `ProbabilityTheory.upperSetDiscrepancy`,
  `ProbabilityTheory.upperSetDiscrepancy_eq_sSup_isClosed_isUpperSet`,
  `ProbabilityTheory.upperSetDiscrepancy_eq_sSup_isOpen_isUpperSet`,
  `ProbabilityTheory.upperSetDiscrepancy_eq_sSup_isClosed_isLowerSet`,
  `ProbabilityTheory.measureReal_orderGraph_le_one_sub_upperSetDiscrepancy`,
  `ProbabilityTheory.exists_max_order_coupling_polish`,
  `ProbabilityTheory.exists_isMonotoneCoupling_iff_isStochasticallyDominated_polish`,
  `ProbabilityTheory.isStochasticallyDominated_iff_forall_isClosed_isUpperSet`,
  `ProbabilityTheory.isStochasticallyDominated_iff_forall_isOpen_isUpperSet`.
* `ProbabilityTheory.IsStochasticallyDominated.antisymm_polish`,
  `ProbabilityTheory.eq_of_forall_measure_isClosed_isUpperSet_eq`,
  `ProbabilityTheory.isStochasticallyDominated_of_tendsto_probabilityMeasure`,
  `ProbabilityTheory.isStochasticallyDominated_of_tendsto_finiteMeasure`.
* `ProbabilityTheory.IsStochasticallyMonotoneKernel.compProd_measure`,
  `ProbabilityTheory.IsStochasticallyMonotoneKernel.markovChainKernel`,
  `ProbabilityTheory.IsStochasticallyMonotoneKernel.markovChainLaw`.
* `ProbabilityTheory.exists_markovKernel_isCoupling_absorbing_orderGraph`,
  `ProbabilityTheory.exists_nonDirac_max_order_coupling_real`,
  `ProbabilityTheory.exists_upperSetDiscrepancy_pos_real`.
-/

public section

open Filter MeasureTheory Set TauCeti Topology
open scoped BoundedContinuousFunction ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Order-Graph Measurability and Directed Indicator Cost -/

section OrderGraph

/-- The order graph `{(x, y) : S × S | x ≤ y}` of a relation `≤` on `S`. -/
def orderGraph (S : Type*) [LE S] : Set (S × S) := {p : S × S | p.1 ≤ p.2}

/-- Definitional unfolding of `orderGraph`. -/
theorem orderGraph_def (S : Type*) [LE S] : orderGraph S = {p : S × S | p.1 ≤ p.2} := by rfl

@[simp, grind =]
theorem mem_orderGraph_iff {S : Type*} [LE S] {p : S × S} : p ∈ orderGraph S ↔ p.1 ≤ p.2 := by rfl

/-- In a preordered topological space with an order-closed topology, `orderGraph S` is closed. -/
theorem isClosed_orderGraph {S : Type*} [TopologicalSpace S] [Preorder S] [OrderClosedTopology S] :
    IsClosed (orderGraph S) := isClosed_le_prod

/-- In a second-countable preordered space with measurable opens and a closed order relation,
`orderGraph S` is measurable in the product `σ`-algebra. -/
theorem measurableSet_orderGraph {S : Type*} [TopologicalSpace S] [Preorder S]
    [OrderClosedTopology S] [MeasurableSpace S] [OpensMeasurableSpace S]
    [SecondCountableTopology S] : MeasurableSet (orderGraph S) := isClosed_orderGraph.measurableSet

/-- The directed order-violation cost `c(x, y) = 1_{x ≰ y}` is lower semicontinuous. -/
theorem lowerSemicontinuous_indicator_compl_orderGraph {S : Type*} [TopologicalSpace S]
    [Preorder S] [OrderClosedTopology S] :
    LowerSemicontinuous ((orderGraph S)ᶜ.indicator (1 : S × S → ℝ≥0∞)) :=
  isClosed_orderGraph.isOpen_compl.lowerSemicontinuous_indicator (zero_le (a := (1 : ℝ≥0∞)))

end OrderGraph

/-! ### Measure Domination via Continuous `[0, 1]` Test Functions -/
section MeasureDomination

private lemma measure_isClosed_le_of_forall_integral_le_continuous_Icc {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {μ ν : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : S → ℝ, Continuous f → (∀ x, f x ∈ Icc (0 : ℝ) 1) → ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν)
    {F : Set S} (hF : IsClosed F) : μ F ≤ ν F := by
  obtain ⟨f, hfIcc, -, hflim⟩ := exists_continuous_Icc_tendsto_indicator_of_isClosed hF
  have hint : ∀ (ρ : Measure S) [IsFiniteMeasure ρ],
      Tendsto (fun n ↦ ∫ x, f n x ∂ρ) atTop (𝓝 (ρ.real F)) := fun ρ _ ↦ by
    simpa only [integral_indicator_one hF.measurableSet] using
      tendsto_integral_of_dominated_convergence (μ := ρ) (fun _ ↦ (1 : ℝ))
        (fun n ↦ (f n).continuous.aestronglyMeasurable) (integrable_const 1)
        (fun n ↦ .of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hfIcc n x).1]; exact (hfIcc n x).2)
        (.of_forall hflim)
  exact (ENNReal.toReal_le_toReal (measure_ne_top μ F) (measure_ne_top ν F)).1 <|
    le_of_tendsto_of_tendsto (hint μ) (hint ν)
      (.of_forall fun n ↦ h (f n) (f n).continuous (hfIcc n))

/-- On a Polish Borel space `S`, if two finite measures `μ, ν` satisfy `∫ f dμ ≤ ∫ f dν` for every
continuous `f : S → ℝ` valued in `[0, 1]`, then `μ ≤ ν`. -/
theorem measure_le_of_forall_integral_le_continuous_Icc {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {μ ν : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : S → ℝ, Continuous f → (∀ x, f x ∈ Icc (0 : ℝ) 1) → ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν) :
    μ ≤ ν := by
  refine Measure.le_iff.2 fun A hA ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨K, hKA, -, hKcl, hdiff⟩ :=
    hA.exists_isCompact_isClosed_sdiff_lt (measure_ne_top μ A) (ENNReal.coe_ne_zero.2 hε.ne')
  calc μ A = μ (K ∪ (A \ K)) := by rw [union_sdiff_cancel hKA]
    _ ≤ μ K + μ (A \ K) := measure_union_le _ _
    _ ≤ ν A + ε := add_le_add
        ((measure_isClosed_le_of_forall_integral_le_continuous_Icc h hKcl).trans (measure_mono hKA))
        hdiff.le

/-- Measure domination is closed under weak convergence of `FiniteMeasure S`. -/
theorem le_of_tendsto_finiteMeasure_of_le {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {ι : Type*} {l : Filter ι} [l.NeBot] {μs νs : ι → FiniteMeasure S} {μ ν : FiniteMeasure S}
    (hμ : Tendsto μs l (𝓝 μ)) (hν : Tendsto νs l (𝓝 ν))
    (hle : ∀ᶠ i in l, (μs i : Measure S) ≤ (νs i : Measure S)) :
    (μ : Measure S) ≤ (ν : Measure S) := by
  refine measure_le_of_forall_integral_le_continuous_Icc fun f hf hfIcc ↦ ?_
  let g : S →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ 1 fun x y ↦ by
    rw [Real.dist_eq, abs_sub_le_iff]; change f x - f y ≤ 1 ∧ f y - f x ≤ 1
    exact ⟨by linarith [(hfIcc x).2, (hfIcc y).1], by linarith [(hfIcc y).2, (hfIcc x).1]⟩
  refine le_of_tendsto_of_tendsto (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hμ g)
    (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hν g) (hle.mono fun i hi ↦ ?_)
  dsimp only; have hnn : ∀ x, 0 ≤ g x := fun x ↦ (hfIcc x).1
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hnn) (g.integrable _).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall hnn) (g.integrable _).aestronglyMeasurable]
  exact ENNReal.toReal_mono (g.integrable _).lintegral_lt_top.ne (lintegral_mono' hi le_rfl)

/-- Specialization of `le_of_tendsto_finiteMeasure_of_le` with a constant dominating measure. -/
theorem le_of_tendsto_finiteMeasure_of_le_const {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {ι : Type*} {l : Filter ι} [l.NeBot] {μs : ι → FiniteMeasure S} {μ ν : FiniteMeasure S}
    (hμ : Tendsto μs l (𝓝 μ)) (hle : ∀ᶠ i in l, (μs i : Measure S) ≤ (ν : Measure S)) :
    (μ : Measure S) ≤ (ν : Measure S) := le_of_tendsto_finiteMeasure_of_le hμ tendsto_const_nhds hle

end MeasureDomination

/-! ### Strassen's Maximal Order Coupling Theorem on Polish Spaces -/
section StrassenPolish

/-- The **upper-set discrepancy** between two measures `μ` and `ν`: the supremum of
`μ.real I - ν.real I` over all measurable upper sets `I`. -/
noncomputable def upperSetDiscrepancy {S : Type*} [MeasurableSpace S] [Preorder S]
    (μ ν : Measure S) : ℝ :=
  sSup {r : ℝ | ∃ I : Set S, MeasurableSet I ∧ IsUpperSet I ∧ r = μ.real I - ν.real I}

/-- Definitional unfolding of `upperSetDiscrepancy`. -/
theorem upperSetDiscrepancy_def {S : Type*} [MeasurableSpace S] [Preorder S]
    (μ ν : Measure S) : upperSetDiscrepancy μ ν =
      sSup {r : ℝ | ∃ I : Set S, MeasurableSet I ∧ IsUpperSet I ∧ r = μ.real I - ν.real I} := by rfl

section UpperSetDiscrepancyBasic
variable {S : Type*} [MeasurableSpace S] [Preorder S]

private lemma bddAbove_upperSetDiscrepancy_set (μ ν : Measure S) [IsFiniteMeasure μ] :
    BddAbove {r : ℝ | ∃ I : Set S, MeasurableSet I ∧ IsUpperSet I ∧ r = μ.real I - ν.real I} := by
  refine ⟨μ.real univ, ?_⟩; rintro _ ⟨I, -, -, rfl⟩
  linarith [measureReal_mono (μ := μ) (subset_univ I), measureReal_nonneg (μ := ν) (s := I)]

/-- Every measurable upper set `I` satisfies `μ.real I - ν.real I ≤ upperSetDiscrepancy μ ν` when
`μ` is finite. -/
theorem measureReal_sub_le_upperSetDiscrepancy {μ ν : Measure S} [IsFiniteMeasure μ]
    {I : Set S} (hI_meas : MeasurableSet I) (hI_upper : IsUpperSet I) :
    μ.real I - ν.real I ≤ upperSetDiscrepancy μ ν :=
  le_csSup (bddAbove_upperSetDiscrepancy_set μ ν) ⟨I, hI_meas, hI_upper, rfl⟩

/-- The upper-set discrepancy is nonnegative for any finite measure `μ`. -/
theorem upperSetDiscrepancy_nonneg (μ ν : Measure S) [IsFiniteMeasure μ] :
    0 ≤ upperSetDiscrepancy μ ν := by
  simpa using measureReal_sub_le_upperSetDiscrepancy (μ := μ) (ν := ν) .empty isUpperSet_empty

/-- For a probability measure `μ`, the upper-set discrepancy is at most `1`. -/
theorem upperSetDiscrepancy_le_one (μ ν : Measure S) [IsProbabilityMeasure μ] :
    upperSetDiscrepancy μ ν ≤ 1 := by
  refine csSup_le ⟨0, ∅, .empty, isUpperSet_empty, by simp⟩ ?_; rintro _ ⟨I, -, -, rfl⟩
  linarith [probReal_univ (μ := μ) ▸ measureReal_mono (μ := μ) (subset_univ I),
    measureReal_nonneg (μ := ν) (s := I)]

/-- Universal upper bound on the order-graph mass of any coupling of two probability measures. -/
theorem measureReal_orderGraph_le_one_sub_upperSetDiscrepancy {μ ν : Measure S}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {σ : Measure (S × S)} (hσ : IsCoupling σ μ ν) (hG : MeasurableSet (orderGraph S)) :
    σ.real (orderGraph S) ≤ 1 - upperSetDiscrepancy μ ν := by
  classical
  let _ : IsProbabilityMeasure σ := hσ.isProbabilityMeasure
  suffices h : upperSetDiscrepancy μ ν ≤ σ.real (orderGraph S)ᶜ by
    linarith [probReal_compl_eq_one_sub (μ := σ) hG]
  refine csSup_le ⟨0, ∅, .empty, isUpperSet_empty, by simp⟩ ?_; rintro _ ⟨I, hI_meas, hI_upper, rfl⟩
  have hsub : I ×ˢ (univ : Set S) ⊆ (univ ×ˢ I) ∪ (orderGraph S)ᶜ := fun p hp ↦
    if hle : p.1 ≤ p.2 then .inl ⟨mem_univ p.1, hI_upper hle hp.1⟩ else .inr hle
  have hle_enn : μ I ≤ ν I + σ (orderGraph S)ᶜ := by
    rw [← hσ.measure_prod_univ hI_meas, ← hσ.measure_univ_prod hI_meas]
    exact (measure_mono hsub).trans (measure_union_le _ _)
  have h := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨measure_ne_top ν I, measure_ne_top σ _⟩) hle_enn
  rw [ENNReal.toReal_add (measure_ne_top ν I) (measure_ne_top σ _), ← measureReal_def,
    ← measureReal_def, ← measureReal_def] at h; linarith

end UpperSetDiscrepancyBasic

private lemma measureReal_add_compl {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [IsFiniteMeasure μ] {A : Set S} (hA : MeasurableSet A) :
    μ.real A + μ.real Aᶜ = μ.real univ := by
  have h := congrArg ENNReal.toReal (measure_add_measure_compl (μ := μ) hA)
  rwa [ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ Aᶜ)] at h

private lemma measureReal_sdiff_compact_bound {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [IsFiniteMeasure μ] {A K : Set S} (hKA : K ⊆ A) {ε : ℝ} (hε : 0 < ε)
    (hdiff : μ (A \ K) < ENNReal.ofReal ε) : μ.real A ≤ μ.real K + ε := by
  have h1 : μ A ≤ μ K + ENNReal.ofReal ε := by
    calc μ A = μ (K ∪ (A \ K)) := by rw [union_sdiff_cancel hKA]
      _ ≤ μ K + μ (A \ K) := measure_union_le _ _
      _ ≤ μ K + ENNReal.ofReal ε := add_le_add_right hdiff.le _
  have h2 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨measure_ne_top μ K, ENNReal.ofReal_ne_top⟩) h1
  rwa [ENNReal.toReal_add (measure_ne_top μ K) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hε.le] at h2

private lemma integrableOn_measureReal_superlevel {S : Type*} [MeasurableSpace S] (ρ : Measure S)
    [IsProbabilityMeasure ρ] (w : S → ℝ) :
    IntegrableOn (fun t : ℝ ↦ ρ.real {x | t ≤ w x}) (Ioc 0 1) volume :=
  Integrable.of_bound
    (Antitone.measurable fun _ _ hst ↦
      measure_mono fun _ hx ↦ hst.trans hx).ennreal_toReal.aestronglyMeasurable
    1 (.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, ← probReal_univ (μ := ρ)]
      exact measureReal_mono (subset_univ _))

private lemma upperSetDiscrepancy_eq_zero_of_isStochasticallyDominated {S : Type*}
    [MeasurableSpace S] [Preorder S] {μ ν : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hdom : IsStochasticallyDominated μ ν) : upperSetDiscrepancy μ ν = 0 :=
  le_antisymm (csSup_le ⟨0, ∅, MeasurableSet.empty, isUpperSet_empty, by simp⟩
    fun _ ⟨I, hI, hUp, hr⟩ ↦ hr ▸ by
      have hle : μ.real I ≤ ν.real I :=
        ENNReal.toReal_mono (measure_ne_top ν I) (hdom.measure_upperSet_le hI hUp)
      linarith)
    (upperSetDiscrepancy_nonneg μ ν)

private lemma isStochasticallyDominated_of_upperSetDiscrepancy_nonpos {S : Type*}
    [MeasurableSpace S] [Preorder S] {μ ν : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : μ Set.univ = ν Set.univ) (hdisc : upperSetDiscrepancy μ ν ≤ 0) :
    IsStochasticallyDominated μ ν := by
  rw [isStochasticallyDominated_iff]
  refine ⟨hmass, fun I hI_meas hI_upper ↦ ?_⟩
  have hreal : μ.real I ≤ ν.real I := by
    linarith [measureReal_sub_le_upperSetDiscrepancy (μ := μ) (ν := ν) hI_meas hI_upper]
  exact (ENNReal.toReal_le_toReal (measure_ne_top μ I) (measure_ne_top ν I)).1 hreal

section PolishStrassenCore
variable {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
  [Preorder S] [OrderClosedTopology S]

/-- `upperSetDiscrepancy μ ν` equals the supremum over closed upper sets. -/
theorem upperSetDiscrepancy_eq_sSup_isClosed_isUpperSet (μ ν : Measure S)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    upperSetDiscrepancy μ ν =
      sSup {r : ℝ | ∃ C : Set S, IsClosed C ∧ IsUpperSet C ∧ r = μ.real C - ν.real C} := by
  have hbdd :
      BddAbove {r : ℝ | ∃ C : Set S, IsClosed C ∧ IsUpperSet C ∧ r = μ.real C - ν.real C} := by
    refine ⟨μ.real univ, ?_⟩; rintro _ ⟨C, -, -, rfl⟩
    linarith [measureReal_mono (μ := μ) (subset_univ C), measureReal_nonneg (μ := ν) (s := C)]
  refine le_antisymm ?_ (csSup_le ⟨0, ∅, isClosed_empty, isUpperSet_empty, by simp⟩
    fun _ ⟨C, hC, hUp, hr⟩ ↦ hr ▸ measureReal_sub_le_upperSetDiscrepancy hC.measurableSet hUp)
  refine csSup_le ⟨0, ∅, .empty, isUpperSet_empty, by simp⟩ ?_
  rintro _ ⟨I, hI_meas, hI_upper, rfl⟩; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨K, hKI, hK_comp, -, hdiff⟩ :=
    hI_meas.exists_isCompact_isClosed_sdiff_lt (measure_ne_top μ I) (ENNReal.ofReal_pos.2 hε).ne'
  have hmem := le_csSup hbdd ⟨upperClosure K, hK_comp.isClosed_upperClosure, UpperSet.upper _, rfl⟩
  linarith [measureReal_sdiff_compact_bound hKI hε hdiff,
    measureReal_mono (μ := μ) (subset_upperClosure (s := K)),
    measureReal_mono (μ := ν) (upperClosure_min hKI hI_upper)]

/-- `upperSetDiscrepancy μ ν` equals the supremum over closed lower sets when `μ univ = ν univ`. -/
theorem upperSetDiscrepancy_eq_sSup_isClosed_isLowerSet (μ ν : Measure S)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hmass : μ Set.univ = ν Set.univ) :
    upperSetDiscrepancy μ ν =
      sSup {r : ℝ | ∃ D : Set S, IsClosed D ∧ IsLowerSet D ∧ r = ν.real D - μ.real D} := by
  have hmass_real : μ.real univ = ν.real univ := congrArg ENNReal.toReal hmass
  have hbdd :
      BddAbove {r : ℝ | ∃ D : Set S, IsClosed D ∧ IsLowerSet D ∧ r = ν.real D - μ.real D} := by
    refine ⟨ν.real univ, ?_⟩; rintro _ ⟨D, -, -, rfl⟩
    linarith [measureReal_mono (μ := ν) (subset_univ D), measureReal_nonneg (μ := μ) (s := D)]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, ∅, .empty, isUpperSet_empty, by simp⟩ ?_
    rintro _ ⟨I, hI_meas, hI_upper, rfl⟩; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨K, hKIc, hK_comp, -, hdiff⟩ := hI_meas.compl.exists_isCompact_isClosed_sdiff_lt
      (measure_ne_top ν Iᶜ) (ENNReal.ofReal_pos.2 hε).ne'
    have hmem := le_csSup hbdd
      ⟨lowerClosure K, hK_comp.isClosed_lowerClosure, LowerSet.lower _, rfl⟩
    linarith [measureReal_sdiff_compact_bound hKIc hε hdiff,
      measureReal_mono (μ := ν) (subset_lowerClosure (s := K)),
      measureReal_mono (μ := μ) (lowerClosure_min hKIc hI_upper.compl),
      measureReal_add_compl (μ := μ) hI_meas, measureReal_add_compl (μ := ν) hI_meas]
  · refine csSup_le ⟨0, ∅, isClosed_empty, isLowerSet_empty, by simp⟩ ?_
    rintro _ ⟨D, hD_cl, hD_low, rfl⟩
    linarith [measureReal_sub_le_upperSetDiscrepancy (μ := μ) (ν := ν)
      hD_cl.isOpen_compl.measurableSet hD_low.compl,
      measureReal_add_compl (μ := μ) hD_cl.measurableSet,
      measureReal_add_compl (μ := ν) hD_cl.measurableSet]

/-- `upperSetDiscrepancy μ ν` equals the supremum over open upper sets when `μ univ = ν univ`. -/
theorem upperSetDiscrepancy_eq_sSup_isOpen_isUpperSet (μ ν : Measure S)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hmass : μ Set.univ = ν Set.univ) :
    upperSetDiscrepancy μ ν =
      sSup {r : ℝ | ∃ U : Set S, IsOpen U ∧ IsUpperSet U ∧ r = μ.real U - ν.real U} := by
  have hmass_real : μ.real univ = ν.real univ := congrArg ENNReal.toReal hmass
  rw [upperSetDiscrepancy_eq_sSup_isClosed_isLowerSet μ ν hmass]
  congr 1; ext r; constructor
  · rintro ⟨D, hD_cl, hD_low, rfl⟩
    exact ⟨Dᶜ, hD_cl.isOpen_compl, hD_low.compl, by
      linarith [measureReal_add_compl (μ := μ) hD_cl.measurableSet,
        measureReal_add_compl (μ := ν) hD_cl.measurableSet]⟩
  · rintro ⟨U, hU_op, hU_up, rfl⟩
    exact ⟨Uᶜ, hU_op.isClosed_compl, hU_up.compl, by
      linarith [measureReal_add_compl (μ := μ) hU_op.measurableSet,
        measureReal_add_compl (μ := ν) hU_op.measurableSet]⟩

private lemma kantorovichDualValue_le_upperSetDiscrepancy (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (φ ψ : S →ᵇ ℝ)
    (hfeas : DualFeasible
      (fun z : S × S ↦ (((orderGraph S)ᶜ.indicator (1 : S × S → ℝ≥0∞) z : ℝ≥0∞) : EReal)) φ ψ) :
    kantorovichDualValue μ ν φ ψ ≤ upperSetDiscrepancy μ ν := by
  have : Nonempty S := nonempty_of_isProbabilityMeasure μ
  have hfeas_le : ∀ x y : S, x ≤ y → φ x + ψ y ≤ 0 := fun x y hxy ↦ by
    have h := hfeas.ofReal_add_le x y
    rwa [indicator_of_notMem (notMem_compl_iff.2 hxy), nonpos_iff_eq_zero,
      ENNReal.ofReal_eq_zero] at h
  have hfeas_all : ∀ x y : S, φ x + ψ y ≤ 1 := fun x y ↦ by
    have h1 : (orderGraph S)ᶜ.indicator (1 : S × S → ℝ≥0∞) (x, y) ≤ 1 := by
      by_cases hxy : (x, y) ∈ (orderGraph S)ᶜ <;> simp [hxy]
    exact ENNReal.ofReal_le_one.1 ((hfeas.ofReal_add_le x y).trans h1)
  have hψ_bdd : BddBelow (range fun y ↦ -ψ y) := by
    obtain ⟨C, hC⟩ := ψ.isBounded_range.subset_closedBall 0
    refine ⟨-C, fun _ ⟨y, hy⟩ ↦ hy ▸ ?_⟩
    linarith [(abs_le.1 (Real.norm_eq_abs (ψ y) ▸ mem_closedBall_zero_iff.1 (hC ⟨y, rfl⟩))).2]
  set b : ℝ := sInf (range fun y ↦ -ψ y)
  have hb_le : ∀ y : S, b ≤ -ψ y := fun y ↦ csInf_le hψ_bdd ⟨y, rfl⟩
  have hφ_le_b1 : ∀ x : S, φ x ≤ b + 1 := fun x ↦ by
    linarith [show φ x - 1 ≤ b from le_csInf (range_nonempty _)
      fun _ ⟨y, hy⟩ ↦ hy ▸ by linarith [hfeas_all x y]]
  let u : S → ℝ := fun x ↦ max (φ x) b - b
  let v : S → ℝ := fun y ↦ min (-ψ y) (b + 1) - b
  have hu_cont : Continuous u := (φ.continuous.max continuous_const).sub continuous_const
  have hv_cont : Continuous v := (ψ.continuous.neg.min continuous_const).sub continuous_const
  have hu_nn : ∀ x, 0 ≤ u x := fun _ ↦ sub_nonneg.2 (le_max_right _ _)
  have hu_le1 : ∀ x, u x ≤ 1 := fun x ↦ by
    dsimp only [u]; linarith [max_le (hφ_le_b1 x) (by linarith : b ≤ b + 1)]
  have hv_nn : ∀ y, 0 ≤ v y := fun y ↦ sub_nonneg.2 (le_min (hb_le y) (by linarith))
  have hv_le1 : ∀ y, v y ≤ 1 := fun y ↦ by dsimp only [v]; linarith [min_le_right (-ψ y) (b + 1)]
  have huv_le : ∀ x y : S, x ≤ y → u x ≤ v y := fun x y hxy ↦ by
    dsimp only [u, v]; linarith [le_min (max_le (by linarith [hfeas_le x y hxy]) (hb_le y))
      (max_le (hφ_le_b1 x) (by linarith))]
  have hu_int : Integrable u μ := Integrable.of_bound hu_cont.aestronglyMeasurable 1
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hu_nn x)]; exact hu_le1 x)
  have hv_int : Integrable v ν := Integrable.of_bound hv_cont.aestronglyMeasurable 1
    (.of_forall fun y ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hv_nn y)]; exact hv_le1 y)
  have hdual_le_uv : kantorovichDualValue μ ν φ ψ ≤ ∫ x, u x ∂μ - ∫ y, v y ∂ν := by
    rw [kantorovichDualValue_def]
    have h1 : ∫ x, φ x ∂μ ≤ ∫ x, (u x + b) ∂μ :=
      integral_mono (φ.integrable μ) (hu_int.add (integrable_const b))
        fun x ↦ by dsimp only [u]; linarith [le_max_left (φ x) b]
    have h2 : ∫ y, ψ y ∂ν ≤ ∫ y, (-(v y + b)) ∂ν :=
      integral_mono (ψ.integrable ν) (hv_int.add (integrable_const b)).neg
        fun y ↦ by dsimp only [v]; linarith [min_le_left (-ψ y) (b + 1)]
    rw [integral_add hu_int (integrable_const b), integral_const, probReal_univ, smul_eq_mul,
      one_mul] at h1
    rw [integral_neg, integral_add hv_int (integrable_const b), integral_const, probReal_univ,
      smul_eq_mul, one_mul] at h2; linarith
  refine hdual_le_uv.trans (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨K, -, hK_comp, -, hK_diff⟩ := MeasurableSet.univ.exists_isCompact_isClosed_sdiff_lt
    (measure_ne_top μ univ) (ENNReal.ofReal_pos.2 hε).ne'
  have hKc_le : μ.real Kᶜ ≤ ε := by
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (show μ Kᶜ ≤ ENNReal.ofReal ε by simpa [compl_eq_univ_sdiff] using hK_diff.le)
    rwa [ENNReal.toReal_ofReal hε.le] at h2
  have hpoint : ∀ t ∈ Ioc (0 : ℝ) 1,
      μ.real {x | t ≤ u x} ≤ ν.real {y | t ≤ v y} + (upperSetDiscrepancy μ ν + ε) := fun t _ ↦ by
    let C : Set S := upperClosure (K ∩ {x : S | t ≤ u x})
    have hC_cl : IsClosed C :=
      (hK_comp.inter_right (isClosed_le continuous_const hu_cont)).isClosed_upperClosure
    have hC_sub : C ⊆ {y : S | t ≤ v y} := fun y hy ↦ by
      obtain ⟨x, ⟨-, htx⟩, hxy⟩ := mem_upperClosure.1 hy; exact htx.trans (huv_le x y hxy)
    have hsub : {x | t ≤ u x} ⊆ (K ∩ {x | t ≤ u x}) ∪ Kᶜ := fun x hx ↦ by
      by_cases hxK : x ∈ K; exacts [.inl ⟨hxK, hx⟩, .inr hxK]
    linarith [(measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _),
      measureReal_mono (μ := μ) (subset_upperClosure (s := K ∩ {x : S | t ≤ u x})),
      measureReal_sub_le_upperSetDiscrepancy (μ := μ) (ν := ν) hC_cl.measurableSet
        (UpperSet.upper _), measureReal_mono (μ := ν) hC_sub]
  have hint_const : IntegrableOn (fun _ : ℝ ↦ upperSetDiscrepancy μ ν + ε) (Ioc 0 1) volume :=
    integrableOn_const (by simp)
  have hint_le : ∫ t in Ioc (0 : ℝ) 1, μ.real {x | t ≤ u x} ≤
      ∫ t in Ioc (0 : ℝ) 1, (ν.real {y | t ≤ v y} + (upperSetDiscrepancy μ ν + ε)) :=
    setIntegral_mono_on (integrableOn_measureReal_superlevel μ u)
      ((integrableOn_measureReal_superlevel ν v).add hint_const) measurableSet_Ioc hpoint
  rw [integral_add (integrableOn_measureReal_superlevel ν v) hint_const, setIntegral_const,
    Real.volume_real_Ioc_of_le zero_le_one, sub_zero, smul_eq_mul, one_mul,
    ← hu_int.integral_eq_integral_Ioc_meas_le (.of_forall hu_nn) (.of_forall hu_le1),
    ← hv_int.integral_eq_integral_Ioc_meas_le (.of_forall hv_nn) (.of_forall hv_le1)] at hint_le
  linarith

/-- **Strassen's maximal order coupling theorem on Polish spaces.**
For any two Borel probability measures `μ, ν` on a preordered Polish space `S` with an
order-closed topology, there exists a coupling `π` of `μ` and `ν` maximizing `π.real (orderGraph S)`
and attaining `1 - upperSetDiscrepancy μ ν`. -/
theorem exists_max_order_coupling_polish (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ π : Measure (S × S), IsCoupling π μ ν ∧
      π.real (orderGraph S) = 1 - upperSetDiscrepancy μ ν ∧
      ∀ σ : Measure (S × S), IsCoupling σ μ ν → σ.real (orderGraph S) ≤ π.real (orderGraph S) := by
  let c : S × S → ℝ≥0∞ := (orderGraph S)ᶜ.indicator (1 : S × S → ℝ≥0∞)
  have hc_lsc : LowerSemicontinuous c := lowerSemicontinuous_indicator_compl_orderGraph
  obtain ⟨π, hπ_opt⟩ := exists_isOptimalCoupling μ ν hc_lsc
  have hπ_cpl : IsCoupling π μ ν := hπ_opt.toIsCoupling
  let _ : IsProbabilityMeasure π := hπ_cpl.isProbabilityMeasure
  have hcost_le : transportCost c μ ν ≤ ENNReal.ofReal (upperSetDiscrepancy μ ν) :=
    (isLUB_ofReal_kantorovichDualValue_boundedContinuous_of_lowerSemicontinuous
      (μ := μ) (ν := ν) hc_lsc).2 fun _ ⟨φ, ψ, hfeas, hr⟩ ↦
        hr ▸ ENNReal.ofReal_le_ofReal (kantorovichDualValue_le_upperSetDiscrepancy μ ν φ ψ hfeas)
  have hπ_compl_le : π.real (orderGraph S)ᶜ ≤ upperSetDiscrepancy μ ν := by
    have h1 : π (orderGraph S)ᶜ = transportCost c μ ν := by
      simpa only [c, lintegral_indicator_one measurableSet_orderGraph.compl] using
        hπ_opt.lintegral_eq
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h1 ▸ hcost_le)
    rwa [ENNReal.toReal_ofReal (upperSetDiscrepancy_nonneg μ ν)] at h3
  have hπ_eq : π.real (orderGraph S) = 1 - upperSetDiscrepancy μ ν := le_antisymm
    (measureReal_orderGraph_le_one_sub_upperSetDiscrepancy hπ_cpl measurableSet_orderGraph)
    (by linarith [probReal_compl_eq_one_sub (μ := π) measurableSet_orderGraph])
  exact ⟨π, hπ_cpl, hπ_eq, fun σ hσ ↦
    hπ_eq ▸ measureReal_orderGraph_le_one_sub_upperSetDiscrepancy hσ measurableSet_orderGraph⟩

/-- **Strassen / Kamae–Krengel–O'Brien monotone coupling theorem on Polish spaces.** -/
theorem exists_isMonotoneCoupling_iff_isStochasticallyDominated_polish'
    {μ ν : Measure S} [IsFiniteMeasure μ] :
    (∃ π : Measure (S × S), IsMonotoneCoupling π μ ν) ↔ IsStochasticallyDominated μ ν := by
  refine ⟨fun ⟨_, hπ⟩ ↦ hπ.isStochasticallyDominated, fun hdom ↦ ?_⟩
  set m : ℝ≥0∞ := μ univ; have hm_top : m ≠ ⊤ := measure_ne_top μ univ
  rcases eq_or_ne m 0 with hm0 | hm0
  · rw [Measure.measure_univ_eq_zero.1 hm0,
      Measure.measure_univ_eq_zero.1 (hdom.measure_univ_eq.symm.trans hm0)]
    exact ⟨0, isMonotoneCoupling_zero⟩
  · let μ₀ : Measure S := m⁻¹ • μ; let ν₀ : Measure S := m⁻¹ • ν
    have hinv : m⁻¹ * m = 1 := ENNReal.inv_mul_cancel hm0 hm_top
    let _ : IsProbabilityMeasure μ₀ := ⟨by simpa only [μ₀, smul_apply, smul_eq_mul] using hinv⟩
    let _ : IsProbabilityMeasure ν₀ :=
      ⟨by simpa only [ν₀, smul_apply, smul_eq_mul, ← hdom.measure_univ_eq] using hinv⟩
    have hdisc_zero := upperSetDiscrepancy_eq_zero_of_isStochasticallyDominated (hdom.smul m⁻¹)
    obtain ⟨π₀, hπ₀_cpl, hπ₀_eq, -⟩ := exists_max_order_coupling_polish μ₀ ν₀
    let _ : IsProbabilityMeasure π₀ := hπ₀_cpl.isProbabilityMeasure
    have hπ₀_mono : IsMonotoneCoupling π₀ μ₀ ν₀ := by
      rw [isMonotoneCoupling_iff]; refine ⟨hπ₀_cpl, ?_⟩; rw [ae_iff]
      have hcompl_real : π₀.real (orderGraph S)ᶜ = 0 := by
        rw [probReal_compl_eq_one_sub measurableSet_orderGraph, hπ₀_eq, hdisc_zero]; ring
      exact (ENNReal.toReal_eq_zero_iff _).1 hcompl_real |>.resolve_right (measure_ne_top π₀ _)
    exact ⟨m • π₀, by simpa only [μ₀, ν₀, smul_smul, ENNReal.mul_inv_cancel hm0 hm_top,
      one_smul] using hπ₀_mono.smul m⟩

/-- On a preordered Polish Borel space with an order-closed topology, first-order stochastic
dominance for finite measures is completely determined by closed upper sets. -/
theorem isStochasticallyDominated_iff_forall_isClosed_isUpperSet
    {μ ν : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsStochasticallyDominated μ ν ↔
      μ Set.univ = ν Set.univ ∧ ∀ C : Set S, IsClosed C → IsUpperSet C → μ C ≤ ν C := by
  refine ⟨fun h ↦ ⟨h.measure_univ_eq, fun _ hC hUp ↦
    h.measure_upperSet_le hC.measurableSet hUp⟩, fun ⟨hmass, hcl⟩ ↦
    isStochasticallyDominated_of_upperSetDiscrepancy_nonpos hmass ?_⟩
  rw [upperSetDiscrepancy_eq_sSup_isClosed_isUpperSet]
  refine csSup_le ⟨0, ∅, isClosed_empty, isUpperSet_empty, by simp⟩ fun _ ⟨C, hC, hUp, hr⟩ ↦ hr ▸ ?_
  have hle : μ.real C ≤ ν.real C := ENNReal.toReal_mono (measure_ne_top ν C) (hcl C hC hUp)
  linarith

/-- On a preordered Polish Borel space with an order-closed topology, first-order stochastic
dominance for finite measures is completely determined by open upper sets. -/
theorem isStochasticallyDominated_iff_forall_isOpen_isUpperSet
    {μ ν : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsStochasticallyDominated μ ν ↔
      μ Set.univ = ν Set.univ ∧ ∀ U : Set S, IsOpen U → IsUpperSet U → μ U ≤ ν U := by
  refine ⟨fun h ↦ ⟨h.measure_univ_eq, fun _ hU hUp ↦
    h.measure_upperSet_le hU.measurableSet hUp⟩, fun ⟨hmass, hop⟩ ↦
    isStochasticallyDominated_of_upperSetDiscrepancy_nonpos hmass ?_⟩
  rw [upperSetDiscrepancy_eq_sSup_isOpen_isUpperSet μ ν hmass]
  refine csSup_le ⟨0, ∅, isOpen_empty, isUpperSet_empty, by simp⟩ fun _ ⟨U, hU, hUp, hr⟩ ↦ hr ▸ ?_
  have hle : μ.real U ≤ ν.real U := ENNReal.toReal_mono (measure_ne_top ν U) (hop U hU hUp)
  linarith

end PolishStrassenCore
end StrassenPolish

/-! ### Partial-Order Antisymmetry and Weak-Limit Closure -/

section AntisymmetryAndWeakLimits

section WeakLimits

variable {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
  [Preorder S] [OrderClosedTopology S]

/-- **Kamae–Krengel–O'Brien weak-limit closure (probability measures).** -/
theorem isStochasticallyDominated_of_tendsto_probabilityMeasure
    {μs νs : ℕ → ProbabilityMeasure S} {μ ν : ProbabilityMeasure S}
    (hμ : Tendsto μs atTop (𝓝 μ)) (hν : Tendsto νs atTop (𝓝 ν))
    (hdom : ∀ n, IsStochasticallyDominated (μs n : Measure S) (νs n : Measure S)) :
    IsStochasticallyDominated (μ : Measure S) (ν : Measure S) := by
  have hπ_ex : ∀ n, ∃ π : ProbabilityMeasure (S × S),
      IsMonotoneCoupling (π : Measure (S × S)) (μs n : Measure S) (νs n : Measure S) := fun n ↦
    let ⟨π, hπ⟩ := exists_isMonotoneCoupling_iff_isStochasticallyDominated_polish'.2 (hdom n)
    ⟨⟨π, hπ.isCoupling.isProbabilityMeasure⟩, hπ⟩
  choose πs hπs using hπ_ex
  obtain ⟨_, π, _, _, hπ_tend, hπ_cpl⟩ :=
    exists_isCoupling_tendsto_of_isTightMeasureSet (l := atTop)
      ⟨univ, univ_mem, by simpa only [image_univ] using isTightMeasureSet_range_of_tendsto hμ⟩
      ⟨univ, univ_mem, by simpa only [image_univ] using isTightMeasureSet_range_of_tendsto hν⟩
      hμ hν (.of_forall fun n ↦ (hπs n).isCoupling)
  refine IsMonotoneCoupling.isStochasticallyDominated (isMonotoneCoupling_iff.2 ⟨hπ_cpl, ?_⟩)
  rw [ae_iff]
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hπ_tend
    isClosed_orderGraph.isOpen_compl
  have hzero : ∀ n, (πs n : Measure (S × S)) (orderGraph S)ᶜ = 0 := fun n ↦ ae_iff.1 (hπs n).ae_le
  simp only [hzero, liminf_const] at hlim; exact nonpos_iff_eq_zero.1 hlim

/-- **Kamae–Krengel–O'Brien weak-limit closure (finite measures).** -/
theorem isStochasticallyDominated_of_tendsto_finiteMeasure
    {μs νs : ℕ → FiniteMeasure S} {μ ν : FiniteMeasure S}
    (hμ : Tendsto μs atTop (𝓝 μ)) (hν : Tendsto νs atTop (𝓝 ν))
    (hdom : ∀ n, IsStochasticallyDominated (μs n : Measure S) (νs n : Measure S)) :
    IsStochasticallyDominated (μ : Measure S) (ν : Measure S) := by
  have hmass_eq : ∀ n, (μs n).mass = (νs n).mass := fun n ↦ by
    rw [← ENNReal.coe_inj, FiniteMeasure.ennreal_mass, FiniteMeasure.ennreal_mass]
    exact (hdom n).measure_univ_eq
  have hmass_lim := tendsto_nhds_unique hμ.mass (by simpa only [hmass_eq] using hν.mass)
  by_cases hμ0 : μ = 0
  · have hν0 : ν = 0 := by
      rw [← FiniteMeasure.mass_zero_iff, ← hmass_lim, hμ0, FiniteMeasure.zero_mass]
    subst hμ0 hν0; exact IsStochasticallyDominated.refl 0
  · have : Nonempty S := by
      by_contra h; have : IsEmpty S := not_nonempty_iff.1 h
      exact hμ0 (Subtype.ext (Measure.ext fun s _ ↦ by simp [Set.eq_empty_of_isEmpty s]))
    have hν0 : ν ≠ 0 := fun h ↦ hμ0 (by
      rw [← FiniteMeasure.mass_zero_iff, hmass_lim, h, FiniteMeasure.zero_mass])
    obtain ⟨N, hN⟩ := eventually_atTop.1 <| (hμ.mass.eventually (Ioi_mem_nhds (pos_iff_ne_zero.2
      ((FiniteMeasure.mass_ne_zero_iff μ).2 hμ0)))).mono fun n hn ↦
        (FiniteMeasure.mass_ne_zero_iff (μs n)).1 (ne_of_gt hn)
    have hdom_norm : ∀ k, IsStochasticallyDominated ((μs (k + N)).normalize : Measure S)
        ((νs (k + N)).normalize : Measure S) := fun k ↦ by
      have hμk := hN (k + N) (Nat.le_add_left N k)
      have hνk : νs (k + N) ≠ 0 := by
        rw [← FiniteMeasure.mass_ne_zero_iff, ← hmass_eq]
        exact (FiniteMeasure.mass_ne_zero_iff _).2 hμk
      rw [FiniteMeasure.toMeasure_normalize_eq_of_ne_zero _ hμk,
        FiniteMeasure.toMeasure_normalize_eq_of_ne_zero _ hνk, hmass_eq (k + N)]
      exact (hdom (k + N)).smul _
    have hdom_lim := isStochasticallyDominated_of_tendsto_probabilityMeasure
      ((FiniteMeasure.tendsto_normalize_of_tendsto hμ hμ0).comp (tendsto_add_atTop_nat N))
      ((FiniteMeasure.tendsto_normalize_of_tendsto hν hν0).comp (tendsto_add_atTop_nat N)) hdom_norm
    have hscale : ∀ ρ : FiniteMeasure S,
        (ρ : Measure S) = (ρ.mass : ℝ≥0∞) • (ρ.normalize : Measure S) := fun ρ ↦ by
      ext s _; simpa only [smul_apply, smul_eq_mul, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_mul] using
        congrArg ENNReal.ofNNReal (ρ.self_eq_mass_mul_normalize s)
    rw [hscale μ, hscale ν, hmass_lim]; exact hdom_lim.smul _

end WeakLimits

section Antisymmetry

variable {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
  [PartialOrder S] [OrderClosedTopology S]

/-- **Kamae–Krengel (1978) Lemma 1 — Antisymmetry of stochastic dominance on partially ordered
Polish spaces.** -/
theorem IsStochasticallyDominated.antisymm_polish {μ ν : Measure S}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h₁ : IsStochasticallyDominated μ ν) (h₂ : IsStochasticallyDominated ν μ) : μ = ν := by
  obtain ⟨π, hπ⟩ := exists_isMonotoneCoupling_iff_isStochasticallyDominated_polish'.2 h₁
  let _ : IsFiniteMeasure π := hπ.isCoupling.isFiniteMeasure
  have hK_ex : ∀ m : ℕ, ∃ K : Set S, IsCompact K ∧ ν Kᶜ < ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun m ↦ by
    obtain ⟨K, -, hK_comp, -, hdiff⟩ := MeasurableSet.univ.exists_isCompact_isClosed_sdiff_lt
      (measure_ne_top ν univ) (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top (m + 1)))
    exact ⟨K, hK_comp, by simpa only [compl_eq_univ_sdiff] using hdiff⟩
  choose K hK_comp hK_tail using hK_ex
  obtain ⟨B, hB_count, -, hB_basis⟩ := TopologicalSpace.exists_countable_basis S
  have hC_ae : ∀ (m : ℕ) (U : Set S), U ∈ B →
      ∀ᵐ p ∂π, p.2 ∈ (upperClosure (K m ∩ closure U) : Set S) →
        p.1 ∈ (upperClosure (K m ∩ closure U) : Set S) := fun m U _ ↦ by
    let C : Set S := upperClosure (K m ∩ closure U)
    have hC_meas : MeasurableSet C :=
      ((hK_comp m).inter_right isClosed_closure).isClosed_upperClosure.measurableSet
    have h_eq : μ C = ν C := le_antisymm (h₁.measure_upperSet_le hC_meas (UpperSet.upper _))
      (h₂.measure_upperSet_le hC_meas (UpperSet.upper _))
    have h_inter : π ((C ×ˢ univ) ∩ (univ ×ˢ C)) = π (C ×ˢ univ) :=
      le_antisymm (measure_mono inter_subset_left) <| measure_mono_ae <|
        hπ.ae_le.mono fun p hp h1 ↦ ⟨h1, mem_univ p.1, UpperSet.upper _ hp h1.1⟩
    have h_sdiff_zero : π ((univ ×ˢ C) \ (C ×ˢ univ)) = 0 := by
      have h_eq_cyl : π (univ ×ˢ C) = π (C ×ˢ univ) := by
        rw [hπ.isCoupling.measure_univ_prod hC_meas, hπ.isCoupling.measure_prod_univ hC_meas, h_eq]
      have h_union : π (univ ×ˢ C) =
          π ((univ ×ˢ C) ∩ (C ×ˢ univ)) + π ((univ ×ˢ C) \ (C ×ˢ univ)) := by
        rw [← measure_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
          ((MeasurableSet.univ.prod hC_meas).diff (hC_meas.prod .univ)), inter_union_sdiff]
      rw [inter_comm, h_inter, ← h_eq_cyl] at h_union
      exact (ENNReal.add_right_inj (measure_ne_top π _)).1
        (by simpa only [add_zero] using h_union.symm)
    rw [ae_iff]; refine measure_mono_null (fun p hp ↦ ?_) h_sdiff_zero
    simp only [mem_ofPred_eq, not_imp] at hp; exact ⟨⟨mem_univ p.1, hp.1⟩, fun h1 ↦ hp.2 h1.1⟩
  have hK_union_ae : ∀ᵐ p ∂π, p.2 ∈ ⋃ m : ℕ, K m := by
    have hν_null : ν (⋃ m : ℕ, K m)ᶜ = 0 := nonpos_iff_eq_zero.1 <|
      ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ by
        rw [zero_add]; obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_ne_zero.2 hε.ne')
        have hm' : ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ (m : ℝ≥0∞)⁻¹ := by
          rcases eq_or_ne m 0 with rfl | _; · simp
          exact ENNReal.inv_le_inv.2 (Nat.cast_le.2 (Nat.le_succ m))
        exact (measure_mono (compl_subset_compl.2 (subset_iUnion K m))).trans
          ((hK_tail m).le.trans (hm'.trans hm.le))
    have hπ_null : π (univ ×ˢ (⋃ m : ℕ, K m)ᶜ) = 0 := by
      rw [hπ.isCoupling.measure_univ_prod
        (MeasurableSet.iUnion fun m ↦ (hK_comp m).isClosed.measurableSet).compl, hν_null]
    rw [ae_iff]; refine measure_mono_null (fun p hp ↦ ?_) hπ_null; exact ⟨mem_univ p.1, hp⟩
  have hall_ae := hπ.ae_le.and
    (hK_union_ae.and (ae_all_iff.2 fun m ↦ (ae_ball_iff hB_count).2 (hC_ae m)))
  have hdiag_ae : ∀ᵐ p ∂π, p.1 = p.2 := by
    filter_upwards [hall_ae] with p ⟨hle, hpK, hC⟩; by_contra hne
    obtain ⟨V, W, hV_op, _, hp2V, hp1W, hVW⟩ := orderClosedTopology_iff_nhds_disjoint.1
      inferInstance (fun hge ↦ hne (le_antisymm hle hge))
    obtain ⟨U₀, ⟨hU₀_nhds, hU₀_cl⟩, hU₀V⟩ := (closed_nhds_basis p.2).mem_iff.1 (hV_op.mem_nhds hp2V)
    obtain ⟨U, hUB, hp2U, hUU₀⟩ := hB_basis.mem_nhds_iff.1 hU₀_nhds
    obtain ⟨m, hp2Km⟩ := mem_iUnion.1 hpK
    obtain ⟨z, ⟨-, hzclU⟩, hzp1⟩ := mem_upperClosure.1
      (hC m U hUB (subset_upperClosure ⟨hp2Km, subset_closure hp2U⟩))
    exact hVW z (((hU₀_cl.closure_subset_iff.2 hUU₀).trans hU₀V) hzclU) p.1 hp1W hzp1
  rw [← hπ.isCoupling.fst_eq, ← hπ.isCoupling.snd_eq, Measure.fst, Measure.snd]
  exact Measure.map_congr hdiag_ae

/-- Equal-mass finite Borel measures on a partially ordered Polish space with an order-closed
topology that agree on all closed upper sets are equal. -/
theorem eq_of_forall_measure_isClosed_isUpperSet_eq {μ ν : Measure S}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hmass : μ Set.univ = ν Set.univ)
    (h : ∀ C : Set S, IsClosed C → IsUpperSet C → μ C = ν C) : μ = ν :=
  (isStochasticallyDominated_iff_forall_isClosed_isUpperSet.2
    ⟨hmass, fun C hC hUp ↦ (h C hC hUp).le⟩).antisymm_polish
    (isStochasticallyDominated_iff_forall_isClosed_isUpperSet.2
      ⟨hmass.symm, fun C hC hUp ↦ (h C hC hUp).ge⟩)

end Antisymmetry
end AntisymmetryAndWeakLimits

/-! ### Monotone Kernel Composition-Products and Path-Space Markov Laws -/

section MonotoneCompProdAndPathSpace
section CompProd

variable {E F : Type*} [MeasurableSpace E] [Preorder E] [MeasurableSpace F] [Preorder F]

/-- **Kamae–Krengel–O'Brien Proposition 1 (composition-product monotonicity).** -/
theorem IsStochasticallyMonotoneKernel.compProd_measure {κ : Kernel E F} [IsMarkovKernel κ]
    (hκ : IsStochasticallyMonotoneKernel κ) {μ ν : Measure E} [SFinite μ] [SFinite ν]
    (hμν : IsStochasticallyDominated μ ν) : IsStochasticallyDominated (μ ⊗ₘ κ) (ν ⊗ₘ κ) := by
  rw [isStochasticallyDominated_iff]
  refine ⟨by rw [Measure.compProd_apply_univ, Measure.compProd_apply_univ, hμν.measure_univ_eq],
    fun U hU_meas hU_upper ↦ ?_⟩
  rw [Measure.compProd_apply hU_meas, Measure.compProd_apply hU_meas]
  refine hμν.lintegral_le_of_monotone (fun x y hxy ↦ ?_)
    (Kernel.measurable_kernel_prodMk_left hU_meas)
  exact ((hκ.isStochasticallyDominated hxy).measure_upperSet_le
    (hU_meas.preimage measurable_prodMk_left)
    fun _ _ hb hmem ↦ hU_upper (Prod.mk_le_mk.2 ⟨le_rfl, hb⟩) hmem).trans
    (measure_mono fun _ hmem ↦ hU_upper (Prod.mk_le_mk.2 ⟨hxy, le_rfl⟩) hmem)

end CompProd

section PathSpace

private lemma isStochasticallyDominated_markovChainLaw_prefix {E : Type*} [MeasurableSpace E]
    [Preorder E] {κ : Kernel E E} [IsMarkovKernel κ] (hκ : IsStochasticallyMonotoneKernel κ)
    {μ ν : Measure E} [SFinite μ] [SFinite ν] (hμν : IsStochasticallyDominated μ ν) (n : ℕ) :
    IsStochasticallyDominated
      ((TauCeti.Probability.markovChainLaw μ κ).map fun x (i : Fin (n + 1)) ↦ x i.1)
      ((TauCeti.Probability.markovChainLaw ν κ).map fun x (i : Fin (n + 1)) ↦ x i.1) := by
  induction n with
  | zero =>
    have hc : (fun (x : ℕ → E) (i : Fin 1) ↦ x i.1) =
        (fun (a : E) (_ : Fin 1) ↦ a) ∘ (fun x : ℕ → E ↦ x 0) :=
      funext fun _ ↦ funext fun i ↦ by simp [Fin.fin_one_eq_zero i]
    have hm : Measurable (fun (a : E) (_ : Fin 1) ↦ a) := measurable_pi_iff.2 fun _ ↦ measurable_id
    rw [hc, ← Measure.map_map hm (measurable_pi_apply 0),
      ← Measure.map_map hm (measurable_pi_apply 0),
      TauCeti.Probability.markovChainLaw_map_eval_zero,
      TauCeti.Probability.markovChainLaw_map_eval_zero]
    exact hμν.map (fun _ _ hab _ ↦ hab) hm
  | succ n ih =>
    have hstep : IsStochasticallyMonotoneKernel
        (κ.comap (fun w : Fin (n + 1) → E ↦ w (Fin.last n)) (measurable_pi_apply (Fin.last n))) :=
      isStochasticallyMonotoneKernel_iff.2 fun _ _ hw ↦ by
        rw [Kernel.comap_apply, Kernel.comap_apply]
        exact hκ.isStochasticallyDominated (hw (Fin.last n))
    have hprod : Measurable (fun x : ℕ → E ↦ ((fun i : Fin (n + 1) ↦ x i.1), x (n + 1))) := by
      fun_prop
    have hsnoc :
        Measurable (fun p : (Fin (n + 1) → E) × E ↦ (Fin.snoc p.1 p.2 : Fin (n + 2) → E)) :=
      measurable_pi_iff.2 fun i ↦ Fin.lastCases (by simp only [Fin.snoc_last]; fun_prop)
        (fun _ ↦ by simp only [Fin.snoc_castSucc]; fun_prop) i
    have hc : (fun (x : ℕ → E) (i : Fin (n + 2)) ↦ x i.1) =
        (fun p : (Fin (n + 1) → E) × E ↦ Fin.snoc p.1 p.2) ∘
          (fun x : ℕ → E ↦ ((fun i : Fin (n + 1) ↦ x i.1), x (n + 1))) :=
      funext fun _ ↦ funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i
    rw [hc, ← Measure.map_map hsnoc hprod, ← Measure.map_map hsnoc hprod,
      TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd,
      TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd]
    exact (hstep.compProd_measure ih).map (fun _ _ hpq i ↦
      Fin.lastCases (by simpa only [Fin.snoc_last] using hpq.2)
        (fun j ↦ by simpa only [Fin.snoc_castSucc] using hpq.1 j) i) hsnoc

variable {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
  [Preorder S] [OrderClosedTopology S]

private lemma isStochasticallyDominated_markovChainLaw_of_isFiniteMeasure {κ : Kernel S S}
    [IsMarkovKernel κ] (hκ : IsStochasticallyMonotoneKernel κ)
    {μ ν : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : IsStochasticallyDominated μ ν) :
    IsStochasticallyDominated (TauCeti.Probability.markovChainLaw μ κ)
      (TauCeti.Probability.markovChainLaw ν κ) := by
  let P := TauCeti.Probability.markovChainLaw μ κ; let Q := TauCeti.Probability.markovChainLaw ν κ
  have hmass : P univ = Q univ := by
    rw [← preimage_univ (f := fun x : ℕ → S ↦ x 0),
      ← Measure.map_apply (measurable_pi_apply 0) .univ,
      ← Measure.map_apply (measurable_pi_apply 0) .univ,
      TauCeti.Probability.markovChainLaw_map_eval_zero,
      TauCeti.Probability.markovChainLaw_map_eval_zero, hμν.measure_univ_eq]
  rw [isStochasticallyDominated_iff_forall_isClosed_isUpperSet]
  refine ⟨hmass, fun C hC_cl hC_up ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_⟩
  obtain ⟨K, hKC, hK_comp, -, hdiff⟩ := hC_cl.measurableSet.exists_isCompact_isClosed_sdiff_lt
    (measure_ne_top P C) (ENNReal.coe_ne_zero.2 hε.ne')
  have hPC : P C ≤ P K + ε := calc P C = P (K ∪ (C \ K)) := by rw [union_sdiff_cancel hKC]
    _ ≤ P K + P (C \ K) := measure_union_le _ _
    _ ≤ P K + ε := add_le_add_right hdiff.le _
  refine hPC.trans (add_le_add_left ?_ _)
  let pref : ∀ n : ℕ, (ℕ → S) → (Fin (n + 1) → S) := fun n x i ↦ x i.1
  have hpref_cont : ∀ n, Continuous (pref n) := fun _ ↦ continuous_pi fun i ↦ continuous_apply i.1
  let U_fin : ∀ n : ℕ, Set (Fin (n + 1) → S) := fun n ↦ upperClosure (pref n '' K)
  have hU_cl : ∀ n, IsClosed (U_fin n) := fun n ↦
    (hK_comp.image (hpref_cont n)).isClosed_upperClosure
  let A : ℕ → Set (ℕ → S) := fun n ↦ pref n ⁻¹' U_fin n
  have hA_anti : Antitone A := fun m n hmn x hx ↦ by
    obtain ⟨_, ⟨y, hyK, rfl⟩, hwx⟩ := mem_upperClosure.1 hx
    exact mem_upperClosure.2 ⟨pref m y, ⟨y, hyK, rfl⟩, fun i ↦
      hwx ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.add_le_add_right hmn 1)⟩⟩
  have hInter_sub : (⋂ n : ℕ, A n) ⊆ C := fun x hx ↦ by
    let F : ℕ → Set (ℕ → S) := fun n ↦ K ∩ {y : ℕ → S | ∀ i : Fin (n + 1), y i.1 ≤ x i.1}
    have hF_cl : ∀ n, IsClosed (F n) := fun n ↦ hK_comp.isClosed.inter (by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_le (continuous_apply i.1) continuous_const)
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      F (fun _ _ ⟨hyK, hyle⟩ ↦ ⟨hyK, fun i ↦ hyle i.castSucc⟩)
      (fun n ↦ let ⟨_, ⟨y, hyK, rfl⟩, hwx⟩ := mem_upperClosure.1 (mem_iInter.1 hx n); ⟨y, hyK, hwx⟩)
      (hK_comp.of_isClosed_subset (hF_cl 0) inter_subset_left) hF_cl
    exact hC_up (fun k ↦ (mem_iInter.1 hy k).2 (Fin.last k)) (hKC (mem_iInter.1 hy 0).1)
  have hPQ_A : ∀ n, P K ≤ Q (A n) := fun n ↦ by
    have hm := (hpref_cont n).measurable
    calc P K ≤ P (A n) := measure_mono fun _ hxK ↦ subset_upperClosure ⟨_, hxK, rfl⟩
      _ = (P.map (pref n)) (U_fin n) := (Measure.map_apply hm (hU_cl n).measurableSet).symm
      _ ≤ (Q.map (pref n)) (U_fin n) :=
          (isStochasticallyDominated_markovChainLaw_prefix hκ hμν n).measure_upperSet_le
            (hU_cl n).measurableSet (UpperSet.upper _)
      _ = Q (A n) := Measure.map_apply hm (hU_cl n).measurableSet
  have htend := tendsto_measure_iInter_atTop
    (fun n ↦ ((hU_cl n).measurableSet.preimage (hpref_cont n).measurable).nullMeasurableSet)
    hA_anti ⟨0, measure_ne_top Q (A 0)⟩
  exact (ge_of_tendsto htend (.of_forall hPQ_A)).trans (measure_mono hInter_sub)

/-- **Kamae–Krengel–O'Brien Proposition 2 (path-space kernel monotonicity).** -/
theorem IsStochasticallyMonotoneKernel.markovChainKernel {κ : Kernel S S} [IsMarkovKernel κ]
    (hκ : IsStochasticallyMonotoneKernel κ) :
    IsStochasticallyMonotoneKernel κ.markovChainKernel :=
  isStochasticallyMonotoneKernel_iff.2 fun _ _ hxy ↦ by
    rw [Kernel.markovChainKernel_apply, Kernel.markovChainKernel_apply]
    exact isStochasticallyDominated_markovChainLaw_of_isFiniteMeasure hκ
      (isStochasticallyDominated_dirac_of_le hxy)

/-- **Kamae–Krengel–O'Brien Proposition 2 (path-space law monotonicity).** -/
theorem IsStochasticallyMonotoneKernel.markovChainLaw {κ : Kernel S S} [IsMarkovKernel κ]
    (hκ : IsStochasticallyMonotoneKernel κ) {μ ν : Measure S}
    (hμν : IsStochasticallyDominated μ ν) :
    IsStochasticallyDominated (TauCeti.Probability.markovChainLaw μ κ)
      (TauCeti.Probability.markovChainLaw ν κ) := by
  rw [Measure.markovChainLaw_eq_comp, Measure.markovChainLaw_eq_comp]
  exact hκ.markovChainKernel.comp_measure hμν

end PathSpace
end MonotoneCompProdAndPathSpace

/-! ### Machida–Shibakov Bivariate Markov Coupling Kernel with Absorbing Order Graph -/

section MachidaShibakov
variable {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
  [Preorder S] [OrderClosedTopology S]

private lemma isClosed_orderGraph_eq_one :
    IsClosed {π : ProbabilityMeasure (S × S) | (π : Measure (S × S)) (orderGraph S) = 1} := by
  let _ : PseudoMetricSpace (S × S) := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (S × S)
  let c : S × S → ℝ≥0∞ := (orderGraph S)ᶜ.indicator (1 : S × S → ℝ≥0∞)
  have heq : {π : ProbabilityMeasure (S × S) | (π : Measure (S × S)) (orderGraph S) = 1} =
      {π : ProbabilityMeasure (S × S) | ∫⁻ z, c z ∂(π : Measure (S × S)) ≤ 0} := by
    ext π; simp only [mem_ofPred_eq, c, lintegral_indicator_one measurableSet_orderGraph.compl,
      nonpos_iff_eq_zero]
    have hsum := measure_add_measure_compl (μ := (π : Measure (S × S))) measurableSet_orderGraph
    rw [measure_univ] at hsum
    exact ⟨fun h1 ↦ (ENNReal.add_right_inj ENNReal.one_ne_top).1
        (by simpa only [h1, add_zero] using hsum), fun h0 ↦ by simpa only [h0, add_zero] using hsum⟩
  rw [heq]; exact isClosed_setOfPred_lintegral_le_probabilityMeasure
    lowerSemicontinuous_indicator_compl_orderGraph 0

private lemma isClosed_exists_monotoneCoupling_mem_closed
    {F : Set (ProbabilityMeasure (S × S))} (hF : IsClosed F) :
    IsClosed {q : ProbabilityMeasure S × ProbabilityMeasure S |
      ∃ π ∈ F, IsCoupling (π : Measure (S × S)) (q.1 : Measure S) (q.2 : Measure S) ∧
        (π : Measure (S × S)) (orderGraph S) = 1} := by
  rw [← isSeqClosed_iff_isClosed]; intro qs q hqs hq_lim
  choose πs hπs_F hπs_cpl hπs_G using hqs
  have hμ_lim : Tendsto (fun n ↦ (qs n).1) atTop (𝓝 q.1) := (continuous_fst.tendsto q).comp hq_lim
  have hν_lim : Tendsto (fun n ↦ (qs n).2) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hq_lim
  obtain ⟨_, π, _, _, hπ_tend, hπ_cpl⟩ :=
    exists_isCoupling_tendsto_of_isTightMeasureSet (l := atTop)
      ⟨univ, univ_mem, by simpa only [image_univ] using isTightMeasureSet_range_of_tendsto hμ_lim⟩
      ⟨univ, univ_mem, by simpa only [image_univ] using isTightMeasureSet_range_of_tendsto hν_lim⟩
      hμ_lim hν_lim (.of_forall hπs_cpl)
  exact ⟨π, hF.mem_of_tendsto hπ_tend (.of_forall hπs_F), hπ_cpl,
    isClosed_orderGraph_eq_one.mem_of_tendsto hπ_tend (.of_forall hπs_G)⟩

/-- **Machida–Shibakov (2010) Theorem 2.3 — Bivariate Markov coupling kernel with absorbing
order graph.** -/
theorem exists_markovKernel_isCoupling_absorbing_orderGraph (κ : Kernel S S) [IsMarkovKernel κ]
    (hκ : IsStochasticallyMonotoneKernel κ) :
    ∃ M : Kernel (S × S) (S × S), IsMarkovKernel M ∧
      (∀ p : S × S, IsCoupling (M p) (κ p.1) (κ p.2)) ∧
      (∀ p : S × S, p.1 ≤ p.2 → M p (orderGraph S) = 1) := by
  classical
  let μp : S × S → ProbabilityMeasure S := fun p ↦ ⟨κ p.1, IsMarkovKernel.isProbabilityMeasure p.1⟩
  let νp : S × S → ProbabilityMeasure S := fun p ↦ ⟨κ p.2, IsMarkovKernel.isProbabilityMeasure p.2⟩
  have hpair_meas : Measurable (fun p : S × S ↦ (μp p, νp p)) :=
    (κ.measurable.comp measurable_fst).subtype_mk.prodMk
      (κ.measurable.comp measurable_snd).subtype_mk
  let Γ : S × S → Set (ProbabilityMeasure (S × S)) := fun p ↦
    if p.1 ≤ p.2 then {π : ProbabilityMeasure (S × S) |
      IsCoupling (π : Measure (S × S)) (κ p.1) (κ p.2) ∧ (π : Measure (S × S)) (orderGraph S) = 1}
    else {(μp p).prod (νp p)}
  have hΓ_closed : ∀ p : S × S, IsClosed (Γ p) := fun p ↦ by
    dsimp only [Γ]; split_ifs
    exacts [(isClosed_setOfPred_isCoupling (μp p) (νp p)).inter isClosed_orderGraph_eq_one,
      isClosed_singleton]
  have hΓ_ne : ∀ p : S × S, (Γ p).Nonempty := fun p ↦ by
    dsimp only [Γ]; split_ifs with hle
    · obtain ⟨π, hπ⟩ := exists_isMonotoneCoupling_iff_isStochasticallyDominated_polish'.2
        (hκ.isStochasticallyDominated hle)
      refine ⟨⟨π, hπ.isCoupling.isProbabilityMeasure⟩, hπ.isCoupling, ?_⟩
      have hsum := measure_add_measure_compl (μ := π) measurableSet_orderGraph
      have : IsProbabilityMeasure π := hπ.isCoupling.isProbabilityMeasure
      rwa [measure_univ, show π (orderGraph S)ᶜ = 0 from ae_iff.1 hπ.ae_le, add_zero] at hsum
    · exact ⟨(μp p).prod (νp p), mem_singleton _⟩
  have hΓ_meas : ∀ U : Set (ProbabilityMeasure (S × S)), IsOpen U →
      MeasurableSet {p : S × S | (Γ p ∩ U).Nonempty} := fun U hU ↦ by
    have hsplit : {p : S × S | (Γ p ∩ U).Nonempty} =
        ({p : S × S | p.1 ≤ p.2 ∧ ∃ π ∈ U, IsCoupling (π : Measure (S × S)) (κ p.1) (κ p.2) ∧
          (π : Measure (S × S)) (orderGraph S) = 1} ∪
        {p : S × S | ¬ p.1 ≤ p.2 ∧ (μp p).prod (νp p) ∈ U}) := by
      ext p; simp only [mem_ofPred_eq, mem_union, Γ]; split_ifs with hle
      · refine ⟨fun ⟨π, ⟨h1, h2⟩, hU⟩ ↦ .inl ⟨hle, π, hU, h1, h2⟩, ?_⟩
        rintro (⟨-, π, hU, h1, h2⟩ | ⟨hn, -⟩); exacts [⟨π, ⟨h1, h2⟩, hU⟩, (hn hle).elim]
      · refine ⟨fun ⟨π, hEq, hU⟩ ↦ .inr ⟨hle, mem_singleton_iff.1 hEq ▸ hU⟩, ?_⟩
        rintro (⟨h', -⟩ | ⟨-, hm⟩); exacts [(hle h').elim, ⟨_, mem_singleton _, hm⟩]
    rw [hsplit]; refine MeasurableSet.union ?_ ?_
    · let _ : PseudoMetricSpace (ProbabilityMeasure (S × S)) :=
        TopologicalSpace.pseudoMetrizableSpacePseudoMetric (ProbabilityMeasure (S × S))
      obtain ⟨F, hF_cl, -, hFU, -⟩ := hU.exists_iUnion_isClosed
      have heq1 : {p : S × S | p.1 ≤ p.2 ∧ ∃ π ∈ U,
          IsCoupling (π : Measure (S × S)) (κ p.1) (κ p.2) ∧
            (π : Measure (S × S)) (orderGraph S) = 1} =
          orderGraph S ∩ ⋃ k : ℕ, (fun p : S × S ↦ (μp p, νp p)) ⁻¹'
            {q : ProbabilityMeasure S × ProbabilityMeasure S |
              ∃ π ∈ F k, IsCoupling (π : Measure (S × S)) (q.1 : Measure S) (q.2 : Measure S) ∧
                (π : Measure (S × S)) (orderGraph S) = 1} := by
        ext p; simp only [mem_ofPred_eq, mem_inter_iff, mem_orderGraph_iff, mem_iUnion,
          mem_preimage, ← hFU, μp, νp]
        exact ⟨fun ⟨hle, π, ⟨k, hk⟩, h1, h2⟩ ↦ ⟨hle, k, π, hk, h1, h2⟩,
          fun ⟨hle, k, π, hk, h1, h2⟩ ↦ ⟨hle, π, ⟨k, hk⟩, h1, h2⟩⟩
      rw [heq1]; exact measurableSet_orderGraph.inter (MeasurableSet.iUnion fun k ↦
        hpair_meas (isClosed_exists_monotoneCoupling_mem_closed (hF_cl k)).measurableSet)
    · have hprod_meas : Measurable (fun p : S × S ↦ (μp p).prod (νp p)) := by
        have h : (fun p : S × S ↦ (μp p).prod (νp p)) =
            (fun q : ProbabilityMeasure S × ProbabilityMeasure S ↦
              (⟨(q.1 : Measure S).prod (q.2 : Measure S), inferInstance⟩ :
                ProbabilityMeasure (S × S))) ∘ (fun p ↦ (μp p, νp p)) :=
          funext fun _ ↦
            ProbabilityMeasure.toMeasure_injective (ProbabilityMeasure.toMeasure_prod _ _)
        rw [h]; exact ProbabilityMeasure.measurable_fun_prod.subtype_mk.comp hpair_meas
      have heq2 : {p : S × S | ¬ p.1 ≤ p.2 ∧ (μp p).prod (νp p) ∈ U} =
          (orderGraph S)ᶜ ∩ (fun p : S × S ↦ (μp p).prod (νp p)) ⁻¹' U := by ext p; simp
      rw [heq2]; exact measurableSet_orderGraph.compl.inter (hprod_meas hU.measurableSet)
  obtain ⟨f, hf_meas, hf_mem⟩ := exists_measurable_forall_mem (M := Γ) hΓ_closed hΓ_ne hΓ_meas
  refine ⟨⟨fun p ↦ (f p : Measure (S × S)), hf_meas.subtype_val⟩, ⟨fun p ↦ (f p).2⟩,
    fun p ↦ ?_, fun p hle ↦ ?_⟩
  · have hm := hf_mem p; dsimp only [Γ] at hm; split_ifs at hm; · exact hm.1
    change IsCoupling ((f p : ProbabilityMeasure (S × S)) : Measure (S × S)) (κ p.1) (κ p.2)
    rw [mem_singleton_iff.1 hm, ProbabilityMeasure.toMeasure_prod]; exact isCoupling_prod _ _
  · have hm := hf_mem p; simp only [Γ, hle, ↓reduceIte, mem_ofPred_eq] at hm; exact hm.2

end MachidaShibakov

/-! ### Concrete Non-Dirac Witnesses on `ℝ` -/

section ConcreteWitnesses

private lemma half_dirac_add_ne_dirac {a b : ℝ} (hab : a ≠ b) (x : ℝ) :
    ((2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b) ≠ Measure.dirac x := by
  intro hx
  have ha := congrArg (fun m : Measure ℝ ↦ m {a}) hx
  have hb := congrArg (fun m : Measure ℝ ↦ m {b}) hx
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
    indicator_singleton, Pi.one_apply] at ha hb
  by_cases hxa : x = a
  · subst hxa; rw [Pi.single_eq_same, Pi.single_eq_of_ne hab, mul_zero, zero_add, mul_one] at hb
    exact (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top) hb
  · rw [Pi.single_eq_same, Pi.single_eq_of_ne hab.symm, Pi.single_eq_of_ne hxa, mul_one, mul_zero,
      add_zero] at ha
    exact (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top) ha

/-- Positive witness on `ℝ`: distinct non-Dirac probability measures attaining maximal order
coupling with `upperSetDiscrepancy μ ν = 0` and strict stochastic dominance. -/
theorem exists_nonDirac_max_order_coupling_real :
    ∃ (μ ν : Measure ℝ) (π : Measure (ℝ × ℝ)), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ x : ℝ, μ ≠ Measure.dirac x) ∧ (∀ y : ℝ, ν ≠ Measure.dirac y) ∧
      IsStochasticallyDominated μ ν ∧ ¬ IsStochasticallyDominated ν μ ∧
      upperSetDiscrepancy μ ν = 0 ∧ IsCoupling π μ ν ∧ π.real (orderGraph ℝ) = 1 := by
  let μ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1
  let ν : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2
  have hdom : IsStochasticallyDominated μ ν :=
    ((isStochasticallyDominated_dirac_of_le (by norm_num : (0 : ℝ) ≤ 1)).smul 2⁻¹).add
      ((isStochasticallyDominated_dirac_of_le (by norm_num : (1 : ℝ) ≤ 2)).smul 2⁻¹)
  have hndom : ¬ IsStochasticallyDominated ν μ := fun hrev ↦ by
    have hle := hrev.measure_upperSet_le measurableSet_Ici (IsUpperSet.Ici (2 : ℝ))
    simp only [μ, ν, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Ici, indicator, mem_Ici, Pi.one_apply] at hle
    norm_num at hle
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have hν : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_two_add_inv_two]⟩
  obtain ⟨π, hπ_cpl, hπ_eq, -⟩ := exists_max_order_coupling_polish μ ν
  have hdisc := upperSetDiscrepancy_eq_zero_of_isStochasticallyDominated hdom
  rw [hdisc, sub_zero] at hπ_eq
  exact ⟨μ, ν, π, hμ, hν, half_dirac_add_ne_dirac zero_ne_one,
    half_dirac_add_ne_dirac (by norm_num), hdom, hndom, hdisc, hπ_cpl, hπ_eq⟩

/-- Negative witness on `ℝ`: non-dominated probability measures with `0 < upperSetDiscrepancy μ ν`
and `σ.real (orderGraph ℝ) < 1` for every coupling `σ`. -/
theorem exists_upperSetDiscrepancy_pos_real :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      ¬ IsStochasticallyDominated μ ν ∧ 0 < upperSetDiscrepancy μ ν ∧
      ∀ σ : Measure (ℝ × ℝ), IsCoupling σ μ ν → σ.real (orderGraph ℝ) < 1 := by
  let μ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2
  let ν : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have hν : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_two_add_inv_two]⟩
  have hndom : ¬ IsStochasticallyDominated μ ν := fun hdom ↦ by
    have hle := hdom.measure_upperSet_le measurableSet_Ici (IsUpperSet.Ici (2 : ℝ))
    simp only [μ, ν, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Ici, indicator, mem_Ici, Pi.one_apply] at hle
    norm_num at hle
  have hpos : 0 < upperSetDiscrepancy μ ν := by
    have h := measureReal_sub_le_upperSetDiscrepancy (μ := μ) (ν := ν)
      measurableSet_Ici (IsUpperSet.Ici (2 : ℝ))
    simp only [μ, ν, measureReal_def, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Ici, indicator, mem_Ici, Pi.one_apply] at h
    norm_num at h; linarith
  exact ⟨μ, ν, hμ, hν, hndom, hpos, fun σ hσ ↦ by
    linarith [measureReal_orderGraph_le_one_sub_upperSetDiscrepancy hσ measurableSet_orderGraph]⟩

end ConcreteWitnesses
end ProbabilityTheory
