module

public import PaperLib.Probability.LargeDeviations.Basic
public import PaperLib.Probability.LargeDeviations.Cramer
public import PaperLib.Probability.LargeDeviations.GartnerEllis
public import PaperLib.Probability.LargeDeviations.InverseContraction
public import PaperLib.Probability.LargeDeviations.Varadhan
public import TauCeti.Probability.LargeDeviations.Contraction

import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Data.EReal.Operations

/-!
# Large Deviation Transfer Principles: Contraction, Tightness, and Exponential Equivalence

This module develops the structural transfer calculus of large deviation theory (Dembo–Zeitouni,
Chapter 4) on top of `TauCeti.Probability.LargeDeviations.{Basic,Contraction}` and
`PaperLib.Probability.LargeDeviations.{Basic,Cramer,GartnerEllis,InverseContraction,Varadhan}`:

- Uniqueness of lower semicontinuous rate functions on regular and locally compact spaces.
- The contracted rate function `contractionRate f I y = ⨅ x ∈ f ⁻¹' {y}, I x`, goodness
  preservation under continuous maps, compositionality, and the Contraction Principle (for full
  LDPs under continuous maps and weak LDPs under proper continuous maps).
- Exponential tightness calculus: equivalence of weak and full LDPs under exponential tightness,
  and preservation of exponential tightness under continuous pushforwards, binary products, finite
  products, and countable products with exponentially summable marginal tails.
- The Inverse Contraction Principle along continuous injections and bijections under exponential
  tightness.
- Exponential equivalence on pseudometric/metric spaces (equivalence relation, stability under
  uniformly continuous maps, preservation of exponential tightness on proper metric spaces, and
  full good-rate LDP invariance) together with the Extended Contraction Principle for
  exponentially good continuous approximations converging uniformly on sublevel sets.
- Concrete non-vacuity witnesses on `ℝ`.

## Main declarations

- `ProbabilityTheory.LDPTransfer.rateFunction_unique_regular`,
  `ProbabilityTheory.LDPTransfer.rateFunction_unique_locallyCompact`,
  `ProbabilityTheory.LDPTransfer.neg_rate_eq_sInf_open_liminf`,
  `ProbabilityTheory.LDPTransfer.neg_rate_eq_sInf_open_limsup`.
- `ProbabilityTheory.LDPTransfer.contractionRate`,
  `ProbabilityTheory.LDPTransfer.contractionRate_def`,
  `ProbabilityTheory.LDPTransfer.contractionRate_apply`,
  `ProbabilityTheory.LDPTransfer.contractionRate_le`,
  `ProbabilityTheory.LDPTransfer.le_contractionRate_iff`,
  `ProbabilityTheory.LDPTransfer.iInf_contractionRate`,
  `ProbabilityTheory.LDPTransfer.contractionRate_id`,
  `ProbabilityTheory.LDPTransfer.contractionRate_comp`,
  `ProbabilityTheory.LDPTransfer.exists_eq_contractionRate`,
  `ProbabilityTheory.LDPTransfer.contractionRate_sublevel`,
  `ProbabilityTheory.LDPTransfer.contractionRate_isGoodRateFunction`,
  `ProbabilityTheory.LDPTransfer.ldp_pushforward_contraction`,
  `ProbabilityTheory.LDPTransfer.weakLDP_pushforward_of_isProperMap`.
- `ProbabilityTheory.LDPTransfer.hasLDP_iff_hasWeakLDP_of_expTight`,
  `ProbabilityTheory.LDPTransfer.isGoodRateFunction_of_weakLDP_expTight`,
  `ProbabilityTheory.LDPTransfer.isExponentiallyTight_map_of_continuous`,
  `ProbabilityTheory.LDPTransfer.isExponentiallyTight_prod`,
  `ProbabilityTheory.LDPTransfer.isExponentiallyTight_pi_finite`,
  `ProbabilityTheory.LDPTransfer.isExponentiallyTight_countable_pi`.
- `ProbabilityTheory.LDPTransfer.inverse_contraction_of_expTight`,
  `ProbabilityTheory.LDPTransfer.inverse_contraction_bijection_of_expTight`,
  `ProbabilityTheory.LDPTransfer.inverse_contraction_isGoodRateFunction`.
- `ProbabilityTheory.LDPTransfer.AreExponentiallyEquivalent`,
  `ProbabilityTheory.LDPTransfer.areExponentiallyEquivalent_def`,
  `ProbabilityTheory.LDPTransfer.AreExponentiallyEquivalent.refl`,
  `ProbabilityTheory.LDPTransfer.AreExponentiallyEquivalent.symm`,
  `ProbabilityTheory.LDPTransfer.AreExponentiallyEquivalent.trans`,
  `ProbabilityTheory.LDPTransfer.AreExponentiallyEquivalent.comp_uniformContinuous`,
  `ProbabilityTheory.LDPTransfer.isExponentiallyTight_of_areExponentiallyEquivalent_proper`,
  `ProbabilityTheory.LDPTransfer.ldp_of_exponentiallyEquivalent`,
  `ProbabilityTheory.LDPTransfer.contractionRate_isGoodRateFunction_of_uniformOnSublevels`,
  `ProbabilityTheory.LDPTransfer.ldp_extended_contraction`,
  `ProbabilityTheory.LDPTransfer.ldp_uniform_approx_contraction`.
- `ProbabilityTheory.LDPTransfer.ldp_pushforward_contraction_affine_gaussian_witness`,
  `ProbabilityTheory.LDPTransfer.areExponentiallyEquivalent_shift_witness`,
  `ProbabilityTheory.LDPTransfer.inverse_contraction_arctan_witness`.
-/

public section

open Filter Topology MeasureTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory.LDPTransfer

/-! ### Rate-Function Uniqueness and Local Variational Formula -/

section RateUniqueness

variable {ι X : Type*}

/-- **Uniqueness of rate functions on regular spaces.** Along any nontrivial filter `l`, a family
of measures on a regular space admits at most one lower semicontinuous rate function for `HasLDP`.
(In particular, this holds on every regular Hausdorff space.) -/
theorem rateFunction_unique_regular [TopologicalSpace X] [RegularSpace X] [MeasurableSpace X]
    {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} {μ : ι → Measure X}
    {I₁ I₂ : X → ℝ≥0∞} (h₁ : HasLDP l ε μ I₁) (h₂ : HasLDP l ε μ I₂) :
    I₁ = I₂ :=
  h₁.rate_unique h₂

/-- **Uniqueness of weak-LDP rate functions on locally compact spaces.** -/
theorem rateFunction_unique_locallyCompact [TopologicalSpace X] [LocallyCompactSpace X]
    [MeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} {μ : ι → Measure X}
    {I₁ I₂ : X → ℝ≥0∞} (h₁ : HasWeakLDP l ε μ I₁) (h₂ : HasWeakLDP l ε μ I₂) :
    I₁ = I₂ :=
  h₁.rate_unique h₂

/-- Pointwise lower-limit identification of `-I x` over open neighborhoods on a regular space. -/
theorem neg_rate_eq_sInf_open_liminf [TopologicalSpace X] [RegularSpace X] [MeasurableSpace X]
    {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} {μ : ι → Measure X} {I : X → ℝ≥0∞}
    (h : HasLDP l ε μ I) (x : X) :
    -(I x : EReal) = sInf ((fun G : Set X ↦
      liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l) ''
      {G : Set X | IsOpen G ∧ x ∈ G}) :=
  h.neg_apply_eq_sInf_liminf x

/-- Pointwise upper-limit identification of `-I x` over open neighborhoods on a regular space. -/
theorem neg_rate_eq_sInf_open_limsup [TopologicalSpace X] [RegularSpace X] [MeasurableSpace X]
    {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} {μ : ι → Measure X} {I : X → ℝ≥0∞}
    (h : HasLDP l ε μ I) (x : X) :
    -(I x : EReal) = sInf ((fun G : Set X ↦
      limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l) ''
      {G : Set X | IsOpen G ∧ x ∈ G}) :=
  h.neg_apply_eq_sInf_limsup x

end RateUniqueness

/-! ### Contraction Rate and the Contraction Principle -/

section ContractionPrinciple

variable {ι X Y Z : Type*}

/-- Pushforward (contracted) rate function `I_f(y) = inf {I(x) | f(x) = y}` in `ℝ≥0∞`, extending
the canonical `TauCeti.Probability.contractedRate` carrier. -/
noncomputable def contractionRate (f : X → Y) (I : X → ℝ≥0∞) (y : Y) : ℝ≥0∞ :=
  TauCeti.Probability.contractedRate f I y

/-- Definitional bridge from `contractionRate` to `TauCeti.Probability.contractedRate`. -/
theorem contractionRate_def (f : X → Y) (I : X → ℝ≥0∞) :
    contractionRate f I = TauCeti.Probability.contractedRate f I := by rfl

/-- Pointwise fiber-infimum formula for `contractionRate`. -/
@[simp, grind =]
theorem contractionRate_apply (f : X → Y) (I : X → ℝ≥0∞) (y : Y) :
    contractionRate f I y = ⨅ x ∈ f ⁻¹' {y}, I x :=
  TauCeti.Probability.contractedRate_apply f I y

/-- Pointwise inequality `contractionRate f I (f x) ≤ I x`. -/
theorem contractionRate_le (f : X → Y) (I : X → ℝ≥0∞) (x : X) :
    contractionRate f I (f x) ≤ I x :=
  TauCeti.Probability.contractedRate_le

/-- Lower-bound characterization of `contractionRate f I y`. -/
theorem le_contractionRate_iff {a : ℝ≥0∞} {f : X → Y} {I : X → ℝ≥0∞} {y : Y} :
    a ≤ contractionRate f I y ↔ ∀ x, f x = y → a ≤ I x :=
  TauCeti.Probability.le_contractedRate_iff

/-- Infimum of `contractionRate f I` over a set `A ⊆ Y` equals the infimum of `I` over `f ⁻¹' A`. -/
theorem iInf_contractionRate (f : X → Y) (I : X → ℝ≥0∞) (A : Set Y) :
    (⨅ y ∈ A, contractionRate f I y) = ⨅ x ∈ f ⁻¹' A, I x :=
  TauCeti.Probability.iInf_contractedRate f I A

/-- Contracting along the identity map leaves any rate function unchanged. -/
@[simp, grind =]
theorem contractionRate_id (I : X → ℝ≥0∞) : contractionRate id I = I := by
  ext x; simp [contractionRate_apply]

/-- Functoriality of `contractionRate` under map composition:
`contractionRate (g ∘ f) I = contractionRate g (contractionRate f I)`. -/
theorem contractionRate_comp (g : Y → Z) (f : X → Y) (I : X → ℝ≥0∞) :
    contractionRate (g ∘ f) I = contractionRate g (contractionRate f I) := by
  ext z
  rw [contractionRate_apply, contractionRate_apply, iInf_contractionRate]
  rfl

/-- For a good rate function `I` and continuous `f`, every finite value of `contractionRate f I`
is attained at some point in the fiber `f ⁻¹' {y}`. -/
theorem exists_eq_contractionRate [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} {I : X → ℝ≥0∞} (hI : IsGoodRateFunction I) (hf : Continuous f)
    {y : Y} (hy : contractionRate f I y ≠ ∞) :
    ∃ x : X, f x = y ∧ I x = contractionRate f I y :=
  hI.exists_eq_contractedRate hf hy

/-- Sublevel-set image identity `{y | contractionRate f I y ≤ α} = f '' {x | I x ≤ α}` for a
good rate function `I`, continuous `f`, and finite `α`. -/
theorem contractionRate_sublevel [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} {I : X → ℝ≥0∞} (hI : IsGoodRateFunction I) (hf : Continuous f)
    {α : ℝ≥0∞} (hα : α ≠ ∞) :
    {y : Y | contractionRate f I y ≤ α} = f '' {x : X | I x ≤ α} :=
  hI.contractedRate_sublevel hf α hα

/-- **Preservation of goodness under continuous maps.** If `I : X → ℝ≥0∞` is a good rate function
and `f : X → Y` is continuous into a Hausdorff space `Y`, then `contractionRate f I` is a good
rate function on `Y`. -/
theorem contractionRate_isGoodRateFunction [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} {I : X → ℝ≥0∞} (hI : IsGoodRateFunction I) (hf : Continuous f) :
    IsGoodRateFunction (contractionRate f I) :=
  hI.contractedRate hf

/-- **Contraction Principle (Dembo–Zeitouni Theorem 4.2.1).** If `μ` satisfies a full LDP with
good rate function `I` on `X` and `f : X → Y` is continuous into a Hausdorff Borel space `Y`,
then the pushforwards `(μ i).map f` satisfy a full LDP with good rate function
`contractionRate f I`. -/
theorem ldp_pushforward_contraction [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X} {I : X → ℝ≥0∞} {f : X → Y}
    (h : HasLDP l ε μ I) (hI : IsGoodRateFunction I) (hf : Continuous f) :
    HasLDP l ε (fun i ↦ (μ i).map f) (contractionRate f I) :=
  h.map hI hf

/-- **Weak Contraction Principle for proper continuous maps.** If `μ` satisfies `HasWeakLDP` with
rate `I` on `X` and `f : X → Y` is a proper continuous map into a Hausdorff Borel space `Y`, then
`(μ i).map f` satisfies `HasWeakLDP` with rate `contractionRate f I` (assuming `I` is good so
`contractionRate f I` is lower semicontinuous). -/
theorem weakLDP_pushforward_of_isProperMap [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X} {I : X → ℝ≥0∞} {f : X → Y}
    (hw : HasWeakLDP l ε μ I) (hI : IsGoodRateFunction I) (hf : Continuous f)
    (hprop : IsProperMap f) :
    HasWeakLDP l ε (fun i ↦ (μ i).map f) (contractionRate f I) where
  lowerSemicontinuous := (contractionRate_isGoodRateFunction hI hf).lowerSemicontinuous
  lower_bound G hG := by
    have hmap : ∀ i, ((μ i).map f) G = μ i (f ⁻¹' G) := fun i ↦
      Measure.map_apply hf.measurable hG.measurableSet
    simp_rw [hmap, sInf_image, iInf_contractionRate]
    simpa only [sInf_image] using hw.lower_bound (f ⁻¹' G) (hG.preimage hf)
  upper_bound K hK := by
    have hmap : ∀ i, ((μ i).map f) K = μ i (f ⁻¹' K) := fun i ↦
      Measure.map_apply hf.measurable hK.isClosed.measurableSet
    simp_rw [hmap, sInf_image, iInf_contractionRate]
    simpa only [sInf_image] using hw.upper_bound (f ⁻¹' K) (hprop.isCompact_preimage hK)

end ContractionPrinciple

/-! ### Exponential Tightness Calculus -/

section ExponentialTightness

variable {ι X Y : Type*}

/-- **Equivalence of weak and full LDP under exponential tightness.** On a Hausdorff space with
`ε → 0`, an exponentially tight family satisfies `HasLDP l ε μ I` if and only if it satisfies
`HasWeakLDP l ε μ I`. -/
theorem hasLDP_iff_hasWeakLDP_of_expTight [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    {l : Filter ι} {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    {μ : ι → Measure X} (ht : IsExponentiallyTight l ε μ) {I : X → ℝ≥0∞} :
    HasLDP l ε μ I ↔ HasWeakLDP l ε μ I :=
  ⟨HasLDP.hasWeakLDP, fun hw ↦ hw.hasLDP_of_isExponentiallyTight hε ht⟩

/-- Under exponential tightness on a Hausdorff space along a nontrivial filter, any weak-LDP rate
function is automatically good. -/
theorem isGoodRateFunction_of_weakLDP_expTight [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} {μ : ι → Measure X}
    {I : X → ℝ≥0∞} (hw : HasWeakLDP l ε μ I) (ht : IsExponentiallyTight l ε μ) :
    IsGoodRateFunction I :=
  hw.isGoodRateFunction_of_isExponentiallyTight ht

/-- **Preservation of exponential tightness under continuous maps.** If `μ` is exponentially tight
on `X` and `f : X → Y` is continuous into a Hausdorff Borel space `Y`, then `(μ i).map f` is
exponentially tight on `Y`. -/
theorem isExponentiallyTight_map_of_continuous [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X} {f : X → Y}
    (hf : Continuous f) (ht : IsExponentiallyTight l ε μ) :
    IsExponentiallyTight l ε (fun i ↦ (μ i).map f) := by
  rw [isExponentiallyTight_def]
  intro M
  obtain ⟨K, hK, hKc⟩ := (isExponentiallyTight_def l ε μ).1 ht M
  refine ⟨f '' K, hK.image hf, lt_of_le_of_lt ?_ hKc⟩
  refine limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
    (ENNReal.log_monotone ?_) (EReal.coe_nonneg.2 (ε i).2))
  rw [Measure.map_apply hf.measurable (hK.image hf).isClosed.isOpen_compl.measurableSet]
  exact measure_mono fun x hx hxK ↦ hx (mem_image_of_mem f hxK)

/-- **Preservation of exponential tightness under binary product measures.** If `μ` on `X` and `ν`
on `Y` are exponentially tight probability-measure families with `ε → 0`, then `(μ i).prod (ν i)`
is exponentially tight on `X × Y`. -/
theorem isExponentiallyTight_prod [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y]
    {l : Filter ι} {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    {μ : ι → Measure X} {ν : ι → Measure Y}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (htμ : IsExponentiallyTight l ε μ) (htν : IsExponentiallyTight l ε ν) :
    IsExponentiallyTight l ε (fun i ↦ (μ i).prod (ν i)) := by
  rw [isExponentiallyTight_def]
  intro M
  obtain ⟨K₁, hK₁, hK₁c⟩ := (isExponentiallyTight_def l ε μ).1 htμ M
  obtain ⟨K₂, hK₂, hK₂c⟩ := (isExponentiallyTight_def l ε ν).1 htν M
  refine ⟨K₁ ×ˢ K₂, hK₁.prod hK₂, ?_⟩
  have hsub : (K₁ ×ˢ K₂)ᶜ ⊆ (K₁ᶜ ×ˢ (Set.univ : Set Y)) ∪ ((Set.univ : Set X) ×ˢ K₂ᶜ) := by
    rintro ⟨x, y⟩ hxy
    simp only [mem_compl_iff, mem_prod, not_and_or] at hxy
    exact hxy.imp (fun hx ↦ ⟨hx, trivial⟩) (fun hy ↦ ⟨trivial, hy⟩)
  have hmeas : ∀ i, ((μ i).prod (ν i)) (K₁ ×ˢ K₂)ᶜ ≤ μ i K₁ᶜ + ν i K₂ᶜ := fun i ↦ by
    calc ((μ i).prod (ν i)) (K₁ ×ˢ K₂)ᶜ
      _ ≤ ((μ i).prod (ν i)) ((K₁ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ K₂ᶜ)) := measure_mono hsub
      _ ≤ ((μ i).prod (ν i)) (K₁ᶜ ×ˢ Set.univ) + ((μ i).prod (ν i)) (Set.univ ×ˢ K₂ᶜ) :=
          measure_union_le _ _
      _ = μ i K₁ᶜ + ν i K₂ᶜ := by
          rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul]
  refine ((limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
    (ENNReal.log_monotone (hmeas i)) (EReal.coe_nonneg.2 (ε i).2))).trans_eq
    (limsup_mul_log_add hε _ _)).trans_lt (max_lt hK₁c hK₂c)

/-- **Preservation of exponential tightness under finite-indexed products.** For a finite index
type `α`, if a family of measures `μ i` on `∀ a : α, X a` has exponentially tight coordinate
marginals `(μ i).map (Function.eval a)` for every `a : α` (with `ε → 0` and `ε > 0` eventually),
then `μ` itself is exponentially tight on `∀ a : α, X a`. -/
theorem isExponentiallyTight_pi_finite {α : Type*} [Finite α] {X : α → Type*}
    [∀ a, TopologicalSpace (X a)] [∀ a, T2Space (X a)]
    [∀ a, MeasurableSpace (X a)] [∀ a, BorelSpace (X a)]
    {l : Filter ι} {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {μ : ι → Measure (∀ a, X a)}
    (ht : ∀ a : α, IsExponentiallyTight l ε (fun i ↦ (μ i).map (Function.eval a))) :
    IsExponentiallyTight l ε μ := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [isExponentiallyTight_def]
  intro M
  choose K hK_cpt hK_bound using fun a ↦ (isExponentiallyTight_def l ε _).1 (ht a) M
  refine ⟨Set.univ.pi K, isCompact_univ_pi hK_cpt, ?_⟩
  have hsub : (Set.univ.pi K)ᶜ ⊆ ⋃ a ∈ (Finset.univ : Finset α),
      (Function.eval a) ⁻¹' (K a)ᶜ := by
    intro x hx
    simp only [mem_compl_iff, mem_univ_pi, not_forall] at hx
    obtain ⟨a, ha⟩ := hx
    exact mem_biUnion (Finset.mem_univ a) ha
  have hlim : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Set.univ.pi K)ᶜ)) l ≤
      (Finset.univ : Finset α).sup (fun a ↦ limsup (fun i ↦
        ((ε i : ℝ) : EReal) * ENNReal.log (μ i ((Function.eval a) ⁻¹' (K a)ᶜ))) l) :=
    (limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone (measure_mono hsub)) (EReal.coe_nonneg.2 (ε i).2))).trans_eq
      (limsup_mul_log_measure_biUnion_finset hε hε_pos μ Finset.univ _)
  refine hlim.trans_lt ?_
  rw [Finset.sup_lt_iff (by rw [← EReal.coe_neg]; exact EReal.bot_lt_coe _)]
  intro a _
  have heq : ∀ i, μ i ((Function.eval a) ⁻¹' (K a)ᶜ) =
      ((μ i).map (Function.eval a)) (K a)ᶜ := fun i ↦
    (Measure.map_apply (measurable_pi_apply a)
      (hK_cpt a).isClosed.isOpen_compl.measurableSet).symm
  simpa only [heq] using hK_bound a

/-- **Exponential tightness on countable products via Tychonoff's theorem.** Let `μ i` be measures
on `∀ n : ℕ, X n` along `l` with `ε → 0` and `ε > 0` eventually. Suppose for every `M : ℝ≥0`
there exist compact sets `K n ⊆ X n` whose coordinate complements satisfy the uniform geometric
exponential bound `μ i ((Function.eval n) ⁻¹' (K n)ᶜ) ≤ exp (-(M + n + 1) / ε i)` eventually
along `l` (uniformly in `n`). Then `μ` is exponentially tight on `∀ n : ℕ, X n`. -/
theorem isExponentiallyTight_countable_pi {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
    [∀ n, MeasurableSpace (X n)] {l : Filter ι} {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {μ : ι → Measure (∀ n, X n)}
    (htail : ∀ M : ℝ≥0, ∃ K : ∀ n : ℕ, Set (X n), (∀ n, IsCompact (K n)) ∧
      ∀ᶠ i in l, ∀ n : ℕ, μ i ((Function.eval n) ⁻¹' (K n)ᶜ) ≤
        ENNReal.ofReal (Real.exp (-((M : ℝ) + (n : ℝ) + 1) / (ε i : ℝ)))) :
    IsExponentiallyTight l ε μ := by
  rw [isExponentiallyTight_def]
  intro M
  obtain ⟨K, hK_cpt, hK_ev⟩ := htail M
  refine ⟨Set.univ.pi K, isCompact_univ_pi hK_cpt, ?_⟩
  rcases eq_or_neBot l with rfl | _
  · simp [limsup_eq, ← EReal.coe_neg]
  have hsub : (Set.univ.pi K)ᶜ ⊆ ⋃ n : ℕ, (Function.eval n) ⁻¹' (K n)ᶜ := by
    intro x hx
    simp only [mem_compl_iff, mem_univ_pi, not_forall] at hx
    obtain ⟨n, hn⟩ := hx
    exact mem_iUnion.2 ⟨n, hn⟩
  have hε_small : ∀ᶠ i in l, (ε i : ℝ) ≤ (Real.log 2)⁻¹ :=
    (tendsto_order.1 (NNReal.tendsto_coe.2 hε)).2 (Real.log 2)⁻¹
      (inv_pos.2 (Real.log_pos one_lt_two)) |>.mono fun _ h ↦ h.le
  have hbound : ∀ᶠ i in l, ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Set.univ.pi K)ᶜ) ≤
      ((-(M : ℝ) - 1 + (ε i : ℝ) * Real.log 2 : ℝ) : EReal) := by
    filter_upwards [hε_pos, hε_small, hK_ev] with i hi hsmall hK_i
    have he : 0 < (ε i : ℝ) := NNReal.coe_pos.2 hi
    set r : ℝ := Real.exp (-1 / (ε i : ℝ))
    have hr_nonneg : 0 ≤ r := (Real.exp_pos _).le
    have hr_le_half : r ≤ 1 / 2 := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hprod : (ε i : ℝ) * Real.log 2 ≤ 1 :=
        (mul_le_mul_of_nonneg_right hsmall hlog2_pos.le).trans_eq (inv_mul_cancel₀ hlog2_pos.ne')
      have h1 : Real.log 2 ≤ 1 / (ε i : ℝ) := (le_div_iff₀ he).2 (by linarith)
      have h2 : -1 / (ε i : ℝ) ≤ -Real.log 2 := by rw [neg_div]; linarith
      calc r = Real.exp (-1 / (ε i : ℝ)) := rfl
        _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.2 h2
        _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log two_pos, one_div]
    have hr_lt_one : r < 1 := lt_of_le_of_lt hr_le_half (by norm_num)
    have hinv_le : (1 - r)⁻¹ ≤ 2 := by
      have hpos : (0 : ℝ) < 1 - r := sub_pos.2 hr_lt_one
      rw [inv_le_iff_one_le_mul₀ hpos]; linarith
    have hgeom : ∑' n : ℕ, ENNReal.ofReal (Real.exp (-((M : ℝ) + (n : ℝ) + 1) / (ε i : ℝ))) =
        ENNReal.ofReal (Real.exp (-((M : ℝ) + 1) / (ε i : ℝ)) * (1 - r)⁻¹) := by
      have hterm : ∀ n : ℕ, Real.exp (-((M : ℝ) + (n : ℝ) + 1) / (ε i : ℝ)) =
          Real.exp (-((M : ℝ) + 1) / (ε i : ℝ)) * r ^ n := fun n ↦ by
        dsimp only [r]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; ring
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ mul_nonneg (Real.exp_pos _).le (pow_nonneg hr_nonneg n))
        ((summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left _),
        tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt_one]
    have hmeas_le : μ i (Set.univ.pi K)ᶜ ≤
        ENNReal.ofReal (2 * Real.exp (-((M : ℝ) + 1) / (ε i : ℝ))) := by
      calc μ i (Set.univ.pi K)ᶜ
        _ ≤ μ i (⋃ n : ℕ, (Function.eval n) ⁻¹' (K n)ᶜ) := measure_mono hsub
        _ ≤ ∑' n : ℕ, μ i ((Function.eval n) ⁻¹' (K n)ᶜ) := measure_iUnion_le _
        _ ≤ ∑' n : ℕ, ENNReal.ofReal (Real.exp (-((M : ℝ) + (n : ℝ) + 1) / (ε i : ℝ))) :=
            tsum_le_tsum hK_i
        _ = ENNReal.ofReal (Real.exp (-((M : ℝ) + 1) / (ε i : ℝ)) * (1 - r)⁻¹) := hgeom
        _ ≤ ENNReal.ofReal (2 * Real.exp (-((M : ℝ) + 1) / (ε i : ℝ))) :=
            ENNReal.ofReal_le_ofReal (by rw [mul_comm 2]; gcongr)
    have hlog := ENNReal.log_monotone hmeas_le
    rw [ENNReal.log_ofReal_of_pos (mul_pos two_pos (Real.exp_pos _)),
      Real.log_mul two_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    refine (mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.2 he.le)).trans ?_
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
    have hcancel : (ε i : ℝ) * (Real.log 2 + -((M : ℝ) + 1) / (ε i : ℝ)) =
        -(M : ℝ) - 1 + (ε i : ℝ) * Real.log 2 := by
      field_simp [he.ne']; ring
    linarith
  have hlim : Tendsto (fun i ↦ ((-(M : ℝ) - 1 + (ε i : ℝ) * Real.log 2 : ℝ) : EReal)) l
      (𝓝 (((-(M : ℝ) - 1 : ℝ) : EReal))) := by
    refine EReal.tendsto_coe.2 ?_
    simpa using tendsto_const_nhds.add ((NNReal.tendsto_coe.2 hε).mul_const (Real.log 2))
  refine ((limsup_le_limsup hbound).trans_eq hlim.limsup_eq).trans_lt ?_
  rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]; linarith

end ExponentialTightness

/-! ### Inverse Contraction Principle -/

section InverseContraction

variable {ι X Y : Type*}

/-- **Inverse Contraction Principle (Dembo–Zeitouni Theorem 4.2.4).** If `f : X → Y` is continuous
and injective into a Hausdorff Borel space `Y`, `ε → 0`, `μ` is exponentially tight on `X`, and
`(μ i).map f` satisfies `HasLDP l ε _ I'`, then `μ` satisfies `HasLDP l ε μ (I' ∘ f)`. -/
theorem inverse_contraction_of_expTight [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {l : Filter ι} {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0)) {μ : ι → Measure X}
    {f : X → Y} (hf : Continuous f) (hinj : Function.Injective f)
    (ht : IsExponentiallyTight l ε μ) {I' : Y → ℝ≥0∞}
    (hmap : HasLDP l ε (fun i ↦ (μ i).map f) I') :
    HasLDP l ε μ (I' ∘ f) :=
  hasLDP_of_continuous_injective_map hε hf hinj ht hmap

/-- **Goodness of the pulled-back rate function in the inverse contraction principle.** When `X` is
Hausdorff and `l` is nontrivial, `I' ∘ f` is a good rate function on `X`. -/
theorem inverse_contraction_isGoodRateFunction [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) {μ : ι → Measure X} {f : X → Y}
    (hf : Continuous f) (hinj : Function.Injective f) (ht : IsExponentiallyTight l ε μ)
    {I' : Y → ℝ≥0∞} (hmap : HasLDP l ε (fun i ↦ (μ i).map f) I') :
    IsGoodRateFunction (I' ∘ f) :=
  isGoodRateFunction_comp_of_continuous_injective_map hε hf hinj ht hmap

/-- **Bijective Inverse Contraction Principle.** When `f : X → Y` is a continuous bijection between
Hausdorff Borel spaces and `μ` is exponentially tight on `X`, an LDP for `(μ i).map f` with rate
`I'` yields both `HasLDP l ε μ (I' ∘ f)` with good rate `I' ∘ f` AND goodness of `I'` on `Y`. -/
theorem inverse_contraction_bijection_of_expTight [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) {μ : ι → Measure X} {f : X → Y}
    (hf : Continuous f) (hbij : Function.Bijective f) (ht : IsExponentiallyTight l ε μ)
    {I' : Y → ℝ≥0∞} (hmap : HasLDP l ε (fun i ↦ (μ i).map f) I') :
    HasLDP l ε μ (I' ∘ f) ∧ IsGoodRateFunction (I' ∘ f) ∧ IsGoodRateFunction I' := by
  have hldp := inverse_contraction_of_expTight hε hf hbij.1 ht hmap
  have hgood := inverse_contraction_isGoodRateFunction hε hf hbij.1 ht hmap
  refine ⟨hldp, hgood, hmap.lowerSemicontinuous, fun α hα ↦ ?_⟩
  have heq : {y : Y | I' y ≤ α} = f '' {x : X | (I' ∘ f) x ≤ α} := by
    ext y; constructor
    · intro hy; obtain ⟨x, rfl⟩ := hbij.2 y; exact ⟨x, hy, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact hx
  rw [heq]
  exact (hgood.isCompact_sublevel α hα).image hf

end InverseContraction

/-! ### Exponential Equivalence and Extended Contraction Principle -/

section ExponentialEquivalenceAndExtendedContraction

variable {ι X Y : Type*}

/-- Exponential equivalence of two families of maps `Y, Z : ∀ i, Ω i → X` into a pseudometric
space `X` along `l` at speed `ε` under `P`, extending
`TauCeti.Probability.AreExponentiallyEquivalent`. -/
def AreExponentiallyEquivalent [PseudoMetricSpace X] (l : Filter ι) (ε : ι → ℝ≥0)
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] (P : ∀ i, Measure (Ω i))
    (Y Z : ∀ i, Ω i → X) : Prop :=
  TauCeti.Probability.AreExponentiallyEquivalent l ε P Y Z

/-- Definitional bridge for `AreExponentiallyEquivalent`. -/
theorem areExponentiallyEquivalent_def [PseudoMetricSpace X] (l : Filter ι) (ε : ι → ℝ≥0)
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] (P : ∀ i, Measure (Ω i))
    (Y Z : ∀ i, Ω i → X) :
    AreExponentiallyEquivalent l ε P Y Z ↔ ∀ δ : ℝ, 0 < δ →
      limsup (fun i ↦
        ((ε i : ℝ) : EReal) * ENNReal.log (P i {ω | δ < dist (Y i ω) (Z i ω)})) l = ⊥ := by
  rw [AreExponentiallyEquivalent, TauCeti.Probability.areExponentiallyEquivalent_def]

/-- Reflexivity of exponential equivalence when `ε > 0` eventually. -/
@[simp]
theorem AreExponentiallyEquivalent.refl [PseudoMetricSpace X] {l : Filter ι} {ε : ι → ℝ≥0}
    (hε : ∀ᶠ i in l, 0 < ε i) {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) (Y : ∀ i, Ω i → X) :
    AreExponentiallyEquivalent l ε P Y Y :=
  TauCeti.Probability.AreExponentiallyEquivalent.refl hε P Y

/-- Symmetry of exponential equivalence. -/
theorem AreExponentiallyEquivalent.symm [PseudoMetricSpace X] {l : Filter ι} {ε : ι → ℝ≥0}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    {Y Z : ∀ i, Ω i → X} (h : AreExponentiallyEquivalent l ε P Y Z) :
    AreExponentiallyEquivalent l ε P Z Y :=
  TauCeti.Probability.AreExponentiallyEquivalent.symm h

/-- Transitivity of exponential equivalence when `ε → 0`. -/
theorem AreExponentiallyEquivalent.trans [PseudoMetricSpace X] {l : Filter ι} {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : ∀ i, Measure (Ω i)} {Y Z W : ∀ i, Ω i → X}
    (hYZ : AreExponentiallyEquivalent l ε P Y Z)
    (hZW : AreExponentiallyEquivalent l ε P Z W) :
    AreExponentiallyEquivalent l ε P Y W :=
  TauCeti.Probability.AreExponentiallyEquivalent.trans hε hYZ hZW

/-- **Stability of exponential equivalence under uniformly continuous maps.** If `Y` and `Z` are
exponentially equivalent and `f : X → Y` is uniformly continuous, then `f ∘ Y` and `f ∘ Z` are
exponentially equivalent. -/
theorem AreExponentiallyEquivalent.comp_uniformContinuous [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {l : Filter ι} {ε : ι → ℝ≥0} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    {U V : ∀ i, Ω i → X} (heq : AreExponentiallyEquivalent l ε P U V)
    {f : X → Y} (hf : UniformContinuous f) :
    AreExponentiallyEquivalent l ε P (fun i ↦ f ∘ U i) (fun i ↦ f ∘ V i) := by
  rw [areExponentiallyEquivalent_def]
  intro δ hδ
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuous_iff.1 hf δ hδ
  have hsub : ∀ i, {ω | δ < dist (f (U i ω)) (f (V i ω))} ⊆
      {ω | η / 2 < dist (U i ω) (V i ω)} := fun i ω hω ↦ by
    simp only [mem_ofPred_eq] at hω ⊢
    by_contra hle; push Not at hle
    exact (hη (lt_of_le_of_lt hle (half_lt_self hη_pos))).not_ge hω.le
  refine le_bot_iff.1 ((limsup_le_limsup (Eventually.of_forall fun i ↦
    mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono (hsub i)))
      (EReal.coe_nonneg.2 (ε i).2))).trans_eq
    ((areExponentiallyEquivalent_def l ε P U V).1 heq (η / 2) (half_pos hη_pos)))

/-- **Exponential equivalence preserves exponential tightness on proper metric spaces.** -/
theorem isExponentiallyTight_of_areExponentiallyEquivalent_proper [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {l : Filter ι} {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    {U V : ∀ i, Ω i → X} (hU : ∀ i, Measurable (U i)) (hV : ∀ i, Measurable (V i))
    (heq : AreExponentiallyEquivalent l ε P U V)
    (htU : IsExponentiallyTight l ε (fun i ↦ (P i).map (U i))) :
    IsExponentiallyTight l ε (fun i ↦ (P i).map (V i)) := by
  rw [isExponentiallyTight_def]
  intro M
  obtain ⟨K, hK, hKc⟩ := (isExponentiallyTight_def l ε _).1 htU M
  have hK1_cpt : IsCompact (Metric.cthickening 1 K) := by
    refine Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening ?_
    rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp [Metric.cthickening_empty]
    · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall x₀
      refine (Metric.isBounded_closedBall (x := x₀) (r := R + 2)).subset fun y hy ↦ ?_
      have hdist : Metric.infDist y K ≤ 1 :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top (Metric.mem_cthickening_iff.1 hy)).trans_eq
          (by simp)
      have hlt : Metric.infDist y K < 2 := lt_of_le_of_lt hdist one_lt_two
      obtain ⟨z, hzK, hyz⟩ := (Metric.infDist_lt_iff ⟨x₀, hx₀⟩).1 hlt
      rw [Metric.mem_closedBall]
      exact (dist_triangle y z x₀).trans (by linarith [Metric.mem_closedBall.1 (hR hzK)])
  refine ⟨Metric.cthickening 1 K, hK1_cpt, ?_⟩
  have hmeas : ∀ i, ((P i).map (V i)) (Metric.cthickening 1 K)ᶜ ≤
      ((P i).map (U i)) Kᶜ + P i {ω | 1 < dist (U i ω) (V i ω)} := fun i ↦ by
    rw [Measure.map_apply (hV i) Metric.isClosed_cthickening.isOpen_compl.measurableSet,
      Measure.map_apply (hU i) hK.isClosed.isOpen_compl.measurableSet]
    refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
    by_cases hd : 1 < dist (U i ω) (V i ω)
    · exact Or.inr hd
    · refine Or.inl fun hUK ↦ hω ?_
      exact Metric.mem_cthickening_of_dist_le (V i ω) (U i ω) 1 K hUK
        (by rw [dist_comm]; exact not_lt.1 hd)
  have hadd := limsup_mul_log_add hε (fun i ↦ ((P i).map (U i)) Kᶜ)
    (fun i ↦ P i {ω | 1 < dist (U i ω) (V i ω)})
  have hle : limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (((P i).map (V i)) (Metric.cthickening 1 K)ᶜ)) l ≤
      limsup (fun i ↦ ((ε i : ℝ) : EReal) *
        ENNReal.log (((P i).map (U i)) Kᶜ + P i {ω | 1 < dist (U i ω) (V i ω)})) l :=
    limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone (hmeas i)) (by exact_mod_cast (ε i).2))
  refine (hle.trans_eq ?_).trans_lt hKc
  rw [hadd, (areExponentiallyEquivalent_def l ε P U V).1 heq 1 zero_lt_one, max_bot_right]

/-- **Exponential Equivalence LDP Invariance (Dembo–Zeitouni Theorem 4.2.13).** On a Borel metric
space `X` with `ε → 0`, if `(P i).map (U i)` satisfies a full LDP with good rate function `I` and
`U` is exponentially equivalent to `V`, then `(P i).map (V i)` satisfies the full LDP with the same
good rate function `I`. -/
theorem ldp_of_exponentiallyEquivalent [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {l : Filter ι} {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    {U V : ∀ i, Ω i → X} (hU : ∀ i, Measurable (U i)) (hV : ∀ i, Measurable (V i))
    (heq : AreExponentiallyEquivalent l ε P U V) {I : X → ℝ≥0∞} (hI : IsGoodRateFunction I)
    (h : HasLDP l ε (fun i ↦ (P i).map (U i)) I) :
    HasLDP l ε (fun i ↦ (P i).map (V i)) I :=
  h.of_areExponentiallyEquivalent hε hU hV heq hI

private lemma continuousOn_of_uniformOnSublevel [TopologicalSpace X] [MetricSpace Y]
    {I : X → ℝ≥0∞} {f : X → Y} {f_m : ℕ → X → Y} (hf_m : ∀ m, Continuous (f_m m))
    {α : ℝ≥0∞}
    (hunif : ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop, ∀ x : X, I x ≤ α → dist (f_m m x) (f x) ≤ δ) :
    ContinuousOn f {x : X | I x ≤ α} := by
  have ht : TendstoUniformlyOn f_m f atTop {x : X | I x ≤ α} := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    exact (hunif (δ / 2) (half_pos hδ)).mono fun m hm x hx ↦ by
      rw [dist_comm]; exact lt_of_le_of_lt (hm x hx) (half_lt_self hδ)
  exact ht.continuousOn (Eventually.of_forall fun m ↦ (hf_m m).continuousOn).frequently

private lemma contractionRate_sublevel_of_uniformOnSublevels [TopologicalSpace X] [MetricSpace Y]
    {I : X → ℝ≥0∞} (hI : IsGoodRateFunction I) {f : X → Y} {f_m : ℕ → X → Y}
    (hf_m : ∀ m, Continuous (f_m m))
    (hunif : ∀ α : ℝ≥0∞, α ≠ ∞ → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ x : X, I x ≤ α → dist (f_m m x) (f x) ≤ δ)
    {α : ℝ≥0∞} (hα : α ≠ ∞) :
    {y : Y | contractionRate f I y ≤ α} = f '' {x : X | I x ≤ α} := by
  ext y; constructor
  · intro hy
    let L : Set X := {x : X | I x ≤ α + 1}
    have hL_cpt : IsCompact L := hI.isCompact_sublevel (α + 1) (ENNReal.add_ne_top.2 ⟨hα, by simp⟩)
    let _ : CompactSpace L := isCompact_iff_compactSpace.1 hL_cpt
    have hf_contL : ContinuousOn f L :=
      continuousOn_of_uniformOnSublevel hf_m (hunif (α + 1) (ENNReal.add_ne_top.2 ⟨hα, by simp⟩))
    let K : ℕ → Set L := fun n ↦
      (Subtype.val ⁻¹' {x : X | I x ≤ α + (((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)}) ∩
        (Subtype.val ⁻¹' (f ⁻¹' {y}))
    have hK_anti : ∀ n : ℕ, K (n + 1) ⊆ K n := fun n x ⟨hxI, hxL⟩ ↦
      ⟨hxI.trans (add_le_add le_rfl (ENNReal.coe_le_coe.2
        (inv_anti₀ (by positivity : (0 : ℝ≥0) < n + 1)
          (show (n : ℝ≥0) + 1 ≤ ((n + 1 : ℕ) : ℝ≥0) + 1 by
            exact_mod_cast Nat.add_le_add_right (Nat.le_succ n) 1)))),
        hxL⟩
    have hK_closed : ∀ n, IsClosed (K n) := fun n ↦
      ((hI.lowerSemicontinuous.isClosed_preimage _).preimage continuous_subtype_val).inter
        (isClosed_singleton.preimage hf_contL.domRestrict)
    have hK_ne : ∀ n, (K n).Nonempty := fun n ↦ by
      have hpos : (0 : ℝ≥0∞) < (((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by positivity
      have hlt : contractionRate f I y < α + (((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) :=
        lt_of_le_of_lt hy (ENNReal.lt_add_right hα hpos.ne')
      rw [contractionRate_apply] at hlt
      simp only [iInf_lt_iff, mem_preimage, mem_singleton_iff] at hlt
      obtain ⟨x, hfx, hxI⟩ := hlt
      have hinv_le_one : ((((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) ≤ 1 := by
        rw [← ENNReal.coe_one, ENNReal.coe_le_coe]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
      exact ⟨⟨x, hxI.le.trans (add_le_add le_rfl hinv_le_one)⟩, hxI.le, hfx⟩
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      K hK_anti hK_ne (hK_closed 0).isCompact hK_closed
    have hx_mem : ∀ n, x ∈ K n := mem_iInter.1 hx
    refine ⟨x.1, ?_, (hx_mem 0).2⟩
    have hle : ∀ n : ℕ, I x.1 ≤ α + (((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := fun n ↦ (hx_mem n).1
    have htend : Tendsto (fun n : ℕ ↦ α + (((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 α) := by
      have h0 : Tendsto (fun n : ℕ ↦ (((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 (0 : ℝ≥0∞)) := by
        simpa only [ENNReal.coe_zero, one_div] using ENNReal.tendsto_coe.2
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
      simpa only [add_zero] using (tendsto_const_nhds (x := α)).add h0
    exact ge_of_tendsto htend (Eventually.of_forall hle)
  · rintro ⟨x, hx, rfl⟩
    exact (contractionRate_le f I x).trans hx

/-- **Goodness of `contractionRate f I` under uniform approximation on sublevel sets.** If `I` is
a good rate function on `X`, `f_m : X → Y` are continuous into a metric space `Y`, and `f_m → f`
uniformly on every compact sublevel set `{x | I x ≤ α}` (`α < ∞`), then `contractionRate f I` is
a good rate function on `Y`. -/
theorem contractionRate_isGoodRateFunction_of_uniformOnSublevels [TopologicalSpace X]
    [MetricSpace Y] {I : X → ℝ≥0∞} (hI : IsGoodRateFunction I) {f : X → Y} {f_m : ℕ → X → Y}
    (hf_m : ∀ m, Continuous (f_m m))
    (hunif : ∀ α : ℝ≥0∞, α ≠ ∞ → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ x : X, I x ≤ α → dist (f_m m x) (f x) ≤ δ) :
    IsGoodRateFunction (contractionRate f I) := by
  have hsub_cpt : ∀ α : ℝ≥0∞, α ≠ ∞ → IsCompact {y : Y | contractionRate f I y ≤ α} := fun α hα ↦ by
    rw [contractionRate_sublevel_of_uniformOnSublevels hI hf_m hunif hα]
    exact (hI.isCompact_sublevel α hα).image_of_continuousOn
      (continuousOn_of_uniformOnSublevel hf_m (hunif α hα))
  refine ⟨lowerSemicontinuous_iff_isClosed_preimage.2 fun α ↦ ?_, hsub_cpt⟩
  rcases eq_or_ne α ∞ with rfl | hα
  · convert isClosed_univ; ext y; simp
  · exact (hsub_cpt α hα).isClosed

private lemma le_liminf_mul_log_of_le_add' {l : Filter ι} {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) {a b c : ι → ℝ≥0∞}
    (hle : ∀ i, a i ≤ b i + c i) {z : ℝ}
    (ha : (z : EReal) < liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (a i)) l)
    (hc : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (c i)) l < (z : EReal)) :
    (z : EReal) ≤ liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (b i)) l := by
  obtain ⟨z', hz_lt, hz'_lt⟩ := EReal.exists_between_coe_real ha
  have hzz' : z < z' := EReal.coe_lt_coe_iff.1 hz_lt
  have hlog2 : Tendsto (fun i ↦ (ε i : ℝ) * Real.log 2) l (𝓝 0) := by
    simpa using (NNReal.tendsto_coe.2 hε).mul_const (Real.log 2)
  have hev_log2 : ∀ᶠ i in l, (ε i : ℝ) * Real.log 2 < (z' - z) / 2 :=
    (tendsto_order.1 hlog2).2 _ (by linarith)
  refine le_liminf_of_le (h := ?_)
  filter_upwards [eventually_lt_of_lt_liminf hz'_lt, hev_log2,
    eventually_lt_of_limsup_lt hc] with i hi1 hi2 hi3
  have hstep := lt_of_lt_of_le hi1 ((mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hle i))
    (EReal.coe_nonneg.2 (ε i).2)).trans (mul_log_add_le_coe_add_max (ε i) (b i) (c i)))
  rcases le_total (((ε i : ℝ) : EReal) * ENNReal.log (b i))
      (((ε i : ℝ) : EReal) * ENNReal.log (c i)) with hbc | hcb
  · rw [max_eq_right hbc] at hstep
    have hbad : (((ε i : ℝ) * Real.log 2 : ℝ) : EReal) +
        ((ε i : ℝ) : EReal) * ENNReal.log (c i) < (z' : EReal) := by
      refine (add_le_add (EReal.coe_le_coe_iff.2 hi2.le) hi3.le).trans_lt ?_
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith
    exact absurd (lt_trans hstep hbad) (lt_irrefl _)
  · rw [max_eq_left hcb] at hstep
    have hgood : (((ε i : ℝ) * Real.log 2 : ℝ) : EReal) + (z : EReal) < (z' : EReal) := by
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith
    exact le_of_not_gt fun hcontr ↦
      not_le_of_gt (lt_trans hgood hstep) (add_le_add_right hcontr.le _)

private lemma exists_pos_disjoint_cthickening_of_isCompact_isClosed [MetricSpace Y]
    {K F : Set Y} (hK : IsCompact K) (hF : IsClosed F) (hdisj : Disjoint K F) :
    ∃ δ : ℝ, 0 < δ ∧ Disjoint K (Metric.cthickening (2 * δ) F) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, disjoint_bot_left⟩
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · exact ⟨1, zero_lt_one, by simp [Metric.cthickening_empty]⟩
  have hpos : ∀ y ∈ K, 0 < Metric.infDist y F := fun y hyK ↦ by
    have hnot : y ∉ F := Set.disjoint_left.1 hdisj hyK
    exact lt_of_le_of_ne Metric.infDist_nonneg fun h0 ↦
      hnot ((hF.mem_iff_infDist_zero hFne).2 h0.symm)
  obtain ⟨y₀, hy₀K, hy₀_min⟩ :=
    hK.exists_isMinOn hKne (Metric.continuous_infDist_pt F).continuousOn
  set d₀ : ℝ := Metric.infDist y₀ F
  have hd₀_pos : 0 < d₀ := hpos y₀ hy₀K
  refine ⟨d₀ / 4, by positivity, Set.disjoint_left.2 fun y hyK hyF ↦ ?_⟩
  have hle : Metric.infDist y F ≤ 2 * (d₀ / 4) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (Metric.mem_cthickening_iff.1 hyF)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hge : d₀ ≤ Metric.infDist y F := hy₀_min hyK
  linarith

/-- **Extended Contraction Principle (Dembo–Zeitouni Theorem 4.2.23).** Suppose `μ` satisfies a
full LDP with good rate function `I` on `X`, `f_m : X → Y` are continuous into a metric Borel
space `Y`, `f : X → Y` is measurable, `f_m → f` uniformly on every finite sublevel set
`{x | I x ≤ α}`, and `f_m` are exponentially good approximations of `f` under `μ`. Then
`contractionRate f I` is a good rate function on `Y` and `(μ i).map f` satisfies
`HasLDP l ε (fun i ↦ (μ i).map f) (contractionRate f I)`. -/
theorem ldp_extended_contraction [TopologicalSpace X] [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {l : Filter ι} {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    {μ : ι → Measure X} {I : X → ℝ≥0∞} (h : HasLDP l ε μ I) (hI : IsGoodRateFunction I)
    {f : X → Y} (hf : Measurable f) {f_m : ℕ → X → Y} (hf_m : ∀ m, Continuous (f_m m))
    (hunif : ∀ α : ℝ≥0∞, α ≠ ∞ → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ x : X, I x ≤ α → dist (f_m m x) (f x) ≤ δ)
    (hgood : IsExpGoodApprox l ε μ (fun _ ↦ f) (fun m _ ↦ f_m m)) :
    HasLDP l ε (fun i ↦ (μ i).map f) (contractionRate f I) ∧
      IsGoodRateFunction (contractionRate f I) := by
  have hI_good : IsGoodRateFunction (contractionRate f I) :=
    contractionRate_isGoodRateFunction_of_uniformOnSublevels hI hf_m hunif
  refine ⟨⟨hI_good.lowerSemicontinuous, fun G hG ↦ ?_, fun F hF ↦ ?_⟩, hI_good⟩
  · rw [EReal.coe_ennreal_iInf, EReal.neg_le]
    refine le_iInf fun y ↦ ?_
    rw [EReal.coe_ennreal_iInf]
    refine le_iInf fun hyG ↦ EReal.neg_le.1 ?_
    rcases eq_or_ne (contractionRate f I y) ∞ with htop | hfin
    · rw [htop]; simp
    have hsub := contractionRate_sublevel_of_uniformOnSublevels hI hf_m hunif hfin
    have hy_mem : y ∈ {w : Y | contractionRate f I w ≤ contractionRate f I y} :=
      show contractionRate f I y ≤ contractionRate f I y from le_rfl
    rw [hsub] at hy_mem
    obtain ⟨x, hxI, rfl⟩ := hy_mem
    have hIx_eq : I x = contractionRate f I (f x) :=
      le_antisymm hxI (contractionRate_le f I x)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hG (f x) hyG
    set δ : ℝ := r / 2
    have hδ_pos : 0 < δ := half_pos hr_pos
    refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz ↦ ?_
    obtain ⟨m, hm_unif, hm_good⟩ := ((hunif (contractionRate f I (f x)) hfin (δ / 2)
      (half_pos hδ_pos)).and (isExpGoodApprox_iff_forall_lt.1 hgood δ hδ_pos z)).exists
    set U : Set X := f_m m ⁻¹' Metric.ball (f x) δ
    have hU_open : IsOpen U := Metric.isOpen_ball.preimage (hf_m m)
    have hxU : x ∈ U := by
      change dist (f_m m x) (f x) < δ
      exact lt_of_le_of_lt (hm_unif x hxI) (half_lt_self hδ_pos)
    have hmeas : ∀ i, μ i U ≤ ((μ i).map f) G + μ i {u | δ < dist (f u) (f_m m u)} := fun i ↦ by
      rw [Measure.map_apply hf hG.measurableSet]
      refine (measure_mono fun u hu ↦ ?_).trans (measure_union_le _ _)
      by_cases hd : δ < dist (f u) (f_m m u)
      · exact Or.inr hd
      · refine Or.inl (hr_sub ?_)
        have hd' : dist (f u) (f_m m u) ≤ δ := not_lt.1 hd
        have hu' : dist (f_m m u) (f x) < δ := hu
        change dist (f u) (f x) < r
        linarith [dist_triangle (f u) (f_m m u) (f x), show 2 * δ = r by dsimp [δ]; ring]
    have ha : (z : EReal) < liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i U)) l := by
      refine lt_of_lt_of_le hz (le_trans ?_ (h.lower_bound U hU_open))
      rw [← hIx_eq]
      exact EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 (biInf_le I hxU))
    exact le_liminf_mul_log_of_le_add' hε hmeas ha hm_good
  · refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
    rcases lt_or_ge (-z) 0 with hzn | hz0
    · have huniv : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i Set.univ)) l ≤ 0 :=
        (h.upper_bound Set.univ isClosed_univ).trans (by simp [EReal.coe_ennreal_nonneg])
      have hmono : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (((μ i).map f) F)) l ≤
          limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i Set.univ)) l :=
        limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
          (ENNReal.log_monotone (by rw [Measure.map_apply hf hF.measurableSet]
                                    exact measure_mono (subset_univ _)))
          (EReal.coe_nonneg.2 (ε i).2))
      exact (hmono.trans huniv).trans (EReal.coe_pos.2 (neg_neg_iff_pos.1 hzn)).le
    · set α : ℝ≥0∞ := ENNReal.ofReal (-z)
      have hα_ne_top : α ≠ ∞ := ENNReal.ofReal_ne_top
      have hα_lt : α < ⨅ y ∈ F, contractionRate f I y := by
        rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hz0,
          EReal.coe_neg]
        simpa using EReal.neg_lt_neg_iff.2 hz
      have hK_cpt : IsCompact {y : Y | contractionRate f I y ≤ α} :=
        hI_good.isCompact_sublevel α hα_ne_top
      have hdisj : Disjoint {y : Y | contractionRate f I y ≤ α} F :=
        Set.disjoint_left.2 fun y hyK hyF ↦ not_lt_of_ge ((biInf_le _ hyF).trans hyK) hα_lt
      obtain ⟨δ, hδ_pos, hδ_disj⟩ :=
        exists_pos_disjoint_cthickening_of_isCompact_isClosed hK_cpt hF hdisj
      obtain ⟨m, hm_unif, hm_good⟩ := ((hunif α hα_ne_top δ hδ_pos).and
        (isExpGoodApprox_iff_forall_lt.1 hgood δ hδ_pos z)).exists
      set C : Set X := f_m m ⁻¹' Metric.cthickening δ F
      have hC_closed : IsClosed C := Metric.isClosed_cthickening.preimage (hf_m m)
      have hmeas : ∀ i, ((μ i).map f) F ≤
          μ i C + μ i {u | δ < dist (f u) (f_m m u)} := fun i ↦ by
        rw [Measure.map_apply hf hF.measurableSet]
        refine (measure_mono fun u hu ↦ ?_).trans (measure_union_le _ _)
        by_cases hd : δ < dist (f u) (f_m m u)
        · exact Or.inr hd
        · refine Or.inl ?_
          exact Metric.mem_cthickening_of_dist_le (f_m m u) (f u) δ F hu
            (by rw [dist_comm]; exact not_lt.1 hd)
      have hα_le_C : α ≤ ⨅ u ∈ C, I u := by
        refine le_iInf₂ fun u huC ↦ le_of_not_gt fun hlt ↦ ?_
        have huK : f u ∈ {y : Y | contractionRate f I y ≤ α} :=
          (contractionRate_le f I u).trans hlt.le
        have hdist_u : dist (f u) (f_m m u) ≤ δ := by
          rw [dist_comm]; exact hm_unif u hlt.le
        have hfu_thick : f u ∈ Metric.cthickening (2 * δ) F := by
          rw [Metric.mem_cthickening_iff]
          have hfm : Metric.infEDist (f_m m u) F ≤ ENNReal.ofReal δ :=
            Metric.mem_cthickening_iff.1 huC
          have hed : edist (f u) (f_m m u) ≤ ENNReal.ofReal δ := by
            rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hdist_u
          calc Metric.infEDist (f u) F
            _ ≤ Metric.infEDist (f_m m u) F + edist (f u) (f_m m u) :=
                Metric.infEDist_le_infEDist_add_edist
            _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ := add_le_add hfm hed
            _ = ENNReal.ofReal (2 * δ) := by
                rw [← ENNReal.ofReal_add hδ_pos.le hδ_pos.le, two_mul]
        exact Set.disjoint_left.1 hδ_disj huK hfu_thick
      have hC_bound : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i C)) l ≤ (z : EReal) :=
        (h.upper_bound C hC_closed).trans (EReal.neg_le_of_neg_le
          (EReal.coe_neg z ▸ EReal.coe_le_coe_ennreal_of_ofReal_le hα_le_C))
      refine ((limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
        (ENNReal.log_monotone (hmeas i)) (EReal.coe_nonneg.2 (ε i).2))).trans_eq
        (limsup_mul_log_add hε _ _)).trans (max_le hC_bound hm_good.le)

/-- **Uniform-Approximation Contraction Principle.** If `f_m : X → Y` are continuous into a metric
Borel space `Y` and converge uniformly on `X` to `f`, and `μ` satisfies a full LDP with good rate
`I` (with `ε → 0` and `ε > 0` eventually), then `(μ i).map f` satisfies a full LDP with good rate
`contractionRate f I`. -/
theorem ldp_uniform_approx_contraction [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {l : Filter ι} {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {μ : ι → Measure X} {I : X → ℝ≥0∞} (h : HasLDP l ε μ I) (hI : IsGoodRateFunction I)
    {f : X → Y} {f_m : ℕ → X → Y} (hf_m : ∀ m, Continuous (f_m m))
    (hunif : TendstoUniformly f_m f atTop) :
    HasLDP l ε (fun i ↦ (μ i).map f) (contractionRate f I) ∧
      IsGoodRateFunction (contractionRate f I) := by
  have hf_cont : Continuous f :=
    hunif.continuous (Eventually.of_forall hf_m).frequently
  have hsub : ∀ α : ℝ≥0∞, α ≠ ∞ → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ x : X, I x ≤ α → dist (f_m m x) (f x) ≤ δ := fun _ _ δ hδ ↦
    (Metric.tendstoUniformly_iff.1 hunif δ hδ).mono fun m hm x _ ↦ by
      rw [dist_comm]; exact (hm x).le
  have hgood : IsExpGoodApprox l ε μ (fun _ ↦ f) (fun m _ ↦ f_m m) := by
    rw [isExpGoodApprox_iff_forall_lt]
    intro δ hδ z
    refine (Metric.tendstoUniformly_iff.1 hunif δ hδ).mono fun m hm ↦ ?_
    have hempty : {u : X | δ < dist (f u) (f_m m u)} = ∅ :=
      eq_empty_of_forall_notMem fun u hu ↦ not_lt_of_ge (hm u).le hu
    simp only [hempty, measure_empty, ENNReal.log_zero]
    have hbot : limsup (fun i ↦ ((ε i : ℝ) : EReal) * (⊥ : EReal)) l = ⊥ := by
      have heq : (fun i ↦ ((ε i : ℝ) : EReal) * (⊥ : EReal)) =ᶠ[l] fun _ ↦ (⊥ : EReal) :=
        hε_pos.mono fun i hi ↦ EReal.mul_bot_of_pos (EReal.coe_pos.2 (NNReal.coe_pos.2 hi))
      rw [limsup_congr heq, limsup_const_bot]
    rw [hbot]
    exact EReal.bot_lt_coe z
  exact ldp_extended_contraction hε h hI hf_cont.measurable hf_m hsub hgood

end ExponentialEquivalenceAndExtendedContraction

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete Contraction Principle witness: pushing forward the Gaussian LDP on `ℝ` along
`x ↦ 2 * x + 1` yields a full LDP with explicit good rate function
`y ↦ ((y - 1) / 2)^2 / 2`. -/
theorem ldp_pushforward_contraction_affine_gaussian_witness :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n : ℕ ↦ (gaussianReal 0 ((n + 1 : ℝ≥0))⁻¹).map (fun x : ℝ ↦ 2 * x + 1))
      (contractionRate (fun x : ℝ ↦ 2 * x + 1) (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2 / 2))) ∧
    ∀ y : ℝ, contractionRate (fun x : ℝ ↦ 2 * x + 1) (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2 / 2)) y =
      ENNReal.ofReal (((y - 1) / 2) ^ 2 / 2) := by
  have hI : IsGoodRateFunction (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2 / 2)) := by
    have h := isGoodRateFunction_gartnerEllisRate (fun t : ℝ ↦ 0 * t + 1 * t ^ 2 / 2)
    convert h using 1
    ext x; rw [gartnerEllisRate_quadratic 0 zero_lt_one x]; norm_num
  have hldp : HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n : ℕ ↦ gaussianReal 0 ((n + 1 : ℝ≥0))⁻¹)
      (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2 / 2)) := by
    simpa using hasLDP_gaussianReal_inv
  refine ⟨ldp_pushforward_contraction hldp hI (by fun_prop), fun y ↦ ?_⟩
  rw [contractionRate_apply]
  have hfiber : (fun x : ℝ ↦ 2 * x + 1) ⁻¹' {y} = {(y - 1) / 2} := by
    ext x; simp only [mem_preimage, mem_singleton_iff]
    constructor <;> intro h <;> linarith
  rw [hfiber, iInf_singleton]

/-- Concrete Exponential Equivalence witness: deterministic vanishing perturbations
`n ↦ 0` and `n ↦ (n + 1)⁻¹` are exponentially equivalent under `Measure.dirac 0` at speed
`(n + 1)⁻¹`, so both satisfy the Dirac LDP at `0`. -/
theorem areExponentiallyEquivalent_shift_witness :
    AreExponentiallyEquivalent atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun _ : ℕ ↦ Measure.dirac (0 : ℝ))
      (fun _ _ ↦ (0 : ℝ)) (fun n _ ↦ ((n : ℝ) + 1)⁻¹) ∧
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n : ℕ ↦ (Measure.dirac (0 : ℝ)).map (fun _ ↦ ((n : ℝ) + 1)⁻¹))
      (Set.indicator ({(0 : ℝ)}ᶜ) (fun _ ↦ (∞ : ℝ≥0∞))) := by
  let ε : ℕ → ℝ≥0 := fun n ↦ ((n + 1 : ℝ≥0))⁻¹
  have hε_zero : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
  have heq : AreExponentiallyEquivalent atTop ε
      (fun _ : ℕ ↦ Measure.dirac (0 : ℝ))
      (fun _ _ ↦ (0 : ℝ)) (fun n _ ↦ ((n : ℝ) + 1)⁻¹) := by
    rw [areExponentiallyEquivalent_def]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
    have hev : ∀ᶠ n : ℕ in atTop,
        ((ε n : ℝ) : EReal) * ENNReal.log
          ((Measure.dirac (0 : ℝ)) {ω : ℝ | δ < dist (0 : ℝ) (((n : ℝ) + 1)⁻¹)}) = ⊥ := by
      refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
      have hle : dist (0 : ℝ) (((n : ℝ) + 1)⁻¹) ≤ δ := by
        rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by positivity)]
        have h1 : δ⁻¹ < (n : ℝ) + 1 :=
          lt_of_lt_of_le hN ((Nat.cast_le.2 hn).trans (by linarith))
        exact (inv_le_comm₀ (by positivity) hδ).2 h1.le
      have hempty : {ω : ℝ | δ < dist (0 : ℝ) (((n : ℝ) + 1)⁻¹)} = ∅ :=
        eq_empty_of_forall_notMem fun _ hlt ↦ not_lt_of_ge hle hlt
      rw [hempty, measure_empty, ENNReal.log_zero]
      exact EReal.mul_bot_of_pos (EReal.coe_pos.2 (NNReal.coe_pos.2 (by dsimp [ε]; positivity)))
    rw [limsup_congr hev, limsup_const_bot]
  have hgood : IsGoodRateFunction (Set.indicator ({(0 : ℝ)}ᶜ) (fun _ ↦ (∞ : ℝ≥0∞))) :=
    (hasWeakLDP_dirac_real 0).isGoodRateFunction_of_isExponentiallyTight
      (isExponentiallyTight_dirac_real 0)
  have hmap0 : (fun _ : ℕ ↦ (Measure.dirac (0 : ℝ)).map (fun _ : ℝ ↦ (0 : ℝ))) =
      fun _ ↦ Measure.dirac (0 : ℝ) := by
    ext n s hs; simp
  have hldp0 : HasLDP atTop ε (fun _ : ℕ ↦ (Measure.dirac (0 : ℝ)).map (fun _ : ℝ ↦ (0 : ℝ)))
      (Set.indicator ({(0 : ℝ)}ᶜ) (fun _ ↦ (∞ : ℝ≥0∞))) := by
    rw [hmap0]; exact hasLDP_dirac_real 0
  exact ⟨heq, ldp_of_exponentiallyEquivalent hε_zero (fun _ ↦ measurable_const)
    (fun _ ↦ measurable_const) heq hgood hldp0⟩

/-- Concrete Inverse Contraction Principle witness: pulling back the LDP of
`(Measure.dirac x₀).map Real.arctan` along the continuous injection `Real.arctan` recovers the
good-rate LDP of `Measure.dirac x₀` on `ℝ`. -/
theorem inverse_contraction_arctan_witness (x₀ : ℝ) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun _ : ℕ ↦ Measure.dirac x₀)
      ((Set.indicator ({Real.arctan x₀}ᶜ) (fun _ ↦ (∞ : ℝ≥0∞))) ∘ Real.arctan) := by
  have hε_zero : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
  have hmap_eq : (fun _ : ℕ ↦ (Measure.dirac x₀).map Real.arctan) =
      fun _ ↦ Measure.dirac (Real.arctan x₀) := by
    funext _
    ext s hs
    rw [Measure.map_apply Real.continuous_arctan.measurable hs,
      Measure.dirac_apply' _ (Real.continuous_arctan.measurable hs),
      Measure.dirac_apply' _ hs]
    rfl
  have hldp : HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun _ : ℕ ↦ (Measure.dirac x₀).map Real.arctan)
      (Set.indicator ({Real.arctan x₀}ᶜ) (fun _ ↦ (∞ : ℝ≥0∞))) := by
    rw [hmap_eq]; exact hasLDP_dirac_real (Real.arctan x₀)
  exact inverse_contraction_of_expTight hε_zero Real.continuous_arctan Real.arctan_injective
    (isExponentiallyTight_dirac_real x₀) hldp

end Witnesses

end ProbabilityTheory.LDPTransfer
