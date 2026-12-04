/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Normal Integrands, Effros Epigraphical Measurability, and Local Lower Integrability

Foundational theory of real-valued normal integrands (random lower semicontinuous functions) on
general topological spaces, their equivalence with Effros epigraphical measurability on
second-countable spaces, Carathéodory sufficiency on separable spaces, coordinate measurability on
first-countable spaces, and local lower integrability conditions for variational strong laws. All
results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.ProbabilityTheory.IsNormalIntegrand`: structure characterizing real-valued normal
  integrands `c : α → Q → ℝ` via pointwise lower semicontinuity and measurability of open-set
  infima in `EReal`, with `isNormalIntegrand_def` and `isNormalIntegrand_iff`.
* `PaperLib.ProbabilityTheory.IsEffrosMeasurableEpi`: Effros measurability of the epigraph
  multifunction `y ↦ {(q, t) ∈ Q × ℝ | c y q ≤ t}`, with `isEffrosMeasurableEpi_def` and
  `isEffrosMeasurableEpi_iff`.
* `PaperLib.ProbabilityTheory.IsEffrosMeasurableEpi.measurable_biInf_isOpen`,
  `PaperLib.ProbabilityTheory.measurable_biInf_isOpen_iff_isEffrosMeasurableEpi`,
  `PaperLib.ProbabilityTheory.isNormalIntegrand_iff_isEffrosMeasurableEpi`: equivalence between
  open-set infimum measurability and Effros epigraphical measurability on second-countable spaces.
* `PaperLib.ProbabilityTheory.IsNormalIntegrand.of_continuous_measurable`: every Carathéodory
  integrand on a separable topological space is a normal integrand.
* `PaperLib.ProbabilityTheory.IsNormalIntegrand.measurable_eval`,
  `PaperLib.ProbabilityTheory.IsNormalIntegrand.measurable_iInf`: coordinate measurability on
  first-countable spaces and global infimum measurability on arbitrary topological spaces.
* `PaperLib.ProbabilityTheory.HasLocalIntegrableInf`: local lower integrability of
  open-neighborhood infima with respect to a measure `P` and random variable `Y`, with
  `hasLocalIntegrableInf_def`, `hasLocalIntegrableInf_iff`, `HasLocalIntegrableInf.of_global`, and
  `HasLocalIntegrableInf.of_lintegral_iSup_bounded`.
* `PaperLib.ProbabilityTheory.isNormalIntegrand_ite_le_real`,
  `PaperLib.ProbabilityTheory.exists_isNormalIntegrand_not_continuous_real`,
  `PaperLib.ProbabilityTheory.exists_isNormalIntegrand_caratheodory_real`: concrete witnesses on `ℝ`
  separating discontinuous lower semicontinuous normal integrands from Carathéodory integrands.

## References

* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften, vol. 317, Springer, 1998. DOI: `10.1007/978-3-642-02431-3`.
* C. Hess, *Epi-convergence of sequences of normal integrands and strong consistency of the
  maximum likelihood estimator*, The Annals of Statistics, 1996. DOI: `10.1214/aos/1032526970`.
* Z. Artstein and R. J.-B. Wets, *Consistency of Minimizers and the SLLN for Stochastic Programs*,
  Journal of Convex Analysis, 1995. DOI: `10.68381/jca02001`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal

namespace PaperLib.ProbabilityTheory

section NormalIntegrandDefs

variable {α Q : Type*} [MeasurableSpace α] [TopologicalSpace Q]

/-- A real-valued random integrand `c : α → Q → ℝ` is a *normal integrand* (random lower
semicontinuous function) if `c y` is lower semicontinuous for every `y : α` and the extended-real
infimum `y ↦ ⨅ q ∈ U, (c y q : EReal)` is measurable for every open set `U ⊆ Q`. -/
structure IsNormalIntegrand (c : α → Q → ℝ) : Prop where
  /-- Pointwise lower semicontinuity in the spatial variable. -/
  lowerSemicontinuous : ∀ y, LowerSemicontinuous (c y)
  /-- Measurability of the extended-real infimum over every open subset of `Q`. -/
  measurable_biInf_isOpen : ∀ U : Set Q, IsOpen U → Measurable fun y ↦ ⨅ q ∈ U, (c y q : EReal)

/-- Definitional characterization of `PaperLib.ProbabilityTheory.IsNormalIntegrand`. -/
theorem isNormalIntegrand_def {c : α → Q → ℝ} :
    IsNormalIntegrand c ↔
      (∀ y, LowerSemicontinuous (c y)) ∧
      ∀ U : Set Q, IsOpen U → Measurable fun y ↦ ⨅ q ∈ U, (c y q : EReal) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

@[grind =]
theorem isNormalIntegrand_iff {c : α → Q → ℝ} :
    IsNormalIntegrand c ↔
      (∀ y, LowerSemicontinuous (c y)) ∧
      ∀ U : Set Q, IsOpen U → Measurable fun y ↦ ⨅ q ∈ U, (c y q : EReal) :=
  isNormalIntegrand_def

/-- An integrand `c : α → Q → ℝ` has *Effros-measurable epigraph* if for every open set
`W ⊆ Q × ℝ`, the hitting set `{y : α | ∃ p ∈ W, c y p.1 ≤ p.2}` where the epigraph of `c y` meets
`W` is measurable in `α`. -/
def IsEffrosMeasurableEpi (c : α → Q → ℝ) : Prop :=
  ∀ W : Set (Q × ℝ), IsOpen W → MeasurableSet {y : α | ∃ p ∈ W, c y p.1 ≤ p.2}

/-- Definitional characterization of `PaperLib.ProbabilityTheory.IsEffrosMeasurableEpi`. -/
theorem isEffrosMeasurableEpi_def {c : α → Q → ℝ} :
    IsEffrosMeasurableEpi c ↔
      ∀ W : Set (Q × ℝ), IsOpen W → MeasurableSet {y : α | ∃ p ∈ W, c y p.1 ≤ p.2} :=
  Iff.rfl

@[grind =]
theorem isEffrosMeasurableEpi_iff {c : α → Q → ℝ} :
    IsEffrosMeasurableEpi c ↔
      ∀ W : Set (Q × ℝ), IsOpen W → MeasurableSet {y : α | ∃ p ∈ W, c y p.1 ≤ p.2} :=
  Iff.rfl

/-- Effros epigraphical measurability implies measurability of the extended-real infimum over every
open set `U ⊆ Q`, without any countability assumption on `Q`. -/
theorem IsEffrosMeasurableEpi.measurable_biInf_isOpen {c : α → Q → ℝ}
    (hc : IsEffrosMeasurableEpi c) {U : Set Q} (hU : IsOpen U) :
    Measurable fun y ↦ ⨅ q ∈ U, (c y q : EReal) := by
  refine measurable_of_Iio fun t ↦ ?_
  induction t with
  | bot =>
    simp only [Iio_bot, preimage_empty, MeasurableSet.empty]
  | top =>
    have hset : ((fun y ↦ ⨅ q ∈ U, (c y q : EReal)) ⁻¹' Iio ⊤) =
        {y : α | ∃ p ∈ U ×ˢ (univ : Set ℝ), c y p.1 ≤ p.2} := by
      ext y
      simp only [mem_preimage, mem_Iio, iInf_lt_iff, mem_ofPred_eq, mem_prod, mem_univ, and_true,
        Prod.exists]
      exact ⟨fun ⟨q, hq, _⟩ ↦ ⟨q, c y q, hq, le_rfl⟩,
        fun ⟨q, _, hq, _⟩ ↦ ⟨q, hq, EReal.coe_lt_top _⟩⟩
    rw [hset]
    exact hc _ (hU.prod isOpen_univ)
  | coe r =>
    have hset : ((fun y ↦ ⨅ q ∈ U, (c y q : EReal)) ⁻¹' Iio (r : EReal)) =
        {y : α | ∃ p ∈ U ×ˢ Iio r, c y p.1 ≤ p.2} := by
      ext y
      simp only [mem_preimage, mem_Iio, iInf_lt_iff, EReal.coe_lt_coe_iff, mem_ofPred_eq, mem_prod,
        Prod.exists]
      exact ⟨fun ⟨q, hq, hlt⟩ ↦ ⟨q, c y q, ⟨hq, hlt⟩, le_rfl⟩,
        fun ⟨q, s, ⟨hq, hs⟩, hle⟩ ↦ ⟨q, hq, hle.trans_lt hs⟩⟩
    rw [hset]
    exact hc _ (hU.prod isOpen_Iio)

/-- On a second-countable topological space `Q`, measurability of the extended-real infimum over all
open subsets of `Q` is equivalent to Effros epigraphical measurability. -/
theorem measurable_biInf_isOpen_iff_isEffrosMeasurableEpi [SecondCountableTopology Q]
    {c : α → Q → ℝ} :
    (∀ U : Set Q, IsOpen U → Measurable fun y ↦ ⨅ q ∈ U, (c y q : EReal)) ↔
      IsEffrosMeasurableEpi c := by
  refine ⟨fun hmeas W hW ↦ ?_, fun heff U hU ↦ heff.measurable_biInf_isOpen hU⟩
  obtain ⟨ℬ, hℬ_count, -, hℬ_basis⟩ := exists_countable_basis Q
  let I : Set (Set Q × ℚ × ℚ) :=
    {p | p.1 ∈ ℬ ∧ p.2.1 < p.2.2 ∧ p.1 ×ˢ Ioo (p.2.1 : ℝ) (p.2.2 : ℝ) ⊆ W}
  have hI_count : I.Countable := by
    refine (hℬ_count.prod (countable_univ.prod countable_univ)).mono ?_
    rintro ⟨U, r, s⟩ h
    exact ⟨h.1, trivial, trivial⟩
  have hW_eq : {y : α | ∃ p ∈ W, c y p.1 ≤ p.2} =
      ⋃ p ∈ I, ((fun y ↦ ⨅ q ∈ p.1, (c y q : EReal)) ⁻¹' Iio ((p.2.2 : ℝ) : EReal)) := by
    ext y
    simp only [mem_ofPred_eq, mem_iUnion, mem_preimage, mem_Iio, iInf_lt_iff, EReal.coe_lt_coe_iff,
      exists_prop]
    constructor
    · rintro ⟨⟨q, t⟩, hqtW, hle⟩
      obtain ⟨U₀, V₀, hU₀, hV₀, hqU₀, htV₀, hsub⟩ := isOpen_prod_iff.1 hW q t hqtW
      obtain ⟨U, hUℬ, hqU, hUU₀⟩ := hℬ_basis.exists_subset_of_mem_open hqU₀ hU₀
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV₀ t htV₀
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (sub_lt_self t hε)
      obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (lt_add_of_pos_right t hε)
      have hrs : r < s := by exact_mod_cast hr2.trans hs1
      have hrect : U ×ˢ Ioo (r : ℝ) (s : ℝ) ⊆ W := by
        rintro ⟨q', t'⟩ ⟨hq', ht'1, ht'2⟩
        refine hsub ⟨hUU₀ hq', hball ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      exact ⟨(U, r, s), ⟨hUℬ, hrs, hrect⟩, q, hqU, hle.trans_lt hs1⟩
    · rintro ⟨⟨U, r, s⟩, ⟨-, hrs, hrect⟩, q, hqU, hlt⟩
      have hrs' : (r : ℝ) < (s : ℝ) := by exact_mod_cast hrs
      have hmax : max (r : ℝ) (c y q) < (s : ℝ) := max_lt hrs' hlt
      let t : ℝ := (max (r : ℝ) (c y q) + (s : ℝ)) / 2
      have hle_r : (r : ℝ) ≤ max (r : ℝ) (c y q) := le_max_left _ _
      have hle_c : c y q ≤ max (r : ℝ) (c y q) := le_max_right _ _
      have ht_mem : t ∈ Ioo (r : ℝ) (s : ℝ) :=
        ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
      exact ⟨(q, t), hrect ⟨hqU, ht_mem⟩, by dsimp only [t]; linarith⟩
  rw [hW_eq]
  refine MeasurableSet.biUnion hI_count fun p hp ↦ ?_
  exact (hmeas p.1 (hℬ_basis.isOpen hp.1)) measurableSet_Iio

/-- On a second-countable topological space `Q`, an integrand `c : α → Q → ℝ` is a normal integrand
if and only if it is pointwise lower semicontinuous and has an Effros-measurable epigraph. -/
theorem isNormalIntegrand_iff_isEffrosMeasurableEpi [SecondCountableTopology Q] {c : α → Q → ℝ} :
    IsNormalIntegrand c ↔ (∀ y, LowerSemicontinuous (c y)) ∧ IsEffrosMeasurableEpi c := by
  rw [isNormalIntegrand_def, measurable_biInf_isOpen_iff_isEffrosMeasurableEpi]

/-- Every Carathéodory integrand (continuous in `q` and measurable in `y`) on a separable
topological space `Q` is a normal integrand. -/
theorem IsNormalIntegrand.of_continuous_measurable [SeparableSpace Q] {c : α → Q → ℝ}
    (hcont : ∀ y, Continuous (c y)) (hmeas : ∀ q, Measurable fun y ↦ c y q) :
    IsNormalIntegrand c where
  lowerSemicontinuous y := (hcont y).lowerSemicontinuous
  measurable_biInf_isOpen U hU := by
    obtain ⟨D, hD_count, hD_dense⟩ := exists_countable_dense Q
    refine measurable_of_Iio fun t ↦ ?_
    have hset : ((fun y ↦ ⨅ q ∈ U, (c y q : EReal)) ⁻¹' Iio t) =
        ⋃ d ∈ D ∩ U, (fun y ↦ (c y d : EReal)) ⁻¹' Iio t := by
      ext y
      simp only [mem_preimage, mem_Iio, iInf_lt_iff, mem_iUnion, exists_prop]
      constructor
      · rintro ⟨q, hqU, hqt⟩
        have hopen : IsOpen (U ∩ (fun q' ↦ (c y q' : EReal)) ⁻¹' Iio t) :=
          hU.inter (isOpen_Iio.preimage (continuous_coe_real_ereal.comp (hcont y)))
        obtain ⟨d, ⟨hdU, hdt⟩, hdD⟩ := hD_dense.inter_open_nonempty _ hopen ⟨q, hqU, hqt⟩
        exact ⟨d, ⟨hdD, hdU⟩, hdt⟩
      · rintro ⟨d, ⟨-, hdU⟩, hdt⟩
        exact ⟨d, hdU, hdt⟩
    rw [hset]
    refine MeasurableSet.biUnion (hD_count.mono inter_subset_left) fun d _ ↦ ?_
    exact (measurable_coe_real_ereal.comp (hmeas d)) measurableSet_Iio

/-- On a first-countable topological space `Q`, every normal integrand is coordinatewise measurable
in the sample variable `y`. -/
theorem IsNormalIntegrand.measurable_eval [FirstCountableTopology Q] {c : α → Q → ℝ}
    (hc : IsNormalIntegrand c) (q : Q) : Measurable fun y ↦ c y q := by
  obtain ⟨s, hs⟩ := (𝓝 q).exists_antitone_basis
  have h_eq :
      (fun y ↦ (c y q : EReal)) = fun y ↦ ⨆ n : ℕ, ⨅ x ∈ interior (s n), (c y x : EReal) := by
    ext y
    refine le_antisymm (le_of_forall_lt fun a ha ↦ ?_) ?_
    · obtain ⟨b, hab, hbc⟩ := EReal.lt_iff_exists_real_btwn.1 ha
      have hbc' : b < c y q := EReal.coe_lt_coe_iff.1 hbc
      obtain ⟨n, -, hn⟩ := hs.1.mem_iff.1 (hc.lowerSemicontinuous y q b hbc')
      refine hab.trans_le (le_iSup_of_le n ?_)
      exact le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.2 (hn (interior_subset hx)).le
    · refine iSup_le fun n ↦ ?_
      exact iInf₂_le q (mem_interior_iff_mem_nhds.2 (hs.mem n))
  have hmeas_ereal : Measurable fun y ↦ (c y q : EReal) := by
    rw [h_eq]
    exact Measurable.iSup fun n ↦ hc.measurable_biInf_isOpen _ isOpen_interior
  simpa only [EReal.toReal_coe] using hmeas_ereal.ereal_toReal

/-- For every normal integrand `c`, the global infimum `y ↦ ⨅ q : Q, (c y q : EReal)` is
measurable. -/
theorem IsNormalIntegrand.measurable_iInf {c : α → Q → ℝ} (hc : IsNormalIntegrand c) :
    Measurable fun y ↦ ⨅ q : Q, (c y q : EReal) := by
  simpa only [iInf_univ] using hc.measurable_biInf_isOpen univ isOpen_univ

end NormalIntegrandDefs

section LocalIntegrableInf

variable {Ω α Q : Type*} [MeasurableSpace Ω] [TopologicalSpace Q]

/-- Local lower integrability of a random integrand `c (Y ω) q` under a measure `P`: every point
`x : Q` admits an open neighborhood `U` whose negative-part infimum
`(-(⨅ q ∈ U, (c (Y ω) q : EReal))).toENNReal` has finite Lebesgue integral with respect to `P`. -/
def HasLocalIntegrableInf (P : Measure Ω) (Y : Ω → α) (c : α → Q → ℝ) : Prop :=
  ∀ x : Q, ∃ U : Set Q, IsOpen U ∧ x ∈ U ∧
    ∫⁻ ω, (-(⨅ q ∈ U, (c (Y ω) q : EReal))).toENNReal ∂P < ⊤

/-- Definitional characterization of `PaperLib.ProbabilityTheory.HasLocalIntegrableInf`. -/
theorem hasLocalIntegrableInf_def {P : Measure Ω} {Y : Ω → α} {c : α → Q → ℝ} :
    HasLocalIntegrableInf P Y c ↔
      ∀ x : Q, ∃ U : Set Q, IsOpen U ∧ x ∈ U ∧
        ∫⁻ ω, (-(⨅ q ∈ U, (c (Y ω) q : EReal))).toENNReal ∂P < ⊤ :=
  Iff.rfl

@[grind =]
theorem hasLocalIntegrableInf_iff {P : Measure Ω} {Y : Ω → α} {c : α → Q → ℝ} :
    HasLocalIntegrableInf P Y c ↔
      ∀ x : Q, ∃ U : Set Q, IsOpen U ∧ x ∈ U ∧
        ∫⁻ ω, (-(⨅ q ∈ U, (c (Y ω) q : EReal))).toENNReal ∂P < ⊤ :=
  Iff.rfl

/-- Global lower integrability of the infimum over all of `Q` implies local lower integrability. -/
theorem HasLocalIntegrableInf.of_global {P : Measure Ω} {Y : Ω → α} {c : α → Q → ℝ}
    (h : ∫⁻ ω, (-(⨅ q : Q, (c (Y ω) q : EReal))).toENNReal ∂P < ⊤) :
    HasLocalIntegrableInf P Y c := fun x ↦
  ⟨univ, isOpen_univ, mem_univ x, by simpa only [iInf_univ] using h⟩

end LocalIntegrableInf

section PseudoMetricLocalIntegrable

variable {Ω α Q : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Q]

/-- On a pseudometric space `Q`, uniform domination of `|c (Y ω) q|` over bounded subsets implies
`PaperLib.ProbabilityTheory.HasLocalIntegrableInf`. -/
theorem HasLocalIntegrableInf.of_lintegral_iSup_bounded {P : Measure Ω} {Y : Ω → α} {c : α → Q → ℝ}
    (h : ∀ B : Set Q, Bornology.IsBounded B →
      ∫⁻ ω, (⨆ q ∈ B, ENNReal.ofReal |c (Y ω) q|) ∂P < ⊤) :
    HasLocalIntegrableInf P Y c := by
  intro x
  refine ⟨Metric.ball x 1, Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) (h (Metric.ball x 1) Metric.isBounded_ball)
  set S : ℝ≥0∞ := ⨆ q ∈ Metric.ball x 1, ENNReal.ofReal |c (Y ω) q|
  have hle : -(S : EReal) ≤ ⨅ q ∈ Metric.ball x 1, (c (Y ω) q : EReal) := by
    refine le_iInf₂ fun q hq ↦ ?_
    have hqS : ENNReal.ofReal |c (Y ω) q| ≤ S := le_iSup₂_of_le q hq le_rfl
    have h1 : -(S : EReal) ≤ -((ENNReal.ofReal |c (Y ω) q| : ℝ≥0∞) : EReal) :=
      EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 hqS)
    have h2 : -((ENNReal.ofReal |c (Y ω) q| : ℝ≥0∞) : EReal) ≤ (c (Y ω) q : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left (abs_nonneg _), ← EReal.coe_neg]
      exact EReal.coe_le_coe_iff.2 (neg_abs_le _)
    exact h1.trans h2
  have hneg : -(⨅ q ∈ Metric.ball x 1, (c (Y ω) q : EReal)) ≤ (S : EReal) := by
    simpa only [neg_neg] using EReal.neg_le_neg_iff.2 hle
  simpa only [EReal.toENNReal_coe] using EReal.toENNReal_le_toENNReal hneg

end PseudoMetricLocalIntegrable

section Witnesses

/-- The random step function `c y q := if q ≤ y then 0 else 1` on `ℝ` is a normal integrand whose
every fiber is discontinuous. -/
theorem isNormalIntegrand_ite_le_real :
    IsNormalIntegrand (fun y q : ℝ ↦ if q ≤ y then (0 : ℝ) else 1) where
  lowerSemicontinuous y := by
    intro q t ht
    by_cases hqy : q ≤ y
    · have ht0 : t < 0 := by simpa [hqy] using ht
      refine Filter.Eventually.of_forall fun q' ↦ ?_
      change t < if q' ≤ y then (0 : ℝ) else 1
      split_ifs
      · exact ht0
      · linarith
    · have hlt : y < q := lt_of_not_ge hqy
      filter_upwards [Ioi_mem_nhds hlt] with q' hq'
      have hnot : ¬ q' ≤ y := not_le_of_gt hq'
      simpa [hqy, hnot] using ht
  measurable_biInf_isOpen U hU := by
    by_cases hne : U.Nonempty
    · let S : Set ℝ := ⋃ q ∈ U, Ioi q
      have heq : (fun y : ℝ ↦ ⨅ q ∈ U, ((if q ≤ y then (0 : ℝ) else 1 : ℝ) : EReal)) =
          S.indicator (fun _ ↦ (0 : EReal)) + Sᶜ.indicator (fun _ ↦ (1 : EReal)) := by
        ext y
        by_cases hy : y ∈ S
        · have hyc : y ∉ Sᶜ := fun h ↦ h hy
          simp only [Pi.add_apply, indicator_of_mem hy, indicator_of_notMem hyc, add_zero]
          obtain ⟨q₀, hq₀U, hq₀y⟩ := mem_iUnion₂.1 hy
          refine le_antisymm ?_ (le_iInf₂ fun q _ ↦ ?_)
          · exact iInf₂_le_of_le q₀ hq₀U (by simp [hq₀y.le])
          · split_ifs
            · exact le_rfl
            · exact zero_le_one
        · simp only [Pi.add_apply, indicator_of_notMem hy, indicator_of_mem (mem_compl hy),
            zero_add]
          have hgt : ∀ q ∈ U, y < q := by
            intro q hqU
            by_contra! hqy
            obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU q hqU
            have hq'U : q - ε / 2 ∈ U := hball (by
              rw [Metric.mem_ball, Real.dist_eq]
              have : |q - ε / 2 - q| = ε / 2 := by
                rw [show q - ε / 2 - q = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
              linarith)
            exact hy (mem_iUnion₂.2 ⟨q - ε / 2, hq'U, mem_Ioi.2 (by linarith)⟩)
          obtain ⟨q₀, hq₀U⟩ := hne
          refine le_antisymm (iInf₂_le_of_le q₀ hq₀U (by simp [not_le.2 (hgt q₀ hq₀U)])) ?_
          exact le_iInf₂ fun q hqU ↦ by simp [not_le.2 (hgt q hqU)]
      rw [heq]
      have hopen : IsOpen S := isOpen_biUnion fun _ _ ↦ isOpen_Ioi
      exact (measurable_const.indicator hopen.measurableSet).add
        (measurable_const.indicator hopen.measurableSet.compl)
    · rw [not_nonempty_iff_eq_empty.1 hne]
      simpa only [mem_empty_iff_false, iInf_false, iInf_top] using measurable_const

/-- Separation witness on `ℝ`: there exists a normal integrand `c : ℝ → ℝ → ℝ` whose fibers `c y`
are discontinuous for every `y : ℝ`, showing that normal integrands strictly generalize
Carathéodory integrands. -/
theorem exists_isNormalIntegrand_not_continuous_real :
    ∃ c : ℝ → ℝ → ℝ, IsNormalIntegrand c ∧ ∀ y, ¬ Continuous (c y) := by
  refine ⟨fun y q ↦ if q ≤ y then 0 else 1, isNormalIntegrand_ite_le_real, fun y hcont ↦ ?_⟩
  have hopen : IsOpen ((fun q ↦ if q ≤ y then (0 : ℝ) else 1) ⁻¹' Iio (1 / 2 : ℝ)) :=
    isOpen_Iio.preimage hcont
  have hpre : ((fun q ↦ if q ≤ y then (0 : ℝ) else 1) ⁻¹' Iio (1 / 2 : ℝ)) = Iic y := by
    ext q
    simp only [mem_preimage, mem_Iio, mem_Iic]
    split_ifs with h <;> constructor <;> intro _ <;> first | assumption | linarith
  rw [hpre] at hopen
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen y le_rfl
  have hmem : y + ε / 2 ∈ Iic y := hball (by
    rw [Metric.mem_ball, Real.dist_eq]
    have : |y + ε / 2 - y| = ε / 2 := by
      rw [show y + ε / 2 - y = ε / 2 by ring, abs_of_pos (half_pos hε)]
    linarith)
  linarith [mem_Iic.1 hmem]

/-- Non-vacuity witness on `ℝ`: the quadratic loss `c y q = (q - y) ^ 2` is a Carathéodory
integrand and hence a normal integrand. -/
theorem exists_isNormalIntegrand_caratheodory_real :
    ∃ c : ℝ → ℝ → ℝ,
      (∀ y, Continuous (c y)) ∧ (∀ q, Measurable fun y ↦ c y q) ∧ IsNormalIntegrand c := by
  let c : ℝ → ℝ → ℝ := fun y q ↦ (q - y) ^ 2
  have hcont : ∀ y, Continuous (c y) := fun y ↦ (continuous_id.sub continuous_const).pow 2
  have hmeas : ∀ q, Measurable fun y ↦ c y q :=
    fun q ↦ ((continuous_const.sub continuous_id).pow 2).measurable
  exact ⟨c, hcont, hmeas, IsNormalIntegrand.of_continuous_measurable hcont hmeas⟩

end Witnesses

end PaperLib.ProbabilityTheory
