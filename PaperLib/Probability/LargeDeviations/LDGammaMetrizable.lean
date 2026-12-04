module

public import PaperLib.Probability.LargeDeviations.LDGammaSpace
public import Mathlib.Topology.MetricSpace.Polish

import PaperLib.Topology.Hyperspace.CompactLimits
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Separation.Regular

/-!
# Metrizability on Polish Spaces for the Large Deviation $\Gamma$-Convergence Space

This module proves **Theorem C** of the metrizability trichotomy for Mariani's unified large
deviation $\Gamma$-convergence space `LDGammaQuotient X` (continuing Theorems A & B from
`PaperLib.Probability.LargeDeviations.LDGammaSpace`; the sharp non-metrizability counterexample
Theorem D on Baire space `ℕ → ℕ` lives in
`PaperLib.Probability.LargeDeviations.LDGammaCounterexample`):

1. **Uniform positive speed lower bound (`HasUniformPosSpeedLB`) and quantitative cocompact
   truncation (`truncation_of_cocompact_pos_speed_lb`)**: a subset `E ⊆ LDGammaQuotient X` has a
   uniform positive speed lower bound when there exists `a₀ > 0` such that every non-rate element
   of `E` admits a scaled-measure representative `ldGammaMeasure a μ` with `a₀ ≤ a`. On any metric
   Borel space `X`, whenever `E` is cocompact-equicoercive and satisfies `HasUniformPosSpeedLB E`,
   for every `t < t'` in `ℝ≥0` there exists a single compact set `K : Compacts X` such that
   `l C ≤ t → l (C ∩ K) < t'` uniformly across all `w ∈ E` and all `C : Compacts X` (via
   `Metric.infEDist` exhaustion of `C \ K` without inner-regularity hypotheses).
2. **Theorem C (Metrizability on arbitrary second-countable metric & Polish Borel spaces)**: if `X`
   is a second-countable metric Borel space (in particular, any `PolishSpace X` with
   `BorelSpace X`), and `E ⊆ LDGammaQuotient X` is cocompact-equicoercive and satisfies
   `HasUniformPosSpeedLB E`, then `E` with the subspace topology from `RegularSetMapSpace X` is
   both `SecondCountableTopology` and `RegularSpace`, hence `T3Space` and `MetrizableSpace` by
   Urysohn's metrization theorem (`TopologicalSpace.metrizableSpace_of_t3_secondCountable`).

## Main declarations

- `TauCeti.Probability.HasUniformPosSpeedLB`, `TauCeti.Probability.hasUniformPosSpeedLB_def`,
  `TauCeti.Probability.hasUniformPosSpeedLB_iff`,
  `TauCeti.Probability.hasUniformPosSpeedLB_subset`,
  `TauCeti.Probability.hasUniformPosSpeedLB_union`
- `TauCeti.Probability.truncation_of_cocompact_pos_speed_lb`
- `TauCeti.Probability.secondCountableTopology_of_isCocompactEquicoercive_of_pos_speed_lb`,
  `TauCeti.Probability.regularSpace_of_isCocompactEquicoercive_of_pos_speed_lb`,
  `TauCeti.Probability.metrizableSpace_of_isCocompactEquicoercive_of_pos_speed_lb`,
  `TauCeti.Probability.metrizableSpace_of_isCocompactEquicoercive_of_pos_speed_lb_polish`
- `TauCeti.Probability.exists_hasUniformPosSpeedLB_witnesses_real`
-/

public section

open Filter Topology MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal
open PaperLib.Probability.LargeDeviations

namespace TauCeti.Probability

/-! ### Part 1: Uniform Positive Speed Lower Bound and Cocompact Truncation -/

section UniformSpeedLB

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- A subset `E ⊆ LDGammaQuotient X` has a uniform positive speed lower bound when there exists
`a₀ > 0` such that every element of `E` is either a rate function `ldGammaRate I` or admits a
scaled-measure representative `ldGammaMeasure a μ` with `a₀ ≤ (a : ℝ)`. -/
def HasUniformPosSpeedLB (E : Set (LDGammaQuotient X)) : Prop :=
  ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ w ∈ E,
    (∃ I : LSCMap X, w = ldGammaRate I) ∨
      ∃ (a : {a : ℝ // 0 < a}) (μ : ProbabilityMeasure X), a₀ ≤ (a : ℝ) ∧ w = ldGammaMeasure a μ

/-- Definitional expansion of `HasUniformPosSpeedLB`. -/
theorem hasUniformPosSpeedLB_def (E : Set (LDGammaQuotient X)) :
    HasUniformPosSpeedLB E =
      ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ w ∈ E,
        (∃ I : LSCMap X, w = ldGammaRate I) ∨
          ∃ (a : {a : ℝ // 0 < a}) (μ : ProbabilityMeasure X),
            a₀ ≤ (a : ℝ) ∧ w = ldGammaMeasure a μ := by
  rfl

/-- Logical characterization of `HasUniformPosSpeedLB`. -/
@[simp, grind =]
theorem hasUniformPosSpeedLB_iff {E : Set (LDGammaQuotient X)} :
    HasUniformPosSpeedLB E ↔
      ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ w ∈ E,
        (∃ I : LSCMap X, w = ldGammaRate I) ∨
          ∃ (a : {a : ℝ // 0 < a}) (μ : ProbabilityMeasure X),
            a₀ ≤ (a : ℝ) ∧ w = ldGammaMeasure a μ :=
  Iff.rfl

/-- `HasUniformPosSpeedLB` is downward-closed under set inclusion. -/
theorem hasUniformPosSpeedLB_subset {E₁ E₂ : Set (LDGammaQuotient X)}
    (hsub : E₁ ⊆ E₂) (h₂ : HasUniformPosSpeedLB E₂) :
    HasUniformPosSpeedLB E₁ := by
  obtain ⟨a₀, ha₀, h⟩ := h₂
  exact ⟨a₀, ha₀, fun w hw ↦ h w (hsub hw)⟩

/-- `HasUniformPosSpeedLB` is closed under binary union. -/
theorem hasUniformPosSpeedLB_union {E₁ E₂ : Set (LDGammaQuotient X)}
    (h₁ : HasUniformPosSpeedLB E₁) (h₂ : HasUniformPosSpeedLB E₂) :
    HasUniformPosSpeedLB (E₁ ∪ E₂) := by
  obtain ⟨a₁, ha₁, hE₁⟩ := h₁
  obtain ⟨a₂, ha₂, hE₂⟩ := h₂
  refine ⟨min a₁ a₂, lt_min ha₁ ha₂, fun w hw ↦ ?_⟩
  rcases hw with hw₁ | hw₂
  · rcases hE₁ w hw₁ with hI | ⟨a, μ, ha, rfl⟩
    · exact Or.inl hI
    · exact Or.inr ⟨a, μ, (min_le_left _ _).trans ha, rfl⟩
  · rcases hE₂ w hw₂ with hI | ⟨a, μ, ha, rfl⟩
    · exact Or.inl hI
    · exact Or.inr ⟨a, μ, (min_le_right _ _).trans ha, rfl⟩

end UniformSpeedLB

section Truncation

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- Exhausting `C \ K` by an increasing sequence of compact subsets disjoint from `K` via
`Metric.infEDist`, uniformly covering both nonempty `K` and `K = ⊥`. -/
private lemma measure_diff_le_of_forall_disjoint {μ : Measure X} {K C : Compacts X}
    {r : ℝ≥0∞} (h : ∀ D : Compacts X, Disjoint (D : Set X) (K : Set X) → μ (D : Set X) ≤ r) :
    μ ((C : Set X) \ (K : Set X)) ≤ r := by
  let S : ℕ → Set X := fun n ↦
    (C : Set X) ∩ {x : X | (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ≤ Metric.infEDist x (K : Set X)}
  have hS_mono : Monotone S := by
    intro m n hmn x ⟨hxC, hx⟩
    refine ⟨hxC, ?_⟩
    change (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ≤ Metric.infEDist x (K : Set X)
    refine le_trans (ENNReal.inv_le_inv.2 ?_) hx
    exact_mod_cast Nat.add_le_add_right hmn 1
  have hS_union : (⋃ n : ℕ, S n) = (C : Set X) \ (K : Set X) := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff, S]
    constructor
    · rintro ⟨n, hxC, hge⟩
      refine ⟨hxC, fun hxK ↦ ?_⟩
      rw [Metric.infEDist_zero_of_mem hxK, nonpos_iff_eq_zero, ENNReal.inv_eq_zero] at hge
      exact ENNReal.natCast_ne_top (n + 1) hge
    · rintro ⟨hxC, hxK⟩
      have hne0 : Metric.infEDist x (K : Set X) ≠ 0 := fun h0 ↦
        hxK ((Metric.mem_iff_infEDist_zero_of_closed K.isCompact.isClosed).2 h0)
      have hpos : 0 < Metric.infEDist x (K : Set X) := pos_iff_ne_zero.2 hne0
      rcases eq_or_ne (Metric.infEDist x (K : Set X)) ⊤ with htop | hne
      · exact ⟨0, hxC, htop ▸ le_top⟩
      · have hrpos : 0 < (Metric.infEDist x (K : Set X)).toReal :=
          ENNReal.toReal_pos hpos.ne' hne
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hrpos
        refine ⟨n, hxC, ?_⟩
        rw [← ENNReal.ofReal_toReal hne]
        have hinv : (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
          rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
          congr 1
          norm_cast
        rw [hinv]
        exact ENNReal.ofReal_le_ofReal hn.le
  rw [← hS_union, hS_mono.measure_iUnion]
  refine iSup_le fun n ↦ ?_
  have hSc : IsCompact (S n) :=
    C.isCompact.inter_right (isClosed_Ici.preimage Metric.continuous_infEDist)
  have hdisj : Disjoint (S n) (K : Set X) := by
    rw [Set.disjoint_left]
    intro x hx hxK
    have hge : (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ≤ Metric.infEDist x (K : Set X) := hx.2
    rw [Metric.infEDist_zero_of_mem hxK, nonpos_iff_eq_zero, ENNReal.inv_eq_zero] at hge
    exact ENNReal.natCast_ne_top (n + 1) hge
  exact h ⟨S n, hSc⟩ hdisj

/-- **Quantitative cocompact truncation lemma**: on any metric measurable space `X`, if
`E ⊆ LDGammaQuotient X` is cocompact-equicoercive and satisfies `HasUniformPosSpeedLB E`, then
for any finite thresholds `t < t'` in `ℝ≥0` there exists a single compact set `K : Compacts X`
such that for every `w ∈ E` and every compact `C : Compacts X`,
`ldGammaQuotientToSetMap w C ≤ t → ldGammaQuotientToSetMap w (C ∩ K) < t'`. -/
theorem truncation_of_cocompact_pos_speed_lb {E : Set (LDGammaQuotient X)}
    (hco : IsCocompactEquicoerciveLDSet E) (hlb : HasUniformPosSpeedLB E)
    {t t' : ℝ≥0} (htt' : t < t') :
    ∃ K : Compacts X, ∀ w ∈ E, ∀ C : Compacts X,
      ldGammaQuotientToSetMap w C ≤ (t : ℝ≥0∞) →
        ldGammaQuotientToSetMap w ⟨(C : Set X) ∩ (K : Set X),
          C.isCompact.inter_right K.isCompact.isClosed⟩ < (t' : ℝ≥0∞) := by
  obtain ⟨a₀, ha₀, hE⟩ := hlb
  have ht'_pos : (0 : ℝ≥0) < t' := lt_of_le_of_lt (bot_le : (0 : ℝ≥0) ≤ t) htt'
  have hδ : 0 < (t' : ℝ) - (t : ℝ) := sub_pos.2 (by exact_mod_cast htt')
  have h1sub_pos : 0 < 1 - Real.exp (-a₀ * ((t' : ℝ) - (t : ℝ))) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    nlinarith
  have h1sub_lt1 : 1 - Real.exp (-a₀ * ((t' : ℝ) - (t : ℝ))) < 1 := by
    linarith [Real.exp_pos (-a₀ * ((t' : ℝ) - (t : ℝ)))]
  have hΔ_pos : 0 < -Real.log (1 - Real.exp (-a₀ * ((t' : ℝ) - (t : ℝ)))) / a₀ :=
    div_pos (neg_pos.2 (Real.log_neg h1sub_pos h1sub_lt1)) ha₀
  let M : ℝ≥0 := ⟨(t : ℝ) + -Real.log (1 - Real.exp (-a₀ * ((t' : ℝ) - (t : ℝ)))) / a₀ + 1,
    by linarith [NNReal.coe_nonneg t]⟩
  have hM_pos : (0 : ℝ≥0) < M := by
    change (0 : ℝ) < (t : ℝ) + -Real.log (1 - Real.exp (-a₀ * ((t' : ℝ) - (t : ℝ)))) / a₀ + 1
    linarith [NNReal.coe_nonneg t]
  have htM : (t : ℝ) < (M : ℝ) := by
    change (t : ℝ) < (t : ℝ) + -Real.log (1 - Real.exp (-a₀ * ((t' : ℝ) - (t : ℝ)))) / a₀ + 1
    linarith
  have hMt_bound : Real.exp (-a₀ * ((M : ℝ) - (t : ℝ))) <
      1 - Real.exp (-a₀ * ((t' : ℝ) - (t : ℝ))) := by
    rw [← Real.exp_log h1sub_pos, Real.exp_lt_exp]
    have hdiff : (M : ℝ) - (t : ℝ) =
        -Real.log (1 - Real.exp (-a₀ * ((t' : ℝ) - (t : ℝ)))) / a₀ + 1 := by
      change (t : ℝ) + -Real.log (1 - Real.exp (-a₀ * ((t' : ℝ) - (t : ℝ)))) / a₀ + 1 - (t : ℝ) = _
      ring
    rw [hdiff]
    have hmul : -a₀ * (-Real.log (1 - Real.exp (-a₀ * ((t' : ℝ) - (t : ℝ)))) / a₀ + 1) =
        Real.log (1 - Real.exp (-a₀ * ((t' : ℝ) - (t : ℝ)))) - a₀ := by
      field_simp [ha₀.ne']
      ring
    rw [hmul]
    linarith
  obtain ⟨K, hK⟩ := hco M
  refine ⟨K, fun w hw C hle ↦ ?_⟩
  rcases hE w hw with ⟨I, rfl⟩ | ⟨a, μ, ha_ge, rfl⟩
  · rw [ldGammaQuotientToSetMap_rate] at hle ⊢
    have hI_le : infRateSetMap I ⟨(C : Set X) ∩ (K : Set X),
        C.isCompact.inter_right K.isCompact.isClosed⟩ ≤ (t : ℝ≥0∞) := by
      by_contra hgt
      push Not at hgt
      have hC_ge : ∀ y ∈ (C : Set X), (t : ℝ≥0∞) < I y := by
        intro y hyC
        by_cases hyK : y ∈ (K : Set X)
        · exact hgt.trans_le (iInf₂_le y ⟨hyC, hyK⟩)
        · have hdisj : Disjoint (({y} : Compacts X) : Set X) (K : Set X) :=
            Set.disjoint_singleton_left.2 hyK
          have hMle := hK (ldGammaRate I) hw {y} hdisj
          rw [ldGammaQuotientToSetMap_rate, infRateSetMap_singleton] at hMle
          exact (show (t : ℝ≥0∞) < (M : ℝ≥0∞) by exact_mod_cast htM).trans_le hMle
      have hC_lt : (t : ℝ≥0∞) < infRateSetMap I C := by
        rw [infRateSetMap_def]
        exact (LSCMap.coe_lt_biInf_iff_of_isCompact C.isCompact I t).2 hC_ge
      exact hC_lt.not_ge hle
    exact hI_le.trans_lt (by exact_mod_cast htt')
  · rw [ldGammaQuotientToSetMap_measure] at hle ⊢
    have hμC : ENNReal.ofReal (Real.exp (-(a : ℝ) * (t : ℝ))) ≤ (μ : Measure X) (C : Set X) :=
      (logMeasureSetMap_le_coe_iff a.2 (μ : Measure X) C t).1 hle
    have hμdiff : (μ : Measure X) ((C : Set X) \ (K : Set X)) ≤
        ENNReal.ofReal (Real.exp (-(a : ℝ) * (M : ℝ))) := by
      refine measure_diff_le_of_forall_disjoint fun D hdisj ↦ ?_
      have hMle := hK (ldGammaMeasure a μ) hw D hdisj
      rw [ldGammaQuotientToSetMap_measure] at hMle
      exact (coe_le_logMeasureSetMap_iff a.2 (μ : Measure X) D hM_pos).1 hMle
    have hsplit : (μ : Measure X) (C : Set X) ≤
        (μ : Measure X) ((C : Set X) ∩ (K : Set X)) +
          (μ : Measure X) ((C : Set X) \ (K : Set X)) := by
      calc (μ : Measure X) (C : Set X)
          ≤ (μ : Measure X) (((C : Set X) ∩ (K : Set X)) ∪ ((C : Set X) \ (K : Set X))) :=
            measure_mono (fun x hx ↦ by
              by_cases hxK : x ∈ (K : Set X)
              · exact Or.inl ⟨hx, hxK⟩
              · exact Or.inr ⟨hx, hxK⟩)
        _ ≤ (μ : Measure X) ((C : Set X) ∩ (K : Set X)) +
              (μ : Measure X) ((C : Set X) \ (K : Set X)) := measure_union_le _ _
    have hstrict : Real.exp (-(a : ℝ) * (t' : ℝ)) + Real.exp (-(a : ℝ) * (M : ℝ)) <
        Real.exp (-(a : ℝ) * (t : ℝ)) := by
      have hfactor : Real.exp (-(a : ℝ) * (t' : ℝ)) + Real.exp (-(a : ℝ) * (M : ℝ)) =
          Real.exp (-(a : ℝ) * (t : ℝ)) *
            (Real.exp (-(a : ℝ) * ((t' : ℝ) - (t : ℝ))) +
              Real.exp (-(a : ℝ) * ((M : ℝ) - (t : ℝ)))) := by
        rw [mul_add, ← Real.exp_add, ← Real.exp_add]
        congr 2 <;> ring
      rw [hfactor]
      have h1 : Real.exp (-(a : ℝ) * ((t' : ℝ) - (t : ℝ))) ≤
          Real.exp (-a₀ * ((t' : ℝ) - (t : ℝ))) :=
        Real.exp_le_exp.2 (by nlinarith)
      have h2 : Real.exp (-(a : ℝ) * ((M : ℝ) - (t : ℝ))) ≤
          Real.exp (-a₀ * ((M : ℝ) - (t : ℝ))) :=
        Real.exp_le_exp.2 (by nlinarith)
      have hsum_lt1 : Real.exp (-(a : ℝ) * ((t' : ℝ) - (t : ℝ))) +
          Real.exp (-(a : ℝ) * ((M : ℝ) - (t : ℝ))) < 1 := by linarith
      nlinarith [Real.exp_pos (-(a : ℝ) * (t : ℝ))]
    rw [logMeasureSetMap_lt_coe_iff a.2 (μ : Measure X) _ ht'_pos]
    have hlt_enn : ENNReal.ofReal (Real.exp (-(a : ℝ) * (t' : ℝ))) +
        ENNReal.ofReal (Real.exp (-(a : ℝ) * (M : ℝ))) <
        ENNReal.ofReal (Real.exp (-(a : ℝ) * (t : ℝ))) := by
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
      exact ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _) |>.2 hstrict
    have hchain : ENNReal.ofReal (Real.exp (-(a : ℝ) * (t' : ℝ))) +
        ENNReal.ofReal (Real.exp (-(a : ℝ) * (M : ℝ))) <
        (μ : Measure X) ((C : Set X) ∩ (K : Set X)) +
          ENNReal.ofReal (Real.exp (-(a : ℝ) * (M : ℝ))) :=
      hlt_enn.trans_le (hμC.trans (hsplit.trans (add_le_add_right hμdiff _)))
    exact (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).1 hchain

end Truncation

/-! ### Part 2: Theorem C — Metrizability on Second-Countable Metric & Polish Borel Spaces -/

section SubspaceHelpers

variable {X : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- Subspace embedding of `E ⊆ LDGammaQuotient X` into `LSCMap (Compacts X)` via
`RegularSetMapSpace.toLSCMap ∘ ldGammaQuotientToRegularSetMap`. -/
noncomputable def ldSubToLSCMap (E : Set (LDGammaQuotient X)) (w : E) :
    LSCMap (Compacts X) :=
  (ldGammaQuotientToRegularSetMap w.1).toLSCMap

@[simp, grind =]
theorem ldSubToLSCMap_apply (E : Set (LDGammaQuotient X)) (w : E) (C : Compacts X) :
    ldSubToLSCMap E w C = ldGammaQuotientToSetMap w.1 C :=
  ldGammaQuotientToRegularSetMap_apply w.1 C

theorem isInducing_ldSubToLSCMap (E : Set (LDGammaQuotient X)) :
    IsInducing (ldSubToLSCMap E) :=
  (RegularSetMapSpace.isEmbedding_toLSCMap.isInducing.comp
    isEmbedding_ldGammaQuotientToRegularSetMap.isInducing).comp IsInducing.subtypeVal

theorem topologicalSpace_ldSub_eq_generateFrom (E : Set (LDGammaQuotient X)) :
    (instTopologicalSpaceSubtype : TopologicalSpace E) =
      TopologicalSpace.generateFrom
        ((fun S : Set (LSCMap (Compacts X)) ↦ ldSubToLSCMap E ⁻¹' S) ''
          LSCMap.gammaSubbasis (Compacts X)) := by
  have h1 := (isInducing_ldSubToLSCMap E).eq_induced
  change (instTopologicalSpaceSubtype : TopologicalSpace E) =
    (TopologicalSpace.generateFrom (LSCMap.gammaSubbasis (Compacts X))).induced
      (ldSubToLSCMap E) at h1
  rwa [induced_generateFrom_eq] at h1

end SubspaceHelpers

section TheoremC

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- Rational approximation helper in `ℝ≥0∞`. -/
private lemma exists_rat_btwn_ennreal {a b : ℝ≥0∞} (hab : a < b) :
    ∃ q : ℚ, a < (Real.toNNReal (q : ℝ) : ℝ≥0∞) ∧ (Real.toNNReal (q : ℝ) : ℝ≥0∞) < b := by
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  have hc_top : c ≠ ⊤ := (hcb.trans_le le_top).ne
  have ha_top : a ≠ ⊤ := (hac.trans_le le_top).ne
  lift a to ℝ≥0 using ha_top
  lift c to ℝ≥0 using hc_top
  have hac' : (a : ℝ) < (c : ℝ) := by exact_mod_cast ENNReal.coe_lt_coe.1 hac
  obtain ⟨q, haq, hqc⟩ := exists_rat_btwn hac'
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := (NNReal.coe_nonneg a).trans haq.le
  have hq_coe : ((Real.toNNReal (q : ℝ) : ℝ≥0) : ℝ) = (q : ℝ) := Real.coe_toNNReal (q : ℝ) hq0
  refine ⟨q, ?_, ?_⟩
  · rw [ENNReal.coe_lt_coe]; exact_mod_cast (hq_coe ▸ haq)
  · exact (ENNReal.coe_lt_coe.2 (by exact_mod_cast (hq_coe ▸ hqc))).trans hcb

/-- **Theorem C, Part 1 (Second-countability)**: on any second-countable metric Borel space `X`,
every cocompact-equicoercive subset `E ⊆ LDGammaQuotient X` with `HasUniformPosSpeedLB E` is
second-countable in the subspace topology from `RegularSetMapSpace X`. -/
theorem secondCountableTopology_of_isCocompactEquicoercive_of_pos_speed_lb
    {E : Set (LDGammaQuotient X)} (hco : IsCocompactEquicoerciveLDSet E)
    (hlb : HasUniformPosSpeedLB E) :
    SecondCountableTopology E := by
  obtain ⟨BX, hBX_count, -, hBX_basis⟩ := TopologicalSpace.exists_countable_basis X
  obtain ⟨BK, hBK_count, -, hBK_basis⟩ := TopologicalSpace.exists_countable_basis (Compacts X)
  let Qnn : Type := {p : ℚ × ℚ // 0 ≤ p.1 ∧ p.1 < p.2}
  choose Kq hKq using fun p : Qnn ↦
    truncation_of_cocompact_pos_speed_lb hco hlb (t := Real.toNNReal (p.1.1 : ℝ))
      (t' := Real.toNNReal (p.1.2 : ℝ))
      ((Real.toNNReal_lt_toNNReal_iff (by
        have h0 : (0 : ℝ) ≤ (p.1.1 : ℝ) := by exact_mod_cast p.2.1
        have hlt : (p.1.1 : ℝ) < (p.1.2 : ℝ) := by exact_mod_cast p.2.2
        linarith)).2 (by exact_mod_cast p.2.2))
  let finSub : Set (Set (Set X)) := {F | F.Finite ∧ F ⊆ BX}
  have hfinSub_count : finSub.Countable := Set.countable_ofPred_finite_subset hBX_count
  let 𝔽 : Set (Compacts X) :=
    (fun p : Qnn × Set (Set X) ↦
      (⟨(Kq p.1 : Set X) ∩ closure (⋃ U ∈ p.2, U),
        (Kq p.1).isCompact.inter_right isClosed_closure⟩ : Compacts X)) ''
      ((univ : Set Qnn) ×ˢ finSub)
  have h𝔽_count : 𝔽.Countable := (countable_univ.prod hfinSub_count).image _
  let S₁ : Set (Set E) :=
    (fun p : Compacts X × ℚ ↦
      ldSubToLSCMap E ⁻¹' LSCMap.gammaSubbasisUpper ({p.1} : Set (Compacts X))
        (Real.toNNReal (p.2 : ℝ))) '' (𝔽 ×ˢ (univ : Set ℚ))
  let S₂ : Set (Set E) :=
    (fun p : Set (Compacts X) × ℚ ↦
      ldSubToLSCMap E ⁻¹' LSCMap.gammaSubbasisLower p.1 (Real.toNNReal (p.2 : ℝ))) ''
      (BK ×ˢ (univ : Set ℚ))
  let S₀ : Set (Set E) := S₁ ∪ S₂
  have hS₀_count : S₀.Countable :=
    ((h𝔽_count.prod countable_univ).image _).union ((hBK_count.prod countable_univ).image _)
  refine ⟨⟨S₀, hS₀_count, ?_⟩⟩
  refine le_antisymm ?_ ?_
  · rw [TopologicalSpace.le_generateFrom_iff_subset_isOpen]
    rintro A (⟨⟨F, q⟩, ⟨_, _⟩, rfl⟩ | ⟨⟨V, q⟩, ⟨hV, _⟩, rfl⟩)
    · exact (LSCMap.isOpen_gammaSubbasisUpper isCompact_singleton _).preimage
        (isInducing_ldSubToLSCMap E).continuous
    · exact (LSCMap.isOpen_gammaSubbasisLower (hBK_basis.isOpen hV) _).preimage
        (isInducing_ldSubToLSCMap E).continuous
  · rw [topologicalSpace_ldSub_eq_generateFrom E,
      TopologicalSpace.le_generateFrom_iff_subset_isOpen]
    rintro A ⟨Bset, (⟨𝒜, t, h𝒜, rfl⟩ | ⟨U, t, hU, rfl⟩), rfl⟩
    · change IsOpen[TopologicalSpace.generateFrom S₀]
        (ldSubToLSCMap E ⁻¹' LSCMap.gammaSubbasisUpper 𝒜 t)
      rw [@isOpen_iff_forall_mem_open _ (TopologicalSpace.generateFrom S₀)]
      rintro ⟨w, hwE⟩ hw
      simp only [mem_preimage, LSCMap.mem_gammaSubbasisUpper_iff] at hw
      obtain ⟨q₁, htq₁, hq₁w⟩ := exists_rat_btwn_ennreal hw
      obtain ⟨q₂, hq₁q₂, hq₂w⟩ := exists_rat_btwn_ennreal hq₁w
      obtain ⟨q₀, htq₀, hq₀q₁⟩ := exists_rat_btwn_ennreal htq₁
      have hq₀_nn : (0 : ℚ) ≤ q₀ := by
        by_contra hneg
        push Not at hneg
        have hzero : Real.toNNReal (q₀ : ℝ) = 0 :=
          Real.toNNReal_of_nonpos (by exact_mod_cast hneg.le)
        rw [hzero, ENNReal.coe_zero] at htq₀
        exact not_lt_zero htq₀
      have hq₀q₁_lt : q₀ < q₁ := by
        have h1 : (Real.toNNReal (q₀ : ℝ) : ℝ) < (Real.toNNReal (q₁ : ℝ) : ℝ) := by
          exact_mod_cast ENNReal.coe_lt_coe.1 hq₀q₁
        have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := by
          by_contra hnp
          push Not at hnp
          rw [Real.toNNReal_of_nonpos hnp] at h1
          exact (NNReal.coe_nonneg _).not_gt h1
        rw [Real.coe_toNNReal _ (by exact_mod_cast hq₀_nn),
          Real.coe_toNNReal _ hq₁_pos.le] at h1
        exact_mod_cast h1
      let qp : Qnn := ⟨(q₀, q₁), hq₀_nn, hq₀q₁_lt⟩
      let Km : Compacts X := Kq qp
      let W : Set (Compacts X) :=
        {D : Compacts X | (Real.toNNReal (q₂ : ℝ) : ℝ≥0∞) < ldGammaQuotientToRegularSetMap w D}
      have hW_open : IsOpen W :=
        (ldGammaQuotientToRegularSetMap w).lowerSemicontinuous.isOpen_preimage _
      have hW_anti : ∀ ⦃K₁ K₂ : Compacts X⦄, K₁ ≤ K₂ → K₂ ∈ W → K₁ ∈ W :=
        fun _ _ hle hK₂ ↦ hK₂.trans_le ((ldGammaQuotientToRegularSetMap w).antitone hle)
      have hW_sub : 𝒜 ⊆ W := fun C hC ↦ hq₂w.trans_le (iInf₂_le C hC)
      have hcover : ∀ C ∈ 𝒜, ∃ Fsub ∈ finSub,
          (C : Set X) ⊆ (⋃ V ∈ Fsub, V) ∧
            ∀ D : Compacts X, (D : Set X) ⊆ closure (⋃ V ∈ Fsub, V) → D ∈ W := by
        intro C hC
        obtain ⟨G, hGopen, hCG, hGW⟩ :=
          exists_vietorisUpper_subset_of_isOpen_antitone hW_open hW_anti (hW_sub hC)
        have hpt : ∀ x ∈ (C : Set X), ∃ V ∈ BX, x ∈ V ∧ closure V ⊆ G := fun x hx ↦
          hBX_basis.exists_closure_subset (hGopen.mem_nhds (hCG hx))
        choose Vx hVxB hxVx hVxcl using hpt
        classical
        let Vfun : X → Set X := fun x ↦ if hx : x ∈ (C : Set X) then Vx x hx else ∅
        obtain ⟨s, hsC, hs_fin, hs_sub⟩ := C.isCompact.elim_finite_subcover_image
          (c := Vfun)
          (fun x hx ↦ by simp only [Vfun, dite_eq_left hx]; exact hBX_basis.isOpen (hVxB x hx))
          (fun x hx ↦ mem_biUnion hx (by simp only [Vfun, dite_eq_left hx]; exact hxVx x hx))
        let Fsub : Set (Set X) := Vfun '' s
        have hFsub_mem : Fsub ∈ finSub := ⟨hs_fin.image Vfun, by
          rintro _ ⟨x, hxs, rfl⟩
          simp only [Vfun, dite_eq_left (hsC hxs)]
          exact hVxB x (hsC hxs)⟩
        refine ⟨Fsub, hFsub_mem, ?_, fun D hD ↦ hGW (hD.trans ?_)⟩
        · intro x hx
          obtain ⟨y, hys, hxy⟩ := mem_iUnion₂.1 (hs_sub hx)
          exact mem_biUnion ⟨y, hys, rfl⟩ hxy
        · rw [Set.Finite.closure_biUnion (hs_fin.image Vfun)]
          refine iUnion₂_subset ?_
          rintro _ ⟨x, hxs, rfl⟩
          simp only [Vfun, dite_eq_left (hsC hxs)]
          exact hVxcl x (hsC hxs)
      choose Fcov hFcov_mem hFcov_sub hFcov_W using hcover
      classical
      let Ocov : Compacts X → Set (Compacts X) := fun C ↦
        if hC : C ∈ 𝒜 then
          {D : Compacts X | (D : Set X) ⊆ ⋃ V ∈ Fcov C hC, V}
        else ∅
      obtain ⟨s𝒜, hs𝒜_sub, hs𝒜_fin, hs𝒜_cov⟩ := h𝒜.elim_finite_subcover_image (c := Ocov)
        (fun C hC ↦ by
          simp only [Ocov, dite_eq_left hC]
          exact Compacts.isOpen_subsets_of_isOpen
            (isOpen_biUnion fun V hV ↦ hBX_basis.isOpen ((hFcov_mem C hC).2 hV)))
        (fun C hC ↦ mem_biUnion hC (by
          simp only [Ocov, dite_eq_left hC, mem_ofPred_eq]
          exact hFcov_sub C hC))
      let Fcomp : Compacts X → Compacts X := fun C ↦
        if hC : C ∈ 𝒜 then
          ⟨(Km : Set X) ∩ closure (⋃ V ∈ Fcov C hC, V),
            Km.isCompact.inter_right isClosed_closure⟩
        else ⊥
      let N : Set E :=
        ⋂ C ∈ s𝒜, ldSubToLSCMap E ⁻¹'
          LSCMap.gammaSubbasisUpper ({Fcomp C} : Set (Compacts X)) (Real.toNNReal (q₁ : ℝ))
      refine ⟨N, ?_, ?_, ?_⟩
      · rintro ⟨h, hhE⟩ hh
        simp only [mem_preimage, LSCMap.mem_gammaSubbasisUpper_iff]
        rw [LSCMap.coe_lt_biInf_iff_of_isCompact h𝒜]
        intro C hC
        obtain ⟨C₀, hC₀s, hCC₀⟩ := mem_iUnion₂.1 (hs𝒜_cov hC)
        have hC₀𝒜 : C₀ ∈ 𝒜 := hs𝒜_sub hC₀s
        simp only [Ocov, dite_eq_left hC₀𝒜, mem_ofPred_eq] at hCC₀
        have hhC₀ := mem_iInter₂.1 hh C₀ hC₀s
        simp only [mem_preimage, LSCMap.mem_gammaSubbasisUpper_iff, iInf_singleton,
          Fcomp, dite_eq_left hC₀𝒜, ldSubToLSCMap_apply] at hhC₀
        have hle_F : (⟨(C : Set X) ∩ (Km : Set X),
            C.isCompact.inter_right Km.isCompact.isClosed⟩ : Compacts X) ≤
            ⟨(Km : Set X) ∩ closure (⋃ V ∈ Fcov C₀ hC₀𝒜, V),
              Km.isCompact.inter_right isClosed_closure⟩ :=
          fun x ⟨hxC, hxK⟩ ↦ ⟨hxK, subset_closure (hCC₀ hxC)⟩
        have hanti : ldGammaQuotientToSetMap h
              ⟨(Km : Set X) ∩ closure (⋃ V ∈ Fcov C₀ hC₀𝒜, V),
                Km.isCompact.inter_right isClosed_closure⟩ ≤
            ldGammaQuotientToSetMap h ⟨(C : Set X) ∩ (Km : Set X),
              C.isCompact.inter_right Km.isCompact.isClosed⟩ := by
          simpa only [ldGammaQuotientToRegularSetMap_apply] using
            (ldGammaQuotientToRegularSetMap h).antitone hle_F
        have hgt_q₁ : (Real.toNNReal (q₁ : ℝ) : ℝ≥0∞) <
            ldGammaQuotientToSetMap h ⟨(C : Set X) ∩ (Km : Set X),
              C.isCompact.inter_right Km.isCompact.isClosed⟩ :=
          hhC₀.trans_le hanti
        by_contra hnot
        push Not at hnot
        rw [ldSubToLSCMap_apply] at hnot
        exact hgt_q₁.not_gt (hKq qp h hhE C (hnot.trans htq₀.le))
      · let _ : TopologicalSpace E := TopologicalSpace.generateFrom S₀
        refine hs𝒜_fin.isOpen_biInter fun C hC ↦
          TopologicalSpace.isOpen_generateFrom_of_mem <|
            Or.inl ⟨(Fcomp C, q₁), ⟨⟨(qp, Fcov C (hs𝒜_sub hC)),
              ⟨mem_univ qp, hFcov_mem C (hs𝒜_sub hC)⟩, by
                simp only [Fcomp, dite_eq_left (hs𝒜_sub hC)]; rfl⟩, mem_univ q₁⟩, rfl⟩
      · refine mem_iInter₂.2 fun C hC ↦ ?_
        have hC𝒜 : C ∈ 𝒜 := hs𝒜_sub hC
        simp only [mem_preimage, LSCMap.mem_gammaSubbasisUpper_iff, iInf_singleton,
          Fcomp, dite_eq_left hC𝒜]
        have hmemW : (⟨(Km : Set X) ∩ closure (⋃ V ∈ Fcov C hC𝒜, V),
            Km.isCompact.inter_right isClosed_closure⟩ : Compacts X) ∈ W :=
          hFcov_W C hC𝒜 _ inter_subset_right
        exact hq₁q₂.trans hmemW
    · change IsOpen[TopologicalSpace.generateFrom S₀]
        (ldSubToLSCMap E ⁻¹' LSCMap.gammaSubbasisLower U t)
      rw [@isOpen_iff_forall_mem_open _ (TopologicalSpace.generateFrom S₀)]
      rintro ⟨w, hwE⟩ hw
      simp only [mem_preimage, LSCMap.mem_gammaSubbasisLower_iff] at hw
      obtain ⟨C, hC⟩ := iInf_lt_iff.1 hw
      obtain ⟨hCU, hCw⟩ := iInf_lt_iff.1 hC
      obtain ⟨V, hVB, hCV, hVU⟩ := hBK_basis.mem_nhds_iff.1 (hU.mem_nhds hCU)
      obtain ⟨q, hqw, hqt⟩ := exists_rat_btwn_ennreal hCw
      refine ⟨ldSubToLSCMap E ⁻¹' LSCMap.gammaSubbasisLower V (Real.toNNReal (q : ℝ)),
        fun ⟨h, _⟩ hh ↦ ?_,
        TopologicalSpace.isOpen_generateFrom_of_mem
          (Or.inr ⟨(V, q), ⟨hVB, mem_univ q⟩, rfl⟩),
        (iInf₂_le (f := fun D (_ : D ∈ V) ↦ ldSubToLSCMap E ⟨w, hwE⟩ D) C hCV).trans_lt hqw⟩
      simp only [mem_preimage, LSCMap.mem_gammaSubbasisLower_iff] at hh ⊢
      exact ((le_iInf₂ fun D hDV ↦ iInf₂_le D (hVU hDV)).trans_lt hh).trans hqt

omit [SecondCountableTopology X] in
/-- **Theorem C, Part 2 (Regularity)**: on any metric Borel space `X`, every cocompact-equicoercive
subset `E ⊆ LDGammaQuotient X` with `HasUniformPosSpeedLB E` is a `RegularSpace`. -/
theorem regularSpace_of_isCocompactEquicoercive_of_pos_speed_lb
    {E : Set (LDGammaQuotient X)} (hco : IsCocompactEquicoerciveLDSet E)
    (hlb : HasUniformPosSpeedLB E) :
    RegularSpace E := by
  rw [regularSpace_generateFrom (topologicalSpace_ldSub_eq_generateFrom E)]
  rintro S ⟨Bset, (⟨𝒜, t, h𝒜, rfl⟩ | ⟨U, t, hU, rfl⟩), rfl⟩ ⟨w, hwE⟩ hw
  · simp only [mem_preimage, LSCMap.mem_gammaSubbasisUpper_iff] at hw
    obtain ⟨q₁, htq₁, hq₁w⟩ := exists_rat_btwn_ennreal hw
    obtain ⟨q₁', hq₁q₁', hq₁'w⟩ := exists_rat_btwn_ennreal hq₁w
    obtain ⟨q₁'', hq₁'q₁'', hq₁''w⟩ := exists_rat_btwn_ennreal hq₁'w
    obtain ⟨q₂, hq₁''q₂, hq₂w⟩ := exists_rat_btwn_ennreal hq₁''w
    let r₁ : ℝ≥0 := Real.toNNReal (q₁ : ℝ)
    let r₁' : ℝ≥0 := Real.toNNReal (q₁' : ℝ)
    let r₁'' : ℝ≥0 := Real.toNNReal (q₁'' : ℝ)
    let r₂ : ℝ≥0 := Real.toNNReal (q₂ : ℝ)
    have htr₁ : t < r₁ := ENNReal.coe_lt_coe.1 htq₁
    have hr₁'r₁'' : r₁' < r₁'' := ENNReal.coe_lt_coe.1 hq₁'q₁''
    obtain ⟨K₁, hK₁⟩ := truncation_of_cocompact_pos_speed_lb hco hlb htr₁
    obtain ⟨K₂, hK₂⟩ := truncation_of_cocompact_pos_speed_lb hco hlb hr₁'r₁''
    let W : Set (Compacts X) :=
      {D : Compacts X | (r₂ : ℝ≥0∞) < ldGammaQuotientToRegularSetMap w D}
    have hW_open : IsOpen W :=
      (ldGammaQuotientToRegularSetMap w).lowerSemicontinuous.isOpen_preimage _
    have hW_anti : ∀ ⦃K₁ K₂ : Compacts X⦄, K₁ ≤ K₂ → K₂ ∈ W → K₁ ∈ W :=
      fun _ _ hle hK₂ ↦ hK₂.trans_le ((ldGammaQuotientToRegularSetMap w).antitone hle)
    have hW_sub : 𝒜 ⊆ W := fun C hC ↦ hq₂w.trans_le (iInf₂_le C hC)
    have hcover : ∀ C ∈ 𝒜, ∃ (O H G : Set X), IsOpen O ∧ IsOpen H ∧ IsOpen G ∧
        (C : Set X) ⊆ O ∧
        ((K₁ : Set X) ∩ closure O) ⊆ H ∧
        closure H ⊆ G ∧
        ∀ D : Compacts X, (D : Set X) ⊆ G → D ∈ W := by
      intro C hC
      obtain ⟨G, hGopen, hCG, hGW⟩ :=
        exists_vietorisUpper_subset_of_isOpen_antitone hW_open hW_anti (hW_sub hC)
      obtain ⟨O, hOopen, hCO, hOcl⟩ :=
        C.isCompact.exists_isOpen_closure_subset (hGopen.mem_nhdsSet.2 hCG)
      have hFcomp : IsCompact ((K₁ : Set X) ∩ closure O) :=
        K₁.isCompact.inter_right isClosed_closure
      have hFG : (K₁ : Set X) ∩ closure O ⊆ G := inter_subset_right.trans hOcl
      obtain ⟨H, hHopen, hFH, hHcl⟩ :=
        hFcomp.exists_isOpen_closure_subset (hGopen.mem_nhdsSet.2 hFG)
      exact ⟨O, H, G, hOopen, hHopen, hGopen, hCO, hFH, hHcl, fun D hD ↦ hGW hD⟩
    choose Ocov Hcov Gcov hOopen hHopen hGopen hCO hFH hHcl hGW using hcover
    classical
    let Ucov : Compacts X → Set (Compacts X) := fun C ↦
      if hC : C ∈ 𝒜 then {D : Compacts X | (D : Set X) ⊆ Ocov C hC} else ∅
    obtain ⟨s𝒜, hs𝒜_sub, hs𝒜_fin, hs𝒜_cov⟩ := h𝒜.elim_finite_subcover_image (c := Ucov)
      (fun C hC ↦ by
        simp only [Ucov, dite_eq_left hC]
        exact Compacts.isOpen_subsets_of_isOpen (hOopen C hC))
      (fun C hC ↦ mem_biUnion hC (by
        simp only [Ucov, dite_eq_left hC, mem_ofPred_eq]
        exact hCO C hC))
    let F₂ : Compacts X → Compacts X := fun C ↦
      if hC : C ∈ 𝒜 then
        ⟨(K₂ : Set X) ∩ closure (Hcov C hC), K₂.isCompact.inter_right isClosed_closure⟩
      else ⊥
    let Gopen : Compacts X → Set (Compacts X) := fun C ↦
      if hC : C ∈ 𝒜 then {D : Compacts X | (D : Set X) ⊆ Hcov C hC} else ∅
    let N : Set E :=
      ⋂ C ∈ s𝒜, ldSubToLSCMap E ⁻¹'
        LSCMap.gammaSubbasisUpper ({F₂ C} : Set (Compacts X)) r₁''
    let Ccl : Set E :=
      ⋂ C ∈ s𝒜, (ldSubToLSCMap E ⁻¹' LSCMap.gammaSubbasisLower (Gopen C) r₁')ᶜ
    have hN_open : IsOpen N := hs𝒜_fin.isOpen_biInter fun C _ ↦
      (LSCMap.isOpen_gammaSubbasisUpper isCompact_singleton r₁'').preimage
        (isInducing_ldSubToLSCMap E).continuous
    have hwN : ⟨w, hwE⟩ ∈ N := by
      refine mem_iInter₂.2 fun C hC ↦ ?_
      have hC𝒜 : C ∈ 𝒜 := hs𝒜_sub hC
      simp only [mem_preimage, LSCMap.mem_gammaSubbasisUpper_iff, iInf_singleton,
        F₂, dite_eq_left hC𝒜]
      have hmemW : (⟨(K₂ : Set X) ∩ closure (Hcov C hC𝒜),
          K₂.isCompact.inter_right isClosed_closure⟩ : Compacts X) ∈ W :=
        hGW C hC𝒜 _ (inter_subset_right.trans (hHcl C hC𝒜))
      exact hq₁''q₂.trans hmemW
    have hCcl_closed : IsClosed Ccl := isClosed_biInter fun C hC ↦ by
      have hC𝒜 : C ∈ 𝒜 := hs𝒜_sub hC
      refine ((LSCMap.isOpen_gammaSubbasisLower ?_ r₁').preimage
        (isInducing_ldSubToLSCMap E).continuous).isClosed_compl
      simp only [Gopen, dite_eq_left hC𝒜]
      exact Compacts.isOpen_subsets_of_isOpen (hHopen C hC𝒜)
    have hNCcl : N ⊆ Ccl := by
      rintro ⟨h, hhE⟩ hh
      refine mem_iInter₂.2 fun C hC ↦ ?_
      have hC𝒜 : C ∈ 𝒜 := hs𝒜_sub hC
      have hhC := mem_iInter₂.1 hh C hC
      simp only [mem_preimage, LSCMap.mem_gammaSubbasisUpper_iff, iInf_singleton,
        F₂, dite_eq_left hC𝒜, ldSubToLSCMap_apply] at hhC
      simp only [mem_compl_iff, mem_preimage, LSCMap.mem_gammaSubbasisLower_iff, not_lt,
        Gopen, dite_eq_left hC𝒜]
      refine le_iInf₂ fun D hDH ↦ ?_
      have hle_F₂ : (⟨(D : Set X) ∩ (K₂ : Set X),
          D.isCompact.inter_right K₂.isCompact.isClosed⟩ : Compacts X) ≤
          ⟨(K₂ : Set X) ∩ closure (Hcov C hC𝒜),
            K₂.isCompact.inter_right isClosed_closure⟩ := fun x ⟨hxD, hxK⟩ ↦
        ⟨hxK, subset_closure (hDH hxD)⟩
      have hanti : ldGammaQuotientToSetMap h
            ⟨(K₂ : Set X) ∩ closure (Hcov C hC𝒜),
              K₂.isCompact.inter_right isClosed_closure⟩ ≤
          ldGammaQuotientToSetMap h ⟨(D : Set X) ∩ (K₂ : Set X),
            D.isCompact.inter_right K₂.isCompact.isClosed⟩ := by
        simpa only [ldGammaQuotientToRegularSetMap_apply] using
          (ldGammaQuotientToRegularSetMap h).antitone hle_F₂
      have hgt : (r₁'' : ℝ≥0∞) < ldGammaQuotientToSetMap h ⟨(D : Set X) ∩ (K₂ : Set X),
          D.isCompact.inter_right K₂.isCompact.isClosed⟩ :=
        hhC.trans_le hanti
      by_contra hlt
      push Not at hlt
      rw [ldSubToLSCMap_apply] at hlt
      exact hgt.not_gt (hK₂ h hhE D hlt.le)
    have hCcl_sub : Ccl ⊆ ldSubToLSCMap E ⁻¹' LSCMap.gammaSubbasisUpper 𝒜 t := by
      rintro ⟨h, hhE⟩ hh
      simp only [mem_preimage, LSCMap.mem_gammaSubbasisUpper_iff]
      rw [LSCMap.coe_lt_biInf_iff_of_isCompact h𝒜]
      intro C hC
      obtain ⟨C₀, hC₀s, hCC₀⟩ := mem_iUnion₂.1 (hs𝒜_cov hC)
      have hC₀𝒜 : C₀ ∈ 𝒜 := hs𝒜_sub hC₀s
      simp only [Ucov, dite_eq_left hC₀𝒜, mem_ofPred_eq] at hCC₀
      have hhC₀ := mem_iInter₂.1 hh C₀ hC₀s
      simp only [mem_compl_iff, mem_preimage, LSCMap.mem_gammaSubbasisLower_iff, not_lt,
        Gopen, dite_eq_left hC₀𝒜, ldSubToLSCMap_apply] at hhC₀
      let F₁ : Compacts X := ⟨(K₁ : Set X) ∩ closure (Ocov C₀ hC₀𝒜),
        K₁.isCompact.inter_right isClosed_closure⟩
      have hF₁_mem : F₁ ∈ {D : Compacts X | (D : Set X) ⊆ Hcov C₀ hC₀𝒜} := hFH C₀ hC₀𝒜
      have hr₁'_le : (r₁' : ℝ≥0∞) ≤ ldGammaQuotientToSetMap h F₁ :=
        hhC₀.trans (iInf₂_le F₁ hF₁_mem)
      have hle_F₁ : (⟨(C : Set X) ∩ (K₁ : Set X),
          C.isCompact.inter_right K₁.isCompact.isClosed⟩ : Compacts X) ≤ F₁ :=
        fun x ⟨hxC, hxK⟩ ↦ ⟨hxK, subset_closure (hCC₀ hxC)⟩
      have hanti : ldGammaQuotientToSetMap h F₁ ≤
          ldGammaQuotientToSetMap h ⟨(C : Set X) ∩ (K₁ : Set X),
            C.isCompact.inter_right K₁.isCompact.isClosed⟩ := by
        simpa only [ldGammaQuotientToRegularSetMap_apply] using
          (ldGammaQuotientToRegularSetMap h).antitone hle_F₁
      have hgt_r₁ : (r₁ : ℝ≥0∞) < ldGammaQuotientToSetMap h ⟨(C : Set X) ∩ (K₁ : Set X),
          C.isCompact.inter_right K₁.isCompact.isClosed⟩ :=
        hq₁q₁'.trans_le (hr₁'_le.trans hanti)
      by_contra hnot
      push Not at hnot
      rw [ldSubToLSCMap_apply] at hnot
      exact hgt_r₁.not_gt (hK₁ h hhE C hnot)
    have hdisj_sets : Disjoint Cclᶜ N := disjoint_compl_left.mono_right hNCcl
    exact Filter.disjoint_of_disjoint_of_mem hdisj_sets
      (hCcl_closed.isOpen_compl.mem_nhdsSet.2 (compl_subset_compl.2 hCcl_sub))
      (hN_open.mem_nhds hwN)
  · simp only [mem_preimage, LSCMap.mem_gammaSubbasisLower_iff] at hw
    obtain ⟨C₀, hC₀⟩ := iInf_lt_iff.1 hw
    obtain ⟨hC₀U, hC₀w⟩ := iInf_lt_iff.1 hC₀
    obtain ⟨q₁, hC₀q₁, hq₁t⟩ := exists_rat_btwn_ennreal hC₀w
    obtain ⟨q₂, hq₁q₂, hq₂t⟩ := exists_rat_btwn_ennreal hq₁t
    let r₁ : ℝ≥0 := Real.toNNReal (q₁ : ℝ)
    let r₂ : ℝ≥0 := Real.toNNReal (q₂ : ℝ)
    have hr₁r₂ : r₁ < r₂ := ENNReal.coe_lt_coe.1 hq₁q₂
    obtain ⟨V, hVopen, hC₀Vsub, hVclU⟩ :=
      isCompact_singleton.exists_isOpen_closure_subset
        (hU.mem_nhdsSet.2 (singleton_subset_iff.2 hC₀U))
    have hC₀V : C₀ ∈ V := hC₀Vsub rfl
    obtain ⟨W₀, hW₀open, hC₀W₀, hW₀V⟩ :=
      Compacts.exists_isOpen_sandwich_of_mem_nhds (hVopen.mem_nhds hC₀V)
    obtain ⟨K₁, hK₁⟩ := truncation_of_cocompact_pos_speed_lb hco hlb hr₁r₂
    let K' : Compacts X := C₀ ⊔ K₁
    let ℬ : Set (Compacts X) :=
      closure V ∩ {D : Compacts X | (D : Set X) ⊆ (K' : Set X)}
    have hℬ_comp : IsCompact ℬ :=
      (Compacts.isCompact_subsets_of_isCompact K'.isCompact).inter_left isClosed_closure
    have hℬ_sub : ℬ ⊆ U := inter_subset_left.trans hVclU
    let N : Set E :=
      ldSubToLSCMap E ⁻¹'
        LSCMap.gammaSubbasisLower {D : Compacts X | (D : Set X) ⊆ W₀} r₁
    let Ccl : Set E := (ldSubToLSCMap E ⁻¹' LSCMap.gammaSubbasisUpper ℬ r₂)ᶜ
    have hN_open : IsOpen N :=
      (LSCMap.isOpen_gammaSubbasisLower (Compacts.isOpen_subsets_of_isOpen hW₀open) r₁).preimage
        (isInducing_ldSubToLSCMap E).continuous
    have hwN : ⟨w, hwE⟩ ∈ N := by
      simp only [N, mem_preimage, LSCMap.mem_gammaSubbasisLower_iff]
      exact (iInf₂_le (f := fun (D : Compacts X) (_ : (D : Set X) ⊆ W₀) ↦
        ldSubToLSCMap E ⟨w, hwE⟩ D) C₀ hC₀W₀).trans_lt hC₀q₁
    have hCcl_closed : IsClosed Ccl :=
      ((LSCMap.isOpen_gammaSubbasisUpper hℬ_comp r₂).preimage
        (isInducing_ldSubToLSCMap E).continuous).isClosed_compl
    have hNCcl : N ⊆ Ccl := by
      rintro ⟨h, hhE⟩ hh
      simp only [N, mem_preimage, LSCMap.mem_gammaSubbasisLower_iff] at hh
      obtain ⟨D, hD⟩ := iInf_lt_iff.1 hh
      obtain ⟨hDW₀, hDh⟩ := iInf_lt_iff.1 hD
      rw [ldSubToLSCMap_apply] at hDh
      let D₁ : Compacts X := ⟨(D : Set X) ∩ (K₁ : Set X),
        D.isCompact.inter_right K₁.isCompact.isClosed⟩
      let D' : Compacts X := D₁ ⊔ C₀
      have hD'V : D' ∈ V :=
        hW₀V D' le_sup_right (union_subset (inter_subset_left.trans hDW₀) hC₀W₀)
      have hD'K' : (D' : Set X) ⊆ (K' : Set X) :=
        union_subset (inter_subset_right.trans subset_union_right) subset_union_left
      have hD'ℬ : D' ∈ ℬ := ⟨subset_closure hD'V, hD'K'⟩
      have hlt_r₂ : ldSubToLSCMap E ⟨h, hhE⟩ D' < (r₂ : ℝ≥0∞) := by
        rw [ldSubToLSCMap_apply]
        have h1 : ldGammaQuotientToSetMap h D' ≤ ldGammaQuotientToSetMap h D₁ := by
          simpa only [ldGammaQuotientToRegularSetMap_apply] using
            (ldGammaQuotientToRegularSetMap h).antitone (le_sup_left : D₁ ≤ D')
        exact h1.trans_lt (hK₁ h hhE D hDh.le)
      simp only [Ccl, mem_compl_iff, mem_preimage, LSCMap.mem_gammaSubbasisUpper_iff, not_lt]
      exact (iInf₂_le D' hD'ℬ).trans hlt_r₂.le
    have hCcl_sub : Ccl ⊆ ldSubToLSCMap E ⁻¹' LSCMap.gammaSubbasisLower U t := by
      rintro ⟨h, hhE⟩ hh
      simp only [Ccl, mem_compl_iff, mem_preimage, LSCMap.mem_gammaSubbasisUpper_iff, not_lt] at hh
      simp only [mem_preimage, LSCMap.mem_gammaSubbasisLower_iff]
      exact (le_iInf₂ fun D hDℬ ↦ iInf₂_le D (hℬ_sub hDℬ)).trans hh |>.trans_lt hq₂t
    have hdisj_sets : Disjoint Cclᶜ N := disjoint_compl_left.mono_right hNCcl
    exact Filter.disjoint_of_disjoint_of_mem hdisj_sets
      (hCcl_closed.isOpen_compl.mem_nhdsSet.2 (compl_subset_compl.2 hCcl_sub))
      (hN_open.mem_nhds hwN)

/-- **Theorem C (Metrizability on second-countable metric Borel spaces)**: if `X` is a
second-countable metric Borel space and `E ⊆ LDGammaQuotient X` is cocompact-equicoercive with a
uniform positive speed lower bound (`HasUniformPosSpeedLB E`), then `E` is metrizable
(`TopologicalSpace.MetrizableSpace E`). -/
theorem metrizableSpace_of_isCocompactEquicoercive_of_pos_speed_lb
    {E : Set (LDGammaQuotient X)} (hco : IsCocompactEquicoerciveLDSet E)
    (hlb : HasUniformPosSpeedLB E) :
    TopologicalSpace.MetrizableSpace E := by
  have : SecondCountableTopology E :=
    secondCountableTopology_of_isCocompactEquicoercive_of_pos_speed_lb hco hlb
  have : RegularSpace E :=
    regularSpace_of_isCocompactEquicoercive_of_pos_speed_lb hco hlb
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable E

end TheoremC

section TheoremCPolish

/-- **Theorem C (Polish-space corollary)**: if `X` is any Polish space with its Borel
$\sigma$-algebra and `E ⊆ LDGammaQuotient X` is cocompact-equicoercive with a uniform positive
speed lower bound (`HasUniformPosSpeedLB E`), then `E` is metrizable. -/
theorem metrizableSpace_of_isCocompactEquicoercive_of_pos_speed_lb_polish
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {E : Set (LDGammaQuotient X)} (hco : IsCocompactEquicoerciveLDSet E)
    (hlb : HasUniformPosSpeedLB E) :
    TopologicalSpace.MetrizableSpace E := by
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable X
  exact metrizableSpace_of_isCocompactEquicoercive_of_pos_speed_lb hco hlb

end TheoremCPolish

/-! ### Part 3: Non-Vacuity and Separation Witnesses on `ℝ` -/

section Witnesses

/-- Positive and negative witnesses on `ℝ` for `HasUniformPosSpeedLB`. -/
theorem exists_hasUniformPosSpeedLB_witnesses_real :
    let δ₀ : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩
    let ν : ProbabilityMeasure ℝ :=
      ⟨(1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1, by
        constructor
        simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          measure_univ, mul_one]
        exact ENNReal.add_halves 1⟩
    HasUniformPosSpeedLB {ldGammaMeasure ⟨1, zero_lt_one⟩ δ₀,
      ldGammaRate (LSCMap.const (Y := ℝ) (0 : ℝ≥0∞))} ∧
    ¬ HasUniformPosSpeedLB (Set.range fun n : ℕ ↦
      ldGammaMeasure ⟨((n + 1 : ℕ) : ℝ)⁻¹, inv_pos.2 (by positivity)⟩ ν) := by
  intro δ₀ ν
  refine ⟨⟨1, zero_lt_one, ?_⟩, ?_⟩
  · rintro w (rfl | rfl)
    · exact Or.inr ⟨⟨1, zero_lt_one⟩, δ₀, le_rfl, rfl⟩
    · exact Or.inl ⟨LSCMap.const (Y := ℝ) 0, rfl⟩
  · rintro ⟨a₀, ha₀, hE⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt ha₀
    let an : {a : ℝ // 0 < a} := ⟨((n + 1 : ℕ) : ℝ)⁻¹, inv_pos.2 (by positivity)⟩
    have han_lt : (an : ℝ) < a₀ := by
      simpa [an, one_div] using hn
    have hν_not_dirac : ∀ x : ℝ, (ν : Measure ℝ) ≠ Measure.dirac x := by
      intro x hx
      have h0 : (ν : Measure ℝ) ({0} : Set ℝ) = (1 / 2 : ℝ≥0∞) := by
        simp [ν]
      have h0d := congrArg (fun μ : Measure ℝ ↦ μ ({0} : Set ℝ)) hx
      rw [h0, Measure.dirac_apply' _ (measurableSet_singleton 0)] at h0d
      by_cases hx0 : x = 0
      · subst hx0
        rw [Set.indicator_of_mem (mem_singleton 0), Pi.one_apply] at h0d
        exact (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top).ne h0d
      · have hnot : x ∉ ({0} : Set ℝ) := hx0
        rw [Set.indicator_of_notMem hnot] at h0d
        exact (ENNReal.div_pos one_ne_zero (by norm_num)).ne' h0d
    rcases hE (ldGammaMeasure an ν) ⟨n, rfl⟩ with ⟨I, heq⟩ | ⟨b, μ, hb_ge, heq⟩
    · obtain ⟨x, hx, -⟩ := (ldGammaMeasure_eq_ldGammaRate_iff an ν I).1 heq
      exact hν_not_dirac x hx
    · have hrel := (ldGammaMeasure_eq_iff an b ν μ inferInstance inferInstance).1 heq
      rcases hrel with hpair | ⟨x, hx, -⟩
      · have hab : (an : ℝ) = (b : ℝ) :=
          congrArg (fun p : {a : ℝ // 0 < a} × ProbabilityMeasure ℝ ↦ (p.1 : ℝ)) hpair
        linarith
      · exact hν_not_dirac x hx

end Witnesses

end TauCeti.Probability
