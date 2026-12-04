module

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Countable-Support Discrete Shannon Entropy and Conditional Entropy Calculus

Extended-nonnegative and real-valued discrete Shannon entropy, conditional entropy using
`ProbabilityTheory.cond`, chain rules, conditioning-reduces-entropy, data processing, independence
additivity, and finite-entropy second-moment criteria on arbitrary measurable spaces with
countable support.

## Main declarations

- `InformationTheory.HasCountableSupport`, `hasCountableSupport_def`,
  `hasCountableSupport_of_countable`, `hasCountableSupport_map`, `hasCountableSupport_prod`,
  `hasCountableSupport_restrict_norm`, `hasCountableSupport_map_prodMk`,
  `hasCountableSupport_cond`, `hasCountableSupport_map_cond`.
- `shannonEntropy_eq_tsum_subtype`, `shannonEntropy_map_of_injOn`,
  `shannonEntropyRV_comp_of_injOn`, `shannonEntropy_le_log_encard`,
  `shannonEntropy_ne_top_of_finite`, `toReal_shannonEntropy_le_log_ncard`.
- `condEntropyRV`, `condEntropyRV_def`, `condEntropyRV_eq_tsum_map`,
  `shannonEntropyRV_prod_eq_add_condEntropyRV`, `condEntropyRV_eq_zero_of_comp`,
  `condEntropyRV_le_shannonEntropyRV`, `condEntropyRV_comp_right_le`,
  `shannonEntropyRV_comp_le_of_countable`, `condEntropyRV_of_indepFun`,
  `shannonEntropyRV_prod_of_indepFun`, `shannonEntropyRV_add_ge_left_of_indepFun`.
- `shannonEntropyRV_ne_top_of_memLp_two_int`, `shannonEntropy_ne_top_of_memLp_two_int`,
  `shannonEntropyRV_ne_top_of_memLp_two_nat`.
- `shannonEntropy_geometricMeasure`, `shannonEntropy_geometricMeasure_ne_top`,
  `countable_entropy_geometric_witness`.
-/

@[expose] public section
noncomputable section

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### 1. Countable support and basic `ℝ≥0∞` Shannon entropy API -/

section CountableSupport
variable {α β Ω : Type*}

/-- A measure $\mu$ on a measurable space $\alpha$ has **countable support** if there exists a
countable set $S \subseteq \alpha$ whose complement has $\mu$-measure zero. -/
def HasCountableSupport [MeasurableSpace α] (μ : Measure α) : Prop :=
  ∃ S : Set α, S.Countable ∧ μ Sᶜ = 0

/-- Definitional unfolding of `HasCountableSupport`. -/
lemma hasCountableSupport_def [MeasurableSpace α] (μ : Measure α) :
    HasCountableSupport μ ↔ ∃ S : Set α, S.Countable ∧ μ Sᶜ = 0 := Iff.rfl

/-- Every measure on a countable measurable space has countable support. -/
theorem hasCountableSupport_of_countable [MeasurableSpace α] [Countable α] (μ : Measure α) :
    HasCountableSupport μ := ⟨Set.univ, Set.to_countable _, by simp⟩

/-- The zero measure has countable support. -/
@[simp] theorem hasCountableSupport_zero [MeasurableSpace α] :
    HasCountableSupport (0 : Measure α) :=
  ⟨∅, Set.countable_empty, by simp⟩

/-- Every Dirac measure has countable support on a measurable singleton space. -/
@[simp] theorem hasCountableSupport_dirac [MeasurableSpace α] [MeasurableSingletonClass α] (a : α) :
    HasCountableSupport (Measure.dirac a) :=
  ⟨{a}, Set.countable_singleton a, by simp⟩

/-- The sum of two measures with countable support has countable support. -/
theorem hasCountableSupport_add [MeasurableSpace α] {μ ν : Measure α}
    (hμ : HasCountableSupport μ) (hν : HasCountableSupport ν) :
    HasCountableSupport (μ + ν) := by
  obtain ⟨S, hS, hμS⟩ := hμ
  obtain ⟨T, hT, hνT⟩ := hν
  refine ⟨S ∪ T, hS.union hT, ?_⟩
  rw [add_apply, measure_mono_null (Set.compl_subset_compl.2 Set.subset_union_left) hμS,
    measure_mono_null (Set.compl_subset_compl.2 Set.subset_union_right) hνT, zero_add]

/-- Scaling a countable-support measure by a constant preserves countable support. -/
theorem hasCountableSupport_smul [MeasurableSpace α] (c : ℝ≥0∞) {μ : Measure α}
    (hμ : HasCountableSupport μ) : HasCountableSupport (c • μ) := by
  obtain ⟨S, hS, hμS⟩ := hμ
  exact ⟨S, hS, by simp [hμS]⟩

/-- Restricting a countable-support measure to any subset preserves countable support. -/
theorem hasCountableSupport_restrict [MeasurableSpace α] (T : Set α) {μ : Measure α}
    (hμ : HasCountableSupport μ) : HasCountableSupport (μ.restrict T) := by
  obtain ⟨S, hS, hμS⟩ := hμ
  exact ⟨S, hS, nonpos_iff_eq_zero.1 ((Measure.restrict_le_self Sᶜ).trans_eq hμS)⟩

/-- Normalizing a restricted countable-support measure `(μ T)⁻¹ • μ.restrict T` preserves
countable support. -/
theorem hasCountableSupport_restrict_norm [MeasurableSpace α] {μ : Measure α}
    (hμ : HasCountableSupport μ) (T : Set α) :
    HasCountableSupport ((μ T)⁻¹ • μ.restrict T) :=
  hasCountableSupport_smul (μ T)⁻¹ (hasCountableSupport_restrict T hμ)

/-- Restricting and normalizing any measure to a countable set yields a measure with countable
support on a measurable singleton space. -/
theorem hasCountableSupport_restrict_norm_of_countable [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) {T : Set α} (hT : T.Countable) :
    HasCountableSupport ((μ T)⁻¹ • μ.restrict T) := by
  refine ⟨T, hT, ?_⟩
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hT.measurableSet.compl,
    Set.compl_inter_self, measure_empty, mul_zero]

/-- Pushing forward a countable-support measure along a measurable map into a measurable
singleton space preserves countable support. -/
theorem hasCountableSupport_map [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] {μ : Measure α} (hμ : HasCountableSupport μ)
    {f : α → β} (hf : Measurable f) : HasCountableSupport (μ.map f) := by
  obtain ⟨S, hS, hμS⟩ := hμ
  refine ⟨f '' S, hS.image f, ?_⟩
  rw [Measure.map_apply hf (hS.image f).measurableSet.compl]
  exact measure_mono_null (t := Sᶜ)
    (fun x hx ↦ Classical.byContradiction fun hxs ↦ hx ⟨x, notMem_compl_iff.1 hxs, rfl⟩) hμS

/-- The product of two measures with countable support has countable support. -/
theorem hasCountableSupport_prod [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (hμ : HasCountableSupport μ) (hν : HasCountableSupport ν) :
    HasCountableSupport (μ.prod ν) := by
  by_cases hsf : SFinite ν
  · obtain ⟨S, hS, hμS⟩ := hμ
    obtain ⟨T, hT, hνT⟩ := hν
    refine ⟨S ×ˢ T, hS.prod hT, nonpos_iff_eq_zero.1 ?_⟩
    calc (μ.prod ν) (S ×ˢ T)ᶜ
      _ ≤ (μ.prod ν) (Sᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ Tᶜ) :=
          measure_mono fun ⟨x, y⟩ hxy ↦ by
            simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or] at hxy
            rcases hxy with hx | hy
            · exact Or.inl ⟨hx, Set.mem_univ y⟩
            · exact Or.inr ⟨Set.mem_univ x, hy⟩
      _ ≤ (μ.prod ν) (Sᶜ ×ˢ Set.univ) + (μ.prod ν) (Set.univ ×ˢ Tᶜ) := measure_union_le _ _
      _ = μ Sᶜ * ν Set.univ + μ Set.univ * ν Tᶜ := by rw [Measure.prod_prod, Measure.prod_prod]
      _ = 0 := by simp [hμS, hνT]
  · rw [Measure.prod_eq_zero_of_not_sfinite hsf]
    exact hasCountableSupport_zero

/-- The joint law `(U, V)_\# P` of two measurable random variables with countable-support
marginals has countable support. -/
theorem hasCountableSupport_map_prodMk [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] {P : Measure Ω}
    {U : Ω → α} {V : Ω → β} (hU : Measurable U) (hV : Measurable V)
    (hU_supp : HasCountableSupport (P.map U)) (hV_supp : HasCountableSupport (P.map V)) :
    HasCountableSupport (P.map fun ω ↦ (U ω, V ω)) := by
  obtain ⟨S, hS, hUS⟩ := hU_supp
  obtain ⟨T, hT, hVT⟩ := hV_supp
  refine ⟨S ×ˢ T, hS.prod hT, nonpos_iff_eq_zero.1 ?_⟩
  rw [Measure.map_apply (hU.prodMk hV) (hS.prod hT).measurableSet.compl]
  calc P ((fun ω ↦ (U ω, V ω)) ⁻¹' (S ×ˢ T)ᶜ)
    _ ≤ P (U ⁻¹' Sᶜ ∪ V ⁻¹' Tᶜ) :=
        measure_mono fun ω hω ↦ by
          simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_prod, not_and_or] at hω ⊢
          exact hω
    _ ≤ P (U ⁻¹' Sᶜ) + P (V ⁻¹' Tᶜ) := measure_union_le _ _
    _ = (P.map U) Sᶜ + (P.map V) Tᶜ := by
        rw [Measure.map_apply hU hS.measurableSet.compl,
          Measure.map_apply hV hT.measurableSet.compl]
    _ = 0 := by simp [hUS, hVT]

/-- For a measure concentrated on a countable set `S` in a measurable singleton space, the sum
of all singleton masses equals the total measure. -/
theorem tsum_singleton_eq_measure [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure α} {S : Set α} (hS : S.Countable) (hμS : μ Sᶜ = 0) :
    ∑' x : α, μ {x} = μ Set.univ := by
  have hsub : ∑' x : α, μ {x} = ∑' x : S, μ {x.1} := by
    refine (tsum_subtype_eq_of_support_subset (f := fun x : α ↦ μ {x}) fun x hx ↦ ?_).symm
    rw [Function.mem_support] at hx
    by_contra hnx
    exact hx (measure_mono_null (Set.singleton_subset_iff.2 hnx) hμS)
  have hunion : (⋃ x : S, ({x.1} : Set α)) = S := by ext x; simp
  have hdisj : Pairwise (Function.onFun Disjoint fun x : S ↦ ({x.1} : Set α)) := fun x y hxy ↦
    Set.disjoint_singleton.2 (Subtype.coe_ne_coe.2 hxy)
  have _ : Countable S := hS.to_subtype
  rw [hsub, ← measure_iUnion hdisj fun x ↦ measurableSet_singleton x.1, hunion,
    ← measure_add_measure_compl hS.measurableSet, hμS, add_zero]

/-- For a probability measure with countable support in a measurable singleton space, the
singleton masses sum to `1`. -/
theorem tsum_singleton_eq_one [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] (hμ : HasCountableSupport μ) :
    ∑' x : α, μ {x} = 1 := by
  obtain ⟨S, hS, hμS⟩ := hμ
  rw [tsum_singleton_eq_measure hS hμS, measure_univ]

/-- For a probability measure with countable support in a measurable singleton space, the real
singleton masses are summable. -/
theorem summable_real_singleton [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] (hμ : HasCountableSupport μ) :
    Summable fun x : α ↦ μ.real {x} := by
  have hsum : ∑' x : α, μ {x} ≠ ⊤ := by
    rw [tsum_singleton_eq_one μ hμ]
    exact ENNReal.one_ne_top
  exact ENNReal.summable_toReal hsum

/-- For a probability measure with countable support in a measurable singleton space, the real
singleton masses sum to `1`. -/
theorem tsum_real_singleton_eq_one [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] (hμ : HasCountableSupport μ) :
    ∑' x : α, μ.real {x} = 1 := by
  have h1 := tsum_singleton_eq_one μ hμ
  have hto := congrArg ENNReal.toReal h1
  rw [ENNReal.tsum_toReal_eq fun x ↦ measure_ne_top μ {x}, ENNReal.toReal_one] at hto
  exact hto

/-- If two measures assign the same mass to every singleton, they have the same discrete Shannon
entropy. -/
theorem shannonEntropy_congr_singleton [MeasurableSpace α] {μ ν : Measure α}
    (h : ∀ x : α, μ {x} = ν {x}) : shannonEntropy μ = shannonEntropy ν := by
  rw [shannonEntropy_def, shannonEntropy_def]
  exact tsum_congr fun x ↦ by simp [Measure.real, h x]

/-- When `μ Sᶜ = 0`, discrete Shannon entropy restricts to a subtype sum over `S`. -/
theorem shannonEntropy_eq_tsum_subtype [MeasurableSpace α] (μ : Measure α) {S : Set α}
    (hμS : μ Sᶜ = 0) :
    shannonEntropy μ = ∑' x : S, ENNReal.ofReal (Real.negMulLog (μ.real {x.1})) := by
  rw [shannonEntropy_def]
  refine (tsum_subtype_eq_of_support_subset
    (f := fun x ↦ ENNReal.ofReal (Real.negMulLog (μ.real {x}))) fun x hx ↦ ?_).symm
  rw [Function.mem_support] at hx
  by_contra hnx
  have h0 : μ {x} = 0 := measure_mono_null (Set.singleton_subset_iff.2 hnx) hμS
  exact hx (by simp [Measure.real, h0])

/-- Pushforward invariance of discrete Shannon entropy along a measurable map injective on a
full-measure set `S`. -/
theorem shannonEntropy_map_of_injOn [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (μ : Measure α) {S : Set α} (hμS : μ Sᶜ = 0)
    {f : α → β} (hf : Measurable f) (hinj : Set.InjOn f S) :
    shannonEntropy (μ.map f) = shannonEntropy μ := by
  have hsub : shannonEntropy (μ.map f) =
      ∑' y : f '' S, ENNReal.ofReal (Real.negMulLog ((μ.map f).real {y.1})) := by
    rw [shannonEntropy_def]
    refine (tsum_subtype_eq_of_support_subset
      (f := fun y ↦ ENNReal.ofReal (Real.negMulLog ((μ.map f).real {y}))) fun y hy ↦ ?_).symm
    rw [Function.mem_support] at hy
    by_contra hny
    have h0 : (μ.map f) {y} = 0 := by
      rw [Measure.map_apply hf (measurableSet_singleton y)]
      exact measure_mono_null (t := Sᶜ)
        (fun x hx ↦ Classical.byContradiction fun hxs ↦ hny ⟨x, notMem_compl_iff.1 hxs, hx⟩) hμS
    exact hy (by simp [Measure.real, h0])
  have hsing : ∀ x : S, (μ.map f) {f x.1} = μ {x.1} := fun x ↦ by
    rw [Measure.map_apply hf (measurableSet_singleton (f x.1))]
    refine le_antisymm ?_ (measure_mono (Set.singleton_subset_iff.2 rfl))
    calc μ (f ⁻¹' {f x.1})
      _ ≤ μ ({x.1} ∪ Sᶜ) :=
          measure_mono fun z hz ↦ by
            by_cases hzS : z ∈ S
            · exact Or.inl (hinj hzS x.2 hz)
            · exact Or.inr hzS
      _ ≤ μ {x.1} + μ Sᶜ := measure_union_le _ _
      _ = μ {x.1} := by rw [hμS, add_zero]
  let e : S ≃ f '' S := hinj.bijOn_image.equiv f
  have he_val : ∀ x : S, (e x).1 = f x.1 := fun _ ↦ rfl
  rw [hsub, ← e.tsum_eq fun y ↦ ENNReal.ofReal (Real.negMulLog ((μ.map f).real {y.1})),
    shannonEntropy_eq_tsum_subtype μ hμS]
  refine tsum_congr fun x ↦ ?_
  rw [he_val, Measure.real, Measure.real, hsing x]

/-- Random-variable invariance of discrete Shannon entropy under post-composition by a measurable
map injective on a full-measure set of `P.map U`. -/
theorem shannonEntropyRV_comp_of_injOn [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (P : Measure Ω) {U : Ω → α} (hU : AEMeasurable U P)
    {S : Set α} (hUS : (P.map U) Sᶜ = 0) {f : α → β} (hf : Measurable f)
    (hinj : Set.InjOn f S) :
    shannonEntropyRV (f ∘ U) P = shannonEntropyRV U P := by
  rw [shannonEntropyRV_def, shannonEntropyRV_def,
    ← AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hU]
  exact shannonEntropy_map_of_injOn (P.map U) hUS hf hinj

/-- **Countable-support Hartley upper bound**: for a probability measure concentrated on a
countable set `S` in a measurable singleton space, $H(\mu) \le \log |S|$. -/
theorem shannonEntropy_le_log_encard [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] {S : Set α} (hS : S.Countable) (hμS : μ Sᶜ = 0) :
    shannonEntropy μ ≤ (ENNReal.log S.encard.toENNReal).toENNReal := by
  have hsum : ∑' x : S, μ {x.1} = 1 := by
    have hunion : (⋃ x : S, ({x.1} : Set α)) = S := by ext x; simp
    have hdisj : Pairwise (Function.onFun Disjoint fun x : S ↦ ({x.1} : Set α)) := fun x y hxy ↦
      Set.disjoint_singleton.2 (Subtype.coe_ne_coe.2 hxy)
    have _ : Countable S := hS.to_subtype
    rw [← measure_iUnion hdisj fun x ↦ measurableSet_singleton x.1, hunion]
    calc μ S
      _ = μ S + μ Sᶜ := by rw [hμS, add_zero]
      _ = μ Set.univ := measure_add_measure_compl hS.measurableSet
      _ = 1 := measure_univ
  let p : PMF S := ⟨fun x : S ↦ μ {x.1}, CompleteLattice.summable.hasSum_iff.2 hsum⟩
  have hp_ent : shannonEntropy μ = pmfShannonEntropy p := by
    rw [shannonEntropy_eq_tsum_subtype μ hμS, pmfShannonEntropy_def]
    refine tsum_congr fun x ↦ ?_
    rw [Measure.real, Real.negMulLog]
    rfl
  have henc : p.support.encard ≤ S.encard := by
    calc p.support.encard
      _ ≤ (Set.univ : Set S).encard := Set.encard_le_encard (Set.subset_univ _)
      _ = S.encard := by simp
  have hle : pmfShannonEntropy p ≤ pmfHartleyEntropy p := by
    simpa [pmfRenyiEntropy_one, pmfRenyiEntropy_zero] using
      pmfRenyiEntropy_anti p (by positivity : (0 : ℝ≥0∞) ≤ 1)
  rw [hp_ent]
  refine hle.trans ?_
  rw [pmfHartleyEntropy_def]
  exact EReal.toENNReal_le_toENNReal (ENNReal.log_monotone (ENat.toENNReal_le.2 henc))

/-- Extended-real formulation of the countable-support Hartley upper bound. -/
theorem shannonEntropy_coe_ereal_le_log_encard [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] {S : Set α} (hS : S.Countable) (hμS : μ Sᶜ = 0) :
    (shannonEntropy μ : EReal) ≤ ENNReal.log S.encard.toENNReal := by
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    simp at hμS
  have h1 : (1 : ℝ≥0∞) ≤ S.encard.toENNReal := by
    exact_mod_cast Set.one_le_encard_iff_nonempty.2 hS_ne
  have hlog_nn : 0 ≤ ENNReal.log S.encard.toENNReal := ENNReal.zero_le_log_iff.2 h1
  calc (shannonEntropy μ : EReal)
    _ ≤ ((ENNReal.log S.encard.toENNReal).toENNReal : EReal) :=
        EReal.coe_ennreal_le_coe_ennreal_iff.2 (shannonEntropy_le_log_encard μ hS hμS)
    _ = ENNReal.log S.encard.toENNReal := EReal.coe_toENNReal hlog_nn

/-- Any measure concentrated on a finite set `S` has finite discrete Shannon entropy. -/
theorem shannonEntropy_ne_top_of_finite [MeasurableSpace α] (μ : Measure α) {S : Set α}
    (hS : S.Finite) (hμS : μ Sᶜ = 0) : shannonEntropy μ ≠ ⊤ := by
  let _ : Fintype S := hS.fintype
  rw [shannonEntropy_eq_tsum_subtype μ hμS, tsum_fintype]
  exact (ENNReal.sum_lt_top.2 fun _ _ ↦ ENNReal.ofReal_lt_top).ne

/-- For a probability measure concentrated on a finite set `S` in a measurable singleton space,
the real-valued Shannon entropy satisfies $H(\mu) \le \log |S|$. -/
theorem toReal_shannonEntropy_le_log_ncard [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] {S : Set α} (hS : S.Finite) (hμS : μ Sᶜ = 0) :
    (shannonEntropy μ).toReal ≤ Real.log S.ncard := by
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    simp at hμS
  have hncard_pos : 0 < S.ncard := (Set.ncard_pos hS).2 hS_ne
  have hlog_pos : 0 < (S.ncard : ℝ) := Nat.cast_pos.2 hncard_pos
  have hle := shannonEntropy_le_log_encard μ hS.countable hμS
  rw [← hS.cast_ncard_eq, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
    ENNReal.log_ofReal_of_pos hlog_pos, EReal.real_coe_toENNReal] at hle
  exact (ENNReal.le_ofReal_iff_toReal_le (shannonEntropy_ne_top_of_finite μ hS hμS)
    (Real.log_nonneg (Nat.one_le_cast.2 hncard_pos))).1 hle

/-- Random-variable Hartley upper bound for a variable taking values a.s. in a countable set `S`. -/
theorem shannonEntropyRV_le_log_encard [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure Ω) [IsProbabilityMeasure P] (U : Ω → α)
    {S : Set α} (hS : S.Countable) (hUS : (P.map U) Sᶜ = 0) :
    shannonEntropyRV U P ≤ (ENNReal.log S.encard.toENNReal).toENNReal :=
  shannonEntropy_le_log_encard (P.map U) hS hUS

/-- Any random variable taking values a.s. in a finite set `S` has finite Shannon entropy. -/
theorem shannonEntropyRV_ne_top_of_finite [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) (U : Ω → α) {S : Set α} (hS : S.Finite) (hUS : (P.map U) Sᶜ = 0) :
    shannonEntropyRV U P ≠ ⊤ :=
  shannonEntropy_ne_top_of_finite (P.map U) hS hUS

/-- Real-valued finite-support entropy bound for random variables. -/
theorem toReal_shannonEntropyRV_le_log_ncard [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure Ω) [IsProbabilityMeasure P] (U : Ω → α)
    {S : Set α} (hS : S.Finite) (hUS : (P.map U) Sᶜ = 0) :
    (shannonEntropyRV U P).toReal ≤ Real.log S.ncard :=
  toReal_shannonEntropy_le_log_ncard (P.map U) hS hUS

end CountableSupport

/-! ### 2. Conditional measures, conditional entropy, and countable-support chain rules -/

section ConditionalCalculus

variable {Ω α β γ : Type*}

/-- Conditioning a countable-support measure on any event preserves countable support. -/
theorem hasCountableSupport_cond [MeasurableSpace α] {μ : Measure α}
    (hμ : HasCountableSupport μ) (S : Set α) :
    HasCountableSupport (ProbabilityTheory.cond μ S) :=
  hasCountableSupport_restrict_norm hμ S

/-- If `P.map U` has countable support, then `(ProbabilityTheory.cond P E).map U` also has
countable support for every conditioning set `E`. -/
theorem hasCountableSupport_map_cond [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] {P : Measure Ω} {U : Ω → α}
    (hU_supp : HasCountableSupport (P.map U)) (hU : Measurable U) (E : Set Ω) :
    HasCountableSupport ((ProbabilityTheory.cond P E).map U) := by
  obtain ⟨S, hS, hUS⟩ := hU_supp
  refine ⟨S, hS, ?_⟩
  rw [Measure.map_apply hU hS.measurableSet.compl, ProbabilityTheory.cond, smul_apply, smul_eq_mul]
  have hUS' : P (U ⁻¹' Sᶜ) = 0 := by rwa [← Measure.map_apply hU hS.measurableSet.compl]
  rw [nonpos_iff_eq_zero.1 ((Measure.restrict_le_self (U ⁻¹' Sᶜ)).trans_eq hUS'), mul_zero]

/-- Conditional discrete Shannon entropy $H_P(U \mid V) =
\sum_{y \in \beta} P(V = y)\, H\bigl(U_\# P(\cdot \mid V = y)\bigr) \in [0, \infty]$ of a
random variable $U : \Omega \to \alpha$ given $V : \Omega \to \beta$ under $P$. -/
def condEntropyRV [MeasurableSpace Ω] [MeasurableSpace α]
    (U : Ω → α) (V : Ω → β) (P : Measure Ω) : ℝ≥0∞ :=
  ∑' y : β, P (V ⁻¹' {y}) * shannonEntropy ((ProbabilityTheory.cond P (V ⁻¹' {y})).map U)

/-- Definitional unfolding of `condEntropyRV`. -/
lemma condEntropyRV_def [MeasurableSpace Ω] [MeasurableSpace α]
    (U : Ω → α) (V : Ω → β) (P : Measure Ω) :
    condEntropyRV U V P =
      ∑' y : β, P (V ⁻¹' {y}) * shannonEntropy ((ProbabilityTheory.cond P (V ⁻¹' {y})).map U) :=
  rfl

/-- Equivalent joint-pushforward fiber representation of `condEntropyRV`. -/
theorem condEntropyRV_eq_tsum_map [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {U : Ω → α} {V : Ω → β} (hU : Measurable U) (hV : Measurable V) (P : Measure Ω) :
    condEntropyRV U V P =
      ∑' y : β, (P.map V) {y} *
        shannonEntropy (ProbabilityTheory.cond (P.map fun ω ↦ (U ω, V ω)) (Prod.snd ⁻¹' {y})) := by
  rw [condEntropyRV_def]
  refine tsum_congr fun y ↦ ?_
  rw [Measure.map_apply hV (measurableSet_singleton y)]
  congr 1
  let ρ := P.map fun ω ↦ (U ω, V ω)
  have hρ_snd : ρ (Prod.snd ⁻¹' {y}) = P (V ⁻¹' {y}) := by
    rw [Measure.map_apply (hU.prodMk hV) (measurable_snd (measurableSet_singleton y))]
    rfl
  rw [shannonEntropy_def, shannonEntropy_def, tsum_prod']
  refine (tsum_congr fun x ↦ ?_).symm
  rw [tsum_eq_single y]
  · have hsing : (ProbabilityTheory.cond ρ (Prod.snd ⁻¹' {y})) {(x, y)} =
        ((ProbabilityTheory.cond P (V ⁻¹' {y})).map U) {x} := by
      rw [ProbabilityTheory.cond_apply (measurable_snd (measurableSet_singleton y)) ρ, hρ_snd,
        Measure.map_apply hU (measurableSet_singleton x),
        ProbabilityTheory.cond_apply (hV (measurableSet_singleton y)) P]
      congr 1
      have hinter : Prod.snd ⁻¹' ({y} : Set β) ∩ {(x, y)} = {(x, y)} := by ext ⟨a, b⟩; simp
      rw [hinter, Measure.map_apply (hU.prodMk hV) (measurableSet_singleton (x, y))]
      congr 1
      ext ω
      simp [and_comm]
    rw [Measure.real, Measure.real, hsing]
  · intro y' hy'
    have h0 : (ProbabilityTheory.cond ρ (Prod.snd ⁻¹' {y})) {(x, y')} = 0 := by
      rw [ProbabilityTheory.cond_apply (measurable_snd (measurableSet_singleton y)) ρ]
      have hemp : Prod.snd ⁻¹' ({y} : Set β) ∩ {(x, y')} = ∅ := by
        ext ⟨a, b⟩
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
          Set.mem_empty_iff_false, iff_false, not_and]
        rintro rfl rfl rfl
        exact hy' rfl
      rw [hemp, measure_empty, mul_zero]
    rw [Measure.real, h0]
    simp

/-- Conditional entropy under the zero measure vanishes. -/
@[simp] theorem condEntropyRV_zero [MeasurableSpace Ω] [MeasurableSpace α]
    (U : Ω → α) (V : Ω → β) : condEntropyRV U V (0 : Measure Ω) = 0 := by
  simp [condEntropyRV_def]

/-- Conditional entropy of a constant random variable given any `V` vanishes. -/
@[simp] theorem condEntropyRV_const_left [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] (c : α) (V : Ω → β) (P : Measure Ω) :
    condEntropyRV (fun _ : Ω ↦ c) V P = 0 := by
  rw [condEntropyRV_def]
  refine (tsum_congr fun y ↦ ?_).trans tsum_zero
  rcases eq_or_ne (P (V ⁻¹' {y})) 0 with hy0 | hy0
  · simp [hy0]
  · rcases eq_or_ne (P (V ⁻¹' {y})) ⊤ with hytop | hytop
    · simp [ProbabilityTheory.cond_eq_zero.2 (Or.inl hytop)]
    · have _ : IsProbabilityMeasure (ProbabilityTheory.cond P (V ⁻¹' {y})) :=
        ProbabilityTheory.cond_isProbabilityMeasure_of_finite hy0 hytop
      rw [Measure.map_const, measure_univ, one_smul, shannonEntropy_dirac, mul_zero]

/-- Conditioning a random variable on a constant leaves its entropy unchanged. -/
@[simp] theorem condEntropyRV_const_right [MeasurableSpace Ω] [MeasurableSpace α]
    (U : Ω → α) (c : β) (P : Measure Ω) [IsProbabilityMeasure P] :
    condEntropyRV U (fun _ : Ω ↦ c) P = shannonEntropyRV U P := by
  classical
  rw [condEntropyRV_def, tsum_eq_single c]
  · have hpre : (fun _ : Ω ↦ c) ⁻¹' ({c} : Set β) = Set.univ := by ext; simp
    rw [hpre, measure_univ, one_mul, ProbabilityTheory.cond_univ, shannonEntropyRV_def]
  · intro y hy
    have hpre : (fun _ : Ω ↦ c) ⁻¹' ({y} : Set β) = ∅ := by
      ext
      simp [Ne.symm hy]
    simp [hpre]

private lemma fiber_sum_singleton [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (P : Measure Ω) [IsProbabilityMeasure P] {U : Ω → α} {V : Ω → β}
    (hU : Measurable U) (hV : Measurable V)
    (hU_supp : HasCountableSupport (P.map U)) (y : β) :
    ∑' x : α, ENNReal.ofReal (Real.negMulLog ((P.map fun ω ↦ (U ω, V ω)).real {(x, y)})) =
      ENNReal.ofReal (Real.negMulLog ((P.map V).real {y})) +
        P (V ⁻¹' {y}) * shannonEntropy ((ProbabilityTheory.cond P (V ⁻¹' {y})).map U) := by
  let ρ := P.map fun ω ↦ (U ω, V ω)
  have hVy_le : P (V ⁻¹' {y}) ≤ 1 := prob_le_one
  have hVy_top : P (V ⁻¹' {y}) ≠ ⊤ := (hVy_le.trans_lt ENNReal.one_lt_top).ne
  rcases eq_or_ne (P (V ⁻¹' {y})) 0 with hy0 | hy0
  · have hV_sing0 : (P.map V) {y} = 0 := by
      rwa [Measure.map_apply hV (measurableSet_singleton y)]
    have hρ0 : ∀ x : α, ρ {(x, y)} = 0 := fun x ↦ by
      rw [Measure.map_apply (hU.prodMk hV) (measurableSet_singleton (x, y))]
      refine measure_mono_null (fun ω hω ↦ ?_) hy0
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at hω ⊢
      exact hω.2
    simp [ρ, hy0, hV_sing0, Measure.real, hρ0]
  · let Py := ProbabilityTheory.cond P (V ⁻¹' {y})
    have _ : IsProbabilityMeasure Py := ProbabilityTheory.cond_isProbabilityMeasure hy0
    have hPyU_supp : HasCountableSupport (Py.map U) :=
      hasCountableSupport_map_cond hU_supp hU (V ⁻¹' {y})
    have hV_sing : (P.map V) {y} = P (V ⁻¹' {y}) :=
      Measure.map_apply hV (measurableSet_singleton y)
    have hρ_sing : ∀ x : α, ρ {(x, y)} = (P.map V) {y} * (Py.map U) {x} := fun x ↦ by
      rw [hV_sing, Measure.map_apply hU (measurableSet_singleton x),
        ProbabilityTheory.cond_apply (hV (measurableSet_singleton y)) P,
        ENNReal.mul_inv_cancel_left hy0 hVy_top,
        Measure.map_apply (hU.prodMk hV) (measurableSet_singleton (x, y))]
      congr 1
      ext ω
      simp [and_comm]
    have hq_nn : 0 ≤ (P.map V).real {y} := measureReal_nonneg
    have hq_le : (P.map V).real {y} ≤ 1 := by
      rw [Measure.real, hV_sing]
      exact ENNReal.toReal_mono ENNReal.one_ne_top hVy_le
    have hnq_nn : 0 ≤ Real.negMulLog ((P.map V).real {y}) := Real.negMulLog_nonneg hq_nn hq_le
    have hterm : ∀ x : α,
        ENNReal.ofReal (Real.negMulLog (ρ.real {(x, y)})) =
          (Py.map U) {x} * ENNReal.ofReal (Real.negMulLog ((P.map V).real {y})) +
            P (V ⁻¹' {y}) * ENNReal.ofReal (Real.negMulLog ((Py.map U).real {x})) := fun x ↦ by
      have hr_nn : 0 ≤ (Py.map U).real {x} := measureReal_nonneg
      have hr_le : (Py.map U).real {x} ≤ 1 := by
        rw [Measure.real]
        exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
      have hnr_nn : 0 ≤ Real.negMulLog ((Py.map U).real {x}) := Real.negMulLog_nonneg hr_nn hr_le
      have hreal : ρ.real {(x, y)} = (P.map V).real {y} * (Py.map U).real {x} := by
        rw [Measure.real, hρ_sing x, ENNReal.toReal_mul, Measure.real, Measure.real]
      rw [hreal, Real.negMulLog_mul,
        ENNReal.ofReal_add (mul_nonneg hr_nn hnq_nn) (mul_nonneg hq_nn hnr_nn),
        ENNReal.ofReal_mul hr_nn, ENNReal.ofReal_mul hq_nn, Measure.real, Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top (Py.map U) {x}),
        ENNReal.ofReal_toReal (measure_ne_top (P.map V) {y}), hV_sing]
    change ∑' x : α, ENNReal.ofReal (Real.negMulLog (ρ.real {(x, y)})) = _
    simp_rw [hterm]
    rw [tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left,
      tsum_singleton_eq_one (Py.map U) hPyU_supp, one_mul, shannonEntropy_def]

/-- **Countable-support Shannon entropy chain rule**: for measurable random variables `U, V`
with countable-support laws under a probability measure `P`,
$H_P(U, V) = H_P(V) + H_P(U \mid V)$. -/
theorem shannonEntropyRV_prod_eq_add_condEntropyRV [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {V : Ω → β}
    (hU : Measurable U) (hV : Measurable V)
    (hU_supp : HasCountableSupport (P.map U)) (hV_supp : HasCountableSupport (P.map V)) :
    shannonEntropyRV (fun ω ↦ (U ω, V ω)) P = shannonEntropyRV V P + condEntropyRV U V P := by
  obtain ⟨T, _, hVT⟩ := hV_supp
  let ρ := P.map fun ω ↦ (U ω, V ω)
  have hout : ∀ y : β, y ∉ T →
      ∑' x : α, ENNReal.ofReal (Real.negMulLog (ρ.real {(x, y)})) = 0 := fun y hy ↦ by
    have hV0 : (P.map V) {y} = 0 := measure_mono_null (Set.singleton_subset_iff.2 hy) hVT
    have hVy0 : P (V ⁻¹' {y}) = 0 := by rwa [← Measure.map_apply hV (measurableSet_singleton y)]
    rw [fiber_sum_singleton P hU hV hU_supp y]
    simp [Measure.real, hV0, hVy0]
  have hρ_prod : shannonEntropyRV (fun ω ↦ (U ω, V ω)) P =
      ∑' y : T, ∑' x : α, ENNReal.ofReal (Real.negMulLog (ρ.real {(x, y.1)})) := by
    rw [shannonEntropyRV_def, shannonEntropy_def, tsum_prod', tsum_comm]
    refine (tsum_subtype_eq_of_support_subset
      (f := fun y : β ↦ ∑' x : α, ENNReal.ofReal (Real.negMulLog (ρ.real {(x, y)})))
      fun y hy ↦ ?_).symm
    rw [Function.mem_support] at hy
    by_contra hny
    exact hy (hout y hny)
  have hcond_sub : condEntropyRV U V P =
      ∑' y : T, P (V ⁻¹' {y.1}) *
        shannonEntropy ((ProbabilityTheory.cond P (V ⁻¹' {y.1})).map U) := by
    rw [condEntropyRV_def]
    refine (tsum_subtype_eq_of_support_subset
      (f := fun y : β ↦
        P (V ⁻¹' {y}) * shannonEntropy ((ProbabilityTheory.cond P (V ⁻¹' {y})).map U))
      fun y hy ↦ ?_).symm
    rw [Function.mem_support] at hy
    by_contra hny
    have hVy0 : P (V ⁻¹' {y}) = 0 := by
      rw [← Measure.map_apply hV (measurableSet_singleton y)]
      exact measure_mono_null (Set.singleton_subset_iff.2 hny) hVT
    exact hy (by simp [hVy0])
  rw [hρ_prod, shannonEntropyRV_def, shannonEntropy_eq_tsum_subtype (P.map V) hVT, hcond_sub,
    ← tsum_add]
  exact tsum_congr fun y ↦ fiber_sum_singleton P hU hV hU_supp y.1

/-- Swapped countable-support Shannon entropy chain rule: $H_P(U, V) = H_P(U) + H_P(V \mid U)$. -/
theorem shannonEntropyRV_prod_eq_left_add_condEntropyRV [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {V : Ω → β}
    (hU : Measurable U) (hV : Measurable V)
    (hU_supp : HasCountableSupport (P.map U)) (hV_supp : HasCountableSupport (P.map V)) :
    shannonEntropyRV (fun ω ↦ (U ω, V ω)) P = shannonEntropyRV U P + condEntropyRV V U P := by
  have hswap : shannonEntropyRV (fun ω ↦ (U ω, V ω)) P =
      shannonEntropyRV (fun ω ↦ (V ω, U ω)) P := by
    rw [shannonEntropyRV_def, shannonEntropyRV_def,
      show (P.map fun ω ↦ (V ω, U ω)) = (P.map fun ω ↦ (U ω, V ω)).map MeasurableEquiv.prodComm by
        rw [Measure.map_map MeasurableEquiv.prodComm.measurable (hU.prodMk hV)]
        rfl,
      shannonEntropy_map_equiv]
  rw [hswap, shannonEntropyRV_prod_eq_add_condEntropyRV hV hU hV_supp hU_supp]

/-- Conditional entropy of `f ∘ V` given `V` vanishes for measurable `f, V`. -/
@[simp] theorem condEntropyRV_comp_self [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass α] {f : β → α} (hf : Measurable f)
    {V : Ω → β} (hV : Measurable V) (P : Measure Ω) :
    condEntropyRV (f ∘ V) V P = 0 := by
  rw [condEntropyRV_def]
  refine (tsum_congr fun y ↦ ?_).trans tsum_zero
  rcases eq_or_ne (P (V ⁻¹' {y})) 0 with hy0 | hy0
  · simp [hy0]
  · rcases eq_or_ne (P (V ⁻¹' {y})) ⊤ with hytop | hytop
    · simp [ProbabilityTheory.cond_eq_zero.2 (Or.inl hytop)]
    · have hdirac : (ProbabilityTheory.cond P (V ⁻¹' {y})).map (f ∘ V) = Measure.dirac (f y) := by
        ext A hA
        rw [Measure.map_apply (hf.comp hV) hA, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
          Measure.dirac_apply' (f y) hA]
        by_cases hfy : f y ∈ A
        · have hinter : (f ∘ V) ⁻¹' A ∩ V ⁻¹' {y} = V ⁻¹' {y} := by
            ext ω
            simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply,
              Set.mem_singleton_iff, and_iff_right_iff_imp]
            intro hω
            rwa [hω]
          rw [Set.indicator_of_mem hfy, Pi.one_apply, Measure.restrict_apply ((hf.comp hV) hA),
            hinter, ENNReal.inv_mul_cancel hy0 hytop]
        · have hemp : (f ∘ V) ⁻¹' A ∩ V ⁻¹' {y} = ∅ := by
            ext ω
            simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply,
              Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
            intro hω hVy
            exact hfy (hVy ▸ hω)
          rw [Set.indicator_of_notMem hfy, Measure.restrict_apply ((hf.comp hV) hA), hemp,
            measure_empty, mul_zero]
      rw [hdirac, shannonEntropy_dirac, mul_zero]

/-- **Deterministic vanishing of conditional entropy**: if `U = f ∘ V` for measurable `f, V`,
then $H_P(U \mid V) = 0$. -/
theorem condEntropyRV_eq_zero_of_comp [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] {U : Ω → α} {V : Ω → β} {f : β → α}
    (hU : U = f ∘ V) (hf : Measurable f) (hV : Measurable V) (P : Measure Ω) :
    condEntropyRV U V P = 0 := by
  subst hU
  exact condEntropyRV_comp_self hf hV P

private lemma negMulLog_le_tangent {t t₀ : ℝ} (ht : 0 ≤ t) (ht₀ : 0 < t₀) :
    Real.negMulLog t ≤ t * (-Real.log t₀ - 1) + t₀ := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [ht₀.le]
  · have hlog := Real.log_le_sub_one_of_pos (div_pos ht₀ ht_pos)
    rw [Real.log_div ht₀.ne' ht_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog ht_pos.le
    have hdiv : t * (t₀ / t - 1) = t₀ - t := by field_simp [ht_pos.ne']
    rw [Real.negMulLog]
    linarith

/-- **Countable mixture concavity**: if $p(\{x\}) = \sum_i W_i q_i(\{x\})$ and $\sum_i W_i = 1$,
then $\sum_i W_i H(q_i) \le H(p)$. -/
theorem tsum_smul_shannonEntropy_le {ι : Type*} [MeasurableSpace α]
    (W : ι → ℝ≥0∞) (hW_sum : ∑' i : ι, W i = 1)
    (q : ι → Measure α) (hq_prob : ∀ i, W i ≠ 0 → IsProbabilityMeasure (q i))
    (p : Measure α) [IsProbabilityMeasure p]
    (hmix : ∀ x : α, p {x} = ∑' i : ι, W i * q i {x}) :
    ∑' i : ι, W i * shannonEntropy (q i) ≤ shannonEntropy p := by
  have hW_le : ∀ i : ι, W i ≤ 1 := fun i ↦ hW_sum ▸ le_tsum W i
  have hW_top : ∀ i : ι, W i ≠ ⊤ := fun i ↦ ((hW_le i).trans_lt ENNReal.one_lt_top).ne
  have hW_summable : Summable fun i : ι ↦ (W i).toReal :=
    ENNReal.summable_toReal (by rw [hW_sum]; exact ENNReal.one_ne_top)
  have hW_real_sum : ∑' i : ι, (W i).toReal = 1 := by
    have h := congrArg ENNReal.toReal hW_sum
    rwa [ENNReal.tsum_toReal_eq hW_top, ENNReal.toReal_one] at h
  have hpt : ∀ x : α,
      ∑' i : ι, W i * ENNReal.ofReal (Real.negMulLog ((q i).real {x})) ≤
        ENNReal.ofReal (Real.negMulLog (p.real {x})) := fun x ↦ by
    have hp_le : p {x} ≤ 1 := prob_le_one
    have hp_top : p {x} ≠ ⊤ := (hp_le.trans_lt ENNReal.one_lt_top).ne
    rcases eq_or_ne (p {x}) 0 with hpx0 | hpx0
    · have hzero : ∀ i : ι, W i * ENNReal.ofReal (Real.negMulLog ((q i).real {x})) = 0 :=
        fun i ↦ by
          have hmul0 : W i * q i {x} = 0 := by
            have hsum0 := (hmix x).symm.trans hpx0
            exact tsum_eq_zero_iff.1 hsum0 i
          rcases mul_eq_zero.1 hmul0 with hWi0 | hqi0
          · simp [hWi0]
          · simp [Measure.real, hqi0]
      simp [hzero]
    · have ht₀ : 0 < p.real {x} := ENNReal.toReal_pos hpx0 hp_top
      have hWq_top : ∀ i : ι, W i * q i {x} ≠ ⊤ := fun i ↦ by
        rcases eq_or_ne (W i) 0 with hWi0 | hWi0
        · simp [hWi0]
        · have _ := hq_prob i hWi0
          exact ENNReal.mul_ne_top (hW_top i) (measure_ne_top (q i) {x})
      have hWq_summable : Summable fun i : ι ↦ (W i).toReal * (q i).real {x} := by
        have hs := ENNReal.summable_toReal (by rw [← hmix x]; exact hp_top)
        refine hs.congr fun i ↦ ?_
        rw [ENNReal.toReal_mul, Measure.real]
      have hWq_sum : ∑' i : ι, (W i).toReal * (q i).real {x} = p.real {x} := by
        have h := congrArg ENNReal.toReal (hmix x)
        rw [ENNReal.tsum_toReal_eq hWq_top] at h
        refine (tsum_congr fun i ↦ ?_).trans h.symm
        rw [ENNReal.toReal_mul, Measure.real]
      have hdom_summable : Summable fun i : ι ↦
          (W i).toReal * (q i).real {x} * (-Real.log (p.real {x}) - 1) +
            (W i).toReal * p.real {x} :=
        (hWq_summable.mul_right (-Real.log (p.real {x}) - 1)).add (hW_summable.mul_right _)
      have hterm_nn : ∀ i : ι, 0 ≤ (W i).toReal * Real.negMulLog ((q i).real {x}) := fun i ↦ by
        rcases eq_or_ne (W i) 0 with hWi0 | hWi0
        · simp [hWi0]
        · have _ := hq_prob i hWi0
          exact mul_nonneg ENNReal.toReal_nonneg
            (Real.negMulLog_nonneg measureReal_nonneg
              (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one))
      have hterm_le : ∀ i : ι,
          (W i).toReal * Real.negMulLog ((q i).real {x}) ≤
            (W i).toReal * (q i).real {x} * (-Real.log (p.real {x}) - 1) +
              (W i).toReal * p.real {x} := fun i ↦ by
        rcases eq_or_ne (W i) 0 with hWi0 | hWi0
        · simp [hWi0]
        · calc (W i).toReal * Real.negMulLog ((q i).real {x})
            _ ≤ (W i).toReal * ((q i).real {x} * (-Real.log (p.real {x}) - 1) + p.real {x}) :=
                mul_le_mul_of_nonneg_left (negMulLog_le_tangent measureReal_nonneg ht₀)
                  ENNReal.toReal_nonneg
            _ = (W i).toReal * (q i).real {x} * (-Real.log (p.real {x}) - 1) +
                  (W i).toReal * p.real {x} := by ring
      have hsum_le : ∑' i : ι, (W i).toReal * Real.negMulLog ((q i).real {x}) ≤
          Real.negMulLog (p.real {x}) := by
        calc ∑' i : ι, (W i).toReal * Real.negMulLog ((q i).real {x})
          _ ≤ ∑' i : ι, ((W i).toReal * (q i).real {x} * (-Real.log (p.real {x}) - 1) +
                (W i).toReal * p.real {x}) :=
              Summable.tsum_le_tsum hterm_le
                (Summable.of_nonneg_of_le hterm_nn hterm_le hdom_summable) hdom_summable
          _ = (∑' i : ι, (W i).toReal * (q i).real {x}) * (-Real.log (p.real {x}) - 1) +
                (∑' i : ι, (W i).toReal) * p.real {x} := by
              rw [Summable.tsum_add (hWq_summable.mul_right _) (hW_summable.mul_right _),
                tsum_mul_right, tsum_mul_right]
          _ = p.real {x} * (-Real.log (p.real {x}) - 1) + 1 * p.real {x} := by
              rw [hWq_sum, hW_real_sum]
          _ = Real.negMulLog (p.real {x}) := by
              rw [Real.negMulLog]
              ring
      have hconv : ∑' i : ι, W i * ENNReal.ofReal (Real.negMulLog ((q i).real {x})) =
          ENNReal.ofReal (∑' i : ι, (W i).toReal * Real.negMulLog ((q i).real {x})) := by
        rw [ENNReal.ofReal_tsum_of_nonneg hterm_nn
          (Summable.of_nonneg_of_le hterm_nn hterm_le hdom_summable)]
        refine tsum_congr fun i ↦ ?_
        rcases eq_or_ne (W i) 0 with hWi0 | hWi0
        · simp [hWi0]
        · have _ := hq_prob i hWi0
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hW_top i)]
      rw [hconv]
      exact ENNReal.ofReal_le_ofReal hsum_le
  calc ∑' i : ι, W i * shannonEntropy (q i)
    _ = ∑' i : ι, ∑' x : α, W i * ENNReal.ofReal (Real.negMulLog ((q i).real {x})) := by
        simp_rw [shannonEntropy_def, ENNReal.tsum_mul_left]
    _ = ∑' x : α, ∑' i : ι, W i * ENNReal.ofReal (Real.negMulLog ((q i).real {x})) := tsum_comm
    _ ≤ ∑' x : α, ENNReal.ofReal (Real.negMulLog (p.real {x})) := tsum_le_tsum hpt
    _ = shannonEntropy p := (shannonEntropy_def p).symm

/-- **Conditioning reduces entropy**: for a measurable random variable $U$ and a countable-support
random variable $V$ under a probability measure $P$, $H_P(U \mid V) \le H_P(U)$. -/
theorem condEntropyRV_le_shannonEntropyRV [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {V : Ω → β}
    (hU : Measurable U) (hV : Measurable V) (hV_supp : HasCountableSupport (P.map V)) :
    condEntropyRV U V P ≤ shannonEntropyRV U P := by
  obtain ⟨T, hT, hVT⟩ := hV_supp
  have hW_sum : ∑' y : β, P (V ⁻¹' {y}) = 1 := by
    have h1 := tsum_singleton_eq_one (P.map V) ⟨T, hT, hVT⟩
    refine (tsum_congr fun y ↦ ?_).trans h1
    exact (Measure.map_apply hV (measurableSet_singleton y)).symm
  have hmix : ∀ x : α, (P.map U) {x} =
      ∑' y : β, P (V ⁻¹' {y}) * ((ProbabilityTheory.cond P (V ⁻¹' {y})).map U) {x} := fun x ↦ by
    have hterm : ∀ y : β,
        P (V ⁻¹' {y}) * ((ProbabilityTheory.cond P (V ⁻¹' {y})).map U) {x} =
          P (U ⁻¹' {x} ∩ V ⁻¹' {y}) := fun y ↦ by
      rcases eq_or_ne (P (V ⁻¹' {y})) 0 with hy0 | hy0
      · simp [hy0, measure_mono_null Set.inter_subset_right hy0]
      · have hytop : P (V ⁻¹' {y}) ≠ ⊤ := (prob_le_one.trans_lt ENNReal.one_lt_top).ne
        rw [Measure.map_apply hU (measurableSet_singleton x),
          ProbabilityTheory.cond_apply (hV (measurableSet_singleton y)) P,
          ENNReal.mul_inv_cancel_left hy0 hytop, Set.inter_comm]
    simp_rw [hterm]
    have hsub : ∑' y : β, P (U ⁻¹' {x} ∩ V ⁻¹' {y}) =
        ∑' y : T, P (U ⁻¹' {x} ∩ V ⁻¹' {y.1}) := by
      refine (tsum_subtype_eq_of_support_subset
        (f := fun y : β ↦ P (U ⁻¹' {x} ∩ V ⁻¹' {y})) fun y hy ↦ ?_).symm
      rw [Function.mem_support] at hy
      by_contra hny
      have hVy0 : P (V ⁻¹' {y}) = 0 := by
        rw [← Measure.map_apply hV (measurableSet_singleton y)]
        exact measure_mono_null (Set.singleton_subset_iff.2 hny) hVT
      exact hy (measure_mono_null Set.inter_subset_right hVy0)
    have hdisj : Pairwise (Function.onFun Disjoint fun y : T ↦ U ⁻¹' {x} ∩ V ⁻¹' {y.1}) :=
      fun y₁ y₂ hy ↦ ((Set.disjoint_singleton.2 (Subtype.coe_ne_coe.2 hy)).preimage V).mono
        Set.inter_subset_right Set.inter_subset_right
    have _ : Countable T := hT.to_subtype
    have hunion : (⋃ y : T, (U ⁻¹' {x} ∩ V ⁻¹' {y.1})) = U ⁻¹' {x} ∩ V ⁻¹' T := by ext ω; simp
    rw [hsub, ← measure_iUnion hdisj fun y ↦
      (hU (measurableSet_singleton x)).inter (hV (measurableSet_singleton y.1)),
      hunion, Measure.map_apply hU (measurableSet_singleton x)]
    refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
    calc P (U ⁻¹' {x})
      _ ≤ P ((U ⁻¹' {x} ∩ V ⁻¹' T) ∪ V ⁻¹' Tᶜ) :=
          measure_mono fun ω hω ↦ by
            by_cases hVω : V ω ∈ T
            · exact Or.inl ⟨hω, hVω⟩
            · exact Or.inr hVω
      _ ≤ P (U ⁻¹' {x} ∩ V ⁻¹' T) + P (V ⁻¹' Tᶜ) := measure_union_le _ _
      _ = P (U ⁻¹' {x} ∩ V ⁻¹' T) := by
          rw [← Measure.map_apply hV hT.measurableSet.compl, hVT, add_zero]
  rw [condEntropyRV_def, shannonEntropyRV_def]
  exact tsum_smul_shannonEntropy_le (fun y : β ↦ P (V ⁻¹' {y})) hW_sum
    (fun y : β ↦ (ProbabilityTheory.cond P (V ⁻¹' {y})).map U)
    (fun y hy ↦ by
      have _ := ProbabilityTheory.cond_isProbabilityMeasure (μ := P) hy
      infer_instance)
    (P.map U) hmix

/-- **Tower / grouping identity for conditional entropy**: conditioning on `V` decomposes over
fibers of any coarsening `f ∘ V`. -/
theorem condEntropyRV_tower [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {V : Ω → β} {f : β → γ}
    (hV : Measurable V) (hf : Measurable f) :
    condEntropyRV U V P =
      ∑' z : γ, P ((f ∘ V) ⁻¹' {z}) *
        condEntropyRV U V (ProbabilityTheory.cond P ((f ∘ V) ⁻¹' {z})) := by
  rw [condEntropyRV_def]
  simp_rw [condEntropyRV_def, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun y ↦ ?_
  rw [tsum_eq_single (f y)]
  · set A : Set Ω := (f ∘ V) ⁻¹' {f y}
    set B : Set Ω := V ⁻¹' {y}
    have hBA : B ⊆ A := fun ω hω ↦ by
      simp only [B, Set.mem_preimage, Set.mem_singleton_iff] at hω
      simp [A, hω]
    rcases eq_or_ne (P A) 0 with hA0 | hA0
    · simp [hA0, measure_mono_null hBA hA0]
    · have hAtop : P A ≠ ⊤ := (prob_le_one.trans_lt ENNReal.one_lt_top).ne
      have hAB : A ∩ B = B := Set.inter_eq_right.2 hBA
      have hmul : P A * (ProbabilityTheory.cond P A) B = P B := by
        rw [ProbabilityTheory.cond_apply ((hf.comp hV) (measurableSet_singleton (f y))) P, hAB,
          ENNReal.mul_inv_cancel_left hA0 hAtop]
      have hcond : ProbabilityTheory.cond (ProbabilityTheory.cond P A) B =
          ProbabilityTheory.cond P B := by
        rw [ProbabilityTheory.cond_cond_eq_cond_inter'
            ((hf.comp hV) (measurableSet_singleton (f y))) (hV (measurableSet_singleton y)) hAtop,
          hAB]
      rw [← mul_assoc, hmul, hcond]
  · intro z hz
    have hemp : (f ∘ V) ⁻¹' {z} ∩ V ⁻¹' {y} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hfz hVy
      exact hz (hVy ▸ hfz).symm
    rw [ProbabilityTheory.cond_apply ((hf.comp hV) (measurableSet_singleton z)) P, hemp,
      measure_empty, mul_zero, zero_mul, mul_zero]

/-- **Conditioning reduces entropy (coarsening inequality)**: for measurable $U$ and
countable-support $V$ under a probability measure $P$ and any measurable map $f : \beta \to \gamma$,
$H_P(U \mid V) \le H_P(U \mid f \circ V)$. -/
theorem condEntropyRV_comp_right_le [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    [MeasurableSingletonClass γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → α} {V : Ω → β} {f : β → γ} (hU : Measurable U) (hV : Measurable V)
    (hf : Measurable f) (hV_supp : HasCountableSupport (P.map V)) :
    condEntropyRV U V P ≤ condEntropyRV U (f ∘ V) P := by
  rw [condEntropyRV_tower hV hf, condEntropyRV_def]
  refine tsum_le_tsum fun z ↦ ?_
  rcases eq_or_ne (P ((f ∘ V) ⁻¹' {z})) 0 with hz0 | hz0
  · simp [hz0]
  · gcongr
    let Pz := ProbabilityTheory.cond P ((f ∘ V) ⁻¹' {z})
    have _ : IsProbabilityMeasure Pz := ProbabilityTheory.cond_isProbabilityMeasure hz0
    exact condEntropyRV_le_shannonEntropyRV hU hV (hasCountableSupport_map_cond hV_supp hV _)

/-- **Data-processing inequality (measure form)**: pushing forward a countable-support
probability measure along a measurable map cannot increase Shannon entropy. -/
theorem shannonEntropy_map_le_of_countable [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] (μ : Measure α)
    [IsProbabilityMeasure μ] (hμ : HasCountableSupport μ) {f : α → β} (hf : Measurable f) :
    shannonEntropy (μ.map f) ≤ shannonEntropy μ := by
  obtain ⟨S, _, hμS⟩ := hμ
  have hμ_id : HasCountableSupport (μ.map id) := by simpa using ⟨S, ‹_›, hμS⟩
  have hμ_f : HasCountableSupport (μ.map f) := hasCountableSupport_map ⟨S, ‹_›, hμS⟩ hf
  have hinj : shannonEntropyRV (fun x : α ↦ (id x, f x)) μ = shannonEntropy μ := by
    have heq := shannonEntropyRV_comp_of_injOn μ aemeasurable_id
      (S := Set.univ) (by simp) (measurable_id.prodMk hf)
      (fun x₁ _ x₂ _ h ↦ (Prod.mk.inj h).1)
    rw [shannonEntropyRV_def, shannonEntropyRV_def, Measure.map_id] at heq
    exact heq
  rw [← hinj, shannonEntropyRV_prod_eq_add_condEntropyRV measurable_id hf hμ_id hμ_f,
    shannonEntropyRV_def]
  exact le_self_add

/-- **Data-processing inequality (random-variable form)**: post-composing a countable-support
random variable with a measurable map cannot increase Shannon entropy. -/
theorem shannonEntropyRV_comp_le_of_countable [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {f : α → β}
    (hU : Measurable U) (hf : Measurable f) (hU_supp : HasCountableSupport (P.map U)) :
    shannonEntropyRV (f ∘ U) P ≤ shannonEntropyRV U P := by
  rw [shannonEntropyRV_def, shannonEntropyRV_def, ← Measure.map_map hf hU]
  exact shannonEntropy_map_le_of_countable (P.map U) hU_supp hf

/-- For independent random variables `U, V` where `V` has countable support, conditioning on `V`
leaves the entropy of `U` unchanged: $H_P(U \mid V) = H_P(U)$. -/
theorem condEntropyRV_of_indepFun [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {V : Ω → β}
    (hU : Measurable U) (hV : Measurable V)
    (hV_supp : HasCountableSupport (P.map V)) (hindep : U ⟂ᵢ[P] V) :
    condEntropyRV U V P = shannonEntropyRV U P := by
  have hV_sum : ∑' y : β, P (V ⁻¹' {y}) = 1 := by
    have h1 := tsum_singleton_eq_one (P.map V) hV_supp
    refine (tsum_congr fun y ↦ ?_).trans h1
    exact (Measure.map_apply hV (measurableSet_singleton y)).symm
  rw [condEntropyRV_def]
  have hterm : ∀ y : β,
      P (V ⁻¹' {y}) * shannonEntropy ((ProbabilityTheory.cond P (V ⁻¹' {y})).map U) =
        P (V ⁻¹' {y}) * shannonEntropyRV U P := fun y ↦ by
    rcases eq_or_ne (P (V ⁻¹' {y})) 0 with hy0 | hy0
    · simp [hy0]
    · have hytop : P (V ⁻¹' {y}) ≠ ⊤ := (prob_le_one.trans_lt ENNReal.one_lt_top).ne
      congr 1
      rw [shannonEntropyRV_def]
      refine shannonEntropy_congr_singleton fun x ↦ ?_
      rw [Measure.map_apply hU (measurableSet_singleton x),
        ProbabilityTheory.cond_apply (hV (measurableSet_singleton y)) P, Set.inter_comm,
        hindep.measure_inter_preimage_eq_mul {x} {y}
          (measurableSet_singleton x) (measurableSet_singleton y),
        mul_comm (P (U ⁻¹' {x})) (P (V ⁻¹' {y})),
        ENNReal.inv_mul_cancel_left hy0 hytop,
        Measure.map_apply hU (measurableSet_singleton x)]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, hV_sum, one_mul]

/-- **Independence additivity of Shannon entropy**: for independent countable-support random
variables $U, V$, $H_P(U, V) = H_P(U) + H_P(V)$. -/
theorem shannonEntropyRV_prod_of_indepFun [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {V : Ω → β}
    (hU : Measurable U) (hV : Measurable V)
    (hU_supp : HasCountableSupport (P.map U)) (hV_supp : HasCountableSupport (P.map V))
    (hindep : U ⟂ᵢ[P] V) :
    shannonEntropyRV (fun ω ↦ (U ω, V ω)) P = shannonEntropyRV U P + shannonEntropyRV V P := by
  rw [shannonEntropyRV_prod_eq_add_condEntropyRV hU hV hU_supp hV_supp,
    condEntropyRV_of_indepFun hU hV hV_supp hindep, add_comm]

/-- Product-measure additivity of discrete Shannon entropy on countable-support probability
measures. -/
theorem shannonEntropy_prod_of_countable [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasCountableSupport μ) (hν : HasCountableSupport ν) :
    shannonEntropy (μ.prod ν) = shannonEntropy μ + shannonEntropy ν := by
  have hindep : (Prod.fst : α × β → α) ⟂ᵢ[μ.prod ν] Prod.snd :=
    indepFun_iff_measure_inter_preimage_eq_mul.2 fun s t _ _ ↦ by
      rw [← Set.prod_eq, ← Set.prod_univ, ← Set.univ_prod, Measure.prod_prod, Measure.prod_prod,
        Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul]
  have h1 : (μ.prod ν).map (Prod.fst : α × β → α) = μ := by simp
  have h2 : (μ.prod ν).map (Prod.snd : α × β → β) = ν := by simp
  have hμ1 : HasCountableSupport ((μ.prod ν).map (Prod.fst : α × β → α)) := by rwa [h1]
  have hν1 : HasCountableSupport ((μ.prod ν).map (Prod.snd : α × β → β)) := by rwa [h2]
  have hid : (μ.prod ν).map (fun z : α × β ↦ (z.1, z.2)) = μ.prod ν := Measure.map_id
  have h := shannonEntropyRV_prod_of_indepFun measurable_fst measurable_snd hμ1 hν1 hindep
  simpa [shannonEntropyRV_def, hid, h1, h2] using h

/-- **Sum-of-independent lower bound**: for independent countable-support real random variables
$X, Y$, adding $Y$ cannot decrease discrete Shannon entropy: $H_P(X) \le H_P(X + Y)$. -/
theorem shannonEntropyRV_add_ge_left_of_indepFun [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hX_supp : HasCountableSupport (P.map X)) (hY_supp : HasCountableSupport (P.map Y))
    (hindep : X ⟂ᵢ[P] Y) :
    shannonEntropyRV X P ≤ shannonEntropyRV (fun ω ↦ X ω + Y ω) P := by
  obtain ⟨S, _, hXS⟩ := hX_supp
  have hXY : Measurable (fun ω ↦ X ω + Y ω) := hX.add hY
  have hY_sum : ∑' y : ℝ, P (Y ⁻¹' {y}) = 1 := by
    have h1 := tsum_singleton_eq_one (P.map Y) hY_supp
    refine (tsum_congr fun y ↦ ?_).trans h1
    exact (Measure.map_apply hY (measurableSet_singleton y)).symm
  have hcond_eq : condEntropyRV (fun ω ↦ X ω + Y ω) Y P = shannonEntropyRV X P := by
    rw [condEntropyRV_def]
    have hterm : ∀ y : ℝ,
        P (Y ⁻¹' {y}) *
            shannonEntropy ((ProbabilityTheory.cond P (Y ⁻¹' {y})).map fun ω ↦ X ω + Y ω) =
          P (Y ⁻¹' {y}) * shannonEntropyRV X P := fun y ↦ by
      rcases eq_or_ne (P (Y ⁻¹' {y})) 0 with hy0 | hy0
      · simp [hy0]
      · have hytop : P (Y ⁻¹' {y}) ≠ ⊤ := (prob_le_one.trans_lt ENNReal.one_lt_top).ne
        congr 1
        let μy : Measure ℝ := (ProbabilityTheory.cond P (Y ⁻¹' {y})).map fun ω ↦ X ω + Y ω
        have hsing : ∀ z : ℝ, μy {z} = (P.map X) {z - y} := fun z ↦ by
          have hpre : Y ⁻¹' {y} ∩ (fun ω ↦ X ω + Y ω) ⁻¹' {z} = X ⁻¹' {z - y} ∩ Y ⁻¹' {y} := by
            ext ω
            simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith⟩⟩
          change ((ProbabilityTheory.cond P (Y ⁻¹' {y})).map fun ω ↦ X ω + Y ω) {z} = _
          rw [Measure.map_apply hXY (measurableSet_singleton z),
            ProbabilityTheory.cond_apply (hY (measurableSet_singleton y)) P, hpre,
            hindep.measure_inter_preimage_eq_mul {z - y} {y}
              (measurableSet_singleton (z - y)) (measurableSet_singleton y),
            mul_comm (P (X ⁻¹' {z - y})) (P (Y ⁻¹' {y})),
            ENNReal.inv_mul_cancel_left hy0 hytop,
            Measure.map_apply hX (measurableSet_singleton (z - y))]
        let Sy : Set ℝ := (fun x : ℝ ↦ x + y) '' S
        have hsub_y : shannonEntropy μy =
            ∑' z : Sy, ENNReal.ofReal (Real.negMulLog (μy.real {z.1})) := by
          rw [shannonEntropy_def]
          refine (tsum_subtype_eq_of_support_subset
            (f := fun z ↦ ENNReal.ofReal (Real.negMulLog (μy.real {z}))) fun z hz ↦ ?_).symm
          rw [Function.mem_support] at hz
          by_contra hnz
          have hzy : z - y ∉ S := fun hmem ↦ hnz ⟨z - y, hmem, sub_add_cancel z y⟩
          have h0 : (P.map X) {z - y} = 0 :=
            measure_mono_null (Set.singleton_subset_iff.2 hzy) hXS
          exact hz (by simp [Measure.real, hsing z, h0])
        let e : S ≃ Sy := Equiv.Set.image (fun x : ℝ ↦ x + y) S (add_left_injective y)
        rw [hsub_y, ← e.tsum_eq, shannonEntropyRV_def,
          shannonEntropy_eq_tsum_subtype (P.map X) hXS]
        refine tsum_congr fun x ↦ ?_
        have he_val : (e x).1 = x.1 + y := rfl
        simp [Measure.real, he_val, hsing (x.1 + y)]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_right, hY_sum, one_mul]
  calc shannonEntropyRV X P
    _ = condEntropyRV (fun ω ↦ X ω + Y ω) Y P := hcond_eq.symm
    _ ≤ shannonEntropyRV (fun ω ↦ X ω + Y ω) P :=
        condEntropyRV_le_shannonEntropyRV (measurable_add.comp (hX.prodMk hY)) hY hY_supp

/-- Symmetric sum-of-independent lower bound: $H_P(Y) \le H_P(X + Y)$. -/
theorem shannonEntropyRV_add_ge_right_of_indepFun [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hX_supp : HasCountableSupport (P.map X)) (hY_supp : HasCountableSupport (P.map Y))
    (hindep : X ⟂ᵢ[P] Y) :
    shannonEntropyRV Y P ≤ shannonEntropyRV (fun ω ↦ X ω + Y ω) P := by
  simpa only [add_comm] using
    shannonEntropyRV_add_ge_left_of_indepFun hY hX hY_supp hX_supp hindep.symm

end ConditionalCalculus

/-! ### 3. Finite entropy on `ℤ` from finite second moment -/

section SecondMomentFiniteEntropy

/-- Pointwise fractional-power bound $-p \log p \le 4 p^{3/4}$ for all $p \ge 0$. -/
lemma negMulLog_le_four_mul_rpow_three_fourths {p : ℝ} (hp : 0 ≤ p) :
    Real.negMulLog p ≤ 4 * p ^ (3 / 4 : ℝ) := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp [Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0)]
  · let u : ℝ := p ^ (1 / 4 : ℝ)
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hp_pos _
    have hu4 : u ^ 4 = p := by
      dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hp]; norm_num
    have hsplit : u * p ^ (3 / 4 : ℝ) = p := by
      dsimp only [u]; rw [← Real.rpow_add hp_pos]; norm_num
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.2 hu_pos)
    rw [Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hu_pos.le
    have hid : u * (u⁻¹ - 1) = 1 - u := by field_simp [hu_pos.ne']
    have hu_bound : u * (-Real.log u) ≤ 1 := by linarith
    have h34_nn : 0 ≤ p ^ (3 / 4 : ℝ) := Real.rpow_nonneg hp _
    calc Real.negMulLog p
      _ = -p * Real.log (u ^ 4) := by rw [Real.negMulLog, hu4]
      _ = -p * (4 * Real.log u) := by rw [Real.log_pow]; norm_num
      _ = 4 * (u * (-Real.log u)) * p ^ (3 / 4 : ℝ) := by
          have : -(u * p ^ (3 / 4 : ℝ)) * (4 * Real.log u) =
              4 * (u * (-Real.log u)) * p ^ (3 / 4 : ℝ) := by ring
          conv_lhs => rw [← hsplit]
          exact this
      _ ≤ 4 * 1 * p ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_bound (by norm_num)) h34_nn
      _ = 4 * p ^ (3 / 4 : ℝ) := by ring

/-- Weighted AM-GM / Young bound $a^{3/4} \le w a + w^{-3}$ for $a \ge 0$ and $w > 0$. -/
lemma rpow_three_fourths_le_weighted_add {a w : ℝ} (ha : 0 ≤ a) (hw : 0 < w) :
    a ^ (3 / 4 : ℝ) ≤ w * a + w ^ (-3 : ℝ) := by
  let u : ℝ := (w * a) ^ (1 / 4 : ℝ)
  let v : ℝ := (w ^ (-3 : ℝ)) ^ (1 / 4 : ℝ)
  have hu4 : u ^ 4 = w * a := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hw.le ha)]; norm_num
  have hv4 : v ^ 4 = w ^ (-3 : ℝ) := by
    dsimp only [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.rpow_nonneg hw.le _)]; norm_num
  have huv : u ^ 3 * v = a ^ (3 / 4 : ℝ) := by
    dsimp only [u, v]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hw.le ha),
      ← Real.rpow_mul hw.le, Real.mul_rpow hw.le ha, mul_assoc,
      mul_comm (a ^ _), ← mul_assoc, ← Real.rpow_add hw]
    norm_num
  have hamgm : 4 * (u ^ 3 * v) ≤ 3 * u ^ 4 + v ^ 4 := by
    nlinarith [sq_nonneg (u - v), sq_nonneg u, sq_nonneg (u + v)]
  have h1 : u ^ 3 * v ≤ (3 / 4 : ℝ) * u ^ 4 + (1 / 4 : ℝ) * v ^ 4 := by linarith
  have hu4_nn : 0 ≤ u ^ 4 := by positivity
  have hv4_nn : 0 ≤ v ^ 4 := by positivity
  calc a ^ (3 / 4 : ℝ)
    _ = u ^ 3 * v := huv.symm
    _ ≤ (3 / 4 : ℝ) * u ^ 4 + (1 / 4 : ℝ) * v ^ 4 := h1
    _ ≤ u ^ 4 + v ^ 4 := by linarith
    _ = w * a + w ^ (-3 : ℝ) := by rw [hu4, hv4]

/-- Summability of $(1 + k^2)^{-3}$ over $k \in \mathbb{Z}$. -/
lemma summable_one_add_int_sq_rpow_neg_three :
    Summable fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) ^ (-3 : ℝ) := by
  have hnat : Summable fun n : ℕ ↦ (1 + (n : ℝ) ^ 2) ^ (-3 : ℝ) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun n ↦ Real.rpow_nonneg (by positivity) _) (fun n ↦ ?_)
      ((summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two))
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have hpow : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (1 + ((n + 1 : ℕ) : ℝ) ^ 2) ^ 3 :=
      (le_add_of_nonneg_left zero_le_one).trans
        (le_self_pow₀ (by linarith) (by norm_num))
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
    exact inv_anti₀ hn_pos hpow
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat, by simpa using hnat⟩

/-- **Finite entropy on `ℤ` from finite second moment**: if $Y : \Omega \to \mathbb{Z}$ is a
measurable random variable with finite second moment under a probability measure $P$, then
$H_P(Y) < \infty$. -/
theorem shannonEntropyRV_ne_top_of_memLp_two_int {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℤ} (hY : Measurable Y)
    (hY2 : MemLp (fun ω ↦ (Y ω : ℝ)) 2 P) :
    shannonEntropyRV Y P ≠ ⊤ := by
  have hint : Integrable (fun ω ↦ 1 + (Y ω : ℝ) ^ 2) P :=
    (integrable_const (1 : ℝ)).add hY2.integrable_sq
  have hlt_top : ∫⁻ ω, ENNReal.ofReal (1 + (Y ω : ℝ) ^ 2) ∂P < ⊤ := hint.lintegral_lt_top
  have huniv : (⋃ k : ℤ, Y ⁻¹' {k}) = Set.univ := by ext ω; simp
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℤ ↦ Y ⁻¹' {k}) := fun j k hjk ↦
    (Set.disjoint_singleton.2 hjk).preimage Y
  have hlint_eq : ∫⁻ ω, ENNReal.ofReal (1 + (Y ω : ℝ) ^ 2) ∂P =
      ∑' k : ℤ, ENNReal.ofReal (1 + (k : ℝ) ^ 2) * P (Y ⁻¹' {k}) := by
    rw [← setLIntegral_univ, ← huniv,
      lintegral_iUnion (fun k ↦ hY (measurableSet_singleton k)) hdisj]
    refine tsum_congr fun k ↦ ?_
    have hcongr : ∫⁻ ω in Y ⁻¹' {k}, ENNReal.ofReal (1 + (Y ω : ℝ) ^ 2) ∂P =
        ∫⁻ _ in Y ⁻¹' {k}, ENNReal.ofReal (1 + (k : ℝ) ^ 2) ∂P := by
      refine setLIntegral_congr_fun (hY (measurableSet_singleton k)) fun ω hω ↦ ?_
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
      simp [hω]
    rw [hcongr, setLIntegral_const, mul_comm]
  have hsum_top : ∑' k : ℤ, ENNReal.ofReal (1 + (k : ℝ) ^ 2) * P (Y ⁻¹' {k}) ≠ ⊤ :=
    (hlint_eq ▸ hlt_top).ne
  have hsum_mom : Summable fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) * (P.map Y).real {k} := by
    refine (ENNReal.summable_toReal hsum_top).congr fun k ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), Measure.real,
      Measure.map_apply hY (measurableSet_singleton k)]
  have hsum_dom : Summable fun k : ℤ ↦
      4 * ((1 + (k : ℝ) ^ 2) * (P.map Y).real {k} + (1 + (k : ℝ) ^ 2) ^ (-3 : ℝ)) :=
    (hsum_mom.add summable_one_add_int_sq_rpow_neg_three).mul_left 4
  have hpt : ∀ k : ℤ,
      Real.negMulLog ((P.map Y).real {k}) ≤
        4 * ((1 + (k : ℝ) ^ 2) * (P.map Y).real {k} + (1 + (k : ℝ) ^ 2) ^ (-3 : ℝ)) := fun k ↦ by
    have hp_nn : 0 ≤ (P.map Y).real {k} := measureReal_nonneg
    have hw_pos : 0 < 1 + (k : ℝ) ^ 2 := by positivity
    calc Real.negMulLog ((P.map Y).real {k})
      _ ≤ 4 * ((P.map Y).real {k}) ^ (3 / 4 : ℝ) := negMulLog_le_four_mul_rpow_three_fourths hp_nn
      _ ≤ 4 * ((1 + (k : ℝ) ^ 2) * (P.map Y).real {k} + (1 + (k : ℝ) ^ 2) ^ (-3 : ℝ)) :=
          mul_le_mul_of_nonneg_left (rpow_three_fourths_le_weighted_add hp_nn hw_pos) (by norm_num)
  have hnn : ∀ k : ℤ, 0 ≤ Real.negMulLog ((P.map Y).real {k}) := fun k ↦
    Real.negMulLog_nonneg measureReal_nonneg
      (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one)
  have hsummable : Summable fun k : ℤ ↦ Real.negMulLog ((P.map Y).real {k}) :=
    Summable.of_nonneg_of_le hnn hpt hsum_dom
  rw [shannonEntropyRV_def, shannonEntropy_def, ← ENNReal.ofReal_tsum_of_nonneg hnn hsummable]
  exact ENNReal.ofReal_ne_top

/-- Measure-level finite entropy on `ℤ` from finite second moment. -/
theorem shannonEntropy_ne_top_of_memLp_two_int (μ : Measure ℤ) [IsProbabilityMeasure μ]
    (hμ2 : MemLp (fun k : ℤ ↦ (k : ℝ)) 2 μ) : shannonEntropy μ ≠ ⊤ := by
  simpa [shannonEntropyRV_def] using
    shannonEntropyRV_ne_top_of_memLp_two_int measurable_id hμ2

/-- Finite entropy on `ℕ` from finite second moment. -/
theorem shannonEntropyRV_ne_top_of_memLp_two_nat {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℕ} (hY : Measurable Y)
    (hY2 : MemLp (fun ω ↦ (Y ω : ℝ)) 2 P) : shannonEntropyRV Y P ≠ ⊤ := by
  have hinj : shannonEntropyRV ((Nat.cast : ℕ → ℤ) ∘ Y) P = shannonEntropyRV Y P :=
    shannonEntropyRV_comp_of_injOn P hY.aemeasurable (S := Set.univ) (by simp)
      measurable_from_top (fun a _ b _ h ↦ Nat.cast_injective h)
  rw [← hinj]
  exact shannonEntropyRV_ne_top_of_memLp_two_int (measurable_from_top.comp hY)
    (by simpa [Function.comp_def] using hY2)

end SecondMomentFiniteEntropy

/-! ### 4. Geometric distribution and concrete `[Nontrivial]` witness -/

section GeometricWitness

/-- Exact closed-form Shannon entropy $H(\mathrm{Geom}(p)) = h_{\mathrm{bin}}(p) / p$ of
`ProbabilityTheory.geometricMeasure p` on `ℕ` for $p \in (0, 1)$. -/
theorem shannonEntropy_geometricMeasure (p : unitInterval) (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    shannonEntropy (ProbabilityTheory.geometricMeasure p) =
      ENNReal.ofReal (Real.binEntropy (p : ℝ) / (p : ℝ)) := by
  let q : ℝ := 1 - (p : ℝ)
  have hp_ne : (p : ℝ) ≠ 0 := fun h ↦ hp0 (Subtype.ext h)
  have hp_ne1 : (p : ℝ) ≠ 1 := fun h ↦ hp1 (Subtype.ext h)
  have hpr : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 hp_ne.symm
  have hpr1 : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 hp_ne1
  have hqr : 0 < q := sub_pos.mpr hpr1
  have hqr1 : q < 1 := sub_lt_self 1 hpr
  have hreal_sing : ∀ n : ℕ,
      (ProbabilityTheory.geometricMeasure p).real {n} = (p : ℝ) * q ^ n := fun n ↦ by
    rw [ProbabilityTheory.geometricMeasure_real_singleton hp0 n]
    dsimp only [q]
    ring
  have hterm : ∀ n : ℕ,
      Real.negMulLog ((p : ℝ) * q ^ n) =
        (-Real.log (p : ℝ)) * ((p : ℝ) * q ^ n) +
          (-(p : ℝ) * Real.log q) * ((n : ℝ) * q ^ n) := fun n ↦ by
    have hqn_pos : 0 < q ^ n := pow_pos hqr n
    rw [Real.negMulLog, Real.log_mul hpr.ne' hqn_pos.ne', Real.log_pow]
    ring
  have hsum1 : Summable fun n : ℕ ↦ (-Real.log (p : ℝ)) * ((p : ℝ) * q ^ n) :=
    ((summable_geometric_of_lt_one hqr.le hqr1).mul_left (p : ℝ)).mul_left (-Real.log (p : ℝ))
  have hsum2 : Summable fun n : ℕ ↦ (-(p : ℝ) * Real.log q) * ((n : ℝ) * q ^ n) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one
      (by rwa [Real.norm_of_nonneg hqr.le])).summable.mul_left (-(p : ℝ) * Real.log q)
  have hnn : ∀ n : ℕ, 0 ≤ Real.negMulLog ((p : ℝ) * q ^ n) := fun n ↦ by
    rw [hterm n]
    have hlogp : 0 < -Real.log (p : ℝ) := neg_pos.2 (Real.log_neg hpr hpr1)
    have hlogq : 0 < -Real.log q := neg_pos.2 (Real.log_neg hqr hqr1)
    have h1 : 0 ≤ (-Real.log (p : ℝ)) * ((p : ℝ) * q ^ n) := by positivity
    have h2 : 0 ≤ (-(p : ℝ) * Real.log q) * ((n : ℝ) * q ^ n) := by
      have : -(p : ℝ) * Real.log q = (p : ℝ) * (-Real.log q) := by ring
      rw [this]
      positivity
    exact add_nonneg h1 h2
  have hsummable : Summable fun n : ℕ ↦ Real.negMulLog ((p : ℝ) * q ^ n) := by
    simpa only [hterm] using hsum1.add hsum2
  rw [shannonEntropy_def]
  simp_rw [hreal_sing]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsummable]
  congr 1
  simp_rw [hterm]
  rw [Summable.tsum_add hsum1 hsum2, tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_geometric_of_lt_one hqr.le hqr1,
    tsum_coe_mul_geometric_of_norm_lt_one (r := q) (by rwa [Real.norm_of_nonneg hqr.le]),
    show (1 : ℝ) - q = (p : ℝ) by dsimp only [q]; ring,
    show q = 1 - (p : ℝ) from rfl,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  field_simp [hpr.ne']

/-- `ProbabilityTheory.geometricMeasure p` on `ℕ` has finite Shannon entropy for every
$p \in (0, 1)$. -/
theorem shannonEntropy_geometricMeasure_ne_top (p : unitInterval) (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    shannonEntropy (ProbabilityTheory.geometricMeasure p) ≠ ⊤ := by
  rw [shannonEntropy_geometricMeasure p hp0 hp1]
  exact ENNReal.ofReal_ne_top

/-- **Concrete `[Nontrivial]` witness on `ℕ`**: `ProbabilityTheory.geometricMeasure (1/2)` on
`ℕ` has countable support, strictly positive finite entropy $2 \log 2$, and splits into
independent quotient $U(n) = \lfloor n / 2 \rfloor$ and parity $V(n) = (n \bmod 2)$ satisfying the
chain rule $H_P(U, V) = H_P(V) + H_P(U \mid V) = H_P(U) + H_P(V) = H_P(P)$. -/
theorem countable_entropy_geometric_witness :
    ∃ (P : Measure ℕ) (U : ℕ → ℕ) (V : ℕ → Bool),
      Nontrivial ℕ ∧ IsProbabilityMeasure P ∧ HasCountableSupport P ∧
      Measurable U ∧ Measurable V ∧
      0 < shannonEntropy P ∧ shannonEntropy P ≠ ⊤ ∧
      0 < shannonEntropyRV U P ∧ 0 < shannonEntropyRV V P ∧
      U ⟂ᵢ[P] V ∧
      shannonEntropyRV (fun n ↦ (U n, V n)) P = shannonEntropyRV V P + condEntropyRV U V P ∧
      condEntropyRV U V P = shannonEntropyRV U P ∧
      shannonEntropyRV (fun n ↦ (U n, V n)) P = shannonEntropyRV U P + shannonEntropyRV V P ∧
      shannonEntropyRV (fun n ↦ (U n, V n)) P = shannonEntropy P := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hp0 : p ≠ 0 := by intro h; exact absurd (congrArg Subtype.val h) (by norm_num [p])
  have hp1 : p ≠ 1 := by intro h; exact absurd (congrArg Subtype.val h) (by norm_num [p])
  let P : Measure ℕ := ProbabilityTheory.geometricMeasure p
  let U : ℕ → ℕ := fun n ↦ n / 2
  let V : ℕ → Bool := fun n ↦ decide (n % 2 = 1)
  have hP_ent : shannonEntropy P = ENNReal.ofReal (2 * Real.log 2) := by
    rw [shannonEntropy_geometricMeasure p hp0 hp1]
    congr 1
    have hp_val : (p : ℝ) = 2⁻¹ := by norm_num [p]
    rw [hp_val, Real.binEntropy_two_inv]
    ring
  have hsing : ∀ n : ℕ, P {n} = ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := fun n ↦ by
    rw [ProbabilityTheory.geometricMeasure_singleton hp0 n]
    congr 1
    have hp_val : (p : ℝ) = 1 / 2 := rfl
    rw [hp_val, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, pow_succ]
  let e : ℕ × Bool ≃ ℕ :=
    { toFun := fun ⟨k, b⟩ ↦ 2 * k + if b then 1 else 0
      invFun := fun n ↦ (U n, V n)
      left_inv := fun ⟨k, b⟩ ↦ by
        cases b
        · simp [U, V]
        · simp [U, V]; omega
      right_inv := fun n ↦ by
        dsimp [U, V]; rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
        · simp [h0]; omega
        · simp [h1]; omega }
  let wU : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((3 / 4 : ℝ) * (1 / 4 : ℝ) ^ k)
  let wV : Bool → ℝ≥0∞ := fun b ↦ ENNReal.ofReal (if b then (1 / 3 : ℝ) else (2 / 3 : ℝ))
  have he_sing : ∀ (k : ℕ) (b : Bool), P {e (k, b)} = wU k * wV b := fun k b ↦ by
    have h4 : (1 / 4 : ℝ) ^ k = (1 / 2 : ℝ) ^ (2 * k) := by rw [pow_mul]; norm_num
    cases b
    · have he0 : e (k, false) = 2 * k := by simp [e]
      rw [he0, hsing]
      dsimp only [wU, wV]; rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; simp only [Bool.false_eq_true, ↓reduceIte, h4, pow_succ']; ring
    · have he1 : e (k, true) = 2 * k + 1 := by simp [e]
      rw [he1, hsing]
      dsimp only [wU, wV]; rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; simp only [↓reduceIte, h4, pow_succ']; ring
  have hwU_sum : ∑' k : ℕ, wU k = 1 := by
    have hs : Summable fun k : ℕ ↦ (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ k :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    dsimp only [wU]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hs, tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hwV_sum : ∑' b : Bool, wV b = 1 := by
    rw [tsum_fintype, Fintype.sum_bool]; dsimp only [wV]
    simp only [↓reduceIte, Bool.false_eq_true,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    norm_num
  have hP_set : ∀ A : Set ℕ, P A = ∑' n : ℕ, A.indicator (fun m ↦ P {m}) n := fun A ↦ by
    have h1 := tsum_singleton_eq_measure (μ := P.restrict A) (S := Set.univ)
      (Set.to_countable _) (by simp)
    rw [Measure.restrict_apply_univ] at h1; rw [← h1]
    refine tsum_congr fun n ↦ ?_
    by_cases hnA : n ∈ A
    · rw [Set.indicator_of_mem hnA, Measure.restrict_apply (measurableSet_singleton n),
        Set.singleton_inter_of_mem hnA]
    · rw [Set.indicator_of_notMem hnA, Measure.restrict_apply (measurableSet_singleton n),
        Set.singleton_inter_of_notMem hnA, measure_empty]
  have hP_inter : ∀ (A : Set ℕ) (B : Set Bool),
      P (U ⁻¹' A ∩ V ⁻¹' B) = (∑' k : ℕ, A.indicator wU k) * (∑' b : Bool, B.indicator wV b) := by
    intro A B
    have hsplit : ∀ (k : ℕ) (b : Bool),
        (U ⁻¹' A ∩ V ⁻¹' B).indicator (fun n ↦ P {n}) (e (k, b)) =
          A.indicator wU k * B.indicator wV b := fun k b ↦ by
      have hmem : e (k, b) ∈ U ⁻¹' A ∩ V ⁻¹' B ↔ k ∈ A ∧ b ∈ B := by
        change U (e (k, b)) ∈ A ∧ V (e (k, b)) ∈ B ↔ k ∈ A ∧ b ∈ B
        have hinv : e.symm (e (k, b)) = (k, b) := e.left_inv (k, b)
        rw [show U (e (k, b)) = k from congrArg Prod.fst hinv,
          show V (e (k, b)) = b from congrArg Prod.snd hinv]
      by_cases hk : k ∈ A <;> by_cases hb : b ∈ B
      · rw [Set.indicator_of_mem (hmem.2 ⟨hk, hb⟩), Set.indicator_of_mem hk,
          Set.indicator_of_mem hb, he_sing]
      · rw [Set.indicator_of_notMem fun h ↦ hb (hmem.1 h).2, Set.indicator_of_mem hk,
          Set.indicator_of_notMem hb, mul_zero]
      · rw [Set.indicator_of_notMem fun h ↦ hk (hmem.1 h).1, Set.indicator_of_notMem hk, zero_mul]
      · rw [Set.indicator_of_notMem fun h ↦ hk (hmem.1 h).1, Set.indicator_of_notMem hk, zero_mul]
    calc P (U ⁻¹' A ∩ V ⁻¹' B)
      _ = ∑' n : ℕ, (U ⁻¹' A ∩ V ⁻¹' B).indicator (fun m ↦ P {m}) n := hP_set _
      _ = ∑' p : ℕ × Bool, (U ⁻¹' A ∩ V ⁻¹' B).indicator (fun m ↦ P {m}) (e p) := (e.tsum_eq _).symm
      _ = ∑' (k : ℕ) (b : Bool), (U ⁻¹' A ∩ V ⁻¹' B).indicator (fun m ↦ P {m}) (e (k, b)) :=
          tsum_prod'
      _ = ∑' (k : ℕ) (b : Bool), A.indicator wU k * B.indicator wV b :=
          tsum_congr fun k ↦ tsum_congr fun b ↦ hsplit k b
      _ = (∑' k : ℕ, A.indicator wU k) * (∑' b : Bool, B.indicator wV b) := by
          simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  have hP_U : ∀ A : Set ℕ, P (U ⁻¹' A) = ∑' k : ℕ, A.indicator wU k := fun A ↦ by
    have h := hP_inter A Set.univ
    have huniv : U ⁻¹' A ∩ V ⁻¹' Set.univ = U ⁻¹' A := by ext n; simp
    rwa [huniv, Set.indicator_univ, hwV_sum, mul_one] at h
  have hP_V : ∀ B : Set Bool, P (V ⁻¹' B) = ∑' b : Bool, B.indicator wV b := fun B ↦ by
    have h := hP_inter Set.univ B
    have huniv : U ⁻¹' Set.univ ∩ V ⁻¹' B = V ⁻¹' B := by ext n; simp
    rwa [huniv, Set.indicator_univ, hwU_sum, one_mul] at h
  have hindep : U ⟂ᵢ[P] V := indepFun_iff_measure_inter_preimage_eq_mul.2 fun A B _ _ ↦ by
    rw [hP_inter, hP_U, hP_V]
  have hU_pos : 0 < shannonEntropyRV U P := by
    rw [shannonEntropyRV_def, shannonEntropy_def]
    refine (ENNReal.ofReal_pos.2 ?_).trans_le
      (le_tsum (fun k : ℕ ↦ ENNReal.ofReal (Real.negMulLog ((P.map U).real {k}))) 0)
    have h0 : (P.map U) {0} = ENNReal.ofReal (3 / 4 : ℝ) := by
      rw [Measure.map_apply measurable_from_top (measurableSet_singleton 0), hP_U, tsum_eq_single 0]
      · simp [wU]
      · intro k hk; simp [hk]
    have h0r : (P.map U).real {0} = 3 / 4 := by
      rw [Measure.real, h0, ENNReal.toReal_ofReal (by norm_num)]
    rw [h0r, Real.negMulLog, neg_mul, neg_pos]
    exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num))
  have hV_pos : 0 < shannonEntropyRV V P := by
    rw [shannonEntropyRV_def, shannonEntropy_def]
    refine (ENNReal.ofReal_pos.2 ?_).trans_le
      (le_tsum (fun b : Bool ↦ ENNReal.ofReal (Real.negMulLog ((P.map V).real {b}))) true)
    have ht : (P.map V) {true} = ENNReal.ofReal (1 / 3 : ℝ) := by
      rw [Measure.map_apply measurable_from_top (measurableSet_singleton true), hP_V,
        tsum_eq_single true]
      · simp [wV]
      · intro b hb; simp [hb]
    have htr : (P.map V).real {true} = 1 / 3 := by
      rw [Measure.real, ht, ENNReal.toReal_ofReal (by norm_num)]
    rw [htr, Real.negMulLog, neg_mul, neg_pos]
    exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num))
  have hpair_eq : shannonEntropyRV (fun n ↦ (U n, V n)) P = shannonEntropy P := by
    have heq := shannonEntropyRV_comp_of_injOn P aemeasurable_id (S := Set.univ)
      (by simp) (measurable_from_top.prodMk measurable_from_top) e.symm.injective.injOn
    simpa [shannonEntropyRV_def] using heq
  exact ⟨P, U, V, inferInstance, inferInstance, hasCountableSupport_of_countable P,
    measurable_from_top, measurable_from_top,
    by rw [hP_ent]; exact ENNReal.ofReal_pos.2 (mul_pos two_pos (Real.log_pos one_lt_two)),
    shannonEntropy_geometricMeasure_ne_top p hp0 hp1, hU_pos, hV_pos, hindep,
    shannonEntropyRV_prod_eq_add_condEntropyRV measurable_from_top measurable_from_top
      (hasCountableSupport_of_countable _) (hasCountableSupport_of_countable _),
    condEntropyRV_of_indepFun measurable_from_top measurable_from_top
      (hasCountableSupport_of_countable _) hindep,
    shannonEntropyRV_prod_of_indepFun measurable_from_top measurable_from_top
      (hasCountableSupport_of_countable _) (hasCountableSupport_of_countable _) hindep,
    hpair_eq⟩

end GeometricWitness
end InformationTheory
end
