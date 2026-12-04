module

public import PaperLib.Probability.ParabolicSPDE.ShigaBracket
public import PaperLib.Probability.FunctionalLimit.Donsker
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Metrizable.ContinuousMap
public import TauCeti.MeasureTheory.Measure.FiniteMeasure.UniformIntegrable
public import TauCeti.MeasureTheory.Measure.Prokhorov
public import TauCeti.MeasureTheory.Measure.Tight.ContinuousMap

import PaperLib.Probability.FunctionalLimit.WalkTightness
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Canonical Path Space, Joint Tightness, Prokhorov Extraction, and Weak-Limit Transfer

This module defines the canonical path space `ShigaPathSpace` carrying all unit-width space-time
boxes `[0, T + 1] × [k, k + 1]` of the interpolated noise-response field `shigaInterpZ` together
with all unit-interval Donsker walk blocks `shigaBlockFamily`. We establish:

1. **Product and box tightness**: countable-product and binary-product tightness lemmas, uniform
   `L^{26}` supremum moment bounds on every `(T, k)` box via 2D dyadic chaining, coordinate-wise
   tightness of boxes and walk blocks, and joint tightness on `ShigaPathSpace`.
2. **Prokhorov extraction**: existence of a weakly convergent subsequence `φ_sub` and a limiting
   Borel probability measure `P` on `ShigaPathSpace`.
3. **Weak-limit transfer**: lower-semicontinuity of `lintegral` for continuous nonnegative
   functions, real-valued uniform-integrability transfer from a uniform second-moment bound,
   closed-set probability-`1` persistence via Portmanteau, and the inherited `L^{26}` box moment
   bound under the limit law `P`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti Topology
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.Shiga

section PathSpaceAndGeneralHelpers

/-- Index set `(T, k) : ℕ × ℤ` for unit-width space-time tiles `[0, T + 1] × [k, k + 1]`. -/
abbrev ShigaBoxIdx := ℕ × ℤ

/-- Index set `(k, m, c) : ℕ × ℕ × Bool` for mode `k`, unit-time block `m`, channel `c`. -/
abbrev ShigaWalkIdx := ℕ × ℕ × Bool

/-- Canonical Polish path space carrying all space-time boxes of `Z` and all unit-time walk blocks
of `(β, w)`. -/
abbrev ShigaPathSpace :=
  (ShigaBoxIdx → C(unitInterval × unitInterval, ℝ)) ×
  (ShigaWalkIdx → C(unitInterval, ℝ))

instance instNontrivialShigaPathSpace : Nontrivial ShigaPathSpace := by
  refine ⟨(0, 0), (fun _ ↦ ContinuousMap.const _ (1 : ℝ), 0), ?_⟩
  intro h
  have h0 := congrFun (congrArg Prod.fst h) (0, 0)
  have h1 := ContinuousMap.congr_fun h0 (0, 0)
  simp at h1

/-- Countable-product tightness from coordinate-wise marginal tightness in Hausdorff spaces. -/
lemma isTightMeasureSet_pi_of_eval {ι : Type*} [Countable ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    {S : Set (Measure (∀ i, X i))}
    (hS : ∀ i,
      IsTightMeasureSet ((fun μ : Measure (∀ i, X i) ↦ μ.map (Function.eval i)) '' S)) :
    IsTightMeasureSet S := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ, hδpos, hδsum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ι
  choose K hK_comp hK_le using fun i : ι ↦
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (hS i)
      (δ i : ℝ≥0∞) (ENNReal.coe_pos.2 (hδpos i))
  refine ⟨Set.univ.pi K, isCompact_univ_pi hK_comp, fun μ hμ ↦ ?_⟩
  have hsub : (Set.univ.pi K)ᶜ ⊆ ⋃ i : ι, (Function.eval i) ⁻¹' (K i)ᶜ := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_univ_pi, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  calc μ (Set.univ.pi K)ᶜ
      ≤ μ (⋃ i : ι, (Function.eval i) ⁻¹' (K i)ᶜ) := measure_mono hsub
    _ ≤ ∑' i : ι, μ ((Function.eval i) ⁻¹' (K i)ᶜ) := measure_iUnion_le _
    _ = ∑' i : ι, (μ.map (Function.eval i)) (K i)ᶜ := by
        refine tsum_congr fun i ↦ ?_
        exact (Measure.map_apply (measurable_pi_apply i)
          (hK_comp i).isClosed.measurableSet.compl).symm
    _ ≤ ∑' i : ι, (δ i : ℝ≥0∞) :=
        tsum_le_tsum (fun i ↦ hK_le i _ ⟨μ, hμ, rfl⟩)
    _ ≤ ε := hδsum.le

/-- Binary-product tightness from first- and second-marginal tightness in Hausdorff spaces. -/
lemma isTightMeasureSet_prod_of_fst_snd {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    [OpensMeasurableSpace X] [OpensMeasurableSpace Y]
    {S : Set (Measure (X × Y))}
    (h₁ : IsTightMeasureSet ((fun μ : Measure (X × Y) ↦ μ.map Prod.fst) '' S))
    (h₂ : IsTightMeasureSet ((fun μ : Measure (X × Y) ↦ μ.map Prod.snd) '' S)) :
    IsTightMeasureSet S := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  have hhalf : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨K₁, hK₁, hμ₁⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp h₁ (ε / 2) hhalf
  obtain ⟨K₂, hK₂, hμ₂⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp h₂ (ε / 2) hhalf
  refine ⟨K₁ ×ˢ K₂, hK₁.prod hK₂, fun μ hμ ↦ ?_⟩
  have hsub : (K₁ ×ˢ K₂)ᶜ ⊆ Prod.fst ⁻¹' K₁ᶜ ∪ Prod.snd ⁻¹' K₂ᶜ := by
    intro p hp
    simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or] at hp
    exact hp
  calc μ (K₁ ×ˢ K₂)ᶜ
      ≤ μ (Prod.fst ⁻¹' K₁ᶜ ∪ Prod.snd ⁻¹' K₂ᶜ) := measure_mono hsub
    _ ≤ μ (Prod.fst ⁻¹' K₁ᶜ) + μ (Prod.snd ⁻¹' K₂ᶜ) := measure_union_le _ _
    _ = (μ.map Prod.fst) K₁ᶜ + (μ.map Prod.snd) K₂ᶜ := by
        rw [Measure.map_apply measurable_fst hK₁.isClosed.measurableSet.compl,
          Measure.map_apply measurable_snd hK₂.isClosed.measurableSet.compl]
    _ ≤ ε / 2 + ε / 2 := add_le_add (hμ₁ _ ⟨μ, hμ, rfl⟩) (hμ₂ _ ⟨μ, hμ, rfl⟩)
    _ = ε := ENNReal.add_halves ε

/-- Lower semicontinuity of `lintegral` for continuous nonnegative functions along weakly
convergent finite measures. -/
lemma lintegral_le_of_tendsto_finiteMeasure {α ι : Type*} {L : Filter ι} [L.NeBot]
    [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α]
    {μs : ι → FiniteMeasure α} {μ : FiniteMeasure α} (h : Tendsto μs L (𝓝 μ))
    {g : α → ℝ≥0} (hg : Continuous g) {C : ℝ≥0∞}
    (hC : ∀ᶠ i in L, ∫⁻ x, (g x : ℝ≥0∞) ∂(μs i : Measure α) ≤ C) :
    ∫⁻ x, (g x : ℝ≥0∞) ∂(μ : Measure α) ≤ C := by
  have hmin : ∀ R : ℕ,
      ∫⁻ x, min (g x : ℝ≥0∞) (R : ℝ≥0∞) ∂(μ : Measure α) ≤ C := by
    intro R
    let Rn : ℝ≥0 := (R : ℝ≥0)
    let f : BoundedContinuousFunction α ℝ≥0 := BoundedContinuousFunction.mkOfBound
      ⟨fun x ↦ min (g x) Rn, hg.min continuous_const⟩ Rn fun x y ↦ by
        rw [NNReal.dist_eq]
        exact abs_sub_le_of_nonneg_of_le (by positivity) (by exact_mod_cast min_le_right _ _)
          (by positivity) (by exact_mod_cast min_le_right _ _)
    have htend : Tendsto
        (fun i ↦ ∫⁻ x, min (g x : ℝ≥0∞) (R : ℝ≥0∞) ∂(μs i : Measure α)) L
        (𝓝 (∫⁻ x, min (g x : ℝ≥0∞) (R : ℝ≥0∞) ∂(μ : Measure α))) := by
      simpa [f, Rn, ENNReal.coe_min] using
        FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.1 h f
    refine le_of_tendsto htend ?_
    filter_upwards [hC] with i hi
    exact (lintegral_mono fun x ↦ min_le_left _ _).trans hi
  have hsup : (fun x ↦ (g x : ℝ≥0∞)) =
      fun x ↦ ⨆ R : ℕ, min (g x : ℝ≥0∞) (R : ℝ≥0∞) := by
    ext x
    refine le_antisymm ?_ (iSup_le fun _ ↦ min_le_left _ _)
    obtain ⟨R, hR⟩ := exists_nat_ge (g x : ℝ)
    refine le_trans ?_ (le_iSup (fun n : ℕ ↦ min (g x : ℝ≥0∞) (n : ℝ≥0∞)) R)
    refine le_min le_rfl ?_
    have h1 : (g x : ℝ≥0) ≤ (R : ℝ≥0) := by exact_mod_cast hR
    exact_mod_cast h1
  have hmono : Monotone (fun R : ℕ ↦ fun x : α ↦ min (g x : ℝ≥0∞) (R : ℝ≥0∞)) :=
    fun m n hmn x ↦ min_le_min le_rfl (Nat.cast_le.2 hmn)
  have hmeas :
      ∀ R : ℕ, Measurable (fun x : α ↦ min (g x : ℝ≥0∞) (R : ℝ≥0∞)) := fun R ↦
    hg.measurable.coe_nnreal_ennreal.min measurable_const
  rw [hsup, lintegral_iSup hmeas hmono]
  exact iSup_le hmin

/-- Real-valued uniform-integrability weak-limit transfer: if `g : α → ℝ` is continuous with an
eventual uniform second-moment bound along weakly convergent finite measures `μs → μ`, then `g`
is `μ`-integrable and `∫ g ∂μs i → ∫ g ∂μ`. -/
lemma tendsto_integral_of_continuous_of_sq_bound {α ι : Type*} {L : Filter ι} [L.NeBot]
    [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α]
    {μs : ι → FiniteMeasure α} {μ : FiniteMeasure α} (h : Tendsto μs L (𝓝 μ))
    {g : α → ℝ} (hg : Continuous g) {C : ℝ≥0}
    (hC : ∀ᶠ i in L, ∫⁻ x, ENNReal.ofReal ((g x) ^ 2) ∂(μs i : Measure α) ≤ C) :
    Integrable g (μ : Measure α) ∧
      Tendsto (fun i ↦ ∫ x, g x ∂(μs i : Measure α)) L
        (𝓝 (∫ x, g x ∂(μ : Measure α))) := by
  let gpos : α → ℝ≥0 := fun x ↦ Real.toNNReal (g x)
  let gneg : α → ℝ≥0 := fun x ↦ Real.toNNReal (-g x)
  have hgpos_cont : Continuous gpos := continuous_real_toNNReal.comp hg
  have hgneg_cont : Continuous gneg := continuous_real_toNNReal.comp hg.neg
  have hsq_pos : ∀ x, (gpos x : ℝ≥0∞) ^ 2 ≤ ENNReal.ofReal ((g x) ^ 2) := fun x ↦ by
    change (ENNReal.ofReal (g x)) ^ 2 ≤ ENNReal.ofReal ((g x) ^ 2)
    by_cases hx : 0 ≤ g x
    · rw [← ENNReal.ofReal_pow hx]
    · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hx), zero_pow (by norm_num)]; exact bot_le
  have hsq_neg : ∀ x, (gneg x : ℝ≥0∞) ^ 2 ≤ ENNReal.ofReal ((g x) ^ 2) := fun x ↦ by
    change (ENNReal.ofReal (-g x)) ^ 2 ≤ ENNReal.ofReal ((g x) ^ 2)
    by_cases hx : 0 ≤ -g x
    · rw [← ENNReal.ofReal_pow hx, neg_sq]
    · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hx), zero_pow (by norm_num)]; exact bot_le
  have hCpos :
      ∀ᶠ i in L, ∫⁻ x, (gpos x : ℝ≥0∞) ^ 2 ∂(μs i : Measure α) ≤ C := by
    filter_upwards [hC] with i hi
    exact (lintegral_mono hsq_pos).trans hi
  have hCneg :
      ∀ᶠ i in L, ∫⁻ x, (gneg x : ℝ≥0∞) ^ 2 ∂(μs i : Measure α) ≤ C := by
    filter_upwards [hC] with i hi
    exact (lintegral_mono hsq_neg).trans hi
  have hlim_pos := TauCeti.tendsto_lintegral_of_sq_bound hgpos_cont h hCpos
  have hlim_neg := TauCeti.tendsto_lintegral_of_sq_bound hgneg_cont h hCneg
  have hlin_fin : ∀ (ν : FiniteMeasure α) (f : α → ℝ≥0),
      ∫⁻ x, (f x : ℝ≥0∞) ^ 2 ∂(ν : Measure α) ≤ C →
      ∫⁻ x, (f x : ℝ≥0∞) ∂(ν : Measure α) < ⊤ := by
    intro ν f hf
    have hpt : ∀ x, (f x : ℝ≥0∞) ≤ 1 + (f x : ℝ≥0∞) ^ 2 := fun x ↦ by
      rcases le_total (f x : ℝ≥0∞) 1 with h1 | h1
      · exact h1.trans le_self_add
      · calc (f x : ℝ≥0∞) = (f x : ℝ≥0∞) * 1 := (mul_one _).symm
          _ ≤ (f x : ℝ≥0∞) * (f x : ℝ≥0∞) := by gcongr
          _ = (f x : ℝ≥0∞) ^ 2 := (sq _).symm
          _ ≤ 1 + (f x : ℝ≥0∞) ^ 2 := le_add_self
    calc ∫⁻ x, (f x : ℝ≥0∞) ∂(ν : Measure α)
        ≤ ∫⁻ x, (1 + (f x : ℝ≥0∞) ^ 2) ∂(ν : Measure α) := lintegral_mono hpt
      _ = ∫⁻ _x, (1 : ℝ≥0∞) ∂(ν : Measure α) +
            ∫⁻ x, (f x : ℝ≥0∞) ^ 2 ∂(ν : Measure α) :=
          lintegral_add_left measurable_const _
      _ ≤ (ν : Measure α) univ + C := by
            rw [lintegral_one]; exact add_le_add le_rfl hf
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨measure_lt_top _ _, ENNReal.coe_lt_top⟩
  have hμ_sq_pos : ∫⁻ x, (gpos x : ℝ≥0∞) ^ 2 ∂(μ : Measure α) ≤ C := by
    let f2 : α → ℝ≥0 := fun x ↦ gpos x ^ 2
    have hf2 : Continuous f2 := hgpos_cont.pow 2
    have hle := lintegral_le_of_tendsto_finiteMeasure h hf2 (by
      filter_upwards [hCpos] with i hi
      simpa only [f2, ENNReal.coe_pow] using hi)
    simpa only [f2, ENNReal.coe_pow] using hle
  have hμ_sq_neg : ∫⁻ x, (gneg x : ℝ≥0∞) ^ 2 ∂(μ : Measure α) ≤ C := by
    let f2 : α → ℝ≥0 := fun x ↦ gneg x ^ 2
    have hf2 : Continuous f2 := hgneg_cont.pow 2
    have hle := lintegral_le_of_tendsto_finiteMeasure h hf2 (by
      filter_upwards [hCneg] with i hi
      simpa only [f2, ENNReal.coe_pow] using hi)
    simpa only [f2, ENNReal.coe_pow] using hle
  have hμ_pos_lt :
      ∫⁻ x, (gpos x : ℝ≥0∞) ∂(μ : Measure α) < ⊤ := hlin_fin μ gpos hμ_sq_pos
  have hμ_neg_lt :
      ∫⁻ x, (gneg x : ℝ≥0∞) ∂(μ : Measure α) < ⊤ := hlin_fin μ gneg hμ_sq_neg
  have hint_of_pos_neg : ∀ (ν : FiniteMeasure α),
      ∫⁻ x, (gpos x : ℝ≥0∞) ∂(ν : Measure α) < ⊤ →
      ∫⁻ x, (gneg x : ℝ≥0∞) ∂(ν : Measure α) < ⊤ →
      Integrable g (ν : Measure α) ∧
        ∫ x, g x ∂(ν : Measure α) =
          (∫⁻ x, (gpos x : ℝ≥0∞) ∂(ν : Measure α)).toReal -
            (∫⁻ x, (gneg x : ℝ≥0∞) ∂(ν : Measure α)).toReal := by
    intro ν hp hn
    have hnorm :
        ∀ x, ‖g x‖ₑ ≤ (gpos x : ℝ≥0∞) + (gneg x : ℝ≥0∞) := fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs]
      by_cases hx : 0 ≤ g x
      · rw [abs_of_nonneg hx]
        exact le_trans le_rfl le_self_add
      · rw [abs_of_neg (lt_of_not_ge hx)]
        exact le_trans le_rfl le_add_self
    have hint_g : Integrable g (ν : Measure α) := by
      refine ⟨hg.aestronglyMeasurable, ?_⟩
      calc ∫⁻ x, ‖g x‖ₑ ∂(ν : Measure α)
          ≤ ∫⁻ x, ((gpos x : ℝ≥0∞) + (gneg x : ℝ≥0∞)) ∂(ν : Measure α) :=
            lintegral_mono hnorm
        _ = (∫⁻ x, (gpos x : ℝ≥0∞) ∂(ν : Measure α)) +
              (∫⁻ x, (gneg x : ℝ≥0∞) ∂(ν : Measure α)) :=
            lintegral_add_left (hgpos_cont.measurable.coe_nnreal_ennreal) _
        _ < ⊤ := ENNReal.add_lt_top.2 ⟨hp, hn⟩
    refine ⟨hint_g, ?_⟩
    have hpos_int : Integrable (fun x ↦ (gpos x : ℝ)) (ν : Measure α) := by
      refine ⟨(NNReal.continuous_coe.comp hgpos_cont).aestronglyMeasurable, ?_⟩
      change ∫⁻ x, ‖(gpos x : ℝ)‖ₑ ∂(ν : Measure α) < ⊤
      simpa [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (NNReal.coe_nonneg _),
        ENNReal.ofReal_coe_nnreal] using hp
    have hneg_int : Integrable (fun x ↦ (gneg x : ℝ)) (ν : Measure α) := by
      refine ⟨(NNReal.continuous_coe.comp hgneg_cont).aestronglyMeasurable, ?_⟩
      change ∫⁻ x, ‖(gneg x : ℝ)‖ₑ ∂(ν : Measure α) < ⊤
      simpa [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (NNReal.coe_nonneg _),
        ENNReal.ofReal_coe_nnreal] using hn
    have hsplit : g = fun x ↦ (gpos x : ℝ) - (gneg x : ℝ) := by
      ext x; simp only [gpos, gneg, Real.coe_toNNReal']
      rcases le_total 0 (g x) with hx | hx
      · rw [max_eq_left hx, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right hx, max_eq_left (by linarith), zero_sub, neg_neg]
    have heq_pos : ∫ x, (gpos x : ℝ) ∂(ν : Measure α) =
        (∫⁻ x, (gpos x : ℝ≥0∞) ∂(ν : Measure α)).toReal := by
      have h1 := integral_eq_lintegral_of_nonneg_ae (μ := (ν : Measure α))
        (.of_forall fun x ↦ NNReal.coe_nonneg (gpos x))
        (NNReal.continuous_coe.comp hgpos_cont).aestronglyMeasurable
      simpa [ENNReal.ofReal_coe_nnreal] using h1
    have heq_neg : ∫ x, (gneg x : ℝ) ∂(ν : Measure α) =
        (∫⁻ x, (gneg x : ℝ≥0∞) ∂(ν : Measure α)).toReal := by
      have h1 := integral_eq_lintegral_of_nonneg_ae (μ := (ν : Measure α))
        (.of_forall fun x ↦ NNReal.coe_nonneg (gneg x))
        (NNReal.continuous_coe.comp hgneg_cont).aestronglyMeasurable
      simpa [ENNReal.ofReal_coe_nnreal] using h1
    conv_lhs => rw [hsplit]
    rw [integral_sub hpos_int hneg_int, heq_pos, heq_neg]
  have hμ_res := hint_of_pos_neg μ hμ_pos_lt hμ_neg_lt
  refine ⟨hμ_res.1, ?_⟩
  have htend_sub :
      Tendsto (fun i ↦ (∫⁻ x, (gpos x : ℝ≥0∞) ∂(μs i : Measure α)).toReal -
        (∫⁻ x, (gneg x : ℝ≥0∞) ∂(μs i : Measure α)).toReal) L
        (𝓝 ((∫⁻ x, (gpos x : ℝ≥0∞) ∂(μ : Measure α)).toReal -
          (∫⁻ x, (gneg x : ℝ≥0∞) ∂(μ : Measure α)).toReal)) :=
    (ENNReal.tendsto_toReal hμ_pos_lt.ne |>.comp hlim_pos).sub
      (ENNReal.tendsto_toReal hμ_neg_lt.ne |>.comp hlim_neg)
  rw [hμ_res.2]
  refine htend_sub.congr' ?_
  filter_upwards [hCpos, hCneg] with i hip hin
  exact (hint_of_pos_neg (μs i) (hlin_fin (μs i) gpos hip) (hlin_fin (μs i) gneg hin)).2.symm

/-- Portmanteau persistence of closed probability-`1` events along weakly convergent probability
measures. -/
lemma measure_isClosed_eq_one_of_tendsto_prob {α ι : Type*} {L : Filter ι} [L.NeBot]
    [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α] [HasOuterApproxClosed α]
    {μs : ι → ProbabilityMeasure α} {μ : ProbabilityMeasure α} (h : Tendsto μs L (𝓝 μ))
    {F : Set α} (hF : IsClosed F)
    (h1 : ∀ᶠ i in L, (μs i : Measure α) F = 1) :
    (μ : Measure α) F = 1 := by
  have hle : (μ : Measure α) F ≤ 1 := by
    simpa [measure_univ] using measure_mono (μ := (μ : Measure α)) (Set.subset_univ F)
  have hge : (1 : ℝ≥0∞) ≤ (μ : Measure α) F := by
    have hsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hF
    have hlim1 : (L.limsup fun i ↦ (μs i : Measure α) F) = 1 := by
      have ht : Tendsto (fun i ↦ (μs i : Measure α) F) L (𝓝 (1 : ℝ≥0∞)) :=
        tendsto_const_nhds.congr' (h1.mono fun _ hi ↦ hi.symm)
      exact ht.limsup_eq
    rwa [hlim1] at hsup
  exact le_antisymm hle hge

end PathSpaceAndGeneralHelpers

section PreLimitMapAndTightness

/-- Extract a nonnegative exponential-growth bound `|u₀ x| ≤ C₀ * exp (lam * |x|)` at any rate
`lam > 0` from tempered decay `∀ lam > 0, ∃ C, ∀ x, |u₀ x| * exp (-lam * |x|) ≤ C`. -/
lemma exists_exp_bound_of_tempered {u₀ : ℝ → ℝ}
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ x : ℝ, |u₀ x| ≤ C₀ * exp (lam * |x|) := by
  obtain ⟨C, hC⟩ := hu₀_tem lam hlam
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  have h1 : |u₀ x| * exp (-lam * |x|) ≤ max C 0 := (hC x).trans (le_max_left _ _)
  have hmul := mul_le_mul_of_nonneg_right h1 (exp_pos (lam * |x|)).le
  have hexp : exp (-lam * |x|) * exp (lam * |x|) = 1 := by
    rw [← exp_add]; simp
  rw [mul_assoc, hexp, mul_one] at hmul
  exact hmul

/-- Canonical pre-limit random element on `ShigaPathSpace` encoding all unit-width space-time boxes
`[0, T + 1] × [k, k + 1]` of `shigaInterpZ` and all unit-time Donsker walk blocks. -/
def shigaCanonMap (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ)
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hh_meas : ∀ k, Measurable (h k)) (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    (n : ℕ) (ω : ShigaCoin) : ShigaPathSpace :=
  (fun idx ↦ shigaBoxMap γ u₀ b h M_h (idx.1 + 1) (idx.2 : ℝ) ((idx.2 : ℝ) + 1) n
      hu₀_cont hu₀_nn hh_meas hh_bdd ω,
    fun idx ↦ shigaBlockFamily b M_h n idx ω)

@[simp] lemma shigaCanonMap_fst (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ)
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hh_meas : ∀ k, Measurable (h k)) (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    (n : ℕ) (ω : ShigaCoin) (idx : ShigaBoxIdx) :
    (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω).1 idx =
      shigaBoxMap γ u₀ b h M_h (idx.1 + 1) (idx.2 : ℝ) ((idx.2 : ℝ) + 1) n
        hu₀_cont hu₀_nn hh_meas hh_bdd ω := rfl

@[simp] lemma shigaCanonMap_snd (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ)
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hh_meas : ∀ k, Measurable (h k)) (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    (n : ℕ) (ω : ShigaCoin) (idx : ShigaWalkIdx) :
    (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω).2 idx =
      shigaBlockFamily b M_h n idx ω := rfl

lemma measurable_shigaBlockFamily (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n : ℕ) (idx : ShigaWalkIdx) :
    Measurable (shigaBlockFamily b M_h n idx) := by
  rcases idx with ⟨k, m, c⟩
  cases c
  · exact measurable_shigaBetaBlock b M_h n k m
  · exact measurable_shigaWBlock b M_h n k m

lemma measurable_shigaCanonMap (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ)
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hh_meas : ∀ k, Measurable (h k)) (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    (n : ℕ) :
    Measurable (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n) := by
  refine Measurable.prodMk ?_ ?_
  · refine Measurable.of_eval fun idx ↦ ContinuousMap.measurable_iff_eval.2 fun p ↦ ?_
    exact measurable_shigaBoxMap_eval γ u₀ b h M_h (idx.1 + 1) (idx.2 : ℝ)
      ((idx.2 : ℝ) + 1) n hu₀_cont hu₀_nn hh_meas hh_bdd p
  · exact Measurable.of_eval fun idx ↦ measurable_shigaBlockFamily b M_h n idx

/-- Pushforward law of `shigaCanonMap ... n` on `ShigaPathSpace`. -/
def shigaCanonLaw (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ)
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hh_meas : ∀ k, Measurable (h k)) (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    (n : ℕ) : Measure ShigaPathSpace :=
  shigaCoinMeasure.map (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n)

instance isProbabilityMeasure_shigaCanonLaw (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ)
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hh_meas : ∀ k, Measurable (h k)) (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    (n : ℕ) :
    IsProbabilityMeasure (shigaCanonLaw γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n) :=
  ⟨by
    rw [shigaCanonLaw, Measure.map_apply
      (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n)
      MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

lemma shigaBoxMap_apply_zero_zero (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (T : ℕ) (a b_end : ℝ) (n : ℕ)
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hh_meas : ∀ k, Measurable (h k)) (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    (ω : ShigaCoin) :
    shigaBoxMap γ u₀ b h M_h T a b_end n hu₀_cont hu₀_nn hh_meas hh_bdd ω (0, 0) = 0 := by
  rw [shigaBoxMap_apply]
  have ht0 : (⟨(T : ℝ) * ((0 : unitInterval) : ℝ),
      mul_nonneg (Nat.cast_nonneg T) (0 : unitInterval).2.1⟩ : ℝ≥0) = (0 : ℝ≥0) :=
    NNReal.eq (by change (T : ℝ) * 0 = 0; ring)
  rw [ht0]
  exact shigaInterpZ_zero γ u₀ b h M_h n ω _

lemma ennreal_nnnorm_continuousMap_eq_iSup {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : C(X, ℝ)) :
    (‖f‖₊ : ℝ≥0∞) = ⨆ p : X, ENNReal.ofReal |f p| := by
  have hle : (⨆ p : X, ENNReal.ofReal |f p|) ≤ (‖f‖₊ : ℝ≥0∞) := by
    refine iSup_le fun p ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm p)
  have hge : (‖f‖₊ : ℝ≥0∞) ≤ ⨆ p : X, ENNReal.ofReal |f p| := by
    set S : ℝ≥0∞ := ⨆ p : X, ENNReal.ofReal |f p|
    have hStop : S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ← ENNReal.ofReal_toReal hStop]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (ContinuousMap.norm_le f ENNReal.toReal_nonneg).2 fun p ↦ ?_
    rw [Real.norm_eq_abs]
    have hp : ENNReal.ofReal |f p| ≤ S := le_iSup (fun q : X ↦ ENNReal.ofReal |f q|) p
    exact (ENNReal.ofReal_le_iff_le_toReal hStop).1 hp
  exact le_antisymm hge hle

/-- Uniform `L^{26}` supremum moment bound on every unit-width box `(T, k)` with explicit
exponential spatial weight `exp (26 * lam * |k|)`. -/
theorem shigaBoxMap_norm_pow26_lintegral_bound
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    (T : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ C_box : ℝ, 0 ≤ C_box ∧
      ∀ (k : ℤ) (n : ℕ),
        ∫⁻ ω, (‖shigaBoxMap γ u₀ b h M_h (T + 1) (k : ℝ) ((k : ℝ) + 1) n
            hu₀_cont hu₀_nn hh_meas
            (abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum) ω‖₊ : ℝ≥0∞) ^ (26 : ℕ)
            ∂shigaCoinMeasure ≤
          ENNReal.ofReal (C_box * exp (26 * lam * |(k : ℝ)|)) := by
  have hh_bdd := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨C₀, hC₀0, hu₀_exp⟩ := exists_exp_bound_of_tempered hu₀_tem hlam
  obtain ⟨C_inc, hCinc0, hCinc⟩ := shigaBoxMap_edist_lintegral_bound hγ₁ hγ₂ hu₀_cont
    hu₀_nn hlam hC₀0 hu₀_exp b hh_meas hh_summ hh_sum (T + 1)
  set D : ℝ := (2 : ℝ) ^ (26 : ℝ) *
    ((4 : ℝ) ^ (26 : ℝ) * 4 / (1 - (2 : ℝ) ^ ((2 - (3 : ℝ)) / (26 : ℝ))) ^ (26 : ℝ))
  have hden_pos : 0 < 1 - (2 : ℝ) ^ ((2 - (3 : ℝ)) / (26 : ℝ)) := by
    have hlt : (2 : ℝ) ^ ((2 - (3 : ℝ)) / (26 : ℝ)) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    rw [Real.rpow_zero] at hlt
    linarith
  have hD0 : 0 ≤ D := by positivity
  set C_box : ℝ := D * (2 * C_inc * (((T + 1 : ℕ) : ℝ) ^ 3 + 1) * exp (26 * lam))
  refine ⟨C_box, by positivity, fun k n ↦ ?_⟩
  let X : ShigaCoin → C(unitInterval × unitInterval, ℝ) :=
    shigaBoxMap γ u₀ b h M_h (T + 1) (k : ℝ) ((k : ℝ) + 1) n
      hu₀_cont hu₀_nn hh_meas hh_bdd
  have hX_ae : ∀ p, AEMeasurable (fun ω ↦ X ω p) shigaCoinMeasure := fun p ↦
    (measurable_shigaBoxMap_eval γ u₀ b h M_h (T + 1) (k : ℝ) ((k : ℝ) + 1) n
      hu₀_cont hu₀_nn hh_meas hh_bdd p).aemeasurable
  have hmax : max |(k : ℝ)| |(k : ℝ) + 1| ≤ |(k : ℝ)| + 1 := by
    refine max_le (le_add_of_nonneg_right zero_le_one) ?_
    simpa [abs_one] using abs_add_le (k : ℝ) 1
  set Ck : ℝ := 2 * C_inc * (((T + 1 : ℕ) : ℝ) ^ 3 + 1) *
    exp (26 * lam * (|(k : ℝ)| + 1))
  have hCk0 : 0 ≤ Ck := by positivity
  have hinc : ∀ p₁ p₂ : unitInterval × unitInterval,
      ∫⁻ ω, edist (X ω p₁) (X ω p₂) ^ (26 : ℝ) ∂shigaCoinMeasure ≤
        ENNReal.ofReal Ck * ENNReal.ofReal (dist p₁ p₂) ^ (3 : ℝ) := by
    intro p₁ p₂
    refine (hCinc (k : ℝ) ((k : ℝ) + 1) n p₁ p₂).trans ?_
    have hdiff : |(k : ℝ) + 1 - (k : ℝ)| ^ 6 = 1 := by norm_num
    rw [hdiff]
    dsimp only [Ck]
    gcongr
  have hchain := dyadic_chaining_2d_sup_lintegral hX_ae
    (q := 26) (β := 3) (C := Ck) (by norm_num) (by norm_num) hCk0 hinc
  have hzero : ∫⁻ ω, ENNReal.ofReal |X ω (0, 0)| ^ (26 : ℝ) ∂shigaCoinMeasure = 0 := by
    have hpt : ∀ ω, ENNReal.ofReal |X ω (0, 0)| ^ (26 : ℝ) = 0 := fun ω ↦ by
      have h0 : X ω (0, 0) = 0 :=
        shigaBoxMap_apply_zero_zero γ u₀ b h M_h (T + 1) (k : ℝ) ((k : ℝ) + 1) n
          hu₀_cont hu₀_nn hh_meas hh_bdd ω
      rw [h0, abs_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
    simp [hpt]
  rw [hzero, zero_add] at hchain
  have hlhs : ∫⁻ ω, (‖X ω‖₊ : ℝ≥0∞) ^ (26 : ℕ) ∂shigaCoinMeasure =
      ∫⁻ ω, (⨆ p : unitInterval × unitInterval, ENNReal.ofReal |X ω p|) ^ (26 : ℝ)
        ∂shigaCoinMeasure := by
    refine lintegral_congr fun ω ↦ ?_
    rw [ennreal_nnnorm_continuousMap_eq_iSup,
      show (26 : ℝ) = ((26 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  rw [hlhs]
  refine hchain.trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp :
      exp (26 * lam * (|(k : ℝ)| + 1)) = exp (26 * lam) * exp (26 * lam * |(k : ℝ)|) := by
    rw [mul_add, mul_one, add_comm, exp_add]
  simp only [C_box, D, Ck, hexp]
  ring_nf
  exact le_rfl

/-- Coordinate-wise tightness of the `(T, k)` box pushforward laws on `C(I × I, ℝ)`. -/
lemma isTightMeasureSet_shigaBox_coord
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h) (idx : ShigaBoxIdx) :
    IsTightMeasureSet
      ((fun μ : Measure ShigaPathSpace ↦ μ.map (fun z ↦ z.1 idx)) ''
        Set.range (shigaCanonLaw γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas
          (abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum))) := by
  have hh_bdd := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  rcases idx with ⟨T, k⟩
  obtain ⟨C₀, hC₀0, hu₀_exp⟩ :=
    exists_exp_bound_of_tempered hu₀_tem (lam := 1) zero_lt_one
  obtain ⟨C_inc, hCinc0, hCinc⟩ := shigaBoxMap_edist_lintegral_bound hγ₁ hγ₂ hu₀_cont
    hu₀_nn zero_lt_one hC₀0 hu₀_exp b hh_meas hh_summ hh_sum (T + 1)
  obtain ⟨C_box, hCbox0, hCbox⟩ :=
    shigaBoxMap_norm_pow26_lintegral_bound hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem b
      hh_meas hh_summ hh_sum T (lam := 1) zero_lt_one
  let X : ℕ → ShigaCoin → C(unitInterval × unitInterval, ℝ) := fun n ↦
    shigaBoxMap γ u₀ b h M_h (T + 1) (k : ℝ) ((k : ℝ) + 1) n
      hu₀_cont hu₀_nn hh_meas hh_bdd
  have hX_meas : ∀ n, Measurable (X n) := fun n ↦
    ContinuousMap.measurable_iff_eval.2 fun p ↦
      measurable_shigaBoxMap_eval γ u₀ b h M_h (T + 1) (k : ℝ) ((k : ℝ) + 1) n
        hu₀_cont hu₀_nn hh_meas hh_bdd p
  have hmap_eq : ∀ n,
      (shigaCanonLaw γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n).map
        (fun z : ShigaPathSpace ↦ z.1 (T, k)) = shigaCoinMeasure.map (X n) := fun n ↦ by
    unfold shigaCanonLaw
    rw [Measure.map_map (g := fun z : ShigaPathSpace ↦ z.1 (T, k))
      ((measurable_pi_apply (T, k)).comp measurable_fst)
      (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n)]
    rfl
  refine TauCeti.isTightMeasureSet_of_map_eval_of_continuity_modulus (D := Set.univ) dense_univ
    ?_ ?_
  · intro p _
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    set B : ℝ := C_box * exp (26 * 1 * |(k : ℝ)|)
    have hB0 : 0 ≤ B := by positivity
    obtain ⟨ε₀, hε₀_pos, hε₀_le⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    have hε₀_posR : (0 : ℝ) < (ε₀ : ℝ) := NNReal.coe_pos.2 (ENNReal.coe_pos.1 hε₀_pos)
    let R : ℝ := max 1 (B / (ε₀ : ℝ))
    have hR1 : 1 ≤ R := le_max_left _ _
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    refine ⟨Set.Icc (-R) R, isCompact_Icc, ?_⟩
    rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
    dsimp only
    rw [hmap_eq n, Measure.map_map (ContinuousMap.measurable_eval p) (hX_meas n),
      Measure.map_apply ((ContinuousMap.measurable_eval p).comp (hX_meas n))
        isClosed_Icc.measurableSet.compl]
    have hsub :
        ((fun γ : C(unitInterval × unitInterval, ℝ) ↦ γ p) ∘ X n) ⁻¹'
            (Set.Icc (-R) R)ᶜ ⊆
          {ω | ENNReal.ofReal R ≤ (‖X n ω‖₊ : ℝ≥0∞) ^ (26 : ℕ)} := by
      intro ω hω
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, Function.comp_apply,
        not_and_or, not_le] at hω
      have hgt : R < |X n ω p| := by
        rcases hω with hlt | hlt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact hlt
      have hle_norm : R ≤ ‖X n ω‖ :=
        hgt.le.trans (by simpa [Real.norm_eq_abs] using (X n ω).norm_coe_le_norm p)
      have hle_pow : R ≤ ‖X n ω‖ ^ (26 : ℕ) := by
        calc R ≤ R ^ (26 : ℕ) := le_self_pow₀ hR1 (by norm_num)
          _ ≤ ‖X n ω‖ ^ (26 : ℕ) := pow_le_pow_left₀ hRpos.le hle_norm 26
      calc ENNReal.ofReal R
          ≤ ENNReal.ofReal (‖X n ω‖ ^ (26 : ℕ)) := ENNReal.ofReal_le_ofReal hle_pow
        _ = (‖X n ω‖₊ : ℝ≥0∞) ^ (26 : ℕ) := by
            rw [ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    have hmeas_pow : AEMeasurable
        (fun ω ↦ (‖X n ω‖₊ : ℝ≥0∞) ^ (26 : ℕ)) shigaCoinMeasure :=
      ((continuous_nnNorm.measurable.comp (hX_meas n)).coe_nnreal_ennreal.pow_const
        26).aemeasurable
    have hmarkov := mul_meas_ge_le_lintegral₀ hmeas_pow (ENNReal.ofReal R)
    have hRposE : (0 : ℝ≥0∞) < ENNReal.ofReal R := ENNReal.ofReal_pos.2 hRpos
    calc shigaCoinMeasure
          (((fun γ : C(unitInterval × unitInterval, ℝ) ↦ γ p) ∘ X n) ⁻¹'
            (Set.Icc (-R) R)ᶜ)
        ≤ shigaCoinMeasure
            {ω | ENNReal.ofReal R ≤ (‖X n ω‖₊ : ℝ≥0∞) ^ (26 : ℕ)} :=
          measure_mono hsub
      _ ≤ (ENNReal.ofReal R)⁻¹ *
            ∫⁻ ω, (‖X n ω‖₊ : ℝ≥0∞) ^ (26 : ℕ) ∂shigaCoinMeasure := by
          calc _ = (ENNReal.ofReal R)⁻¹ * (ENNReal.ofReal R *
                shigaCoinMeasure
                  {ω | ENNReal.ofReal R ≤ (‖X n ω‖₊ : ℝ≥0∞) ^ (26 : ℕ)}) := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel hRposE.ne' ENNReal.ofReal_ne_top,
                  one_mul]
            _ ≤ _ := by gcongr
      _ ≤ (ENNReal.ofReal R)⁻¹ * ENNReal.ofReal B := by
          gcongr; exact hCbox k n
      _ = ENNReal.ofReal (R⁻¹ * B) := by
          rw [← ENNReal.ofReal_inv_of_pos hRpos, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (ε₀ : ℝ) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [inv_mul_eq_div, div_le_iff₀ hRpos]
          have hBR : B / (ε₀ : ℝ) ≤ R := le_max_right _ _
          have h1 := mul_le_mul_of_nonneg_left hBR hε₀_posR.le
          rw [mul_div_cancel₀ B hε₀_posR.ne'] at h1
          exact h1
      _ ≤ ε := by rw [ENNReal.ofReal_coe_nnreal]; exact hε₀_le.le
  · intro η hη ε hε
    set Ck : ℝ := 2 * C_inc * (((T + 1 : ℕ) : ℝ) ^ 3 + |(k : ℝ) + 1 - (k : ℝ)| ^ 6) *
      exp (26 * 1 * max |(k : ℝ)| |(k : ℝ) + 1|)
    have hCk0 : 0 ≤ Ck := by positivity
    set A : ℝ := (4 : ℝ) ^ (26 : ℝ) * (4 * Ck) /
      (η ^ (26 : ℝ) * (1 - (2 : ℝ) ^ ((2 - (3 : ℝ)) / (26 : ℝ))) ^ (26 : ℝ))
    have hden_pos : 0 < 1 - (2 : ℝ) ^ ((2 - (3 : ℝ)) / (26 : ℝ)) := by
      have hlt : (2 : ℝ) ^ ((2 - (3 : ℝ)) / (26 : ℝ)) < (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      rw [Real.rpow_zero] at hlt
      linarith
    have hA0 : 0 ≤ A := by positivity
    obtain ⟨ε₀, hε₀_pos, hε₀_le⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    have hε₀_posR : (0 : ℝ) < (ε₀ : ℝ) := NNReal.coe_pos.2 (ENNReal.coe_pos.1 hε₀_pos)
    have htend :
        Tendsto (fun m : ℕ ↦ A * ((2 : ℝ) ^ (2 - (3 : ℝ))) ^ m) atTop (𝓝 0) := by
      have h2 : (2 : ℝ) ^ (2 - (3 : ℝ)) = (1 / 2 : ℝ) := by
        rw [show (2 - (3 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]; norm_num
      rw [h2]
      simpa [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul A
    obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hε₀_posR)).exists
    refine ⟨(2 : ℝ)⁻¹ ^ m, by positivity, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    dsimp only
    rw [hmap_eq n]
    let S_osc : C(unitInterval × unitInterval, ℝ) → ℝ≥0∞ :=
      fun γ ↦ (4 * ∑' r : ℕ, edgeOscE γ (m + r)) ^ (26 : ℝ)
    have hS_meas : Measurable S_osc := by
      have hedge : ∀ k : ℕ, Measurable (fun γ : C(unitInterval × unitInterval, ℝ) ↦
          edgeOscE γ k) := fun k ↦ by
        have hed : ∀ p₁ p₂ : unitInterval × unitInterval,
            Measurable (fun γ : C(unitInterval × unitInterval, ℝ) ↦
              edist (γ p₁) (γ p₂)) :=
          fun p₁ p₂ ↦ continuous_edist.measurable.comp
            ((ContinuousMap.measurable_eval p₁).prodMk (ContinuousMap.measurable_eval p₂))
        have hsup : ∀ (s : Finset ℕ)
            (F : ℕ → C(unitInterval × unitInterval, ℝ) → ℝ≥0∞),
            (∀ i ∈ s, Measurable (F i)) → Measurable (fun γ ↦ s.sup fun i ↦ F i γ) := by
          intro s
          refine Finset.induction_on s (fun _ _ ↦ by simp) ?_
          intro a s ha ih F hF
          have heq : (fun γ ↦ (insert a s).sup fun i ↦ F i γ) =
              fun γ ↦ F a γ ⊔ s.sup fun i ↦ F i γ := by
            ext γ; exact Finset.sup_insert
          rw [heq]
          exact (hF a (Finset.mem_insert_self a s)).sup
            (ih F fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
        have h1 := hsup (Finset.range (2 ^ k))
          (fun i γ ↦ (Finset.range (2 ^ k + 1)).sup fun j ↦
            edist (γ (dyadicCoord k i, dyadicCoord k j))
              (γ (dyadicCoord k (i + 1), dyadicCoord k j)))
          (fun i _ ↦ hsup _ _ fun j _ ↦ hed _ _)
        have h2 := hsup (Finset.range (2 ^ k + 1))
          (fun i γ ↦ (Finset.range (2 ^ k)).sup fun j ↦
            edist (γ (dyadicCoord k i, dyadicCoord k j))
              (γ (dyadicCoord k i, dyadicCoord k (j + 1))))
          (fun i _ ↦ hsup _ _ fun j _ ↦ hed _ _)
        exact h1.sup h2
      exact ((Measurable.tsum fun r ↦ hedge (m + r)).const_mul 4).pow_const (26 : ℝ)
    let T_osc : Set C(unitInterval × unitInterval, ℝ) :=
      {γ | ENNReal.ofReal (η ^ (26 : ℝ)) ≤ S_osc γ}
    have hT_meas : MeasurableSet T_osc := measurableSet_le measurable_const hS_meas
    have hsub_osc :
        {γ : C(unitInterval × unitInterval, ℝ) |
          ∃ p₁ p₂ : unitInterval × unitInterval,
            dist p₁ p₂ < (2 : ℝ)⁻¹ ^ m ∧ η ≤ dist (γ p₁) (γ p₂)} ⊆ T_osc := by
      rintro γ ⟨p₁, p₂, hdist, hosc⟩
      simp only [T_osc, S_osc, Set.mem_ofPred_eq]
      rw [← ENNReal.ofReal_rpow_of_pos hη]
      refine ENNReal.rpow_le_rpow ?_ (by norm_num : (0 : ℝ) ≤ 26)
      calc ENNReal.ofReal η ≤ ENNReal.ofReal (dist (γ p₁) (γ p₂)) :=
            ENNReal.ofReal_le_ofReal hosc
        _ = edist (γ p₁) (γ p₂) := (edist_dist _ _).symm
        _ ≤ 4 * ∑' r : ℕ, edgeOscE γ (m + r) := edist_le_four_tsum_edgeOscE γ hdist.le
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := shigaCoinMeasure)
      (hS_meas.comp (hX_meas n)).aemeasurable (ENNReal.ofReal (η ^ (26 : ℝ)))
    have hηq_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (η ^ (26 : ℝ)) :=
      ENNReal.ofReal_pos.2 (by positivity)
    have hlin := lintegral_rpow_four_tsum_edgeOscE_le
      (fun p ↦ ((ContinuousMap.measurable_eval p).comp (hX_meas n)).aemeasurable)
      (q := 26) (β := 3) (C := Ck) (by norm_num) (by norm_num) hCk0
      (fun p₁ p₂ ↦ hCinc (k : ℝ) ((k : ℝ) + 1) n p₁ p₂) m
    calc (shigaCoinMeasure.map (X n))
          {γ | ∃ p₁ p₂ : unitInterval × unitInterval,
            dist p₁ p₂ < (2 : ℝ)⁻¹ ^ m ∧ η ≤ dist (γ p₁) (γ p₂)}
        ≤ (shigaCoinMeasure.map (X n)) T_osc := measure_mono hsub_osc
      _ = shigaCoinMeasure (X n ⁻¹' T_osc) := Measure.map_apply (hX_meas n) hT_meas
      _ ≤ (ENNReal.ofReal (η ^ (26 : ℝ)))⁻¹ *
            ∫⁻ ω, S_osc (X n ω) ∂shigaCoinMeasure := by
          calc shigaCoinMeasure (X n ⁻¹' T_osc)
              = (ENNReal.ofReal (η ^ (26 : ℝ)))⁻¹ *
                  (ENNReal.ofReal (η ^ (26 : ℝ)) * shigaCoinMeasure (X n ⁻¹' T_osc)) := by
                rw [← mul_assoc,
                  ENNReal.inv_mul_cancel hηq_pos.ne' ENNReal.ofReal_ne_top, one_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_left hmarkov bot_le
      _ ≤ (ENNReal.ofReal (η ^ (26 : ℝ)))⁻¹ *
            ENNReal.ofReal ((4 : ℝ) ^ (26 : ℝ) * (4 * Ck) /
              (1 - (2 : ℝ) ^ ((2 - (3 : ℝ)) / (26 : ℝ))) ^ (26 : ℝ) *
              ((2 : ℝ) ^ (2 - (3 : ℝ))) ^ m) := by gcongr
      _ = ENNReal.ofReal (A * ((2 : ℝ) ^ (2 - (3 : ℝ))) ^ m) := by
          rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; simp only [A]; ring
      _ ≤ ENNReal.ofReal (ε₀ : ℝ) := ENNReal.ofReal_le_ofReal hm.le
      _ ≤ ε := by rw [ENNReal.ofReal_coe_nnreal]; exact hε₀_le.le

/-- Canonical i.i.d. Rademacher sequence `i ↦ shigaXi i 0` used for Donsker tightness and FCLT. -/
def shigaStdXi (i : ℕ) (ω : ShigaCoin) : ℝ := shigaXi i 0 ω

lemma iIndepFun_shigaStdXi : iIndepFun shigaStdXi shigaCoinMeasure := by
  have he_inj : Function.Injective (fun i : ℕ ↦ (i, (0 : ℕ), false)) := by
    intro i₁ i₂ h; exact (Prod.mk.inj h).1
  let proj : ℕ → ShigaCoin → Bool := fun i ω ↦ ω (i, 0, false)
  have hproj_meas : ∀ i, Measurable (proj i) := fun i ↦ measurable_pi_apply (i, 0, false)
  have hproj_indep : iIndepFun proj shigaCoinMeasure := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hproj_meas]
    have hcoin : shigaCoinMeasure =
        Measure.infinitePi (fun _ : ℕ × ℕ × Bool ↦ uniformBoolMeasure) := rfl
    rw [hcoin,
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ ↦ uniformBoolMeasure) he_inj]
    refine congrArg Measure.infinitePi (funext fun i ↦ ?_)
    exact (Measure.infinitePi_map_eval (μ := fun _ : ℕ × ℕ × Bool ↦ uniformBoolMeasure)
      (i, (0 : ℕ), false)).symm
  have heq : shigaStdXi = fun i ω ↦ rademacherVal (proj i ω) := rfl
  rw [heq]
  exact hproj_indep.comp (fun _ ↦ rademacherVal) (fun _ ↦ measurable_of_countable _)

lemma identDistrib_shigaStdXi (i : ℕ) :
    IdentDistrib (shigaStdXi i) (shigaStdXi 0) shigaCoinMeasure shigaCoinMeasure := by
  have hmeas : ∀ j, Measurable (fun ω : ShigaCoin ↦ ω (j, 0, false)) :=
    fun j ↦ measurable_pi_apply (j, 0, false)
  have hmap : ∀ j, shigaCoinMeasure.map (fun ω : ShigaCoin ↦ ω (j, 0, false)) =
      uniformBoolMeasure := fun j ↦
    Measure.infinitePi_map_eval (μ := fun _ : ℕ × ℕ × Bool ↦ uniformBoolMeasure)
      (j, (0 : ℕ), false)
  have hb : IdentDistrib (fun ω : ShigaCoin ↦ ω (i, 0, false))
      (fun ω : ShigaCoin ↦ ω (0, 0, false)) shigaCoinMeasure shigaCoinMeasure :=
    ⟨(hmeas i).aemeasurable, (hmeas 0).aemeasurable, by rw [hmap i, hmap 0]⟩
  exact hb.comp (measurable_of_countable rademacherVal)

lemma memLp_shigaStdXi : MemLp (shigaStdXi 0) 2 shigaCoinMeasure :=
  MemLp.of_bound (measurable_shigaXi 0 0).aestronglyMeasurable 1
    (.of_forall fun ω ↦ by
      change |shigaXi 0 0 ω| ≤ 1
      rw [abs_shigaXi])

lemma integral_shigaStdXi : ∫ ω, shigaStdXi 0 ω ∂shigaCoinMeasure = 0 :=
  integral_shigaXi 0 0

lemma variance_shigaStdXi : Var[shigaStdXi 0; shigaCoinMeasure] = 1 := by
  unfold shigaStdXi
  rw [variance_eq_integral (measurable_shigaXi 0 0).aemeasurable, integral_shigaXi]
  simp only [sub_zero, shigaXi_sq, integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- Coordinate-wise tightness of every walk-block coordinate `z ↦ z.2 idx` on `C(I, ℝ)`. -/
lemma isTightMeasureSet_shigaWalk_coord
    {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0)) (idx : ShigaWalkIdx) :
    IsTightMeasureSet
      ((fun μ : Measure ShigaPathSpace ↦ μ.map (fun z ↦ z.2 idx)) ''
        Set.range (shigaCanonLaw γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd)) := by
  have htight := isTightMeasureSet_range_map_donskerWalk
    iIndepFun_shigaStdXi identDistrib_shigaStdXi memLp_shigaStdXi integral_shigaStdXi
  refine htight.subset ?_
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  refine ⟨shigaStepsPerUnit b M_h n, ?_⟩
  dsimp only
  unfold shigaCanonLaw
  rw [Measure.map_map (g := fun z : ShigaPathSpace ↦ z.2 idx)
    ((measurable_pi_apply idx).comp measurable_snd)
    (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n)]
  exact (identDistrib_shigaBlockFamily b M_h n idx).map_eq.symm

/-- Joint tightness of the canonical pre-limit laws `shigaCanonLaw ... n` on `ShigaPathSpace`. -/
theorem isTightMeasureSet_shigaCanonLaw
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h) :
    IsTightMeasureSet
      (Set.range (shigaCanonLaw γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas
        (abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum))) := by
  have hh_bdd := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  refine isTightMeasureSet_prod_of_fst_snd ?_ ?_
  · refine isTightMeasureSet_pi_of_eval fun idx ↦ ?_
    have himg : ((fun μ : Measure (ShigaBoxIdx → C(unitInterval × unitInterval, ℝ)) ↦
          μ.map (Function.eval idx)) ''
        ((fun μ : Measure ShigaPathSpace ↦ μ.map Prod.fst) ''
          Set.range (shigaCanonLaw γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd))) =
        ((fun μ : Measure ShigaPathSpace ↦ μ.map (fun z ↦ z.1 idx)) ''
          Set.range (shigaCanonLaw γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd)) := by
      ext ν
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
        exact ⟨_, ⟨n, rfl⟩, (Measure.map_map (measurable_pi_apply idx) measurable_fst).symm⟩
      · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
        exact ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩,
          Measure.map_map (measurable_pi_apply idx) measurable_fst⟩
    rw [himg]
    exact isTightMeasureSet_shigaBox_coord hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem b
      hh_meas hh_summ hh_sum idx
  · refine isTightMeasureSet_pi_of_eval fun idx ↦ ?_
    have himg : ((fun μ : Measure (ShigaWalkIdx → C(unitInterval, ℝ)) ↦
          μ.map (Function.eval idx)) ''
        ((fun μ : Measure ShigaPathSpace ↦ μ.map Prod.snd) ''
          Set.range (shigaCanonLaw γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd))) =
        ((fun μ : Measure ShigaPathSpace ↦ μ.map (fun z ↦ z.2 idx)) ''
          Set.range (shigaCanonLaw γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd)) := by
      ext ν
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
        exact ⟨_, ⟨n, rfl⟩, (Measure.map_map (measurable_pi_apply idx) measurable_snd).symm⟩
      · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
        exact ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩,
          Measure.map_map (measurable_pi_apply idx) measurable_snd⟩
    rw [himg]
    exact isTightMeasureSet_shigaWalk_coord hu₀_cont hu₀_nn b hh_meas hh_bdd idx

/-- **Prokhorov subsequence extraction on `ShigaPathSpace`**: extracts a limiting Borel
probability measure `P` and a strictly increasing subsequence `φ_sub` along which
`shigaCanonLaw ... (φ_sub j)` converges weakly to `P` in `ProbabilityMeasure ShigaPathSpace`,
together with the inherited uniform `L^{26}` box supremum moment bounds under `P`. -/
theorem exists_shigaLimitMeasure
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h) :
    ∃ (P : ProbabilityMeasure ShigaPathSpace) (φ_sub : ℕ → ℕ),
      StrictMono φ_sub ∧
      Tendsto (β := ProbabilityMeasure ShigaPathSpace)
        (fun j ↦ ⟨shigaCanonLaw γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas
          (abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum) (φ_sub j), inferInstance⟩)
        atTop (𝓝 P) ∧
      (∀ (T : ℕ) (lam : ℝ), 0 < lam →
        ∃ C_box : ℝ, 0 ≤ C_box ∧
          ∀ k : ℤ, ∫⁻ z, (‖z.1 (T, k)‖₊ : ℝ≥0∞) ^ (26 : ℕ)
              ∂(P : Measure ShigaPathSpace) ≤
            ENNReal.ofReal (C_box * exp (26 * lam * |(k : ℝ)|))) := by
  have hh_bdd := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  have htight := isTightMeasureSet_shigaCanonLaw hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem b
    hh_meas hh_summ hh_sum
  obtain ⟨P, φ_sub, hP_fin, hφ_mono, _hP_mass, hweak⟩ :=
    TauCeti.finite_measure_subseq_limit
      (shigaCanonLaw γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd)
      1 (fun n ↦ by simp) htight
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    have h1 := hweak (BoundedContinuousFunction.const ShigaPathSpace (1 : ℝ))
    have hreal : (P univ).toReal = 1 := by
      have h2 : (1 : ℝ) = P.real univ := by simpa using h1
      rw [← Measure.real_def, ← h2]
    have htop : P univ ≠ ⊤ := measure_ne_top P univ
    rw [← ENNReal.ofReal_toReal htop, hreal, ENNReal.ofReal_one]
  let Pprob : ProbabilityMeasure ShigaPathSpace := ⟨P, hP_prob⟩
  let μs : ℕ → ProbabilityMeasure ShigaPathSpace := fun j ↦
    ⟨shigaCanonLaw γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j), inferInstance⟩
  have htend_prob : Tendsto μs atTop (𝓝 Pprob) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro g
    simpa [μs, Pprob] using hweak g
  have htend_fin : Tendsto (fun j ↦ (μs j).toFiniteMeasure) atTop (𝓝 Pprob.toFiniteMeasure) :=
    (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds atTop).1 htend_prob
  refine ⟨Pprob, φ_sub, hφ_mono, htend_prob, fun T lam hlam ↦ ?_⟩
  obtain ⟨C_box, hCbox0, hCbox⟩ :=
    shigaBoxMap_norm_pow26_lintegral_bound hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem b
      hh_meas hh_summ hh_sum T hlam
  refine ⟨C_box, hCbox0, fun k ↦ ?_⟩
  let g : ShigaPathSpace → ℝ≥0 := fun z ↦ ‖z.1 (T, k)‖₊ ^ (26 : ℕ)
  have hg_cont : Continuous g :=
    (continuous_nnNorm.comp ((continuous_apply (T, k)).comp continuous_fst)).pow 26
  have hle : ∫⁻ z, (g z : ℝ≥0∞)
      ∂(Pprob.toFiniteMeasure : Measure ShigaPathSpace) ≤
      ENNReal.ofReal (C_box * exp (26 * lam * |(k : ℝ)|)) := by
    refine lintegral_le_of_tendsto_finiteMeasure htend_fin hg_cont (.of_forall fun j ↦ ?_)
    have hmeas_g : Measurable (fun z : ShigaPathSpace ↦ (g z : ℝ≥0∞)) :=
      hg_cont.measurable.coe_nnreal_ennreal
    change ∫⁻ z, (g z : ℝ≥0∞) ∂(shigaCanonLaw γ u₀ b h M_h hu₀_cont hu₀_nn
        hh_meas hh_bdd (φ_sub j)) ≤ _
    unfold shigaCanonLaw
    rw [lintegral_map hmeas_g
      (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j))]
    simpa [g, shigaCanonMap, ENNReal.coe_pow] using hCbox k (φ_sub j)
  have hcoe : (Pprob.toFiniteMeasure : Measure ShigaPathSpace) = (Pprob : Measure ShigaPathSpace) :=
    rfl
  rw [hcoe] at hle
  simpa [g, ENNReal.coe_pow] using hle

end PreLimitMapAndTightness

end ProbabilityTheory.Shiga
