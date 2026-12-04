/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.OptimalTransport.QuadraticallyRegularized
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.TietzeExtension

/-!
# Duality and KKT Potentials for Quadratically Regularized Optimal Transport

Existence, uniqueness, and continuous dual KKT potentials for quadratically regularized optimal
transport (QOT) of compactly supported Borel probability measures on metric spaces, via the
elementary Arzelà–Ascoli, intermediate-value, and Tietze extension argument of Lorenz, Manns,
and Meyer.

## Main declarations

* `MeasureTheory.measure_compl_support_of_isCompact_compl_eq_zero`: a Borel measure carried on a
  compact set has compact support of full measure (`μ (Measure.support μ)ᶜ = 0`).
* `MeasureTheory.exists_qot_dual_potentials`: existence of globally continuous dual potentials
  `f : X → ℝ` and `g : Y → ℝ` solving the regularized KKT marginal equations on the supports.
* `MeasureTheory.isCoupling_of_qot_dual_potentials`,
  `MeasureTheory.attains_qot_of_dual_potentials`,
  `MeasureTheory.eq_of_attains_qot_of_dual_potentials`, and
  `MeasureTheory.qot_primal_opt_and_unique_of_dual_potentials`: any pair of continuous KKT
  potentials induces a hinge-density coupling that attains `quadraticallyRegularizedTransportCost`
  and is the unique optimal coupling.
* `MeasureTheory.quadraticallyRegularizedTransportCost_eq_of_dual_potentials`: strong duality
  value formula in terms of dual potentials.
* `MeasureTheory.exists_qot_primal_opt_and_dual_potentials`: simultaneous existence and
  uniqueness of the optimal coupling and existence of continuous KKT potentials.
* `MeasureTheory.exists_dual_potentials_of_attains_qot`: every optimal coupling arises as the
  hinge-density plan of continuous KKT potentials.
-/

public section

noncomputable section

open Filter Set Topology TauCeti
open scoped ENNReal NNReal BoundedContinuousFunction

namespace MeasureTheory

universe u₁ u₂

/-! ### 1. Support Pullbacks, Measurability on Compact Supports, and Full-Measure Support -/

section SupportHelpers

private lemma nonempty_support_of_measure_compl_eq_zero {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ_supp : μ (Measure.support μ)ᶜ = 0) :
    (Measure.support μ).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  simp [hne] at hμ_supp

private lemma isProbabilityMeasure_comap_support {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ_supp : μ (Measure.support μ)ᶜ = 0) :
    IsProbabilityMeasure (μ.comap (Subtype.val : Measure.support μ → X)) := by
  refine ⟨?_⟩
  rw [comap_subtype_coe_apply Measure.isClosed_support.measurableSet, image_univ,
    Subtype.range_coe, ← add_zero (μ (Measure.support μ)), ← hμ_supp,
    measure_add_measure_compl Measure.isClosed_support.measurableSet, measure_univ]

private lemma isOpenPosMeasure_comap_support {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    (hμ_supp : μ (Measure.support μ)ᶜ = 0) :
    (μ.comap (Subtype.val : Measure.support μ → X)).IsOpenPosMeasure := by
  refine ⟨fun U hUo hUne ↦ ?_⟩
  rw [comap_subtype_coe_apply Measure.isClosed_support.measurableSet]
  obtain ⟨x, hxU⟩ := hUne
  obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hUo
  have hVpos : 0 < μ V :=
    (Measure.mem_support_iff_forall x.1).mp x.2 V (hVo.mem_nhds hxU)
  have hsub : V ⊆ (Subtype.val '' (Subtype.val ⁻¹' V : Set (Measure.support μ))) ∪
      (Measure.support μ)ᶜ := by
    intro y hy
    by_cases hys : y ∈ Measure.support μ
    · exact Or.inl ⟨⟨y, hys⟩, hy, rfl⟩
    · exact Or.inr hys
  intro hzero
  have hle : μ V ≤ 0 := (measure_mono hsub).trans
    ((measure_union_le _ _).trans (by rw [hzero, hμ_supp, add_zero]))
  exact hVpos.not_ge hle

private lemma borelSpace_support {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) : BorelSpace (Measure.support μ) :=
  (MeasurableEmbedding.subtype_coe Measure.isClosed_support.measurableSet).borelSpace
    IsInducing.subtypeVal

private lemma continuous_prodSupport_cost {X : Type*} {Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}
    {c : X × Y → ℝ} (hc_cont : ContinuousOn c (Measure.support μ ×ˢ Measure.support ν)) :
    Continuous fun z : Measure.support μ × Measure.support ν ↦ c (z.1.1, z.2.1) := by
  rw [continuousOn_iff_continuous_domRestrict] at hc_cont
  let homeo : Measure.support μ × Measure.support ν →
      ↥(Measure.support μ ×ˢ Measure.support ν) :=
    fun z ↦ ⟨(z.1.1, z.2.1), ⟨z.1.2, z.2.2⟩⟩
  have hcont : Continuous homeo :=
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  exact hc_cont.comp hcont

private lemma prod_support_mem_ae {X : Type*} {Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    (hμ_supp : μ (Measure.support μ)ᶜ = 0) (hν_supp : ν (Measure.support ν)ᶜ = 0)
    {π : Measure (X × Y)} (hπ : IsCoupling π μ ν) :
    Measure.support μ ×ˢ Measure.support ν ∈ ae π := by
  rw [mem_ae_iff]
  have hsub : (Measure.support μ ×ˢ Measure.support ν)ᶜ ⊆
      ((Measure.support μ)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Measure.support ν)ᶜ) := by
    intro z hz
    simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or] at hz
    rcases hz with h1 | h2
    · exact Or.inl ⟨h1, Set.mem_univ _⟩
    · exact Or.inr ⟨Set.mem_univ _, h2⟩
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [hπ.measure_prod_univ Measure.isClosed_support.isOpen_compl.measurableSet, hμ_supp]
  · rw [hπ.measure_univ_prod Measure.isClosed_support.isOpen_compl.measurableSet, hν_supp]

private lemma exists_measurable_cost_extension {X : Type*} {Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y}
    (hμ_comp : IsCompact (Measure.support μ)) (hν_comp : IsCompact (Measure.support ν))
    {c : X × Y → ℝ} (hc_cont : ContinuousOn c (Measure.support μ ×ˢ Measure.support ν)) :
    ∃ c₀ : X × Y → ℝ, Measurable c₀ ∧
      (∀ z ∈ Measure.support μ ×ˢ Measure.support ν, c₀ z = c z) ∧
      (∀ z ∉ Measure.support μ ×ˢ Measure.support ν, c₀ z = 0) := by
  have : CompactSpace (Measure.support μ) := isCompact_iff_compactSpace.mp hμ_comp
  have : CompactSpace (Measure.support ν) := isCompact_iff_compactSpace.mp hν_comp
  have : BorelSpace (Measure.support μ) := borelSpace_support μ
  have : BorelSpace (Measure.support ν) := borelSpace_support ν
  have : SecondCountableTopology (Measure.support μ) := inferInstance
  have : SecondCountableTopology (Measure.support ν) := inferInstance
  have : BorelSpace (Measure.support μ × Measure.support ν) := inferInstance
  let eX := MeasurableEmbedding.subtype_coe (Measure.isClosed_support (μ := μ)).measurableSet
  let eY := MeasurableEmbedding.subtype_coe (Measure.isClosed_support (μ := ν)).measurableSet
  let e : Measure.support μ × Measure.support ν → X × Y := Prod.map Subtype.val Subtype.val
  have he : MeasurableEmbedding e := eX.prodMap eY
  let c_sub : Measure.support μ × Measure.support ν → ℝ := fun z ↦ c (z.1.1, z.2.1)
  let c₀ : X × Y → ℝ := Function.extend e c_sub 0
  have hc₀_meas : Measurable c₀ :=
    he.measurable_extend (continuous_prodSupport_cost hc_cont).measurable measurable_const
  refine ⟨c₀, hc₀_meas, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hz_eq : e (⟨z.1, hz.1⟩, ⟨z.2, hz.2⟩) = z := by ext <;> rfl
    simpa [c₀, c_sub, hz_eq] using he.injective.extend_apply c_sub 0 (⟨z.1, hz.1⟩, ⟨z.2, hz.2⟩)
  · have hzmem : z ∉ Set.range e := fun ⟨⟨x, y⟩, hxy⟩ ↦ hz (hxy ▸ ⟨x.2, y.2⟩)
    exact Function.extend_apply' _ _ _ hzmem

private lemma exists_measurable_nonneg_bound_cost {X : Type*} {Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y}
    (hμ_comp : IsCompact (Measure.support μ)) (hν_comp : IsCompact (Measure.support ν))
    {c : X × Y → ℝ} (hc_cont : ContinuousOn c (Measure.support μ ×ˢ Measure.support ν))
    (hc_nonneg : ∀ z ∈ Measure.support μ ×ˢ Measure.support ν, 0 ≤ c z) :
    ∃ (c₀ : X × Y → ℝ) (M_c : ℝ), Measurable c₀ ∧ 0 ≤ M_c ∧
      (∀ z, 0 ≤ c₀ z ∧ c₀ z ≤ M_c) ∧
      (∀ z ∈ Measure.support μ ×ˢ Measure.support ν, c₀ z = c z) := by
  obtain ⟨c₀, hc₀_meas, hc₀_eq, hc₀_out⟩ :=
    exists_measurable_cost_extension hμ_comp hν_comp hc_cont
  rcases Set.eq_empty_or_nonempty (Measure.support μ ×ˢ Measure.support ν) with hemp | hne
  · refine ⟨c₀, 0, hc₀_meas, le_rfl, fun z ↦ ?_, fun z hz ↦ absurd (hemp ▸ hz) (Set.notMem_empty _)⟩
    have hz_out : z ∉ Measure.support μ ×ˢ Measure.support ν := hemp ▸ Set.notMem_empty z
    simp [hc₀_out z hz_out]
  · obtain ⟨z_max, hz_max_mem, hz_max⟩ := (hμ_comp.prod hν_comp).exists_isMaxOn hne hc_cont
    refine ⟨c₀, c z_max, hc₀_meas, hc_nonneg z_max hz_max_mem, fun z ↦ ?_, hc₀_eq⟩
    by_cases hzS : z ∈ Measure.support μ ×ˢ Measure.support ν
    · rw [hc₀_eq z hzS]
      exact ⟨hc_nonneg z hzS, hz_max hzS⟩
    · rw [hc₀_out z hzS]
      exact ⟨le_rfl, hc_nonneg z_max hz_max_mem⟩

/-- A Borel measure on a metric space that gives zero measure to the complement of a compact
set `K` has compact topological support and gives zero measure to `(Measure.support μ)ᶜ`. -/
theorem measure_compl_support_of_isCompact_compl_eq_zero {X : Type u₁} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : Set X}
    (hK : IsCompact K) (hKc : μ Kᶜ = 0) :
    IsCompact (Measure.support μ) ∧ μ (Measure.support μ)ᶜ = 0 := by
  have hsub : Measure.support μ ⊆ K :=
    Measure.support_subset_of_isClosed hK.isClosed (mem_ae_iff.mpr hKc)
  have hcomp_supp : IsCompact (Measure.support μ) :=
    hK.of_isClosed_subset Measure.isClosed_support hsub
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : SecondCountableTopology K := inferInstance
  let μK : Measure K := μ.comap Subtype.val
  have hμK_ae : μK (Measure.support μK)ᶜ = 0 := Measure.measure_compl_support
  have hsubK : (Subtype.val ⁻¹' (Measure.support μ)ᶜ : Set K) ⊆ (Measure.support μK)ᶜ := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_preimage] at hx ⊢
    intro hxμK
    apply hx
    rw [Measure.mem_support_iff_forall]
    intro U hU
    have hU' : Subtype.val ⁻¹' U ∈ 𝓝 x := continuous_subtype_val.continuousAt hU
    have hpos : 0 < μK (Subtype.val ⁻¹' U) :=
      (Measure.mem_support_iff_forall x).mp hxμK _ hU'
    rw [comap_subtype_coe_apply hK.isClosed.measurableSet] at hpos
    exact hpos.trans_le (measure_mono (Set.image_preimage_subset _ _))
  have hzero_inter : μ (K ∩ (Measure.support μ)ᶜ) = 0 := by
    have h1 : μK (Subtype.val ⁻¹' (Measure.support μ)ᶜ : Set K) = 0 :=
      measure_mono_null hsubK hμK_ae
    rw [comap_subtype_coe_apply hK.isClosed.measurableSet, Set.image_preimage_eq_inter_range,
      Subtype.range_coe, Set.inter_comm] at h1
    exact h1
  refine ⟨hcomp_supp, measure_mono_null (fun x hx ↦ ?_) (measure_union_null hzero_inter hKc)⟩
  by_cases hxK : x ∈ K <;> [exact Or.inl ⟨hxK, hx⟩; exact Or.inr hxK]

end SupportHelpers

/-! ### 2. Dual Root Operators and Variational Inequality on Compact Spaces -/

section CompactDualOperators

private lemma integrable_compact {γ : Type*} [TopologicalSpace γ] [CompactSpace γ]
    [MeasurableSpace γ] [BorelSpace γ] (μ : Measure γ) [IsFiniteMeasure μ]
    {φ : γ → ℝ} (hφ : Continuous φ) : Integrable φ μ :=
  hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma abs_max_zero_sub_max_zero_le (a b : ℝ) :
    |max a 0 - max b 0| ≤ |a - b| := by
  rw [abs_le]
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
    simp [ha, hb] <;> constructor <;>
    linarith [le_abs_self (a - b), neg_le_abs (a - b)]

private lemma continuous_integral_bcf {γ : Type*} [TopologicalSpace γ] [CompactSpace γ]
    [MeasurableSpace γ] [BorelSpace γ] (μ : Measure γ) [IsProbabilityMeasure μ] :
    Continuous fun f : γ →ᵇ ℝ ↦ ∫ x, f x ∂μ := by
  rw [Metric.continuous_iff]
  intro f η hη
  refine ⟨η, hη, fun f' hf' ↦ ?_⟩
  rw [Real.dist_eq, ← integral_sub (integrable_compact μ f'.continuous)
    (integrable_compact μ f.continuous)]
  calc
    |∫ x, (f' x - f x) ∂μ| ≤ ∫ x, |f' x - f x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _, dist f' f ∂μ :=
        integral_mono (integrable_compact μ (f'.continuous.sub f.continuous).abs)
          (integrable_const _) fun x ↦ by
            simpa [Real.dist_eq] using
              BoundedContinuousFunction.dist_coe_le_dist (f := f') (g := f) x
    _ = dist f' f := by simp
    _ < η := hf'

private lemma continuous_hinge_sq {α : Type*} {β : Type*}
    [TopologicalSpace α] [TopologicalSpace β]
    (c₀ : α × β → ℝ) (hc₀ : Continuous c₀) (f : α →ᵇ ℝ) (g : β →ᵇ ℝ) :
    Continuous fun z : α × β ↦ (max (f z.1 + g z.2 - c₀ z) 0) ^ 2 :=
  ((((f.continuous.comp continuous_fst).add (g.continuous.comp continuous_snd)).sub hc₀).max
    continuous_const).pow 2

private lemma integrable_hinge_sq {α : Type*} {β : Type*}
    [MetricSpace α] [CompactSpace α] [MeasurableSpace α] [BorelSpace α]
    [MetricSpace β] [CompactSpace β] [MeasurableSpace β] [BorelSpace β]
    (c₀ : α × β → ℝ) (hc₀ : Continuous c₀)
    (μα : Measure α) [IsProbabilityMeasure μα]
    (νβ : Measure β) [IsProbabilityMeasure νβ]
    (f : α →ᵇ ℝ) (g : β →ᵇ ℝ) :
    Integrable (fun z : α × β ↦ (max (f z.1 + g z.2 - c₀ z) 0) ^ 2) (μα.prod νβ) :=
  integrable_compact (μα.prod νβ) (continuous_hinge_sq c₀ hc₀ f g)

private lemma integrable_hinge_section {α : Type*} {β : Type*}
    [TopologicalSpace α] [TopologicalSpace β] [CompactSpace β] [MeasurableSpace β] [BorelSpace β]
    (c₀ : α × β → ℝ) (hc₀ : Continuous c₀)
    (νβ : Measure β) [IsProbabilityMeasure νβ] (g : β →ᵇ ℝ) (x : α) (s : ℝ) :
    Integrable (fun y : β ↦ max (s + g y - c₀ (x, y)) 0) νβ :=
  integrable_compact νβ (((continuous_const.add g.continuous).sub
    (hc₀.comp (continuous_const.prodMk continuous_id))).max continuous_const)

private def qotMargIntegral {α : Type u₁} {β : Type u₂} [TopologicalSpace β] [MeasurableSpace β]
    (c₀ : α × β → ℝ) (νβ : Measure β) (g : β →ᵇ ℝ) (x : α) (s : ℝ) : ℝ :=
  ∫ y, max (s + g y - c₀ (x, y)) 0 ∂νβ

private lemma lipschitzWith_qotMargIntegral {α : Type*} {β : Type*}
    [TopologicalSpace α] [MetricSpace β] [CompactSpace β] [MeasurableSpace β] [BorelSpace β]
    (c₀ : α × β → ℝ) (hc₀ : Continuous c₀)
    (νβ : Measure β) [IsProbabilityMeasure νβ] (g : β →ᵇ ℝ) (x : α) :
    LipschitzWith 1 (qotMargIntegral c₀ νβ g x) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro s₁ s₂
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, qotMargIntegral]
  have hint₁ := integrable_hinge_section c₀ hc₀ νβ g x s₁
  have hint₂ := integrable_hinge_section c₀ hc₀ νβ g x s₂
  rw [← integral_sub hint₁ hint₂]
  calc
    |∫ y, (max (s₁ + g y - c₀ (x, y)) 0 - max (s₂ + g y - c₀ (x, y)) 0) ∂νβ|
      ≤ ∫ y, |max (s₁ + g y - c₀ (x, y)) 0 - max (s₂ + g y - c₀ (x, y)) 0| ∂νβ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _, |s₁ - s₂| ∂νβ := by
        refine integral_mono (hint₁.sub hint₂).abs (integrable_const _) fun y ↦ ?_
        have hdiff : (s₁ + g y - c₀ (x, y)) - (s₂ + g y - c₀ (x, y)) = s₁ - s₂ := by ring
        simpa [hdiff] using abs_max_zero_sub_max_zero_le (s₁ + g y - c₀ (x, y))
          (s₂ + g y - c₀ (x, y))
    _ = |s₁ - s₂| := by simp

private lemma qotMargIntegral_strictMono_of_pos {α : Type*} {β : Type*}
    [TopologicalSpace α] [MetricSpace β] [CompactSpace β] [MeasurableSpace β] [BorelSpace β]
    (c₀ : α × β → ℝ) (hc₀ : Continuous c₀)
    (νβ : Measure β) [IsProbabilityMeasure νβ] [νβ.IsOpenPosMeasure]
    (g : β →ᵇ ℝ) (x : α) {s₁ s₂ : ℝ} (hs : s₁ < s₂)
    (hpos : 0 < qotMargIntegral c₀ νβ g x s₂) :
    qotMargIntegral c₀ νβ g x s₁ < qotMargIntegral c₀ νβ g x s₂ := by
  have hint₁ := integrable_hinge_section c₀ hc₀ νβ g x s₁
  have hint₂ := integrable_hinge_section c₀ hc₀ νβ g x s₂
  have hex : ∃ y₀ : β, 0 < max (s₂ + g y₀ - c₀ (x, y₀)) 0 := by
    by_contra hall
    push Not at hall
    exact hpos.not_ge (integral_nonpos_of_ae (ae_of_all _ hall))
  obtain ⟨y₀, hy₀⟩ := hex
  have hy₀_pos : 0 < s₂ + g y₀ - c₀ (x, y₀) := by
    rw [lt_max_iff] at hy₀
    exact hy₀.resolve_right (lt_irrefl 0)
  have hdiff_ne : max (s₂ + g y₀ - c₀ (x, y₀)) 0 - max (s₁ + g y₀ - c₀ (x, y₀)) 0 ≠ 0 := by
    apply ne_of_gt
    rw [sub_pos, max_lt_iff]
    exact ⟨lt_max_of_lt_left (by linarith), hy₀⟩
  have hcont_diff : Continuous fun y : β ↦
      max (s₂ + g y - c₀ (x, y)) 0 - max (s₁ + g y - c₀ (x, y)) 0 :=
    (((continuous_const.add g.continuous).sub
      (hc₀.comp (continuous_const.prodMk continuous_id))).max continuous_const).sub
      (((continuous_const.add g.continuous).sub
        (hc₀.comp (continuous_const.prodMk continuous_id))).max continuous_const)
  have hnonneg : 0 ≤ fun y : β ↦
      max (s₂ + g y - c₀ (x, y)) 0 - max (s₁ + g y - c₀ (x, y)) 0 := fun y ↦
    sub_nonneg.mpr (max_le_max (by linarith) le_rfl)
  have hpos_int : 0 < ∫ y, (max (s₂ + g y - c₀ (x, y)) 0 -
      max (s₁ + g y - c₀ (x, y)) 0) ∂νβ :=
    integral_pos_of_integrable_nonneg_ne_zero hcont_diff (hint₂.sub hint₁) hnonneg hdiff_ne
  rwa [integral_sub hint₂ hint₁, sub_pos] at hpos_int

private lemma exists_bound_continuous_on_compact {γ : Type*} [TopologicalSpace γ] [CompactSpace γ]
    [Nonempty γ] (f : γ → ℝ) (hf : Continuous f) :
    ∃ M : ℝ, (∀ z, f z ≤ M) ∧ ∃ z₀, f z₀ = M := by
  obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
  exact ⟨f z₀, fun z ↦ hz₀ (Set.mem_univ z), z₀, rfl⟩

variable {α : Type u₁} {β : Type u₂}
  [MetricSpace α] [CompactSpace α] [Nonempty α]
  [MetricSpace β] [CompactSpace β] [Nonempty β] [MeasurableSpace β] [BorelSpace β]

private lemma existsUnique_qotMargIntegral_eq (c₀ : α × β → ℝ) (hc₀ : Continuous c₀)
    (hc₀_nonneg : ∀ z, 0 ≤ c₀ z) (νβ : Measure β) [IsProbabilityMeasure νβ] [νβ.IsOpenPosMeasure]
    (g : β →ᵇ ℝ) (x : α) {ε : ℝ} (hε : 0 < ε) :
    ∃! s : ℝ, qotMargIntegral c₀ νβ g x s = ε := by
  obtain ⟨M_c, hM_c, z₀, rfl⟩ := exists_bound_continuous_on_compact c₀ hc₀
  have hMc0 : 0 ≤ c₀ z₀ := hc₀_nonneg z₀
  let s_lo : ℝ := -‖g‖
  let s_hi : ℝ := ‖g‖ + c₀ z₀ + ε
  have hs_le : s_lo ≤ s_hi := by linarith [norm_nonneg g]
  have hlo : qotMargIntegral c₀ νβ g x s_lo = 0 := by
    have hpt : ∀ y : β, max (s_lo + g y - c₀ (x, y)) 0 = 0 := fun y ↦ by
      rw [max_eq_right_iff]
      linarith [(abs_le.mp (g.norm_coe_le_norm y)).2, hc₀_nonneg (x, y)]
    simp_rw [qotMargIntegral, hpt]
    simp
  have hhi : ε ≤ qotMargIntegral c₀ νβ g x s_hi := by
    have hpt : ∀ y : β, ε ≤ max (s_hi + g y - c₀ (x, y)) 0 := fun y ↦
      le_max_of_le_left (by linarith [(abs_le.mp (g.norm_coe_le_norm y)).1, hM_c (x, y)])
    calc
      ε = ∫ _, ε ∂νβ := by simp
      _ ≤ ∫ y, max (s_hi + g y - c₀ (x, y)) 0 ∂νβ :=
        integral_mono (integrable_const _) (integrable_hinge_section c₀ hc₀ νβ g x s_hi) hpt
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc hs_le
    (lipschitzWith_qotMargIntegral c₀ hc₀ νβ g x).continuous.continuousOn ⟨by linarith, hhi⟩
  refine ⟨s, hs, fun s' hs' ↦ ?_⟩
  rcases lt_trichotomy s' s with hlt | rfl | hgt
  · have := qotMargIntegral_strictMono_of_pos c₀ hc₀ νβ g x hlt (by rw [hs]; exact hε)
    linarith
  · rfl
  · have := qotMargIntegral_strictMono_of_pos c₀ hc₀ νβ g x hgt (by rw [hs']; exact hε)
    linarith

private def qotRootVal (c₀ : α × β → ℝ) (hc₀ : Continuous c₀) (hc₀_nonneg : ∀ z, 0 ≤ c₀ z)
    (νβ : Measure β) [IsProbabilityMeasure νβ] [νβ.IsOpenPosMeasure]
    (g : β →ᵇ ℝ) (ε : ℝ) (hε : 0 < ε) (x : α) : ℝ :=
  Classical.choose (existsUnique_qotMargIntegral_eq c₀ hc₀ hc₀_nonneg νβ g x hε).exists

private lemma qotRootVal_spec (c₀ : α × β → ℝ) (hc₀ : Continuous c₀)
    (hc₀_nonneg : ∀ z, 0 ≤ c₀ z) (νβ : Measure β) [IsProbabilityMeasure νβ]
    [νβ.IsOpenPosMeasure] (g : β →ᵇ ℝ) (ε : ℝ) (hε : 0 < ε) (x : α) :
    qotMargIntegral c₀ νβ g x (qotRootVal c₀ hc₀ hc₀_nonneg νβ g ε hε x) = ε :=
  Classical.choose_spec (existsUnique_qotMargIntegral_eq c₀ hc₀ hc₀_nonneg νβ g x hε).exists

private lemma qotRootVal_osc_le (c₀ : α × β → ℝ) (hc₀ : Continuous c₀)
    (hc₀_nonneg : ∀ z, 0 ≤ c₀ z) (νβ : Measure β) [IsProbabilityMeasure νβ]
    [νβ.IsOpenPosMeasure] (g : β →ᵇ ℝ) (ε : ℝ) (hε : 0 < ε)
    {x x' : α} {δ : ℝ} (hδ : ∀ y : β, |c₀ (x, y) - c₀ (x', y)| ≤ δ) :
    |qotRootVal c₀ hc₀ hc₀_nonneg νβ g ε hε x -
      qotRootVal c₀ hc₀ hc₀_nonneg νβ g ε hε x'| ≤ δ := by
  have hle_side : ∀ (a b : α), (∀ y : β, |c₀ (a, y) - c₀ (b, y)| ≤ δ) →
      qotRootVal c₀ hc₀ hc₀_nonneg νβ g ε hε a ≤
        qotRootVal c₀ hc₀ hc₀_nonneg νβ g ε hε b + δ := by
    intro a b hab
    have hsa := qotRootVal_spec c₀ hc₀ hc₀_nonneg νβ g ε hε a
    have hsb := qotRootVal_spec c₀ hc₀ hc₀_nonneg νβ g ε hε b
    have hcomp : qotMargIntegral c₀ νβ g a (qotRootVal c₀ hc₀ hc₀_nonneg νβ g ε hε a) ≤
        qotMargIntegral c₀ νβ g a (qotRootVal c₀ hc₀ hc₀_nonneg νβ g ε hε b + δ) := by
      calc qotMargIntegral c₀ νβ g a (qotRootVal c₀ hc₀ hc₀_nonneg νβ g ε hε a)
          = qotMargIntegral c₀ νβ g b (qotRootVal c₀ hc₀ hc₀_nonneg νβ g ε hε b) :=
            hsa.trans hsb.symm
        _ ≤ qotMargIntegral c₀ νβ g a (qotRootVal c₀ hc₀ hc₀_nonneg νβ g ε hε b + δ) :=
            integral_mono (integrable_hinge_section c₀ hc₀ νβ g b _)
              (integrable_hinge_section c₀ hc₀ νβ g a _) fun y ↦
              max_le_max (by linarith [(abs_le.mp (hab y)).2]) le_rfl
    by_contra hgt
    rw [not_le] at hgt
    exact hcomp.not_gt
      (qotMargIntegral_strictMono_of_pos c₀ hc₀ νβ g a hgt (by rw [hsa]; exact hε))
  have h1 := hle_side x x' hδ
  have h2 := hle_side x' x fun y ↦ by simpa only [abs_sub_comm] using hδ y
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma continuous_qotRootVal (c₀ : α × β → ℝ) (hc₀ : Continuous c₀)
    (hc₀_nonneg : ∀ z, 0 ≤ c₀ z) (νβ : Measure β) [IsProbabilityMeasure νβ]
    [νβ.IsOpenPosMeasure] (g : β →ᵇ ℝ) (ε : ℝ) (hε : 0 < ε) :
    Continuous (qotRootVal c₀ hc₀ hc₀_nonneg νβ g ε hε) := by
  rw [Metric.continuous_iff]
  intro x η hη
  have huc := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hc₀)
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (η / 2) (half_pos hη)
  refine ⟨δ, hδ_pos, fun x' hx' ↦ ?_⟩
  have hosc : ∀ y : β, |c₀ (x', y) - c₀ (x, y)| ≤ η / 2 := fun y ↦
    (hδ (by simpa [Prod.dist_eq, dist_self] using hx' : dist (x', y) (x, y) < δ)).le
  have hle := qotRootVal_osc_le c₀ hc₀ hc₀_nonneg νβ g ε hε hosc
  rw [Real.dist_eq]
  linarith

private def qotRootOp (c₀ : α × β → ℝ) (hc₀ : Continuous c₀) (hc₀_nonneg : ∀ z, 0 ≤ c₀ z)
    (νβ : Measure β) [IsProbabilityMeasure νβ] [νβ.IsOpenPosMeasure]
    (ε : ℝ) (hε : 0 < ε) (g : β →ᵇ ℝ) : α →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨qotRootVal c₀ hc₀ hc₀_nonneg νβ g ε hε, continuous_qotRootVal c₀ hc₀ hc₀_nonneg νβ g ε hε⟩

private lemma qotRootOp_spec (c₀ : α × β → ℝ) (hc₀ : Continuous c₀)
    (hc₀_nonneg : ∀ z, 0 ≤ c₀ z) (νβ : Measure β) [IsProbabilityMeasure νβ]
    [νβ.IsOpenPosMeasure] (ε : ℝ) (hε : 0 < ε) (g : β →ᵇ ℝ) (x : α) :
    ∫ y, max (qotRootOp c₀ hc₀ hc₀_nonneg νβ ε hε g x + g y - c₀ (x, y)) 0 ∂νβ = ε :=
  qotRootVal_spec c₀ hc₀ hc₀_nonneg νβ g ε hε x

private lemma lipschitzWith_qotRootOp (c₀ : α × β → ℝ) (hc₀ : Continuous c₀)
    (hc₀_nonneg : ∀ z, 0 ≤ c₀ z) (νβ : Measure β) [IsProbabilityMeasure νβ]
    [νβ.IsOpenPosMeasure] (ε : ℝ) (hε : 0 < ε) :
    LipschitzWith 1 (qotRootOp c₀ hc₀ hc₀_nonneg νβ ε hε) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro g₁ g₂
  simp only [NNReal.coe_one, one_mul]
  rw [BoundedContinuousFunction.dist_le dist_nonneg]
  intro x
  have hle_side : ∀ (a b : β →ᵇ ℝ),
      qotRootOp c₀ hc₀ hc₀_nonneg νβ ε hε a x ≤
        qotRootOp c₀ hc₀ hc₀_nonneg νβ ε hε b x + dist a b := by
    intro a b
    have hsa := qotRootVal_spec c₀ hc₀ hc₀_nonneg νβ a ε hε x
    have hsb := qotRootVal_spec c₀ hc₀ hc₀_nonneg νβ b ε hε x
    have hcomp : qotMargIntegral c₀ νβ a x (qotRootVal c₀ hc₀ hc₀_nonneg νβ a ε hε x) ≤
        qotMargIntegral c₀ νβ a x (qotRootVal c₀ hc₀ hc₀_nonneg νβ b ε hε x + dist a b) := by
      calc qotMargIntegral c₀ νβ a x (qotRootVal c₀ hc₀ hc₀_nonneg νβ a ε hε x)
          = qotMargIntegral c₀ νβ b x (qotRootVal c₀ hc₀ hc₀_nonneg νβ b ε hε x) :=
            hsa.trans hsb.symm
        _ ≤ qotMargIntegral c₀ νβ a x
              (qotRootVal c₀ hc₀ hc₀_nonneg νβ b ε hε x + dist a b) := by
            refine integral_mono (integrable_hinge_section c₀ hc₀ νβ b x _)
              (integrable_hinge_section c₀ hc₀ νβ a x _) fun y ↦ max_le_max ?_ le_rfl
            have hd : dist (b y) (a y) ≤ dist b a := BoundedContinuousFunction.dist_coe_le_dist y
            rw [Real.dist_eq, dist_comm b a] at hd
            linarith [(le_abs_self _).trans hd]
    by_contra hgt
    rw [not_le] at hgt
    exact hcomp.not_gt
      (qotMargIntegral_strictMono_of_pos c₀ hc₀ νβ a x hgt (by rw [hsa]; exact hε))
  have h1 := hle_side g₁ g₂
  have h2 := hle_side g₂ g₁
  rw [dist_comm g₂ g₁] at h2
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith, by linarith⟩

variable [MeasurableSpace α] [BorelSpace α]

private def qotDualFun (c₀ : α × β → ℝ) (μα : Measure α) (νβ : Measure β) (ε : ℝ)
    (f : α →ᵇ ℝ) (g : β →ᵇ ℝ) : ℝ :=
  ∫ x, f x ∂μα + ∫ y, g y ∂νβ -
    (2 * ε)⁻¹ * ∫ z : α × β, (max (f z.1 + g z.2 - c₀ z) 0) ^ 2 ∂(μα.prod νβ)

private lemma continuous_qotDualFun (c₀ : α × β → ℝ) (hc₀ : Continuous c₀)
    (μα : Measure α) [IsProbabilityMeasure μα]
    (νβ : Measure β) [IsProbabilityMeasure νβ] (ε : ℝ) :
    Continuous fun p : (α →ᵇ ℝ) × (β →ᵇ ℝ) ↦ qotDualFun c₀ μα νβ ε p.1 p.2 := by
  have hint3 : Continuous fun p : (α →ᵇ ℝ) × (β →ᵇ ℝ) ↦
      ∫ z : α × β, (max (p.1 z.1 + p.2 z.2 - c₀ z) 0) ^ 2 ∂(μα.prod νβ) := by
    obtain ⟨M_c, hM_c, -, -⟩ := exists_bound_continuous_on_compact c₀ hc₀
    obtain ⟨m_c, hm_c, -, -⟩ := exists_bound_continuous_on_compact (-c₀) hc₀.neg
    have hc_abs : ∀ z, |c₀ z| ≤ max M_c m_c := fun z ↦ abs_le.mpr
      ⟨by linarith [show -c₀ z ≤ m_c from hm_c z, le_max_right M_c m_c],
        (hM_c z).trans (le_max_left _ _)⟩
    rw [Metric.continuous_iff]
    rintro ⟨f, g⟩ η hη
    have hM_nonneg : 0 ≤ max M_c m_c := (abs_nonneg _).trans (hc_abs (Classical.arbitrary _))
    let B : ℝ := 2 * (‖f‖ + ‖g‖ + 2 + max M_c m_c) + 1
    have hB : 0 < B := by linarith [norm_nonneg f, norm_nonneg g]
    let δ : ℝ := min 1 (η / (2 * B))
    refine ⟨δ, lt_min one_pos (div_pos hη (by linarith)), ?_⟩
    rintro ⟨f', g'⟩ hp
    have hpf : dist f' f < δ := (max_lt_iff.mp hp).1
    have hpg : dist g' g < δ := (max_lt_iff.mp hp).2
    have hf'_norm : ‖f'‖ ≤ ‖f‖ + 1 := by
      linarith [norm_sub_norm_le f' f, (dist_eq_norm f' f).symm ▸ hpf.trans_le (min_le_left _ _)]
    have hg'_norm : ‖g'‖ ≤ ‖g‖ + 1 := by
      linarith [norm_sub_norm_le g' g, (dist_eq_norm g' g).symm ▸ hpg.trans_le (min_le_left _ _)]
    have hpt : ∀ z : α × β,
        |(max (f' z.1 + g' z.2 - c₀ z) 0) ^ 2 - (max (f z.1 + g z.2 - c₀ z) 0) ^ 2| ≤
          B * (dist f' f + dist g' g) := fun z ↦ by
      let u := max (f' z.1 + g' z.2 - c₀ z) 0
      let v := max (f z.1 + g z.2 - c₀ z) 0
      have hu_le : u ≤ ‖f'‖ + ‖g'‖ + max M_c m_c := max_le
        (by linarith [(abs_le.mp (f'.norm_coe_le_norm z.1)).2,
          (abs_le.mp (g'.norm_coe_le_norm z.2)).2, (abs_le.mp (hc_abs z)).1])
        (by linarith [norm_nonneg f', norm_nonneg g'])
      have hv_le : v ≤ ‖f‖ + ‖g‖ + max M_c m_c := max_le
        (by linarith [(abs_le.mp (f.norm_coe_le_norm z.1)).2,
          (abs_le.mp (g.norm_coe_le_norm z.2)).2, (abs_le.mp (hc_abs z)).1])
        (by linarith [norm_nonneg f, norm_nonneg g])
      have huv_sum : |u + v| ≤ B := by
        rw [abs_of_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _))]; linarith
      have huv_diff : |u - v| ≤ dist f' f + dist g' g := calc
        |u - v| ≤ |(f' z.1 + g' z.2 - c₀ z) - (f z.1 + g z.2 - c₀ z)| :=
          abs_max_zero_sub_max_zero_le _ _
        _ = |(f' z.1 - f z.1) + (g' z.2 - g z.2)| := by ring_nf
        _ ≤ |f' z.1 - f z.1| + |g' z.2 - g z.2| := abs_add_le _ _
        _ ≤ dist f' f + dist g' g := add_le_add
          (by simpa [Real.dist_eq] using
            BoundedContinuousFunction.dist_coe_le_dist (f := f') (g := f) z.1)
          (by simpa [Real.dist_eq] using
            BoundedContinuousFunction.dist_coe_le_dist (f := g') (g := g) z.2)
      calc
        |u ^ 2 - v ^ 2| = |u + v| * |u - v| := by rw [← abs_mul]; congr 1; ring
        _ ≤ B * (dist f' f + dist g' g) := mul_le_mul huv_sum huv_diff (abs_nonneg _) hB.le
    rw [Real.dist_eq, ← integral_sub (integrable_hinge_sq c₀ hc₀ μα νβ f' g')
      (integrable_hinge_sq c₀ hc₀ μα νβ f g)]
    have hsum_lt : dist f' f + dist g' g < η / B := calc
      dist f' f + dist g' g < η / (2 * B) + η / (2 * B) :=
        add_lt_add (hpf.trans_le (min_le_right _ _)) (hpg.trans_le (min_le_right _ _))
      _ = η / B := by field_simp; ring
    calc
      |∫ z, ((max (f' z.1 + g' z.2 - c₀ z) 0) ^ 2 -
          (max (f z.1 + g z.2 - c₀ z) 0) ^ 2) ∂(μα.prod νβ)|
        ≤ ∫ z, |(max (f' z.1 + g' z.2 - c₀ z) 0) ^ 2 -
            (max (f z.1 + g z.2 - c₀ z) 0) ^ 2| ∂(μα.prod νβ) := abs_integral_le_integral_abs
      _ ≤ ∫ _, B * (dist f' f + dist g' g) ∂(μα.prod νβ) :=
        integral_mono ((integrable_hinge_sq c₀ hc₀ μα νβ f' g').sub
          (integrable_hinge_sq c₀ hc₀ μα νβ f g)).abs (integrable_const _) hpt
      _ = B * (dist f' f + dist g' g) := by simp
      _ < B * (η / B) := mul_lt_mul_of_pos_left hsum_lt hB
      _ = η := mul_div_cancel₀ η hB.ne'
  exact (((continuous_integral_bcf μα).comp continuous_fst).add
    ((continuous_integral_bcf νβ).comp continuous_snd)).sub (continuous_const.mul hint3)

private lemma hinge_variational_ineq (a b : ℝ) :
    (max a 0 - max b 0) ^ 2 / 2 ≤
      max a 0 * (a - b) - ((max a 0) ^ 2 - (max b 0) ^ 2) / 2 := by
  have h1 : max a 0 * (a - max a 0) = 0 := by rcases le_total a 0 with ha | ha <;> simp [ha]
  have h2 : 0 ≤ max a 0 * (max b 0 - b) :=
    mul_nonneg (le_max_right _ _) (sub_nonneg.mpr (le_max_left _ _))
  linarith [h1, h2]

private lemma qotDualFun_le_qotDualFun_rootOp (c₀ : α × β → ℝ) (hc₀ : Continuous c₀)
    (hc₀_nonneg : ∀ z, 0 ≤ c₀ z) (μα : Measure α) [IsProbabilityMeasure μα]
    (νβ : Measure β) [IsProbabilityMeasure νβ] [νβ.IsOpenPosMeasure]
    (ε : ℝ) (hε : 0 < ε) (f : α →ᵇ ℝ) (g : β →ᵇ ℝ) :
    (2 * ε)⁻¹ * ∫ z : α × β,
        (max (qotRootOp c₀ hc₀ hc₀_nonneg νβ ε hε g z.1 + g z.2 - c₀ z) 0 -
          max (f z.1 + g z.2 - c₀ z) 0) ^ 2 ∂(μα.prod νβ) ≤
      qotDualFun c₀ μα νβ ε (qotRootOp c₀ hc₀ hc₀_nonneg νβ ε hε g) g -
        qotDualFun c₀ μα νβ ε f g := by
  let f₁ := qotRootOp c₀ hc₀ hc₀_nonneg νβ ε hε g
  let h₁ : α × β → ℝ := fun z ↦ f₁ z.1 + g z.2 - c₀ z
  let h₂ : α × β → ℝ := fun z ↦ f z.1 + g z.2 - c₀ z
  have hcont₁ : Continuous fun z : α × β ↦ max (h₁ z) 0 :=
    (((f₁.continuous.comp continuous_fst).add (g.continuous.comp continuous_snd)).sub hc₀).max
      continuous_const
  have hcont₂ : Continuous fun z : α × β ↦ max (h₂ z) 0 :=
    (((f.continuous.comp continuous_fst).add (g.continuous.comp continuous_snd)).sub hc₀).max
      continuous_const
  have hint_prod : Integrable (fun z : α × β ↦ max (h₁ z) 0 * (h₁ z - h₂ z)) (μα.prod νβ) :=
    integrable_compact (μα.prod νβ) (hcont₁.mul
      ((((f₁.continuous.comp continuous_fst).add (g.continuous.comp continuous_snd)).sub hc₀).sub
        (((f.continuous.comp continuous_fst).add (g.continuous.comp continuous_snd)).sub hc₀)))
  have hFubini : ∫ x, (f₁ x - f x) ∂μα =
      ε⁻¹ * ∫ z : α × β, max (h₁ z) 0 * (h₁ z - h₂ z) ∂(μα.prod νβ) := by
    have hsplit : ∫ z : α × β, max (h₁ z) 0 * (h₁ z - h₂ z) ∂(μα.prod νβ) =
        ∫ x : α, ∫ y : β, max (f₁ x + g y - c₀ (x, y)) 0 * (f₁ x - f x) ∂νβ ∂μα := by
      rw [integral_prod _ hint_prod]
      refine integral_congr_ae (ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun y ↦ ?_))
      have hdiff : h₁ (x, y) - h₂ (x, y) = f₁ x - f x := by simp only [h₁, h₂]; ring
      dsimp only
      rw [hdiff]
    have hint_diff : ∫ x, (f₁ x - f x) ∂μα =
        ε⁻¹ * ∫ x : α, (∫ y : β, max (f₁ x + g y - c₀ (x, y)) 0 ∂νβ) * (f₁ x - f x) ∂μα := by
      have h_eq : ∀ x : α, (∫ y : β, max (f₁ x + g y - c₀ (x, y)) 0 ∂νβ) * (f₁ x - f x) =
          ε * (f₁ x - f x) := fun x ↦ by
        dsimp only [f₁]
        rw [qotRootOp_spec c₀ hc₀ hc₀_nonneg νβ ε hε g x]
      simp_rw [h_eq, integral_const_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
    rw [hint_diff, hsplit]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x ↦ (integral_mul_const (f₁ x - f x) _).symm)
  have hgap : qotDualFun c₀ μα νβ ε f₁ g - qotDualFun c₀ μα νβ ε f g =
      ε⁻¹ * ∫ z : α × β, (max (h₁ z) 0 * (h₁ z - h₂ z) -
        ((max (h₁ z) 0) ^ 2 - (max (h₂ z) 0) ^ 2) / 2) ∂(μα.prod νβ) := by
    have hsq₁ := integrable_hinge_sq c₀ hc₀ μα νβ f₁ g
    have hsq₂ := integrable_hinge_sq c₀ hc₀ μα νβ f g
    have h1 := integral_sub hint_prod ((hsq₁.sub hsq₂).div_const 2)
    dsimp only [Pi.sub_apply, Pi.div_apply] at h1
    rw [integral_div] at h1
    simp only [qotDualFun]
    rw [show (∫ x, f₁ x ∂μα + ∫ y, g y ∂νβ -
        (2 * ε)⁻¹ * ∫ z, (max (h₁ z) 0) ^ 2 ∂(μα.prod νβ)) -
        (∫ x, f x ∂μα + ∫ y, g y ∂νβ -
        (2 * ε)⁻¹ * ∫ z, (max (h₂ z) 0) ^ 2 ∂(μα.prod νβ)) =
        (∫ x, f₁ x ∂μα - ∫ x, f x ∂μα) -
        (2 * ε)⁻¹ * (∫ z, (max (h₁ z) 0) ^ 2 ∂(μα.prod νβ) -
          ∫ z, (max (h₂ z) 0) ^ 2 ∂(μα.prod νβ)) by ring]
    rw [← integral_sub (integrable_compact μα f₁.continuous) (integrable_compact μα f.continuous),
      hFubini, ← integral_sub hsq₁ hsq₂]
    dsimp only [h₁, h₂] at h1 ⊢
    rw [h1]
    field_simp
  rw [hgap]
  have hint_lhs : Integrable (fun z : α × β ↦ (max (h₁ z) 0 - max (h₂ z) 0) ^ 2 / 2)
      (μα.prod νβ) :=
    integrable_compact (μα.prod νβ) (((hcont₁.sub hcont₂).pow 2).div_const 2)
  have hint_rhs : Integrable (fun z : α × β ↦ max (h₁ z) 0 * (h₁ z - h₂ z) -
      ((max (h₁ z) 0) ^ 2 - (max (h₂ z) 0) ^ 2) / 2) (μα.prod νβ) :=
    hint_prod.sub (((integrable_hinge_sq c₀ hc₀ μα νβ f₁ g).sub
      (integrable_hinge_sq c₀ hc₀ μα νβ f g)).div_const 2)
  have hmono := integral_mono hint_lhs hint_rhs fun z ↦ hinge_variational_ineq (h₁ z) (h₂ z)
  rw [integral_div] at hmono
  calc
    (2 * ε)⁻¹ * ∫ z : α × β, (max (h₁ z) 0 - max (h₂ z) 0) ^ 2 ∂(μα.prod νβ)
      = ε⁻¹ * ((∫ z : α × β, (max (h₁ z) 0 - max (h₂ z) 0) ^ 2 ∂(μα.prod νβ)) / 2) := by
          field_simp
    _ ≤ ε⁻¹ * ∫ z : α × β, (max (h₁ z) 0 * (h₁ z - h₂ z) -
          ((max (h₁ z) 0) ^ 2 - (max (h₂ z) 0) ^ 2) / 2) ∂(μα.prod νβ) := by gcongr

omit [Nonempty α] [BorelSpace α] [Nonempty β] [BorelSpace β] in
private lemma qotDualFun_swap (c₀ : α × β → ℝ) (μα : Measure α) [IsProbabilityMeasure μα]
    (νβ : Measure β) [IsProbabilityMeasure νβ] (ε : ℝ) (f : α →ᵇ ℝ) (g : β →ᵇ ℝ) :
    qotDualFun (fun p : β × α ↦ c₀ p.swap) νβ μα ε g f = qotDualFun c₀ μα νβ ε f g := by
  simp only [qotDualFun]
  have hswap : ∫ w : β × α, (max (g w.1 + f w.2 - c₀ w.swap) 0) ^ 2 ∂(νβ.prod μα) =
      ∫ z : α × β, (max (f z.1 + g z.2 - c₀ z) 0) ^ 2 ∂(μα.prod νβ) := by
    have hfun : (fun w : β × α ↦ (max (g w.1 + f w.2 - c₀ w.swap) 0) ^ 2) =
        fun w : β × α ↦ (max (f w.swap.1 + g w.swap.2 - c₀ w.swap) 0) ^ 2 := by
      ext w; simp [add_comm]
    rw [hfun, ← integral_prod_swap (fun z : α × β ↦ (max (f z.1 + g z.2 - c₀ z) 0) ^ 2)]
  rw [hswap]
  ring

omit [Nonempty α] [Nonempty β] in
private lemma qotDualFun_sub_const_add_const (c₀ : α × β → ℝ)
    (μα : Measure α) [IsProbabilityMeasure μα]
    (νβ : Measure β) [IsProbabilityMeasure νβ] (ε : ℝ)
    (f : α →ᵇ ℝ) (g : β →ᵇ ℝ) (m : ℝ) :
    qotDualFun c₀ μα νβ ε (f - BoundedContinuousFunction.const α m)
        (g + BoundedContinuousFunction.const β m) =
      qotDualFun c₀ μα νβ ε f g := by
  simp only [qotDualFun]
  have hsub_int : ∫ x, (f - BoundedContinuousFunction.const α m) x ∂μα =
      ∫ x, f x ∂μα - m := by
    change ∫ x, (f x - m) ∂μα = _
    rw [integral_sub (integrable_compact μα f.continuous) (integrable_const _), integral_const]
    simp
  have hadd_int : ∫ y, (g + BoundedContinuousFunction.const β m) y ∂νβ =
      ∫ y, g y ∂νβ + m := by
    change ∫ y, (g y + m) ∂νβ = _
    rw [integral_add (integrable_compact νβ g.continuous) (integrable_const _), integral_const]
    simp
  have hpt : ∀ z : α × β,
      (f - BoundedContinuousFunction.const α m) z.1 +
          (g + BoundedContinuousFunction.const β m) z.2 - c₀ z =
        f z.1 + g z.2 - c₀ z := fun z ↦ by
    change f z.1 - m + (g z.2 + m) - c₀ z = f z.1 + g z.2 - c₀ z
    ring
  rw [hsub_int, hadd_int]
  simp_rw [hpt]
  ring

end CompactDualOperators

/-! ### 3. Existence of Continuous Dual KKT Potentials -/

section Existence

private theorem exists_compact_qot_dual_potentials {α : Type u₁} {β : Type u₂}
    [MetricSpace α] [CompactSpace α] [Nonempty α] [MeasurableSpace α] [BorelSpace α]
    [MetricSpace β] [CompactSpace β] [Nonempty β] [MeasurableSpace β] [BorelSpace β]
    {μα : Measure α} [IsProbabilityMeasure μα] [μα.IsOpenPosMeasure]
    {νβ : Measure β} [IsProbabilityMeasure νβ] [νβ.IsOpenPosMeasure]
    {c₀ : α × β → ℝ} (hc₀ : Continuous c₀) (hc₀_nonneg : ∀ z, 0 ≤ c₀ z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : C(α, ℝ)) (g : C(β, ℝ)),
      (∀ x : α, ∫ y : β, max (f x + g y - c₀ (x, y)) 0 ∂νβ = ε) ∧
      (∀ y : β, ∫ x : α, max (f x + g y - c₀ (x, y)) 0 ∂μα = ε) := by
  obtain ⟨M_c, hM_c, z₀, hMc_eq⟩ := exists_bound_continuous_on_compact c₀ hc₀
  have hMc0 : 0 ≤ M_c := hMc_eq ▸ hc₀_nonneg z₀
  let ℱ : Set (α →ᵇ ℝ) :=
    {f | (∫ x, f x ∂μα = 0) ∧
      ∀ x x' : α, ∀ δ : ℝ, (∀ y : β, |c₀ (x, y) - c₀ (x', y)| ≤ δ) → |f x - f x'| ≤ δ}
  have h0_mem : (0 : α →ᵇ ℝ) ∈ ℱ := ⟨by simp, fun x x' δ hδ ↦ by
    simpa using (abs_nonneg _).trans (hδ (Classical.arbitrary β))⟩
  have hℱ_closed : IsClosed ℱ := by
    rw [show ℱ = {f : α →ᵇ ℝ | ∫ x, f x ∂μα = 0} ∩ ⋂ (x : α) (x' : α) (δ : ℝ),
        {f : α →ᵇ ℝ | (∀ y : β, |c₀ (x, y) - c₀ (x', y)| ≤ δ) → |f x - f x'| ≤ δ} by
      ext f; simp [ℱ]]
    refine (isClosed_eq (continuous_integral_bcf μα) continuous_const).inter
      (isClosed_iInter fun x ↦ isClosed_iInter fun x' ↦ isClosed_iInter fun δ ↦ ?_)
    by_cases hcond : ∀ y : β, |c₀ (x, y) - c₀ (x', y)| ≤ δ
    · rw [show {f : α →ᵇ ℝ | (∀ y : β, |c₀ (x, y) - c₀ (x', y)| ≤ δ) → |f x - f x'| ≤ δ} =
          {f : α →ᵇ ℝ | |f x - f x'| ≤ δ} by ext f; simp [hcond]]
      exact isClosed_le ((continuous_eval_const x).sub (continuous_eval_const x')).abs
        continuous_const
    · rw [show {f : α →ᵇ ℝ | (∀ y : β, |c₀ (x, y) - c₀ (x', y)| ≤ δ) → |f x - f x'| ≤ δ} =
          Set.univ by ext f; simp [hcond]]
      exact isClosed_univ
  have hℱ_bound : ∀ (f : α →ᵇ ℝ) (x : α), f ∈ ℱ → f x ∈ Set.Icc (-M_c) M_c := fun f x hf ↦ by
    have hf_osc : ∀ x' : α, |f x - f x'| ≤ M_c := fun x' ↦ hf.2 x x' M_c fun y ↦ abs_le.mpr
      ⟨by linarith [hc₀_nonneg (x, y), hM_c (x', y)], by linarith [hc₀_nonneg (x', y), hM_c (x, y)]⟩
    have hval : |f x| ≤ M_c := calc
      |f x| = |∫ x', (f x - f x') ∂μα| := by
        rw [integral_sub (integrable_const _) (integrable_compact μα f.continuous), hf.1,
          sub_zero, integral_const]; simp
      _ ≤ ∫ x', |f x - f x'| ∂μα := abs_integral_le_integral_abs
      _ ≤ ∫ _, M_c ∂μα :=
        integral_mono (integrable_compact μα (continuous_const.sub f.continuous).abs)
          (integrable_const _) hf_osc
      _ = M_c := by simp
    exact abs_le.mp hval
  have hℱ_equi : Equicontinuous ((↑) : ℱ → α → ℝ) := by
    intro x₀
    rw [Metric.equicontinuousAt_iff]
    intro η hη
    obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hc₀)) (η / 2) (half_pos hη)
    refine ⟨δ, hδ_pos, fun x hx ⟨f, hf⟩ ↦ ?_⟩
    have hosc : ∀ y : β, |c₀ (x₀, y) - c₀ (x, y)| ≤ η / 2 := fun y ↦
      (hδ (by simpa [Prod.dist_eq, dist_self, dist_comm x x₀] using hx :
        dist (x₀, y) (x, y) < δ)).le
    rw [Real.dist_eq]
    exact (hf.2 x₀ x (η / 2) hosc).trans_lt (half_lt_self hη)
  have hℱ_compact : IsCompact ℱ := BoundedContinuousFunction.arzela_ascoli₂
    (Set.Icc (-M_c) M_c) isCompact_Icc ℱ hℱ_closed hℱ_bound hℱ_equi
  let c₀_swap : β × α → ℝ := fun p ↦ c₀ p.swap
  have hc₀_swap : Continuous c₀_swap := hc₀.comp continuous_swap
  have hc₀_swap_nonneg : ∀ p, 0 ≤ c₀_swap p := fun p ↦ hc₀_nonneg p.swap
  let T₁ : (β →ᵇ ℝ) → (α →ᵇ ℝ) := qotRootOp c₀ hc₀ hc₀_nonneg νβ ε hε
  let T₂ : (α →ᵇ ℝ) → (β →ᵇ ℝ) := qotRootOp c₀_swap hc₀_swap hc₀_swap_nonneg μα ε hε
  let Ψ : (α →ᵇ ℝ) → ℝ := fun f ↦ qotDualFun c₀ μα νβ ε f (T₂ f)
  have hΨ_cont : Continuous Ψ := (continuous_qotDualFun c₀ hc₀ μα νβ ε).comp
    (continuous_id.prodMk
      (lipschitzWith_qotRootOp c₀_swap hc₀_swap hc₀_swap_nonneg μα ε hε).continuous)
  obtain ⟨f_star, hf_star_mem, hf_star_max⟩ :=
    hℱ_compact.exists_isMaxOn ⟨0, h0_mem⟩ hΨ_cont.continuousOn
  let g_star : β →ᵇ ℝ := T₂ f_star
  let f₁ : α →ᵇ ℝ := T₁ g_star
  let m : ℝ := ∫ x, f₁ x ∂μα
  let f' : α →ᵇ ℝ := f₁ - BoundedContinuousFunction.const α m
  have hf'_mem : f' ∈ ℱ := by
    refine ⟨?_, fun x x' δ hδ ↦ ?_⟩
    · change ∫ x, (f₁ x - m) ∂μα = 0
      rw [integral_sub (integrable_compact μα f₁.continuous) (integrable_const _), integral_const]
      simp [m]
    · change |(f₁ x - m) - (f₁ x' - m)| ≤ δ
      rw [sub_sub_sub_cancel_right]
      exact qotRootVal_osc_le c₀ hc₀ hc₀_nonneg νβ g_star ε hε hδ
  have hΨ_le : Ψ f' ≤ Ψ f_star := hf_star_max hf'_mem
  have hT₂_opt :
      qotDualFun c₀ μα νβ ε f' (g_star + BoundedContinuousFunction.const β m) ≤ Ψ f' := by
    have hswap := qotDualFun_le_qotDualFun_rootOp c₀_swap hc₀_swap hc₀_swap_nonneg νβ μα ε hε
      (g_star + BoundedContinuousFunction.const β m) f'
    rw [qotDualFun_swap, qotDualFun_swap] at hswap
    have hnonneg : 0 ≤ (2 * ε)⁻¹ * ∫ w : β × α,
        (max (T₂ f' w.1 + f' w.2 - c₀_swap w) 0 -
          max ((g_star + BoundedContinuousFunction.const β m) w.1 + f' w.2 - c₀_swap w) 0) ^ 2
        ∂(νβ.prod μα) :=
      mul_nonneg (inv_nonneg.mpr (by linarith)) (integral_nonneg fun _ ↦ sq_nonneg _)
    linarith
  have hshift := qotDualFun_sub_const_add_const c₀ μα νβ ε f₁ g_star m
  have hT₁_opt :=
    qotDualFun_le_qotDualFun_rootOp c₀ hc₀ hc₀_nonneg μα νβ ε hε f_star g_star
  have hint_zero : ∫ z : α × β,
      (max (f₁ z.1 + g_star z.2 - c₀ z) 0 -
        max (f_star z.1 + g_star z.2 - c₀ z) 0) ^ 2 ∂(μα.prod νβ) ≤ 0 := by
    have hchain : (2 * ε)⁻¹ * ∫ z : α × β,
        (max (f₁ z.1 + g_star z.2 - c₀ z) 0 -
          max (f_star z.1 + g_star z.2 - c₀ z) 0) ^ 2 ∂(μα.prod νβ) ≤ 0 := by
      have : Ψ f_star = qotDualFun c₀ μα νβ ε f_star g_star := rfl
      linarith
    exact nonpos_of_mul_nonpos_right hchain (inv_pos.mpr (by linarith))
  have hhinge_eq : ∀ z : α × β,
      max (f₁ z.1 + g_star z.2 - c₀ z) 0 = max (f_star z.1 + g_star z.2 - c₀ z) 0 := fun z ↦ by
    by_contra hne
    have hcont_sq : Continuous fun w : α × β ↦
        (max (f₁ w.1 + g_star w.2 - c₀ w) 0 -
          max (f_star w.1 + g_star w.2 - c₀ w) 0) ^ 2 :=
      ((((((f₁.continuous.comp continuous_fst).add
        (g_star.continuous.comp continuous_snd)).sub hc₀).max continuous_const).sub
        ((((f_star.continuous.comp continuous_fst).add
          (g_star.continuous.comp continuous_snd)).sub hc₀).max continuous_const))).pow 2
    exact hint_zero.not_gt (integral_pos_of_integrable_nonneg_ne_zero hcont_sq
      (integrable_compact (μα.prod νβ) hcont_sq) (fun _ ↦ sq_nonneg _)
      (pow_ne_zero 2 (sub_ne_zero.mpr hne)))
  refine ⟨f_star.toContinuousMap, g_star.toContinuousMap, fun x ↦ ?_, fun y ↦ ?_⟩
  · change ∫ y : β, max (f_star x + g_star y - c₀ (x, y)) 0 ∂νβ = ε
    rw [show (fun y : β ↦ max (f_star x + g_star y - c₀ (x, y)) 0) =
        fun y : β ↦ max (f₁ x + g_star y - c₀ (x, y)) 0 from funext fun y ↦ (hhinge_eq (x, y)).symm]
    exact qotRootOp_spec c₀ hc₀ hc₀_nonneg νβ ε hε g_star x
  · change ∫ x : α, max (f_star x + g_star y - c₀ (x, y)) 0 ∂μα = ε
    rw [show (fun x : α ↦ max (f_star x + g_star y - c₀ (x, y)) 0) =
        fun x : α ↦ max (g_star y + f_star x - c₀_swap (y, x)) 0 from funext fun x ↦ by
      dsimp only [c₀_swap]; rw [Prod.swap_prod_mk, add_comm (f_star x)]]
    exact qotRootOp_spec c₀_swap hc₀_swap hc₀_swap_nonneg μα ε hε f_star y

/-- **Existence of continuous dual KKT potentials for QOT (Lorenz–Manns–Meyer).**
Let `μ` and `ν` be Borel probability measures on metric spaces `X` and `Y` whose topological
supports are compact and carry full measure (`μ (Measure.support μ)ᶜ = 0` and
`ν (Measure.support ν)ᶜ = 0`, which hold automatically when `X` and `Y` are second-countable or
hereditarily Lindelöf, or when `μ` and `ν` are inner regular). For any continuous nonnegative cost
`c` on `Measure.support μ ×ˢ Measure.support ν` and any `ε > 0`, there exist globally continuous
potentials `f : X → ℝ` and `g : Y → ℝ` solving the regularized KKT marginal equations on the
supports. -/
theorem exists_qot_dual_potentials
    {X : Type u₁} {Y : Type u₂}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_comp : IsCompact (Measure.support μ)) (hν_comp : IsCompact (Measure.support ν))
    (hμ_supp : μ (Measure.support μ)ᶜ = 0) (hν_supp : ν (Measure.support ν)ᶜ = 0)
    {c : X × Y → ℝ} (hc_cont : ContinuousOn c (Measure.support μ ×ˢ Measure.support ν))
    (hc_nonneg : ∀ z ∈ Measure.support μ ×ˢ Measure.support ν, 0 ≤ c z)
    {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) :
    ∃ (f : X → ℝ) (g : Y → ℝ), Continuous f ∧ Continuous g ∧
      (∀ x ∈ Measure.support μ, ∫ y, max (f x + g y - c (x, y)) 0 ∂ν = (ε : ℝ)) ∧
      (∀ y ∈ Measure.support ν, ∫ x, max (f x + g y - c (x, y)) 0 ∂μ = (ε : ℝ)) := by
  have : CompactSpace (Measure.support μ) := isCompact_iff_compactSpace.mp hμ_comp
  have : CompactSpace (Measure.support ν) := isCompact_iff_compactSpace.mp hν_comp
  have : Nonempty (Measure.support μ) :=
    (nonempty_support_of_measure_compl_eq_zero hμ_supp).to_subtype
  have : Nonempty (Measure.support ν) :=
    (nonempty_support_of_measure_compl_eq_zero hν_supp).to_subtype
  have : BorelSpace (Measure.support μ) := borelSpace_support μ
  have : BorelSpace (Measure.support ν) := borelSpace_support ν
  let μα : Measure (Measure.support μ) := μ.comap Subtype.val
  let νβ : Measure (Measure.support ν) := ν.comap Subtype.val
  have : IsProbabilityMeasure μα := isProbabilityMeasure_comap_support hμ_supp
  have : IsProbabilityMeasure νβ := isProbabilityMeasure_comap_support hν_supp
  have : μα.IsOpenPosMeasure := isOpenPosMeasure_comap_support hμ_supp
  have : νβ.IsOpenPosMeasure := isOpenPosMeasure_comap_support hν_supp
  let c₀ : Measure.support μ × Measure.support ν → ℝ := fun z ↦ c (z.1.1, z.2.1)
  have hc₀ : Continuous c₀ := continuous_prodSupport_cost hc_cont
  have hc₀_nonneg : ∀ z, 0 ≤ c₀ z := fun z ↦ hc_nonneg _ ⟨z.1.2, z.2.2⟩
  obtain ⟨f₀, g₀, hf₀_eq, hg₀_eq⟩ :=
    exists_compact_qot_dual_potentials (μα := μα) (νβ := νβ) hc₀ hc₀_nonneg hε
  obtain ⟨f, hf_ext⟩ := f₀.exists_restrict_eq Measure.isClosed_support
  obtain ⟨g, hg_ext⟩ := g₀.exists_restrict_eq Measure.isClosed_support
  refine ⟨f, g, f.continuous, g.continuous, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rw [← Measure.restrict_eq_self_of_ae_mem (μ := ν) (s := Measure.support ν)
      (mem_ae_iff.mpr hν_supp), ← integral_subtype_comap Measure.isClosed_support.measurableSet]
    refine (integral_congr_ae (ae_of_all _ fun y' ↦ ?_)).trans (hf₀_eq ⟨x, hx⟩)
    rw [congrArg (fun φ : C(Measure.support μ, ℝ) ↦ φ ⟨x, hx⟩) hf_ext.symm,
      congrArg (fun φ : C(Measure.support ν, ℝ) ↦ φ y') hg_ext.symm]; rfl
  · rw [← Measure.restrict_eq_self_of_ae_mem (μ := μ) (s := Measure.support μ)
      (mem_ae_iff.mpr hμ_supp), ← integral_subtype_comap Measure.isClosed_support.measurableSet]
    refine (integral_congr_ae (ae_of_all _ fun x' ↦ ?_)).trans (hg₀_eq ⟨y, hy⟩)
    rw [congrArg (fun φ : C(Measure.support μ, ℝ) ↦ φ x') hf_ext.symm,
      congrArg (fun φ : C(Measure.support ν, ℝ) ↦ φ ⟨y, hy⟩) hg_ext.symm]; rfl

end Existence

/-! ### 4. Primal Optimality, Uniqueness, and KKT Characterization -/

section PrimalOptimality

private lemma integrable_hinge_row {X : Type*} {Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure ν]
    (hν_comp : IsCompact (Measure.support ν)) (hν_supp : ν (Measure.support ν)ᶜ = 0)
    {c : X × Y → ℝ} (hc_cont : ContinuousOn c (Measure.support μ ×ˢ Measure.support ν))
    {f : X → ℝ} {g : Y → ℝ} (hg : Continuous g) {x : X} (hx : x ∈ Measure.support μ) :
    Integrable (fun y ↦ max (f x + g y - c (x, y)) 0) ν := by
  have : CompactSpace (Measure.support ν) := isCompact_iff_compactSpace.mp hν_comp
  have : Nonempty (Measure.support ν) :=
    (nonempty_support_of_measure_compl_eq_zero hν_supp).to_subtype
  have : BorelSpace (Measure.support ν) := borelSpace_support ν
  have hcont_sub : Continuous fun y : Measure.support ν ↦ max (f x + g y.1 - c (x, y.1)) 0 := by
    rw [continuousOn_iff_continuous_domRestrict] at hc_cont
    have hc_y : Continuous fun y : Measure.support ν ↦ c (x, y.1) :=
      hc_cont.comp ((continuous_const.prodMk continuous_subtype_val).subtype_mk fun y ↦ ⟨hx, y.2⟩)
    exact ((continuous_const.add (hg.comp continuous_subtype_val)).sub hc_y).max continuous_const
  let eY : Measure.support ν → Y := Subtype.val
  have heY : MeasurableEmbedding eY :=
    MeasurableEmbedding.subtype_coe (Measure.isClosed_support (μ := ν)).measurableSet
  let h_sub : Measure.support ν → ℝ := fun y ↦ max (f x + g y.1 - c (x, y.1)) 0
  let h_ext : Y → ℝ := Function.extend eY h_sub 0
  have h_meas : Measurable h_ext := heY.measurable_extend hcont_sub.measurable measurable_const
  obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty (α := Measure.support ν)) hcont_sub.continuousOn
  let M : ℝ := max (h_sub y₀) 0
  have h_bdd : ∀ y : Y, |h_ext y| ≤ M := fun y ↦ by
    by_cases hy : y ∈ Measure.support ν
    · have hval : h_ext y = h_sub ⟨y, hy⟩ := heY.injective.extend_apply h_sub 0 ⟨y, hy⟩
      rw [hval, abs_of_nonneg (le_max_right _ _)]
      exact (hy₀ (Set.mem_univ ⟨y, hy⟩)).trans (le_max_left _ _)
    · have hy_mem : y ∉ Set.range eY := fun ⟨y', hy'⟩ ↦ hy (hy' ▸ y'.2)
      dsimp only [h_ext]
      rw [Function.extend_apply' _ _ _ hy_mem]
      simpa only [Pi.zero_apply, abs_zero] using le_max_right (h_sub y₀) 0
  refine (Integrable.of_bound h_meas.aestronglyMeasurable M (ae_of_all _ fun y ↦ by
    simpa only [Real.norm_eq_abs] using h_bdd y)).congr ?_
  filter_upwards [mem_ae_iff.mpr hν_supp] with y hy
  exact heY.injective.extend_apply h_sub 0 ⟨y, hy⟩

/-- Given continuous dual KKT potentials `(f, g)` satisfying the marginal equations on
`Measure.support μ` and `Measure.support ν`, the induced hinge-density measure against `μ.prod ν`
is a coupling of `μ` and `ν`. -/
theorem isCoupling_of_qot_dual_potentials
    {X : Type u₁} {Y : Type u₂}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_comp : IsCompact (Measure.support μ)) (hν_comp : IsCompact (Measure.support ν))
    (hμ_supp : μ (Measure.support μ)ᶜ = 0) (hν_supp : ν (Measure.support ν)ᶜ = 0)
    {c : X × Y → ℝ} (hc_cont : ContinuousOn c (Measure.support μ ×ˢ Measure.support ν))
    {ε : ℝ≥0} (hε : 0 < (ε : ℝ))
    {f : X → ℝ} {g : Y → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf_eq : ∀ x ∈ Measure.support μ, ∫ y, max (f x + g y - c (x, y)) 0 ∂ν = (ε : ℝ))
    (hg_eq : ∀ y ∈ Measure.support ν, ∫ x, max (f x + g y - c (x, y)) 0 ∂μ = (ε : ℝ)) :
    IsCoupling
      ((μ.prod ν).withDensity fun z ↦ ENNReal.ofReal (max (f z.1 + g z.2 - c z) 0 / (ε : ℝ)))
      μ ν := by
  obtain ⟨c_tilde, hc_tilde_meas, hc_tilde_eq, -⟩ :=
    exists_measurable_cost_extension hμ_comp hν_comp hc_cont
  have hd_meas : Measurable fun z : X × Y ↦
      ENNReal.ofReal (max (f z.1 + g z.2 - c_tilde z) 0 / (ε : ℝ)) :=
    (((((hf.measurable.comp measurable_fst).add (hg.measurable.comp measurable_snd)).sub
      hc_tilde_meas).max measurable_const).div_const _).ennreal_ofReal
  have hdens_aemeas : AEMeasurable
      (fun z ↦ ENNReal.ofReal (max (f z.1 + g z.2 - c z) 0 / (ε : ℝ))) (μ.prod ν) := by
    refine hd_meas.aemeasurable.congr ?_
    filter_upwards [prod_support_mem_ae hμ_supp hν_supp (isCoupling_prod μ ν)] with z hz
    rw [hc_tilde_eq z hz]
  refine isCoupling_withDensity_of_lintegral_eq (μ := μ) (ν := ν) (κ := 1)
    (by simp) hdens_aemeas ?_ ?_
  · filter_upwards [mem_ae_iff.mpr hμ_supp] with x hx
    have hint := (integrable_hinge_row (f := f) hν_comp hν_supp hc_cont hg hx).div_const (ε : ℝ)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun y ↦ div_nonneg (le_max_right _ _) hε.le),
      integral_div, hf_eq x hx, div_self hε.ne', ENNReal.ofReal_one]
  · filter_upwards [mem_ae_iff.mpr hν_supp] with y hy
    have hc_swap : ContinuousOn (fun p : Y × X ↦ c p.swap)
        (Measure.support ν ×ˢ Measure.support μ) :=
      hc_cont.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩
    have hint : Integrable (fun x ↦ max (f x + g y - c (x, y)) 0 / (ε : ℝ)) μ := by
      have hrow :=
        (integrable_hinge_row (f := g) hμ_comp hμ_supp hc_swap hf hy).div_const (ε : ℝ)
      simpa [add_comm (g y)] using hrow
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x ↦ div_nonneg (le_max_right _ _) hε.le),
      integral_div, hg_eq y hy, div_self hε.ne', ENNReal.ofReal_one]

private lemma kkt_hinge_gap_ineq (c f g u u_star ε : ℝ) (hu : 0 ≤ u) (hε : 0 < ε)
    (hu_star : u_star = max (f + g - c) 0 / ε) :
    ε / 2 * (u - u_star) ^ 2 ≤
      (c * u + ε / 2 * u ^ 2) - (c * u_star + ε / 2 * u_star ^ 2) -
        (f + g) * (u - u_star) := by
  have hterm : 0 ≤ (ε * u_star - (f + g - c)) * (u - u_star) := by
    rw [show ε * u_star = max (f + g - c) 0 by rw [hu_star, mul_div_cancel₀ _ hε.ne']]
    rcases le_total (f + g - c) 0 with h | h
    · have hu_star0 : u_star = 0 := by rw [hu_star, max_eq_right h, zero_div]
      rw [max_eq_right h, hu_star0, sub_zero]
      exact mul_nonneg (by linarith) hu
    · rw [max_eq_left h, sub_self, zero_mul]
  nlinarith

private lemma exists_bounded_measurable_on_support {Z : Type*}
    [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {μ : Measure Z} (hcomp : IsCompact (Measure.support μ)) (hne : (Measure.support μ).Nonempty)
    {φ : Z → ℝ} (hφ : Continuous φ) :
    ∃ (φ₀ : Z → ℝ) (M : ℝ), Measurable φ₀ ∧ 0 ≤ M ∧ (∀ z, |φ₀ z| ≤ M) ∧
      ∀ z ∈ Measure.support μ, φ₀ z = φ z := by
  have : CompactSpace (Measure.support μ) := isCompact_iff_compactSpace.mp hcomp
  have : Nonempty (Measure.support μ) := hne.to_subtype
  obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty (α := Measure.support μ)) (hφ.abs.comp continuous_subtype_val).continuousOn
  refine ⟨(Measure.support μ).indicator φ, |φ z₀.1|,
    hφ.measurable.indicator Measure.isClosed_support.measurableSet, abs_nonneg _, fun z ↦ ?_,
    fun z hz ↦ Set.indicator_of_mem hz _⟩
  by_cases hz : z ∈ Measure.support μ
  · simpa [hz] using hz₀ (Set.mem_univ ⟨z, hz⟩)
  · simp [hz]

private lemma qot_coupling_cost_gap_of_dual_potentials
    {X : Type u₁} {Y : Type u₂}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_comp : IsCompact (Measure.support μ)) (hν_comp : IsCompact (Measure.support ν))
    (hμ_supp : μ (Measure.support μ)ᶜ = 0) (hν_supp : ν (Measure.support ν)ᶜ = 0)
    {c : X × Y → ℝ} (hc_cont : ContinuousOn c (Measure.support μ ×ˢ Measure.support ν))
    (hc_nonneg : ∀ z ∈ Measure.support μ ×ˢ Measure.support ν, 0 ≤ c z)
    {ε : ℝ≥0} (hε : 0 < (ε : ℝ))
    {f : X → ℝ} {g : Y → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf_eq : ∀ x ∈ Measure.support μ, ∫ y, max (f x + g y - c (x, y)) 0 ∂ν = (ε : ℝ))
    (hg_eq : ∀ y ∈ Measure.support ν, ∫ x, max (f x + g y - c (x, y)) 0 ∂μ = (ε : ℝ)) :
    let π_star := (μ.prod ν).withDensity
      fun z ↦ ENNReal.ofReal (max (f z.1 + g z.2 - c z) 0 / (ε : ℝ))
    let obj : Measure (X × Y) → ℝ≥0∞ := fun π ↦
      ∫⁻ z, ENNReal.ofReal (c z) ∂π +
        (ε : ℝ≥0∞) / 2 * quadraticallyRegularizedL2Penalty π (μ.prod ν)
    obj π_star = ENNReal.ofReal (∫ x, f x ∂μ + ∫ y, g y ∂ν -
        (2 * (ε : ℝ))⁻¹ * ∫ z : X × Y, max (f z.1 + g z.2 - c z) 0 ^ 2 ∂(μ.prod ν)) ∧
      ∀ π, IsCoupling π μ ν → obj π_star ≤ obj π ∧ (obj π = obj π_star → π = π_star) := by
  intro π_star obj
  obtain ⟨c_tilde, M_c, hc_meas, hMc0, hc_bdd, hc_eq⟩ :=
    exists_measurable_nonneg_bound_cost hμ_comp hν_comp hc_cont hc_nonneg
  have hπ_star : IsCoupling π_star μ ν :=
    isCoupling_of_qot_dual_potentials hμ_comp hν_comp hμ_supp hν_supp hc_cont hε hf hg hf_eq hg_eq
  obtain ⟨f_bdd, M_f, hf_bdd_meas, hMf0, hf_bdd_le, hf_eq_s⟩ :=
    exists_bounded_measurable_on_support hμ_comp
      (nonempty_support_of_measure_compl_eq_zero hμ_supp) hf
  obtain ⟨g_bdd, M_g, hg_bdd_meas, hMg0, hg_bdd_le, hg_eq_s⟩ :=
    exists_bounded_measurable_on_support hν_comp
      (nonempty_support_of_measure_compl_eq_zero hν_supp) hg
  let u_star : X × Y → ℝ := fun z ↦ max (f_bdd z.1 + g_bdd z.2 - c_tilde z) 0 / (ε : ℝ)
  have hu_star_meas : Measurable u_star :=
    (((((hf_bdd_meas.comp measurable_fst).add (hg_bdd_meas.comp measurable_snd)).sub
      hc_meas).max measurable_const).div_const _)
  have hu_star_nonneg : ∀ z, 0 ≤ u_star z := fun z ↦ div_nonneg (le_max_right _ _) hε.le
  let M_u : ℝ := (M_f + M_g + M_c) / (ε : ℝ)
  have hu_star_le : ∀ z, u_star z ≤ M_u := fun z ↦ div_le_div_of_nonneg_right
    (max_le (by linarith [(abs_le.mp (hf_bdd_le z.1)).2, (abs_le.mp (hg_bdd_le z.2)).2,
      (hc_bdd z).1]) (by linarith)) hε.le
  have hu_star_int : Integrable u_star (μ.prod ν) :=
    Integrable.of_bound hu_star_meas.aestronglyMeasurable M_u (ae_of_all _ fun z ↦ by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hu_star_nonneg z)] using hu_star_le z)
  have hu_star_sq_int : Integrable (fun z ↦ u_star z ^ 2) (μ.prod ν) :=
    Integrable.of_bound (hu_star_meas.pow_const 2).aestronglyMeasurable (M_u ^ 2)
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hu_star_nonneg z) (hu_star_le z) 2)
  have hprod_supp : Measure.support μ ×ˢ Measure.support ν ∈ ae (μ.prod ν) :=
    prod_support_mem_ae hμ_supp hν_supp (isCoupling_prod μ ν)
  have hπ_star_eq : π_star = (μ.prod ν).withDensity fun z ↦ ENNReal.ofReal (u_star z) := by
    refine withDensity_congr_ae ?_
    filter_upwards [hprod_supp] with z hz
    simp only [u_star, hf_eq_s z.1 hz.1, hg_eq_s z.2 hz.2, hc_eq z hz]
  have hπ_star_ac : π_star ≪ μ.prod ν := withDensity_absolutelyContinuous _ _
  have hrn_star : π_star.rnDeriv (μ.prod ν) =ᵐ[μ.prod ν] fun z ↦ ENNReal.ofReal (u_star z) := by
    rw [hπ_star_eq]
    exact Measure.rnDeriv_withDensity (μ.prod ν) hu_star_meas.ennreal_ofReal
  have obj_eval : ∀ {π : Measure (X × Y)} (hπ : IsCoupling π μ ν)
      (hac : π ≪ μ.prod ν) {u : X × Y → ℝ},
      Measurable u → (∀ z, 0 ≤ u z) →
      (π.rnDeriv (μ.prod ν) =ᵐ[μ.prod ν] fun z ↦ ENNReal.ofReal (u z)) →
      Integrable (fun z ↦ u z ^ 2) (μ.prod ν) →
      Integrable u (μ.prod ν) →
      obj π = ENNReal.ofReal (∫ z, (c_tilde z * u z + (ε : ℝ) / 2 * u z ^ 2) ∂(μ.prod ν)) ∧
        Integrable (fun z ↦ c_tilde z * u z + (ε : ℝ) / 2 * u z ^ 2) (μ.prod ν) ∧
        Integrable (fun z ↦ (f_bdd z.1 + g_bdd z.2) * u z) (μ.prod ν) ∧
        ∫ z, (f_bdd z.1 + g_bdd z.2) * u z ∂(μ.prod ν) = ∫ x, f_bdd x ∂μ + ∫ y, g_bdd y ∂ν := by
    intro π hπ hac u hu_meas hu_nonneg hrn hu_sq_int hu_int
    have : IsFiniteMeasure π := hπ.isFiniteMeasure
    have hπ_eq : π = (μ.prod ν).withDensity fun z ↦ ENNReal.ofReal (u z) :=
      (Measure.withDensity_rnDeriv_eq π (μ.prod ν) hac).symm.trans (withDensity_congr_ae hrn)
    have hc_u_int : Integrable (fun z ↦ c_tilde z * u z) (μ.prod ν) := by
      refine (hu_int.const_mul M_c).mono' (hc_meas.mul hu_meas).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc_bdd z).1,
        abs_of_nonneg (hu_nonneg z)]
      exact mul_le_mul_of_nonneg_right (hc_bdd z).2 (hu_nonneg z)
    have hcost_eq : ∫⁻ z, ENNReal.ofReal (c z) ∂π =
        ENNReal.ofReal (∫ z, c_tilde z * u z ∂(μ.prod ν)) := by
      have hc_ae_π : (fun z ↦ ENNReal.ofReal (c z)) =ᵐ[π] fun z ↦ ENNReal.ofReal (c_tilde z) := by
        filter_upwards [prod_support_mem_ae hμ_supp hν_supp hπ] with z hz
        rw [hc_eq z hz]
      rw [lintegral_congr_ae hc_ae_π, hπ_eq,
        lintegral_withDensity_eq_lintegral_mul _ hu_meas.ennreal_ofReal hc_meas.ennreal_ofReal]
      simp_rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hu_nonneg _), mul_comm (u _)]
      rw [← ofReal_integral_eq_lintegral_ofReal hc_u_int
        (ae_of_all _ fun z ↦ mul_nonneg (hc_bdd z).1 (hu_nonneg z))]
    have hpen_eq : (ε : ℝ≥0∞) / 2 * quadraticallyRegularizedL2Penalty π (μ.prod ν) =
        ENNReal.ofReal ((ε : ℝ) / 2 * ∫ z, u z ^ 2 ∂(μ.prod ν)) := by
      rw [quadraticallyRegularizedL2Penalty_of_ac hac]
      have hae_sq : (fun z ↦ π.rnDeriv (μ.prod ν) z ^ 2) =ᵐ[μ.prod ν]
          fun z ↦ ENNReal.ofReal (u z ^ 2) := by
        filter_upwards [hrn] with z hz
        rw [hz, ← ENNReal.ofReal_pow (hu_nonneg z)]
      rw [lintegral_congr_ae hae_sq,
        ← ofReal_integral_eq_lintegral_ofReal hu_sq_int (ae_of_all _ fun z ↦ sq_nonneg (u z))]
      have hε2 : (ε : ℝ≥0∞) / 2 = ENNReal.ofReal ((ε : ℝ) / 2) := by
        rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat]
      rw [hε2, ← ENNReal.ofReal_mul (div_nonneg hε.le (by norm_num))]
    have hobj_eq : obj π =
        ENNReal.ofReal (∫ z, (c_tilde z * u z + (ε : ℝ) / 2 * u z ^ 2) ∂(μ.prod ν)) := by
      dsimp only [obj]
      rw [hcost_eq, hpen_eq,
        ← ENNReal.ofReal_add (integral_nonneg fun z ↦ mul_nonneg (hc_bdd z).1 (hu_nonneg z))
          (mul_nonneg (div_nonneg hε.le (by norm_num)) (integral_nonneg fun z ↦ sq_nonneg (u z))),
        ← integral_const_mul, ← integral_add hc_u_int (hu_sq_int.const_mul _)]
    have hf_u_int : Integrable (fun z ↦ f_bdd z.1 * u z) (μ.prod ν) :=
      (hu_int.const_mul M_f).mono' ((hf_bdd_meas.comp measurable_fst).mul
        hu_meas).aestronglyMeasurable (ae_of_all _ fun z ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu_nonneg z)]
        exact mul_le_mul_of_nonneg_right (hf_bdd_le z.1) (hu_nonneg z))
    have hg_u_int : Integrable (fun z ↦ g_bdd z.2 * u z) (μ.prod ν) :=
      (hu_int.const_mul M_g).mono' ((hg_bdd_meas.comp measurable_snd).mul
        hu_meas).aestronglyMeasurable (ae_of_all _ fun z ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu_nonneg z)]
        exact mul_le_mul_of_nonneg_right (hg_bdd_le z.2) (hu_nonneg z))
    have hfg_u_int : Integrable (fun z ↦ (f_bdd z.1 + g_bdd z.2) * u z) (μ.prod ν) :=
      (hf_u_int.add hg_u_int).congr (ae_of_all _ fun z ↦ by dsimp; ring)
    have hfg_eq : ∫ z, (f_bdd z.1 + g_bdd z.2) * u z ∂(μ.prod ν) =
        ∫ x, f_bdd x ∂μ + ∫ y, g_bdd y ∂ν := by
      simp_rw [add_mul]
      rw [integral_add hf_u_int hg_u_int,
        show ∫ z, f_bdd z.1 * u z ∂(μ.prod ν) = ∫ x, f_bdd x ∂μ by
          rw [← hπ.integral_comp_fst hf_bdd_meas.aestronglyMeasurable, hπ_eq,
            integral_withDensity_eq_integral_toReal_smul hu_meas.ennreal_ofReal
              (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
          exact integral_congr_ae (ae_of_all _ fun z ↦ by
            dsimp only; rw [ENNReal.toReal_ofReal (hu_nonneg z), smul_eq_mul, mul_comm]),
        show ∫ z, g_bdd z.2 * u z ∂(μ.prod ν) = ∫ y, g_bdd y ∂ν by
          rw [← hπ.integral_comp_snd hg_bdd_meas.aestronglyMeasurable, hπ_eq,
            integral_withDensity_eq_integral_toReal_smul hu_meas.ennreal_ofReal
              (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
          exact integral_congr_ae (ae_of_all _ fun z ↦ by
            dsimp only; rw [ENNReal.toReal_ofReal (hu_nonneg z), smul_eq_mul, mul_comm])]
    exact ⟨hobj_eq, hc_u_int.add (hu_sq_int.const_mul _), hfg_u_int, hfg_eq⟩
  obtain ⟨hobj_star, hJ_star_int, hfg_star_int, hfg_star_eq⟩ :=
    obj_eval hπ_star hπ_star_ac hu_star_meas hu_star_nonneg hrn_star hu_star_sq_int hu_star_int
  have hstar_val : obj π_star = ENNReal.ofReal (∫ x, f x ∂μ + ∫ y, g y ∂ν -
      (2 * (ε : ℝ))⁻¹ * ∫ z : X × Y, max (f z.1 + g z.2 - c z) 0 ^ 2 ∂(μ.prod ν)) := by
    have hf_ae : f_bdd =ᵐ[μ] f := by
      filter_upwards [mem_ae_iff.mpr hμ_supp] with x hx; exact hf_eq_s x hx
    have hg_ae : g_bdd =ᵐ[ν] g := by
      filter_upwards [mem_ae_iff.mpr hν_supp] with y hy; exact hg_eq_s y hy
    have hhinge_ae : (fun z : X × Y ↦ max (f z.1 + g z.2 - c z) 0 ^ 2) =ᵐ[μ.prod ν]
        fun z ↦ (ε : ℝ) ^ 2 * u_star z ^ 2 := by
      filter_upwards [hprod_supp] with z hz
      simp only [u_star, hf_eq_s z.1 hz.1, hg_eq_s z.2 hz.2, hc_eq z hz]
      field_simp [hε.ne']
    have hpt_id : ∀ z : X × Y,
        c_tilde z * u_star z + (ε : ℝ) / 2 * u_star z ^ 2 =
          (f_bdd z.1 + g_bdd z.2) * u_star z - (ε : ℝ) / 2 * u_star z ^ 2 := fun z ↦ by
      have hmul : (f_bdd z.1 + g_bdd z.2 - c_tilde z) * u_star z = (ε : ℝ) * u_star z ^ 2 := by
        dsimp only [u_star]
        rcases le_total (f_bdd z.1 + g_bdd z.2 - c_tilde z) 0 with h | h
        · simp [h]
        · rw [max_eq_left h]; field_simp [hε.ne']
      linarith
    rw [hobj_star]; simp_rw [hpt_id]
    rw [integral_sub hfg_star_int (hu_star_sq_int.const_mul _), hfg_star_eq,
      integral_congr_ae hf_ae, integral_congr_ae hg_ae, integral_congr_ae hhinge_ae,
      integral_const_mul, integral_const_mul]
    congr 1; field_simp [hε.ne']
  have hstar_fin : obj π_star < ⊤ := by rw [hobj_star]; exact ENNReal.ofReal_lt_top
  have hε_ne : ε ≠ 0 := NNReal.coe_pos.mp hε |>.ne'
  refine ⟨hstar_val, fun π hπ ↦ ?_⟩
  by_cases hac : π ≪ μ.prod ν
  · by_cases hfin_l2 : ∫⁻ z, π.rnDeriv (μ.prod ν) z ^ 2 ∂(μ.prod ν) = ⊤
    · have hobj_top : obj π = ⊤ := by
        dsimp only [obj]
        rw [quadraticallyRegularizedL2Penalty_of_ac hac, hfin_l2, ENNReal.mul_top, add_top]
        simp [ENNReal.div_eq_zero_iff, hε_ne]
      exact ⟨hobj_top ▸ le_top, fun hEq ↦ absurd (hEq.symm.trans hobj_top) hstar_fin.ne⟩
    · let r := π.rnDeriv (μ.prod ν)
      let u : X × Y → ℝ := fun z ↦ (r z).toReal
      have hu_meas : Measurable u := (Measure.measurable_rnDeriv π (μ.prod ν)).ennreal_toReal
      have hu_nonneg : ∀ z, 0 ≤ u z := fun _ ↦ ENNReal.toReal_nonneg
      have hr2_lt : ∀ᵐ z ∂(μ.prod ν), r z ^ 2 < ⊤ :=
        ae_lt_top ((Measure.measurable_rnDeriv π (μ.prod ν)).pow_const 2) hfin_l2
      have hr_lt_top : ∀ᵐ z ∂(μ.prod ν), r z < ⊤ := by
        filter_upwards [hr2_lt] with z hz
        by_contra hnot; rw [not_lt, top_le_iff] at hnot; simp [hnot] at hz
      have hrn : π.rnDeriv (μ.prod ν) =ᵐ[μ.prod ν] fun z ↦ ENNReal.ofReal (u z) :=
        hr_lt_top.mono fun z hz ↦ (ENNReal.ofReal_toReal hz.ne).symm
      have hu_sq_int : Integrable (fun z ↦ u z ^ 2) (μ.prod ν) :=
        (integrable_toReal_of_lintegral_ne_top
          ((Measure.measurable_rnDeriv π (μ.prod ν)).pow_const 2).aemeasurable hfin_l2).congr
          (ae_of_all _ fun z ↦ by dsimp only [u, r]; rw [ENNReal.toReal_pow])
      have hu_int : Integrable u (μ.prod ν) := by
        refine ((integrable_const (1 : ℝ)).add hu_sq_int).mono' hu_meas.aestronglyMeasurable
          (ae_of_all _ fun z ↦ ?_)
        simp only [Real.norm_eq_abs, Pi.add_apply, abs_of_nonneg (hu_nonneg z)]
        nlinarith [sq_nonneg (u z - 1)]
      obtain ⟨hobj_π, hJ_π_int, hfg_π_int, hfg_π_eq⟩ :=
        obj_eval hπ hac hu_meas hu_nonneg hrn hu_sq_int hu_int
      have hprod_int : Integrable (fun z ↦ u z * u_star z) (μ.prod ν) := by
        refine (hu_int.const_mul M_u).mono' (hu_meas.mul hu_star_meas).aestronglyMeasurable
          (ae_of_all _ fun z ↦ ?_)
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu_nonneg z),
          abs_of_nonneg (hu_star_nonneg z)]
        rw [mul_comm M_u]; exact mul_le_mul_of_nonneg_left (hu_star_le z) (hu_nonneg z)
      have hdiff_sq_base : Integrable (fun z ↦ (u z - u_star z) ^ 2) (μ.prod ν) := by
        rw [show (fun z ↦ (u z - u_star z) ^ 2) =
          fun z ↦ u z ^ 2 - 2 * (u z * u_star z) + u_star z ^ 2 by ext z; ring]
        exact (hu_sq_int.sub (hprod_int.const_mul 2)).add hu_star_sq_int
      have hfg_diff_fun : (fun z ↦ (f_bdd z.1 + g_bdd z.2) * (u z - u_star z)) =
          fun z ↦ (f_bdd z.1 + g_bdd z.2) * u z - (f_bdd z.1 + g_bdd z.2) * u_star z :=
        funext fun z ↦ mul_sub _ _ _
      have hfg_diff_int : Integrable (fun z ↦ (f_bdd z.1 + g_bdd z.2) * (u z - u_star z))
          (μ.prod ν) := by rw [hfg_diff_fun]; exact hfg_π_int.sub hfg_star_int
      have hgap_int : (ε : ℝ) / 2 * ∫ z, (u z - u_star z) ^ 2 ∂(μ.prod ν) ≤
          ∫ z, (c_tilde z * u z + (ε : ℝ) / 2 * u z ^ 2) ∂(μ.prod ν) -
            ∫ z, (c_tilde z * u_star z + (ε : ℝ) / 2 * u_star z ^ 2) ∂(μ.prod ν) := by
        have hmono := integral_mono (hdiff_sq_base.const_mul _)
          ((hJ_π_int.sub hJ_star_int).sub hfg_diff_int) fun z ↦
          kkt_hinge_gap_ineq (c_tilde z) (f_bdd z.1) (g_bdd z.2) (u z) (u_star z) (ε : ℝ)
            (hu_nonneg z) hε rfl
        have hfg_diff_zero : ∫ z, (f_bdd z.1 + g_bdd z.2) * (u z - u_star z) ∂(μ.prod ν) = 0 := by
          rw [hfg_diff_fun, integral_sub hfg_π_int hfg_star_int, hfg_π_eq, hfg_star_eq, sub_self]
        have h1 := integral_sub (hJ_π_int.sub hJ_star_int) hfg_diff_int
        dsimp only [Pi.sub_apply] at hmono h1
        rw [hfg_diff_zero, sub_zero, integral_sub hJ_π_int hJ_star_int] at h1
        rw [integral_const_mul] at hmono; linarith
      have hJ_le : ∫ z, (c_tilde z * u_star z + (ε : ℝ) / 2 * u_star z ^ 2) ∂(μ.prod ν) ≤
          ∫ z, (c_tilde z * u z + (ε : ℝ) / 2 * u z ^ 2) ∂(μ.prod ν) := by
        linarith [mul_nonneg (div_nonneg hε.le two_pos.le)
          (integral_nonneg (μ := μ.prod ν) fun z ↦ sq_nonneg (u z - u_star z))]
      refine ⟨hobj_star ▸ hobj_π ▸ ENNReal.ofReal_le_ofReal hJ_le, fun hEq ↦ ?_⟩
      rw [hobj_π, hobj_star] at hEq
      have hJ_eq := (ENNReal.ofReal_eq_ofReal_iff
        (integral_nonneg fun z ↦ add_nonneg (mul_nonneg (hc_bdd z).1 (hu_nonneg z))
          (mul_nonneg (div_nonneg hε.le (by norm_num)) (sq_nonneg _)))
        (integral_nonneg fun z ↦ add_nonneg (mul_nonneg (hc_bdd z).1 (hu_star_nonneg z))
          (mul_nonneg (div_nonneg hε.le (by norm_num)) (sq_nonneg _)))).mp hEq
      have hint_sq_zero : ∫ z, (u z - u_star z) ^ 2 ∂(μ.prod ν) = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right (by linarith) (div_pos hε two_pos))
          (integral_nonneg fun _ ↦ sq_nonneg _)
      have hae_u : (fun z ↦ ENNReal.ofReal (u z)) =ᵐ[μ.prod ν]
          fun z ↦ ENNReal.ofReal (u_star z) :=
        ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hdiff_sq_base).mp
          hint_sq_zero).mono fun _ hz ↦
            congrArg ENNReal.ofReal (sub_eq_zero.mp (sq_eq_zero_iff.mp hz))
      have : IsFiniteMeasure π := hπ.isFiniteMeasure
      rw [(Measure.withDensity_rnDeriv_eq π (μ.prod ν) hac).symm.trans (withDensity_congr_ae hrn),
        hπ_star_eq]
      exact withDensity_congr_ae hae_u
  · have hobj_top : obj π = ⊤ := by
      dsimp only [obj]
      rw [quadraticallyRegularizedL2Penalty_of_not_ac hac, ENNReal.mul_top, add_top]
      simp [ENNReal.div_eq_zero_iff, hε_ne]
    exact ⟨hobj_top ▸ le_top, fun hEq ↦ absurd (hEq.symm.trans hobj_top) hstar_fin.ne⟩

/-- Given continuous dual KKT potentials `(f, g)` satisfying the marginal equations on
`Measure.support μ` and `Measure.support ν`, the induced hinge-density coupling attains the
quadratically regularized optimal transport cost `quadraticallyRegularizedTransportCost`. -/
theorem attains_qot_of_dual_potentials
    {X : Type u₁} {Y : Type u₂}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_comp : IsCompact (Measure.support μ)) (hν_comp : IsCompact (Measure.support ν))
    (hμ_supp : μ (Measure.support μ)ᶜ = 0) (hν_supp : ν (Measure.support ν)ᶜ = 0)
    {c : X × Y → ℝ} (hc_cont : ContinuousOn c (Measure.support μ ×ˢ Measure.support ν))
    (hc_nonneg : ∀ z ∈ Measure.support μ ×ˢ Measure.support ν, 0 ≤ c z)
    {ε : ℝ≥0} (hε : 0 < (ε : ℝ))
    {f : X → ℝ} {g : Y → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf_eq : ∀ x ∈ Measure.support μ, ∫ y, max (f x + g y - c (x, y)) 0 ∂ν = (ε : ℝ))
    (hg_eq : ∀ y ∈ Measure.support ν, ∫ x, max (f x + g y - c (x, y)) 0 ∂μ = (ε : ℝ)) :
    ∫⁻ z, ENNReal.ofReal (c z)
        ∂((μ.prod ν).withDensity
          fun z ↦ ENNReal.ofReal (max (f z.1 + g z.2 - c z) 0 / (ε : ℝ))) +
      (ε : ℝ≥0∞) / 2 * quadraticallyRegularizedL2Penalty
        ((μ.prod ν).withDensity fun z ↦ ENNReal.ofReal (max (f z.1 + g z.2 - c z) 0 / (ε : ℝ)))
        (μ.prod ν) =
      quadraticallyRegularizedTransportCost (fun z ↦ ENNReal.ofReal (c z)) ε μ ν := by
  have hπ_star := isCoupling_of_qot_dual_potentials hμ_comp hν_comp hμ_supp hν_supp hc_cont hε
    hf hg hf_eq hg_eq
  have ⟨_, hgap⟩ := qot_coupling_cost_gap_of_dual_potentials hμ_comp hν_comp hμ_supp hν_supp
    hc_cont hc_nonneg hε hf hg hf_eq hg_eq
  exact le_antisymm
    (le_quadraticallyRegularizedTransportCost fun π hπ ↦ (hgap π hπ).1)
    (quadraticallyRegularizedTransportCost_le hπ_star _ ε)

/-- Every coupling `π` of `μ` and `ν` attaining `quadraticallyRegularizedTransportCost` agrees
with the hinge-density coupling induced by any continuous KKT potentials `(f, g)`. -/
theorem eq_of_attains_qot_of_dual_potentials
    {X : Type u₁} {Y : Type u₂}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_comp : IsCompact (Measure.support μ)) (hν_comp : IsCompact (Measure.support ν))
    (hμ_supp : μ (Measure.support μ)ᶜ = 0) (hν_supp : ν (Measure.support ν)ᶜ = 0)
    {c : X × Y → ℝ} (hc_cont : ContinuousOn c (Measure.support μ ×ˢ Measure.support ν))
    (hc_nonneg : ∀ z ∈ Measure.support μ ×ˢ Measure.support ν, 0 ≤ c z)
    {ε : ℝ≥0} (hε : 0 < (ε : ℝ))
    {f : X → ℝ} {g : Y → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf_eq : ∀ x ∈ Measure.support μ, ∫ y, max (f x + g y - c (x, y)) 0 ∂ν = (ε : ℝ))
    (hg_eq : ∀ y ∈ Measure.support ν, ∫ x, max (f x + g y - c (x, y)) 0 ∂μ = (ε : ℝ))
    {π : Measure (X × Y)} (hπ : IsCoupling π μ ν)
    (hopt : ∫⁻ z, ENNReal.ofReal (c z) ∂π +
      (ε : ℝ≥0∞) / 2 * quadraticallyRegularizedL2Penalty π (μ.prod ν) =
        quadraticallyRegularizedTransportCost (fun z ↦ ENNReal.ofReal (c z)) ε μ ν) :
    π = (μ.prod ν).withDensity
      fun z ↦ ENNReal.ofReal (max (f z.1 + g z.2 - c z) 0 / (ε : ℝ)) := by
  have hatt := attains_qot_of_dual_potentials hμ_comp hν_comp hμ_supp hν_supp hc_cont hc_nonneg
    hε hf hg hf_eq hg_eq
  have ⟨_, hgap⟩ := qot_coupling_cost_gap_of_dual_potentials hμ_comp hν_comp hμ_supp hν_supp
    hc_cont hc_nonneg hε hf hg hf_eq hg_eq
  exact (hgap π hπ).2 (hopt.trans hatt.symm)

/-- **Primal KKT optimality and uniqueness from dual potentials.** Given any pair of continuous
potentials `(f, g)` satisfying the regularized KKT marginal equations on `Measure.support μ` and
`Measure.support ν`, the hinge-density plan
`π_star := (μ.prod ν).withDensity (fun z ↦ ENNReal.ofReal (max (f z.1 + g z.2 - c z) 0 / ε))`
is a coupling of `μ` and `ν`, attains `quadraticallyRegularizedTransportCost`, and is the unique
optimal coupling. -/
theorem qot_primal_opt_and_unique_of_dual_potentials
    {X : Type u₁} {Y : Type u₂}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_comp : IsCompact (Measure.support μ)) (hν_comp : IsCompact (Measure.support ν))
    (hμ_supp : μ (Measure.support μ)ᶜ = 0) (hν_supp : ν (Measure.support ν)ᶜ = 0)
    {c : X × Y → ℝ} (hc_cont : ContinuousOn c (Measure.support μ ×ˢ Measure.support ν))
    (hc_nonneg : ∀ z ∈ Measure.support μ ×ˢ Measure.support ν, 0 ≤ c z)
    {ε : ℝ≥0} (hε : 0 < (ε : ℝ))
    {f : X → ℝ} {g : Y → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf_eq : ∀ x ∈ Measure.support μ, ∫ y, max (f x + g y - c (x, y)) 0 ∂ν = (ε : ℝ))
    (hg_eq : ∀ y ∈ Measure.support ν, ∫ x, max (f x + g y - c (x, y)) 0 ∂μ = (ε : ℝ)) :
    let π_star := (μ.prod ν).withDensity
      fun z ↦ ENNReal.ofReal (max (f z.1 + g z.2 - c z) 0 / (ε : ℝ))
    IsCoupling π_star μ ν ∧
      (∫⁻ z, ENNReal.ofReal (c z) ∂π_star +
        (ε : ℝ≥0∞) / 2 * quadraticallyRegularizedL2Penalty π_star (μ.prod ν) =
          quadraticallyRegularizedTransportCost (fun z ↦ ENNReal.ofReal (c z)) ε μ ν) ∧
      ∀ π, IsCoupling π μ ν →
        ∫⁻ z, ENNReal.ofReal (c z) ∂π +
          (ε : ℝ≥0∞) / 2 * quadraticallyRegularizedL2Penalty π (μ.prod ν) =
            quadraticallyRegularizedTransportCost (fun z ↦ ENNReal.ofReal (c z)) ε μ ν →
        π = π_star :=
  ⟨isCoupling_of_qot_dual_potentials hμ_comp hν_comp hμ_supp hν_supp hc_cont hε hf hg hf_eq hg_eq,
    attains_qot_of_dual_potentials hμ_comp hν_comp hμ_supp hν_supp hc_cont hc_nonneg hε hf hg
      hf_eq hg_eq,
    fun _ hπ hopt ↦ eq_of_attains_qot_of_dual_potentials hμ_comp hν_comp hμ_supp hν_supp
      hc_cont hc_nonneg hε hf hg hf_eq hg_eq hπ hopt⟩

/-- **Strong duality value formula for QOT.** Whenever continuous `(f, g)` solve the regularized KKT
marginal equations on `Measure.support μ` and `Measure.support ν`, the QOT cost equals the
unconstrained quadratic dual value evaluated at `(f, g)`. -/
theorem quadraticallyRegularizedTransportCost_eq_of_dual_potentials
    {X : Type u₁} {Y : Type u₂}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_comp : IsCompact (Measure.support μ)) (hν_comp : IsCompact (Measure.support ν))
    (hμ_supp : μ (Measure.support μ)ᶜ = 0) (hν_supp : ν (Measure.support ν)ᶜ = 0)
    {c : X × Y → ℝ} (hc_cont : ContinuousOn c (Measure.support μ ×ˢ Measure.support ν))
    (hc_nonneg : ∀ z ∈ Measure.support μ ×ˢ Measure.support ν, 0 ≤ c z)
    {ε : ℝ≥0} (hε : 0 < (ε : ℝ))
    {f : X → ℝ} {g : Y → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf_eq : ∀ x ∈ Measure.support μ, ∫ y, max (f x + g y - c (x, y)) 0 ∂ν = (ε : ℝ))
    (hg_eq : ∀ y ∈ Measure.support ν, ∫ x, max (f x + g y - c (x, y)) 0 ∂μ = (ε : ℝ)) :
    quadraticallyRegularizedTransportCost (fun z ↦ ENNReal.ofReal (c z)) ε μ ν =
      ENNReal.ofReal (∫ x, f x ∂μ + ∫ y, g y ∂ν -
        (2 * (ε : ℝ))⁻¹ * ∫ z : X × Y, max (f z.1 + g z.2 - c z) 0 ^ 2 ∂(μ.prod ν)) := by
  have hatt := attains_qot_of_dual_potentials hμ_comp hν_comp hμ_supp hν_supp hc_cont hc_nonneg
    hε hf hg hf_eq hg_eq
  have ⟨hval, _⟩ := qot_coupling_cost_gap_of_dual_potentials hμ_comp hν_comp hμ_supp hν_supp
    hc_cont hc_nonneg hε hf hg hf_eq hg_eq
  exact hatt.symm.trans hval

/-- **Existence and uniqueness of the QOT optimal coupling and dual KKT potentials
(Lorenz–Manns–Meyer).** For compactly supported Borel probability measures `μ` and `ν` on metric
spaces `X` and `Y` whose supports carry full measure, any continuous nonnegative cost `c` on the
product support, and any `ε > 0`, there exist a unique optimal coupling `π` and continuous dual KKT
potentials `(f, g)` such that `π` is the hinge-density coupling induced by `(f, g)`. -/
theorem exists_qot_primal_opt_and_dual_potentials
    {X : Type u₁} {Y : Type u₂}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_comp : IsCompact (Measure.support μ)) (hν_comp : IsCompact (Measure.support ν))
    (hμ_supp : μ (Measure.support μ)ᶜ = 0) (hν_supp : ν (Measure.support ν)ᶜ = 0)
    {c : X × Y → ℝ} (hc_cont : ContinuousOn c (Measure.support μ ×ˢ Measure.support ν))
    (hc_nonneg : ∀ z ∈ Measure.support μ ×ˢ Measure.support ν, 0 ≤ c z)
    {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) :
    ∃ (π : Measure (X × Y)) (f : X → ℝ) (g : Y → ℝ),
      IsCoupling π μ ν ∧ Continuous f ∧ Continuous g ∧
      (∀ x ∈ Measure.support μ, ∫ y, max (f x + g y - c (x, y)) 0 ∂ν = (ε : ℝ)) ∧
      (∀ y ∈ Measure.support ν, ∫ x, max (f x + g y - c (x, y)) 0 ∂μ = (ε : ℝ)) ∧
      π = (μ.prod ν).withDensity
        (fun z ↦ ENNReal.ofReal (max (f z.1 + g z.2 - c z) 0 / (ε : ℝ))) ∧
      (∫⁻ z, ENNReal.ofReal (c z) ∂π +
        (ε : ℝ≥0∞) / 2 * quadraticallyRegularizedL2Penalty π (μ.prod ν) =
          quadraticallyRegularizedTransportCost (fun z ↦ ENNReal.ofReal (c z)) ε μ ν) ∧
      ∀ π', IsCoupling π' μ ν →
        ∫⁻ z, ENNReal.ofReal (c z) ∂π' +
          (ε : ℝ≥0∞) / 2 * quadraticallyRegularizedL2Penalty π' (μ.prod ν) =
            quadraticallyRegularizedTransportCost (fun z ↦ ENNReal.ofReal (c z)) ε μ ν →
        π' = π := by
  obtain ⟨f, g, hf, hg, hf_eq, hg_eq⟩ :=
    exists_qot_dual_potentials hμ_comp hν_comp hμ_supp hν_supp hc_cont hc_nonneg hε
  obtain ⟨hπ, hatt, huniq⟩ := qot_primal_opt_and_unique_of_dual_potentials
    hμ_comp hν_comp hμ_supp hν_supp hc_cont hc_nonneg hε hf hg hf_eq hg_eq
  exact ⟨_, f, g, hπ, hf, hg, hf_eq, hg_eq, rfl, hatt, huniq⟩

/-- **KKT characterization of every QOT optimal coupling.** If `π` is a coupling of compactly
supported Borel probability measures `μ` and `ν` (whose supports carry full measure) attaining
`quadraticallyRegularizedTransportCost` for a continuous nonnegative cost `c` on the product
support and `ε > 0`, then there exist continuous KKT potentials `(f, g)` satisfying the marginal
equations on the supports such that `π` is the hinge-density coupling induced by `(f, g)`. -/
theorem exists_dual_potentials_of_attains_qot
    {X : Type u₁} {Y : Type u₂}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_comp : IsCompact (Measure.support μ)) (hν_comp : IsCompact (Measure.support ν))
    (hμ_supp : μ (Measure.support μ)ᶜ = 0) (hν_supp : ν (Measure.support ν)ᶜ = 0)
    {c : X × Y → ℝ} (hc_cont : ContinuousOn c (Measure.support μ ×ˢ Measure.support ν))
    (hc_nonneg : ∀ z ∈ Measure.support μ ×ˢ Measure.support ν, 0 ≤ c z)
    {ε : ℝ≥0} (hε : 0 < (ε : ℝ))
    {π : Measure (X × Y)} (hπ : IsCoupling π μ ν)
    (hopt : ∫⁻ z, ENNReal.ofReal (c z) ∂π +
      (ε : ℝ≥0∞) / 2 * quadraticallyRegularizedL2Penalty π (μ.prod ν) =
        quadraticallyRegularizedTransportCost (fun z ↦ ENNReal.ofReal (c z)) ε μ ν) :
    ∃ (f : X → ℝ) (g : Y → ℝ), Continuous f ∧ Continuous g ∧
      (∀ x ∈ Measure.support μ, ∫ y, max (f x + g y - c (x, y)) 0 ∂ν = (ε : ℝ)) ∧
      (∀ y ∈ Measure.support ν, ∫ x, max (f x + g y - c (x, y)) 0 ∂μ = (ε : ℝ)) ∧
      π = (μ.prod ν).withDensity
        fun z ↦ ENNReal.ofReal (max (f z.1 + g z.2 - c z) 0 / (ε : ℝ)) := by
  obtain ⟨f, g, hf, hg, hf_eq, hg_eq⟩ :=
    exists_qot_dual_potentials hμ_comp hν_comp hμ_supp hν_supp hc_cont hc_nonneg hε
  exact ⟨f, g, hf, hg, hf_eq, hg_eq,
    eq_of_attains_qot_of_dual_potentials hμ_comp hν_comp hμ_supp hν_supp hc_cont hc_nonneg
      hε hf hg hf_eq hg_eq hπ hopt⟩

end PrimalOptimality

end MeasureTheory
