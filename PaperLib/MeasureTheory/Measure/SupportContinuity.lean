module

public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Topology.Separation.Basic

/-!
# Continuity on the Topological Support of a Measure

This module proves the supportwise upgrade of almost-everywhere equality for continuous functions
on the topological support `μ.support` of a Borel measure `μ` in a hereditarily Lindelöf space
(in particular, any separable metric space).

## Main results

* `PaperLib.MeasureTheory.ae_eq_of_continuousOn_support`: two functions into a Hausdorff space that
  are continuous on `μ.support` and agree `μ`-almost everywhere coincide pointwise on `μ.support`.
* `PaperLib.MeasureTheory.ae_eq_zero_of_continuousOn_support`: specialization to functions
  vanishing `μ`-almost everywhere.
* `PaperLib.MeasureTheory.eq_of_continuous_support_ae_eq`: subtype formulation for continuous
  functions defined directly on `μ.support`.

## References

* D. H. Fremlin, *Measure Theory*, Vol. 4 (Topological Measure Spaces), Torres Fremlin, 2003.
* V. I. Bogachev, *Measure Theory*, Vol. II, Springer, 2007.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace PaperLib.MeasureTheory

section SupportContinuity

variable {α β : Type*} [TopologicalSpace α] [HereditarilyLindelofSpace α]
  [MeasurableSpace α] [TopologicalSpace β] [T2Space β]

/-- If `f, g : α → β` are continuous on `μ.support` and agree `μ`-almost everywhere in a
hereditarily Lindelöf space (such as any separable metric space), then `f` and `g` agree
pointwise everywhere on `μ.support`. -/
theorem ae_eq_of_continuousOn_support {μ : Measure α} {f g : α → β}
    (hf : ContinuousOn f μ.support) (hg : ContinuousOn g μ.support) (hfg : f =ᵐ[μ] g) :
    EqOn f g μ.support := by
  intro a₀ ha₀
  by_contra hne
  obtain ⟨V₁, V₂, hV₁, hV₂, hfV₁, hgV₂, hdisj⟩ := t2_separation hne
  have hf_nhds : f ⁻¹' V₁ ∈ 𝓝[μ.support] a₀ :=
    hf a₀ ha₀ (hV₁.mem_nhds hfV₁)
  have hg_nhds : g ⁻¹' V₂ ∈ 𝓝[μ.support] a₀ :=
    hg a₀ ha₀ (hV₂.mem_nhds hgV₂)
  obtain ⟨U₁, ⟨haU₁, hU₁⟩, hU₁sub⟩ :=
    (nhdsWithin_basis_open a₀ μ.support).mem_iff.mp hf_nhds
  obtain ⟨U₂, ⟨haU₂, hU₂⟩, hU₂sub⟩ :=
    (nhdsWithin_basis_open a₀ μ.support).mem_iff.mp hg_nhds
  have hU_open : IsOpen (U₁ ∩ U₂) := hU₁.inter hU₂
  have hU_pos : 0 < μ (U₁ ∩ U₂) :=
    (Measure.mem_support_iff_forall a₀).mp ha₀ (U₁ ∩ U₂) (hU_open.mem_nhds ⟨haU₁, haU₂⟩)
  have h_compl : μ μ.supportᶜ = 0 := Measure.measure_compl_support
  have h_inter_pos : 0 < μ ((U₁ ∩ U₂) ∩ μ.support) := by
    have h_eq : μ (U₁ ∩ U₂) ≤ μ ((U₁ ∩ U₂) ∩ μ.support) + μ μ.supportᶜ := by
      calc μ (U₁ ∩ U₂)
          ≤ μ (((U₁ ∩ U₂) ∩ μ.support) ∪ μ.supportᶜ) :=
            measure_mono (fun x hx ↦ by
              by_cases hxs : x ∈ μ.support
              · exact Or.inl ⟨hx, hxs⟩
              · exact Or.inr hxs)
        _ ≤ μ ((U₁ ∩ U₂) ∩ μ.support) + μ μ.supportᶜ := measure_union_le _ _
    rw [h_compl, add_zero] at h_eq
    exact lt_of_lt_of_le hU_pos h_eq
  have h_sub : (U₁ ∩ U₂) ∩ μ.support ⊆ {a | f a ≠ g a} := by
    intro a ⟨⟨ha₁, ha₂⟩, has⟩ hEq
    have h1 : f a ∈ V₁ := hU₁sub ⟨ha₁, has⟩
    have h2 : g a ∈ V₂ := hU₂sub ⟨ha₂, has⟩
    rw [hEq] at h1
    exact Set.disjoint_left.mp hdisj h1 h2
  have h_zero : μ {a | f a ≠ g a} = 0 := ae_iff.mp hfg
  exact (lt_of_lt_of_le h_inter_pos (measure_mono h_sub)).ne' h_zero

/-- If `f : α → β` is continuous on `μ.support` and vanishes `μ`-almost everywhere, then `f`
vanishes pointwise on `μ.support`. -/
theorem ae_eq_zero_of_continuousOn_support [Zero β] {μ : Measure α} {f : α → β}
    (hf : ContinuousOn f μ.support) (hf0 : f =ᵐ[μ] 0) :
    EqOn f 0 μ.support :=
  ae_eq_of_continuousOn_support hf continuousOn_const hf0

/-- Subtype formulation: if `f, g : μ.support → β` are continuous and agree on `μ.support`
`μ`-almost everywhere, then `f = g`. -/
theorem eq_of_continuous_support_ae_eq {μ : Measure α} {f g : μ.support → β}
    (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ᵐ a ∂μ, ∀ (ha : a ∈ μ.support), f ⟨a, ha⟩ = g ⟨a, ha⟩) :
    f = g := by
  funext ⟨a₀, ha₀⟩
  by_contra hne
  obtain ⟨V₁, V₂, hV₁, hV₂, hfV₁, hgV₂, hdisj⟩ := t2_separation hne
  have hO₁ : IsOpen (f ⁻¹' V₁) := hV₁.preimage hf
  have hO₂ : IsOpen (g ⁻¹' V₂) := hV₂.preimage hg
  obtain ⟨U₁, hU₁, hU₁_eq⟩ := isOpen_induced_iff.mp hO₁
  obtain ⟨U₂, hU₂, hU₂_eq⟩ := isOpen_induced_iff.mp hO₂
  have haU₁ : a₀ ∈ U₁ := by
    have : ⟨a₀, ha₀⟩ ∈ Subtype.val ⁻¹' U₁ := by rw [hU₁_eq]; exact hfV₁
    exact this
  have haU₂ : a₀ ∈ U₂ := by
    have : ⟨a₀, ha₀⟩ ∈ Subtype.val ⁻¹' U₂ := by rw [hU₂_eq]; exact hgV₂
    exact this
  have hU_pos : 0 < μ (U₁ ∩ U₂) :=
    (Measure.mem_support_iff_forall a₀).mp ha₀ (U₁ ∩ U₂) ((hU₁.inter hU₂).mem_nhds ⟨haU₁, haU₂⟩)
  have h_compl : μ μ.supportᶜ = 0 := Measure.measure_compl_support
  have h_inter_pos : 0 < μ ((U₁ ∩ U₂) ∩ μ.support) := by
    have h_eq : μ (U₁ ∩ U₂) ≤ μ ((U₁ ∩ U₂) ∩ μ.support) + μ μ.supportᶜ := by
      calc μ (U₁ ∩ U₂)
          ≤ μ (((U₁ ∩ U₂) ∩ μ.support) ∪ μ.supportᶜ) :=
            measure_mono (fun x hx ↦ by
              by_cases hxs : x ∈ μ.support
              · exact Or.inl ⟨hx, hxs⟩
              · exact Or.inr hxs)
        _ ≤ μ ((U₁ ∩ U₂) ∩ μ.support) + μ μ.supportᶜ := measure_union_le _ _
    rw [h_compl, add_zero] at h_eq
    exact lt_of_lt_of_le hU_pos h_eq
  have h_sub : (U₁ ∩ U₂) ∩ μ.support ⊆ {a | ¬∀ (ha : a ∈ μ.support), f ⟨a, ha⟩ = g ⟨a, ha⟩} := by
    intro a ⟨⟨ha₁, ha₂⟩, has⟩ hall
    have h1 : f ⟨a, has⟩ ∈ V₁ := by
      have : ⟨a, has⟩ ∈ Subtype.val ⁻¹' U₁ := ha₁
      rwa [hU₁_eq] at this
    have h2 : g ⟨a, has⟩ ∈ V₂ := by
      have : ⟨a, has⟩ ∈ Subtype.val ⁻¹' U₂ := ha₂
      rwa [hU₂_eq] at this
    rw [hall has] at h1
    exact Set.disjoint_left.mp hdisj h1 h2
  have h_zero : μ {a | ¬∀ (ha : a ∈ μ.support), f ⟨a, ha⟩ = g ⟨a, ha⟩} = 0 := ae_iff.mp hfg
  exact (lt_of_lt_of_le h_inter_pos (measure_mono h_sub)).ne' h_zero

/-- Subtype formulation for zero: if `f : μ.support → β` is continuous and vanishes `μ`-almost
everywhere on `μ.support`, then `f = 0`. -/
theorem eq_zero_of_continuous_support_ae_eq [Zero β] {μ : Measure α} {f : μ.support → β}
    (hf : Continuous f) (hf0 : ∀ᵐ a ∂μ, ∀ (ha : a ∈ μ.support), f ⟨a, ha⟩ = 0) :
    f = 0 :=
  eq_of_continuous_support_ae_eq hf continuous_const hf0

end SupportContinuity

private example :
    let μ : Measure ℝ := Measure.dirac 0
    EqOn (fun x : ℝ ↦ x) 0 μ.support := by
  intro μ
  refine ae_eq_zero_of_continuousOn_support continuous_id.continuousOn ?_
  rw [EventuallyEq, ae_iff]
  simp [μ]

end PaperLib.MeasureTheory
