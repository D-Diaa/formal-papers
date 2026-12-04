module

public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Function.Lusin

/-!
# Lusin Open-Trace Approximations and Measure Support Restrictions

Building on `TauCeti.MeasureTheory.Function.Lusin`, this module establishes simultaneous closed-set
open-trace approximations for individual measurable sets and countable measurable families on
pseudo-metrizable Borel spaces equipped with finite measures, deduces the global complement form of
Lusin's theorem for measurable maps into second-countable topological spaces with measurable opens,
and proves null complement bounds for restricted measure supports and real complement lower bounds
for probability measures.

## Main declarations

- `MeasureTheory.exists_isClosed_compl_lt_and_inter_eq_isOpen`: closed-set approximation of a
  measurable set on which its trace coincides with the trace of an open set.
- `MeasureTheory.exists_isClosed_compl_lt_and_forall_inter_eq_isOpen`: simultaneous closed-set
  open-trace approximation for a countable family of measurable sets.
- `Measurable.exists_isClosed_compl_lt_continuousOn`: global complement formulation of Lusin's
  theorem on pseudo-metrizable Borel finite measure spaces.
- `MeasureTheory.measure_sdiff_support_restrict_eq_zero`,
  `MeasureTheory.one_sub_lt_measureReal_of_compl_lt`: measure-zero exterior of restricted support
  and real probability complement lower bound.
-/

@[expose] public section

section LusinTrace

namespace MeasureTheory

open TopologicalSpace
open scoped ENNReal

/-- For any measurable set $A$ in a pseudo-metrizable Borel space with finite measure $\mu$ and any
$\varepsilon > 0$, there exist a closed set $C \subseteq X$ with $\mu(C^c) < \varepsilon$ and an
open set $U \subseteq X$ such that $A \cap C = U \cap C$. -/
theorem exists_isClosed_compl_lt_and_inter_eq_isOpen {X : Type*} [TopologicalSpace X]
    [PseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {A : Set X} (hA : MeasurableSet A) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ C : Set X, IsClosed C ∧ μ Cᶜ < ε ∧ ∃ U : Set X, IsOpen U ∧ A ∩ C = U ∩ C := by
  have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨F₁, hF₁_sub, hF₁_cl, hF₁_lt⟩ :=
    hA.exists_isClosed_sdiff_lt (measure_ne_top μ A) hε2.ne'
  obtain ⟨F₂, hF₂_sub, hF₂_cl, hF₂_lt⟩ :=
    hA.compl.exists_isClosed_sdiff_lt (measure_ne_top μ Aᶜ) hε2.ne'
  refine ⟨F₁ ∪ F₂, hF₁_cl.union hF₂_cl, ?_, F₂ᶜ, hF₂_cl.isOpen_compl, ?_⟩
  · have h_sub : (F₁ ∪ F₂)ᶜ ⊆ (A \ F₁) ∪ (Aᶜ \ F₂) := by
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hx
      by_cases hxA : x ∈ A
      · exact Or.inl ⟨hxA, hx.1⟩
      · exact Or.inr ⟨hxA, hx.2⟩
    calc
      μ (F₁ ∪ F₂)ᶜ ≤ μ ((A \ F₁) ∪ (Aᶜ \ F₂)) := measure_mono h_sub
      _ ≤ μ (A \ F₁) + μ (Aᶜ \ F₂) := measure_union_le _ _
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hF₁_lt hF₂_lt
      _ = ε := ENNReal.add_halves ε
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
    refine ⟨fun ⟨hxA, hxF⟩ ↦ ⟨fun hxF₂ ↦ hF₂_sub hxF₂ hxA, hxF⟩, ?_⟩
    rintro ⟨hxF₂, hxF₁ | hxF₂'⟩
    · exact ⟨hF₁_sub hxF₁, Or.inl hxF₁⟩
    · exact absurd hxF₂' hxF₂

/-- For any countable family of measurable sets $A : \mathbb{N} \to \mathrm{Set}\, X$ in a
pseudo-metrizable Borel space with finite measure $\mu$ and any $\varepsilon > 0$, there exists a
closed set $C \subseteq X$ with $\mu(C^c) < \varepsilon$ such that every $A_m \cap C$ coincides
with $U_m \cap C$ for some open set $U_m \subseteq X$. -/
theorem exists_isClosed_compl_lt_and_forall_inter_eq_isOpen {X : Type*} [TopologicalSpace X]
    [PseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {A : ℕ → Set X} (hA : ∀ m, MeasurableSet (A m)) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ C : Set X, IsClosed C ∧ μ Cᶜ < ε ∧ ∀ m, ∃ U : Set X, IsOpen U ∧ A m ∩ C = U ∩ C := by
  obtain ⟨δ, hδ_pos, hδ_sum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  choose C hC_cl hC_lt U hU_open hU_eq using fun m ↦
    exists_isClosed_compl_lt_and_inter_eq_isOpen μ (hA m) (hδ_pos m)
  refine ⟨⋂ m, C m, isClosed_iInter hC_cl, ?_, fun m ↦ ⟨U m, hU_open m, ?_⟩⟩
  · rw [Set.compl_iInter]
    calc
      μ (⋃ m, (C m)ᶜ) ≤ ∑' m, μ (C m)ᶜ := measure_iUnion_le _
      _ ≤ ∑' m, δ m := tsum_le_tsum fun m ↦ (hC_lt m).le
      _ < ε := hδ_sum
  · have h_sub : (⋂ k, C k) ⊆ C m := Set.iInter_subset C m
    calc
      A m ∩ ⋂ k, C k = (A m ∩ C m) ∩ ⋂ k, C k := by
        rw [Set.inter_assoc, Set.inter_eq_self_of_subset_right h_sub]
      _ = (U m ∩ C m) ∩ ⋂ k, C k := by rw [hU_eq m]
      _ = U m ∩ ⋂ k, C k := by
        rw [Set.inter_assoc, Set.inter_eq_self_of_subset_right h_sub]

/-- Lusin's theorem on global complements: if $X$ is a pseudo-metrizable Borel space with finite
measure $\mu$, $Y$ is a second-countable topological space with measurable opens, and $g : X \to Y$
is measurable, then for every $\varepsilon > 0$ there exists a closed set $C \subseteq X$ with
$\mu(C^c) < \varepsilon$ such that $g$ is continuous on $C$. -/
theorem _root_.Measurable.exists_isClosed_compl_lt_continuousOn {X Y : Type*}
    [TopologicalSpace X] [PseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [TopologicalSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {g : X → Y} (hg : Measurable g) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ C : Set X, IsClosed C ∧ μ Cᶜ < ε ∧ ContinuousOn g C := by
  obtain ⟨C, -, hC_cl, hC_lt, hC_cont⟩ :=
    hg.exists_isClosed_measure_sdiff_lt_continuousOn (μ := μ) MeasurableSet.univ.nullMeasurableSet
      (measure_ne_top μ Set.univ) hε.ne'
  rw [← Set.compl_eq_univ_sdiff] at hC_lt
  exact ⟨C, hC_cl, hC_lt, hC_cont⟩

/-- Removing points outside the support of $\omega|_{K_0}$ from a set $K_0 \subseteq M$ in a
second-countable topological space with measurable opens has $\omega$-measure zero. -/
theorem measure_sdiff_support_restrict_eq_zero {M : Type*} [TopologicalSpace M]
    [SecondCountableTopology M] [MeasurableSpace M] [OpensMeasurableSpace M]
    (ω : Measure M) (K₀ : Set M) :
    ω (K₀ \ (K₀ ∩ (ω.restrict K₀).support)) = 0 := by
  have heq : K₀ \ (K₀ ∩ (ω.restrict K₀).support) = (ω.restrict K₀).supportᶜ ∩ K₀ := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff, not_and]
    exact ⟨fun ⟨hx0, hnot⟩ ↦ ⟨hnot hx0, hx0⟩, fun ⟨hnot, hx0⟩ ↦ ⟨hx0, fun _ ↦ hnot⟩⟩
  rw [heq, ← Measure.restrict_apply Measure.isOpen_compl_support.measurableSet,
    Measure.measure_compl_support]

/-- If a closed set $K \subseteq M$ satisfies $\omega(K^c) < \max(\varepsilon, 0)$ in $[0, \infty]$
for a probability measure $\omega$ and $\varepsilon \in \mathbb{R}$, then
$1 - \varepsilon < \omega_{\mathbb{R}}(K)$. -/
theorem one_sub_lt_measureReal_of_compl_lt {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] {ω : Measure M} [IsProbabilityMeasure ω]
    {K : Set M} (hK_cl : IsClosed K) {ε : ℝ} (hK_lt : ω Kᶜ < ENNReal.ofReal ε) :
    1 - ε < ω.real K := by
  have h_compl_real : ω.real Kᶜ < ε := by
    rw [Measure.real]
    exact ENNReal.toReal_lt_of_lt_ofReal hK_lt
  have h_add : ω.real K + ω.real Kᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hK_cl.isOpen_compl.measurableSet,
      Set.union_compl_self, Measure.real, measure_univ, ENNReal.toReal_one]
  linarith

end MeasureTheory

end LusinTrace
