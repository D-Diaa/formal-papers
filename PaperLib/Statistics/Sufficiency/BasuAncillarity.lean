/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Sufficiency.GaussianCompleteness
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Martingale.Basic

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
import Mathlib.MeasureTheory.Function.LpSeminorm.Trim
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Martingale.Convergence
import TauCeti.MeasureTheory.Function.L1Space.Dual

/-!
# Sufficiency, Bounded Completeness, Basu's Theorems, and $L^1$-Denseness Criteria

General measure-theoretic theory of sufficient, minimal sufficient, boundedly complete, ancillary,
and maximal ancillary sub-$\sigma$-algebras for statistical experiments $\mathcal{P} =
\{P_\theta : \theta \in \Theta\}$ on a measurable space $(\Omega, \mathcal{B}_0)$. All results are
proved under standard Lean axioms.

## Main definitions

- `ProbabilityTheory.IsMutuallyACFamily`,
  `ProbabilityTheory.ContainsNullSets`,
  `ProbabilityTheory.IsEssentialSubσAlg`,
  `ProbabilityTheory.IsEssentialEquivSubσAlg`:
  mutual absolute continuity, null-set inclusion, and essential sub-$\sigma$-algebra inclusion and
  equivalence up to $\mathcal{P}$-null sets.
- `ProbabilityTheory.IsBoundedlyCompleteSubσAlg`,
  `ProbabilityTheory.IsCompleteSubσAlg`,
  `ProbabilityTheory.IsSufficientSubσAlg`,
  `ProbabilityTheory.IsMinimalSufficientSubσAlg`,
  `ProbabilityTheory.IsAncillarySubσAlg`,
  `ProbabilityTheory.IsMaximalAncillarySubσAlg`:
  statistical sub-$\sigma$-algebra predicates.
- `ProbabilityTheory.lrSubσAlg`, `ProbabilityTheory.condLR`,
  `ProbabilityTheory.lrSubmodule`:
  likelihood-ratio sub-$\sigma$-algebra, conditional likelihood ratios, and their $L^1$ linear span.

## Main results

- `ProbabilityTheory.basu_first`,
  `ProbabilityTheory.not_basu_first_without_mutualAC`:
  Basu's First Theorem under mutual absolute continuity, together with a sharpness witness on
  `Bool` when mutual absolute continuity fails.
- `ProbabilityTheory.basu_second`: Basu's Second Theorem (independence of boundedly complete
  sufficient and ancillary sub-$\sigma$-algebras).
- `ProbabilityTheory.basu_third_essential`, `ProbabilityTheory.basu_third`:
  Basu's Third Theorem characterizing maximal ancillary sub-$\sigma$-algebras generated together
  with a boundedly complete sufficient sub-$\sigma$-algebra.
- `ProbabilityTheory.isMinimalSufficientSubσAlg_lrSubσAlg`:
  minimal sufficiency of `lrSubσAlg`.
- `ProbabilityTheory.isBoundedlyCompleteSubσAlg_iff_dense_lrSubmodule`,
  `ProbabilityTheory.isBoundedlyCompleteSubσAlg_iff_condLR_dense`:
  Farrell–Hallin–Werker–Zhou $L^1$-denseness characterization of bounded completeness.
- `ProbabilityTheory.isBoundedlyCompleteSubσAlg_iSup_iff`: convergent-filtration bounded
  completeness theorem when each finite-stage likelihood-ratio span lies in the $L^1$ closure of
  the limit likelihood-ratio span.

## References

- D. Basu, *On statistics independent of a complete sufficient statistic*, Sankhyā 15 (1955),
  377–380; reprinted in *Selected Works of Debabrata Basu*, Springer (2010), 61–64,
  doi:10.1007/978-1-4419-5825-9_14.
- R. R. Bahadur, *Sufficiency and statistical decision functions*, Ann. Math. Statist. 25 (1954),
  423–462, doi:10.1214/aoms/1177728715.
- E. L. Lehmann and G. Casella, *Theory of Point Estimation*, 2nd ed., Springer Texts in
  Statistics (1998), doi:10.1007/b98854.
- E. L. Lehmann and J. P. Romano, *Testing Statistical Hypotheses*, 3rd ed., Springer Texts in
  Statistics (2005), doi:10.1007/0-387-27605-x, ISBN 978-0-387-98864-1.
- R. H. Farrell, *Towards a theory of generalized Bayes tests*, Ann. Math. Statist. 39 (1968),
  1–22; M. Hallin, B. J. M. Werker, and B. Zhou (2015), *L1-denseness criteria for bounded
  completeness*.
-/

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal symmDiff

namespace ProbabilityTheory

/-! ### Predicates on sub-$\sigma$-algebras of a statistical experiment -/

section Predicates

variable {Θ Ω : Type*}

/-- A family of measures `P : Θ → Measure Ω` is mutually absolutely continuous if
`P θ₁ ≪ P θ₂` for all `θ₁ θ₂ : Θ`. -/
@[expose] def IsMutuallyACFamily [MeasurableSpace Ω] (P : Θ → Measure Ω) : Prop :=
  ∀ θ₁ θ₂ : Θ, P θ₁ ≪ P θ₂

/-- Unfolding characterization of `IsMutuallyACFamily`. -/
@[simp]
theorem isMutuallyACFamily_iff [MeasurableSpace Ω] {P : Θ → Measure Ω} :
    IsMutuallyACFamily P ↔ ∀ θ₁ θ₂ : Θ, P θ₁ ≪ P θ₂ :=
  Iff.rfl

/-- A sub-$\sigma$-algebra `m` contains all `P`-null sets of `m₀` if every `m₀`-measurable set
assigned measure zero by every `P θ` belongs to `m`. -/
@[expose] def ContainsNullSets (m₀ : MeasurableSpace Ω) (P : Θ → Measure Ω)
    (m : MeasurableSpace Ω) : Prop :=
  ∀ s : Set Ω, MeasurableSet[m₀] s → (∀ θ : Θ, P θ s = 0) → MeasurableSet[m] s

/-- Unfolding characterization of `ContainsNullSets`. -/
@[simp]
theorem containsNullSets_iff {m₀ : MeasurableSpace Ω} {P : Θ → Measure Ω}
    {m : MeasurableSpace Ω} :
    ContainsNullSets m₀ P m ↔
      ∀ s : Set Ω, MeasurableSet[m₀] s → (∀ θ : Θ, P θ s = 0) → MeasurableSet[m] s :=
  Iff.rfl

/-- Sub-$\sigma$-algebra `m₁` is essentially contained in `m₂` up to `P`-null sets if every
`m₁`-measurable set agrees `P θ`-almost everywhere (for all `θ`) with an `m₂`-measurable set. -/
@[expose] def IsEssentialSubσAlg (_m₀ : MeasurableSpace Ω) (P : Θ → Measure Ω)
    (m₁ m₂ : MeasurableSpace Ω) : Prop :=
  ∀ s : Set Ω, MeasurableSet[m₁] s →
    ∃ t : Set Ω, MeasurableSet[m₂] t ∧ ∀ θ : Θ, P θ (s ∆ t) = 0

/-- Reflexivity of essential sub-$\sigma$-algebra inclusion `IsEssentialSubσAlg`. -/
@[simp]
theorem IsEssentialSubσAlg.refl (m₀ : MeasurableSpace Ω) (P : Θ → Measure Ω)
    (m : MeasurableSpace Ω) : IsEssentialSubσAlg m₀ P m m :=
  fun s hs ↦ ⟨s, hs, fun _ ↦ by simp⟩

/-- Literal inclusion `m₁ ≤ m₂` implies essential inclusion `IsEssentialSubσAlg m₀ P m₁ m₂`. -/
theorem IsEssentialSubσAlg.of_le (m₀ : MeasurableSpace Ω) (P : Θ → Measure Ω)
    {m₁ m₂ : MeasurableSpace Ω} (h : m₁ ≤ m₂) : IsEssentialSubσAlg m₀ P m₁ m₂ :=
  fun s hs ↦ ⟨s, h s hs, fun _ ↦ by simp⟩

/-- Transitivity of essential sub-$\sigma$-algebra inclusion `IsEssentialSubσAlg`. -/
theorem IsEssentialSubσAlg.trans {m₀ : MeasurableSpace Ω} {P : Θ → Measure Ω}
    {m₁ m₂ m₃ : MeasurableSpace Ω}
    (h₁₂ : IsEssentialSubσAlg m₀ P m₁ m₂) (h₂₃ : IsEssentialSubσAlg m₀ P m₂ m₃) :
    IsEssentialSubσAlg m₀ P m₁ m₃ := by
  intro s hs
  obtain ⟨t, ht, hst⟩ := h₁₂ s hs
  obtain ⟨u, hu, htu⟩ := h₂₃ t ht
  refine ⟨u, hu, fun θ ↦ ?_⟩
  refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null (hst θ) (htu θ))
  simp only [Set.mem_union, Set.mem_symmDiff] at hx ⊢
  by_cases hxs : x ∈ s <;> by_cases hxt : x ∈ t <;> by_cases hxu : x ∈ u <;> simp_all

/-- Two sub-$\sigma$-algebras `m₁` and `m₂` are essentially equivalent up to `P`-null sets if
each is essentially contained in the other. -/
@[expose] def IsEssentialEquivSubσAlg (m₀ : MeasurableSpace Ω) (P : Θ → Measure Ω)
    (m₁ m₂ : MeasurableSpace Ω) : Prop :=
  IsEssentialSubσAlg m₀ P m₁ m₂ ∧ IsEssentialSubσAlg m₀ P m₂ m₁

/-- Symmetry of essential sub-$\sigma$-algebra equivalence `IsEssentialEquivSubσAlg`. -/
theorem IsEssentialEquivSubσAlg.symm {m₀ : MeasurableSpace Ω} {P : Θ → Measure Ω}
    {m₁ m₂ : MeasurableSpace Ω} (h : IsEssentialEquivSubσAlg m₀ P m₁ m₂) :
    IsEssentialEquivSubσAlg m₀ P m₂ m₁ :=
  ⟨h.2, h.1⟩

/-- A sub-$\sigma$-algebra `m ≤ m₀` is boundedly complete for `P` if every bounded `m`-measurable
real statistic with zero expectation under every `P θ` vanishes `P θ`-almost everywhere for all
`θ`. -/
@[expose] def IsBoundedlyCompleteSubσAlg (m₀ : MeasurableSpace Ω) (P : Θ → Measure Ω)
    (m : MeasurableSpace Ω) : Prop :=
  m ≤ m₀ ∧ ∀ g : Ω → ℝ, StronglyMeasurable[m] g → (∃ C : ℝ, ∀ ω, |g ω| ≤ C) →
    (∀ θ : Θ, ∫ ω, g ω ∂(P θ) = 0) → ∀ θ : Θ, g =ᵐ[P θ] 0

/-- A sub-$\sigma$-algebra `m ≤ m₀` is complete for `P` if every `m`-measurable statistic
integrable under all `P θ` with zero expectation under every `P θ` vanishes `P θ`-almost
everywhere. -/
@[expose] def IsCompleteSubσAlg (m₀ : MeasurableSpace Ω) (P : Θ → Measure Ω)
    (m : MeasurableSpace Ω) : Prop :=
  m ≤ m₀ ∧ ∀ g : Ω → ℝ, StronglyMeasurable[m] g → (∀ θ : Θ, Integrable g (P θ)) →
    (∀ θ : Θ, ∫ ω, g ω ∂(P θ) = 0) → ∀ θ : Θ, g =ᵐ[P θ] 0

/-- Completeness implies bounded completeness for families of finite measures. -/
theorem IsCompleteSubσAlg.isBoundedlyComplete [m₀ : MeasurableSpace Ω] {P : Θ → Measure Ω}
    [∀ θ, IsFiniteMeasure (P θ)] {m : MeasurableSpace Ω}
    (hc : IsCompleteSubσAlg m₀ P m) : IsBoundedlyCompleteSubσAlg m₀ P m := by
  refine ⟨hc.1, fun g hg ⟨C, hC⟩ hzero θ ↦ ?_⟩
  refine hc.2 g hg (fun θ' ↦ ?_) hzero θ
  exact (integrable_const C).mono' (hg.mono hc.1).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hC ω)

/-- Completeness of the trimmed family `(P θ).trim hm` on `m` implies `IsCompleteSubσAlg m₀ P m`. -/
theorem isCompleteSubσAlg_of_isCompleteFamily_trim [m₀ : MeasurableSpace Ω] {P : Θ → Measure Ω}
    {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (hc : @IsCompleteFamily Θ Ω m (fun θ ↦ (P θ).trim hm)) :
    IsCompleteSubσAlg m₀ P m := by
  refine ⟨hm, fun g hg hint hzero θ ↦ ?_⟩
  have hint_trim : ∀ θ', Integrable g ((P θ').trim hm) := fun θ' ↦
    (hint θ').trim hm hg
  have hzero_trim : ∀ θ', ∫ ω, g ω ∂((P θ').trim hm) = 0 := fun θ' ↦ by
    rw [← integral_trim hm hg]
    exact hzero θ'
  exact ae_of_ae_trim hm (hc g hint_trim hzero_trim θ)

/-- A sub-$\sigma$-algebra `m ≤ m₀` is sufficient for `P` if every `m₀`-measurable event admits
a parameter-free `m`-measurable version of its conditional probability `P θ[1_s | m]`. -/
@[expose] def IsSufficientSubσAlg (m₀ : MeasurableSpace Ω) (P : Θ → Measure Ω)
    (m : MeasurableSpace Ω) : Prop :=
  m ≤ m₀ ∧ ∀ s : Set Ω, MeasurableSet[m₀] s →
    ∃ g : Ω → ℝ, StronglyMeasurable[m] g ∧
      ∀ θ : Θ, MeasureTheory.condExp m (m₀ := m₀) (P θ) (s.indicator (fun _ ↦ (1 : ℝ))) =ᵐ[P θ] g

/-- A sub-$\sigma$-algebra `m` is minimal sufficient for `P` if it is sufficient and essentially
contained in every sufficient sub-$\sigma$-algebra. -/
@[expose] def IsMinimalSufficientSubσAlg (m₀ : MeasurableSpace Ω) (P : Θ → Measure Ω)
    (m : MeasurableSpace Ω) : Prop :=
  IsSufficientSubσAlg m₀ P m ∧
    ∀ m' : MeasurableSpace Ω, IsSufficientSubσAlg m₀ P m' → IsEssentialSubσAlg m₀ P m m'

/-- A sub-$\sigma$-algebra `m ≤ m₀` is ancillary for `P` if every `m`-measurable event has
the same probability under all `P θ`. -/
@[expose] def IsAncillarySubσAlg (m₀ : MeasurableSpace Ω) (P : Θ → Measure Ω)
    (m : MeasurableSpace Ω) : Prop :=
  m ≤ m₀ ∧ ∀ θ₁ θ₂ : Θ, ∀ s : Set Ω, MeasurableSet[m] s → P θ₁ s = P θ₂ s

/-- A sub-$\sigma$-algebra `m` is maximal ancillary for `P` if it is ancillary and every
ancillary sub-$\sigma$-algebra essentially containing `m` is essentially equivalent to `m`. -/
@[expose] def IsMaximalAncillarySubσAlg (m₀ : MeasurableSpace Ω) (P : Θ → Measure Ω)
    (m : MeasurableSpace Ω) : Prop :=
  IsAncillarySubσAlg m₀ P m ∧
    ∀ m' : MeasurableSpace Ω, IsAncillarySubσAlg m₀ P m' →
      IsEssentialSubσAlg m₀ P m m' → IsEssentialSubσAlg m₀ P m' m

/-- Bounded completeness passes downward along sub-$\sigma$-algebra inclusions. -/
theorem isBoundedlyCompleteSubσAlg_of_le {m₀ : MeasurableSpace Ω} {P : Θ → Measure Ω}
    {m₁ m₂ : MeasurableSpace Ω} (h₁₂ : m₁ ≤ m₂)
    (h₂ : IsBoundedlyCompleteSubσAlg m₀ P m₂) :
    IsBoundedlyCompleteSubσAlg m₀ P m₁ :=
  ⟨h₁₂.trans h₂.1, fun g hg hb hzero θ ↦ h₂.2 g (hg.mono h₁₂) hb hzero θ⟩

end Predicates

/-! ### Basu's First, Second, and Third Theorems -/

section Basu

variable {Θ Ω : Type*}

private lemma stronglyMeasurable_indicator_one {m : MeasurableSpace Ω} {s : Set Ω}
    (hs : MeasurableSet[m] s) : StronglyMeasurable[m] (s.indicator (fun _ ↦ (1 : ℝ))) :=
  stronglyMeasurable_const.indicator hs

private lemma ae_nonneg_le_one_condExp_indicator {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [@IsFiniteMeasure Ω m₀ μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀) {s : Set Ω}
    (hs₀ : MeasurableSet[m₀] s) :
    (0 ≤ᵐ[μ] MeasureTheory.condExp m (m₀ := m₀) μ (s.indicator (fun _ ↦ (1 : ℝ)))) ∧
      (MeasureTheory.condExp m (m₀ := m₀) μ (s.indicator (fun _ ↦ (1 : ℝ))) ≤ᵐ[μ]
        (1 : Ω → ℝ)) := by
  let _ := m₀
  refine ⟨condExp_nonneg (ae_of_all _ fun ω ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω), ?_⟩
  have h1 : MeasureTheory.condExp m (m₀ := m₀) μ (s.indicator (fun _ ↦ (1 : ℝ))) ≤ᵐ[μ]
      MeasureTheory.condExp m (m₀ := m₀) μ (1 : Ω → ℝ) :=
    condExp_mono ((integrable_const 1).indicator hs₀) (integrable_const 1)
      (ae_of_all _ fun ω ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω)
  exact h1.trans (EventuallyEq.le (Filter.EventuallyEq.of_eq (condExp_const hm (1 : ℝ))))

private lemma integrable_of_ae_condExp_indicator {m₀ : MeasurableSpace Ω} {μ ν : Measure Ω}
    [@IsFiniteMeasure Ω m₀ μ] [@IsFiniteMeasure Ω m₀ ν] (hAC : ν ≪ μ)
    {m : MeasurableSpace Ω} (hm : m ≤ m₀) {s : Set Ω} (hs₀ : MeasurableSet[m₀] s) {g : Ω → ℝ}
    (hg : StronglyMeasurable[m] g)
    (hcond : MeasureTheory.condExp m (m₀ := m₀) μ (s.indicator (fun _ ↦ (1 : ℝ))) =ᵐ[μ] g) :
    Integrable g ν := by
  let _ := m₀
  obtain ⟨h0, h1⟩ := ae_nonneg_le_one_condExp_indicator (μ := μ) hm hs₀
  have h0' : 0 ≤ᵐ[μ] g := by
    filter_upwards [h0, hcond] with ω hω₁ hω₂
    exact hω₂ ▸ hω₁
  have h1' : g ≤ᵐ[μ] (1 : Ω → ℝ) := by
    filter_upwards [h1, hcond] with ω hω₁ hω₂
    exact hω₂ ▸ hω₁
  refine (integrable_const 1).mono' (hg.mono hm).aestronglyMeasurable ?_
  filter_upwards [hAC.ae_le h0', hAC.ae_le h1'] with ω h0ω h1ω
  dsimp only [Pi.zero_apply, Pi.one_apply] at h0ω h1ω
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, h1ω⟩

/-- **Basu's First Theorem** for mutually absolutely continuous families of probability measures:
if `m_suff` is sufficient for `P` and `m_anc ≤ m₀` is `P θ`-independent of `m_suff` for every `θ`,
then `m_anc` is ancillary for `P`. -/
theorem basu_first [m₀ : MeasurableSpace Ω] {P : Θ → Measure Ω}
    [∀ θ, IsProbabilityMeasure (P θ)]
    (hac : IsMutuallyACFamily P)
    {m_suff m_anc : MeasurableSpace Ω}
    (hsuff : IsSufficientSubσAlg m₀ P m_suff) (hanc₀ : m_anc ≤ m₀)
    (hind : ∀ θ : Θ, Indep m_anc m_suff (P θ)) :
    IsAncillarySubσAlg m₀ P m_anc := by
  refine ⟨hanc₀, fun θ₁ θ₂ s hs ↦ ?_⟩
  have hs₀ : MeasurableSet[m₀] s := hanc₀ s hs
  obtain ⟨g, _, hcond⟩ := hsuff.2 s hs₀
  have hind_eq : ∀ θ : Θ, (P θ)[s.indicator (fun _ ↦ (1 : ℝ)) | m_suff] =ᵐ[P θ]
      fun _ ↦ (P θ).real s := fun θ ↦ by
    have h := condExp_indep_eq hanc₀ hsuff.1 (stronglyMeasurable_indicator_one hs) (hind θ)
    simpa [integral_indicator hs₀, measureReal_def] using h
  have hconst : ∀ θ : Θ, g =ᵐ[P θ] fun _ ↦ (P θ).real s := fun θ ↦
    (hcond θ).symm.trans (hind_eq θ)
  have h12 : ∀ᵐ ω ∂(P θ₁), g ω = (P θ₁).real s ∧ g ω = (P θ₂).real s :=
    (hconst θ₁).and ((hac θ₁ θ₂).ae_eq (hconst θ₂))
  obtain ⟨ω, hω₁, hω₂⟩ := h12.exists
  have hreal : (P θ₁).real s = (P θ₂).real s := hω₁.symm.trans hω₂
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (P θ₁) s)
    (measure_ne_top (P θ₂) s)).mp hreal

/-- Sharpness witness for Basu's First Theorem: without mutual absolute continuity (even for
two Dirac measures on `Bool`), a statistic can be independent of a sufficient $\sigma$-algebra
without being ancillary. -/
theorem not_basu_first_without_mutualAC :
    ∃ (P : Bool → Measure Bool) (_ : ∀ b, IsProbabilityMeasure (P b))
      (m_suff m_anc : MeasurableSpace Bool),
      IsSufficientSubσAlg Bool.instMeasurableSpace P m_suff ∧
      m_anc ≤ Bool.instMeasurableSpace ∧
      (∀ b : Bool, Indep m_anc m_suff (P b)) ∧
      ¬ IsAncillarySubσAlg Bool.instMeasurableSpace P m_anc := by
  refine ⟨fun b ↦ Measure.dirac b, inferInstance, Bool.instMeasurableSpace,
    Bool.instMeasurableSpace, ?_, le_rfl, ?_, ?_⟩
  · refine ⟨le_rfl, fun s hs ↦ ⟨s.indicator (fun _ ↦ (1 : ℝ)),
      stronglyMeasurable_indicator_one hs, fun b ↦ ?_⟩⟩
    exact Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable le_rfl
      (stronglyMeasurable_indicator_one hs) ((integrable_const 1).indicator hs))
  · intro b
    rw [Indep_iff]
    intro s t _ _
    by_cases hbs : b ∈ s <;> by_cases hbt : b ∈ t <;>
      simp [Measure.dirac_apply', hbs, hbt]
  · intro ⟨_, hanc⟩
    have h := hanc true false {true} (MeasurableSet.singleton true)
    simp [Measure.dirac_apply'] at h

/-- **Basu's Second Theorem**: if `m_suff` is sufficient and boundedly complete for `P`, and
`m_anc` is ancillary for `P`, then `m_suff` and `m_anc` are independent under every `P θ`. -/
theorem basu_second [m₀ : MeasurableSpace Ω] {P : Θ → Measure Ω}
    [∀ θ, IsProbabilityMeasure (P θ)]
    {m_suff m_anc : MeasurableSpace Ω}
    (hsuff : IsSufficientSubσAlg m₀ P m_suff)
    (hcomp : IsBoundedlyCompleteSubσAlg m₀ P m_suff)
    (hanc : IsAncillarySubσAlg m₀ P m_anc) :
    ∀ θ : Θ, Indep m_suff m_anc (P θ) := by
  intro θ
  rw [Indep_iff]
  intro s t hs ht
  have ht₀ : MeasurableSet[m₀] t := hanc.1 t ht
  obtain ⟨g, hg, hcond⟩ := hsuff.2 t ht₀
  -- Step 1: Clamp `g` to `[0, 1]` so it is uniformly bounded while remaining `m_suff`-measurable.
  let gClamp : Ω → ℝ := fun ω ↦ max 0 (min 1 (g ω))
  have hgClamp_meas : StronglyMeasurable[m_suff] gClamp :=
    (continuous_const.max (continuous_const.min continuous_id)).comp_stronglyMeasurable hg
  have hgClamp_ae : ∀ θ' : Θ, gClamp =ᵐ[P θ'] g := fun θ' ↦ by
    obtain ⟨h0, h1⟩ := ae_nonneg_le_one_condExp_indicator (μ := P θ') hsuff.1 ht₀
    filter_upwards [hcond θ', h0, h1] with ω hω h0ω h1ω
    have hg0 : 0 ≤ g ω := hω ▸ h0ω
    have hg1 : g ω ≤ 1 := hω ▸ h1ω
    simp [gClamp, min_eq_right hg1, max_eq_right hg0]
  -- Step 2: Apply bounded completeness to `gClamp - (P θ).real t`.
  let c : ℝ := (P θ).real t
  let h : Ω → ℝ := fun ω ↦ gClamp ω - c
  have hh_meas : StronglyMeasurable[m_suff] h := hgClamp_meas.sub stronglyMeasurable_const
  have hh_bd : ∃ C : ℝ, ∀ ω, |h ω| ≤ C := by
    refine ⟨1 + |c|, fun ω ↦ ?_⟩
    have hg_bd : |gClamp ω| ≤ 1 :=
      abs_le.mpr ⟨by linarith [le_max_left 0 (min 1 (g ω))], max_le zero_le_one (min_le_left _ _)⟩
    linarith [abs_sub (gClamp ω) c]
  have hh_zero : ∀ θ' : Θ, ∫ ω, h ω ∂(P θ') = 0 := fun θ' ↦ by
    have hint_g : Integrable gClamp (P θ') :=
      (integrable_const 1).mono' (hgClamp_meas.mono hsuff.1).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [le_max_left 0 (min 1 (g ω))], max_le zero_le_one (min_le_left _ _)⟩)
    rw [integral_sub hint_g (integrable_const c)]
    have heq_g : ∫ ω, gClamp ω ∂(P θ') = ∫ ω, t.indicator (fun _ ↦ (1 : ℝ)) ω ∂(P θ') := by
      rw [integral_congr_ae ((hgClamp_ae θ').trans (hcond θ').symm),
        integral_condExp hsuff.1]
    rw [heq_g, integral_indicator ht₀, setIntegral_const, integral_const, smul_eq_mul,
      smul_eq_mul, mul_one]
    simp only [c, measureReal_def, hanc.2 θ' θ t ht, measure_univ, ENNReal.toReal_one,
      one_mul, sub_self]
  have hh_ae : h =ᵐ[P θ] 0 := hcomp.2 h hh_meas hh_bd hh_zero θ
  have hcond_const : (P θ)[t.indicator (fun _ ↦ (1 : ℝ)) | m_suff] =ᵐ[P θ] fun _ ↦ c := by
    filter_upwards [hcond θ, hgClamp_ae θ, hh_ae] with ω hω₁ hω₂ hω₃
    have : gClamp ω - c = 0 := hω₃
    linarith
  -- Step 3: Integrate the constant conditional expectation over `s ∈ m_suff`.
  have hint_st : (P θ).real (s ∩ t) = (P θ).real s * (P θ).real t := by
    have h1 : ∫ ω in s, (P θ)[t.indicator (fun _ ↦ (1 : ℝ)) | m_suff] ω ∂(P θ) =
        ∫ ω in s, t.indicator (fun _ ↦ (1 : ℝ)) ω ∂(P θ) :=
      setIntegral_condExp hsuff.1 ((integrable_const 1).indicator ht₀) hs
    have h2 : ∫ ω in s, (P θ)[t.indicator (fun _ ↦ (1 : ℝ)) | m_suff] ω ∂(P θ) =
        (P θ).real s * (P θ).real t := by
      rw [setIntegral_congr_ae (hsuff.1 s hs)
          (by filter_upwards [hcond_const] with ω hω _ using hω),
        setIntegral_const, smul_eq_mul, measureReal_def]
    have h3 : ∫ ω in s, t.indicator (fun _ ↦ (1 : ℝ)) ω ∂(P θ) = (P θ).real (s ∩ t) := by
      rw [← integral_indicator (hsuff.1 s hs), Set.indicator_indicator,
        integral_indicator ((hsuff.1 s hs).inter ht₀)]
      simp [measureReal_def]
    linarith
  simp only [measureReal_def, ← ENNReal.toReal_mul] at hint_st
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (P θ) (s ∩ t))
    (ENNReal.mul_ne_top (measure_ne_top (P θ) s) (measure_ne_top (P θ) t))).mp hint_st

/-- **Basu's Third Theorem (essential version)**: if `P` is a mutually absolutely continuous
family of probability measures, `m_suff` is boundedly complete and sufficient, and `m_anc` is
ancillary with `m_suff ⊔ m_anc = m₀`, then `m_anc` is maximal ancillary up to `P`-null sets. -/
theorem basu_third_essential [m₀ : MeasurableSpace Ω] {P : Θ → Measure Ω}
    [Nonempty Θ] [∀ θ, IsProbabilityMeasure (P θ)]
    (hac : IsMutuallyACFamily P)
    {m_suff m_anc : MeasurableSpace Ω}
    (hsuff : IsSufficientSubσAlg m₀ P m_suff)
    (hcomp : IsBoundedlyCompleteSubσAlg m₀ P m_suff)
    (hanc : IsAncillarySubσAlg m₀ P m_anc)
    (hsup : m_suff ⊔ m_anc = m₀) :
    IsMaximalAncillarySubσAlg m₀ P m_anc := by
  refine ⟨hanc, fun m' hm' hsub e he ↦ ?_⟩
  obtain ⟨θ₀⟩ := ‹Nonempty Θ›
  -- Step 1: By Basu's Second Theorem, `m_suff` is `P θ₀`-independent of both `m_anc` and `m'`.
  have hind_anc : Indep m_suff m_anc (P θ₀) := basu_second (m₀ := m₀) hsuff hcomp hanc θ₀
  have hind_m' : Indep m_suff m' (P θ₀) := basu_second (m₀ := m₀) hsuff hcomp hm' θ₀
  let f : Ω → ℝ := e.indicator (fun _ ↦ (1 : ℝ))
  let g : Ω → ℝ := (P θ₀)[f | m_anc]
  have he₀ : MeasurableSet[m₀] e := hm'.1 e he
  have hf_int : Integrable f (P θ₀) := (integrable_const 1).indicator he₀
  have hg_int : Integrable g (P θ₀) := integrable_condExp
  -- Step 2: Show `1_e` and `P θ₀[1_e | m_anc]` have equal set integrals on the generating π-system.
  have hpi : IsPiSystem {b : Set Ω | ∃ s a, MeasurableSet[m_suff] s ∧
      MeasurableSet[m_anc] a ∧ b = s ∩ a} := by
    rintro _ ⟨s₁, a₁, hs₁, ha₁, rfl⟩ _ ⟨s₂, a₂, hs₂, ha₂, rfl⟩ _
    refine ⟨s₁ ∩ s₂, a₁ ∩ a₂, hs₁.inter hs₂, ha₁.inter ha₂, ?_⟩
    ext ω; simp [and_left_comm, and_assoc]
  have hgen : m₀ = MeasurableSpace.generateFrom {b : Set Ω | ∃ s a, MeasurableSet[m_suff] s ∧
      MeasurableSet[m_anc] a ∧ b = s ∩ a} := by
    rw [← hsup]
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · intro s hs
      exact MeasurableSpace.measurableSet_generateFrom ⟨s, Set.univ, hs, MeasurableSet.univ,
        by simp⟩
    · intro a ha
      exact MeasurableSpace.measurableSet_generateFrom ⟨Set.univ, a, MeasurableSet.univ, ha,
        by simp⟩
    · rintro _ ⟨s, a, hs, ha, rfl⟩
      exact (le_sup_left (a := m_suff) (b := m_anc) s hs).inter
        (le_sup_right (a := m_suff) (b := m_anc) a ha)
  have hset_eq : ∀ b, MeasurableSet[m₀] b →
      ∫ ω in b, f ω ∂(P θ₀) = ∫ ω in b, g ω ∂(P θ₀) := by
    refine MeasurableSpace.induction_on_inter hgen hpi ?_ ?_ ?_ ?_
    · simp
    · rintro _ ⟨s, a, hs, ha, rfl⟩
      obtain ⟨a', ha', haa'⟩ := hsub a ha
      have hs₀ : MeasurableSet[m₀] s := hsuff.1 s hs
      have ha₀ : MeasurableSet[m₀] a := hanc.1 a ha
      have hnull_ea : (P θ₀) ((e ∩ a) ∆ (e ∩ a')) = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (haa' θ₀)
        simp only [Set.mem_symmDiff, Set.mem_inter_iff] at hω ⊢
        tauto
      have hnull_sea : (P θ₀) ((s ∩ (e ∩ a)) ∆ (s ∩ (e ∩ a'))) = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) hnull_ea
        simp only [Set.mem_symmDiff, Set.mem_inter_iff] at hω ⊢
        tauto
      have heq_ea : (P θ₀) (e ∩ a) = (P θ₀) (e ∩ a') := by
        refine measure_congr (ae_iff.mpr (measure_mono_null (fun ω hω ↦ ?_) hnull_ea))
        by_cases h1 : ω ∈ e ∩ a <;> by_cases h2 : ω ∈ e ∩ a' <;> simp_all [Set.mem_symmDiff]
      have heq_sea : (P θ₀) (s ∩ (e ∩ a)) = (P θ₀) (s ∩ (e ∩ a')) := by
        refine measure_congr (ae_iff.mpr (measure_mono_null (fun ω hω ↦ ?_) hnull_sea))
        by_cases h1 : ω ∈ s ∩ (e ∩ a) <;> by_cases h2 : ω ∈ s ∩ (e ∩ a') <;>
          simp_all [Set.mem_symmDiff]
      have hind_sa' : (P θ₀).real (s ∩ (e ∩ a')) = (P θ₀).real s * (P θ₀).real (e ∩ a') := by
        have h := (Indep_iff _ _ (P θ₀)).mp hind_m' s (e ∩ a') hs (he.inter ha')
        have h' := congrArg ENNReal.toReal h
        simpa [measureReal_def, ENNReal.toReal_mul] using h'
      have hind_sa : (P θ₀).real (s ∩ (e ∩ a)) = (P θ₀).real s * (P θ₀).real (e ∩ a) := by
        simpa [measureReal_def, heq_sea, heq_ea] using hind_sa'
      have hf_lhs : ∫ ω in s ∩ a, f ω ∂(P θ₀) = (P θ₀).real (s ∩ (e ∩ a)) := by
        rw [← integral_indicator (hs₀.inter ha₀), Set.indicator_indicator,
          Set.inter_comm (s ∩ a) e, ← Set.inter_assoc, Set.inter_comm e s, Set.inter_assoc,
          integral_indicator (hs₀.inter (he₀.inter ha₀))]
        simp [measureReal_def]
      have hg_anc_meas : StronglyMeasurable[m_anc] (a.indicator g) :=
        (stronglyMeasurable_condExp (m := m_anc)).indicator ha
      have hcond_ind : (P θ₀)[a.indicator g | m_suff] =ᵐ[P θ₀]
          fun _ ↦ ∫ ω, a.indicator g ω ∂(P θ₀) :=
        condExp_indep_eq hanc.1 hsuff.1 hg_anc_meas hind_anc.symm
      have hf_rhs : ∫ ω in s ∩ a, g ω ∂(P θ₀) = (P θ₀).real s * ∫ ω in a, g ω ∂(P θ₀) := by
        rw [← setIntegral_indicator ha₀,
          ← setIntegral_condExp hsuff.1 (hg_int.indicator ha₀) hs,
          setIntegral_congr_ae hs₀ (by filter_upwards [hcond_ind] with ω hω _ using hω),
          setIntegral_const, smul_eq_mul, integral_indicator ha₀]
      have hcond_a : ∫ ω in a, g ω ∂(P θ₀) = (P θ₀).real (e ∩ a) := by
        rw [setIntegral_condExp hanc.1 hf_int ha, ← integral_indicator ha₀,
          Set.indicator_indicator, Set.inter_comm a e, integral_indicator (he₀.inter ha₀)]
        simp [measureReal_def]
      rw [hf_lhs, hind_sa, hf_rhs, hcond_a]
    · intro t ht ht_eq
      rw [setIntegral_compl ht hf_int, setIntegral_compl ht hg_int, ht_eq,
        integral_condExp hanc.1]
    · intro u hdisj hu hum_eq
      rw [integral_iUnion hu hdisj hf_int.integrableOn,
        integral_iUnion hu hdisj hg_int.integrableOn]
      exact tsum_congr hum_eq
  -- Step 3: Conclude `1_e =ᵐ[P θ₀] g`, threshold `g` at `1 / 2`, and transfer via `hac`.
  have hae : f =ᵐ[P θ₀] g :=
    ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ _ ↦ hf_int.integrableOn) (fun _ _ _ ↦ hg_int.integrableOn)
      (fun b hb _ ↦ hset_eq b hb)
  let a : Set Ω := {ω | 1 / 2 ≤ g ω}
  have ha : MeasurableSet[m_anc] a := by
    change MeasurableSet[m_anc] (g ⁻¹' Set.Ici (1 / 2))
    exact (stronglyMeasurable_condExp (m := m_anc)).measurable measurableSet_Ici
  refine ⟨a, ha, fun θ ↦ ?_⟩
  have hnull₀ : (P θ₀) (e ∆ a) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
    change f ω ≠ g ω
    by_cases hwe : ω ∈ e
    · have hwa : ω ∉ a := by
        simp only [Set.mem_symmDiff] at hω
        tauto
      have hg_lt : g ω < 1 / 2 := not_le.mp hwa
      simp only [f, Set.indicator_of_mem hwe]
      linarith
    · have hwa : ω ∈ a := by
        simp only [Set.mem_symmDiff] at hω
        tauto
      have hg_ge : 1 / 2 ≤ g ω := hwa
      simp only [f, Set.indicator_of_notMem hwe]
      linarith
  exact hac θ θ₀ hnull₀

/-- **Basu's Third Theorem** (strict-inclusion form when `m_anc` contains all `P`-null sets):
any ancillary sub-$\sigma$-algebra `m'` essentially containing `m_anc` is literally contained in
`m_anc`. -/
theorem basu_third [m₀ : MeasurableSpace Ω] {P : Θ → Measure Ω}
    [Nonempty Θ] [∀ θ, IsProbabilityMeasure (P θ)]
    (hac : IsMutuallyACFamily P)
    {m_suff m_anc : MeasurableSpace Ω}
    (hsuff : IsSufficientSubσAlg m₀ P m_suff)
    (hcomp : IsBoundedlyCompleteSubσAlg m₀ P m_suff)
    (hanc : IsAncillarySubσAlg m₀ P m_anc)
    (hnull : ContainsNullSets m₀ P m_anc)
    (hsup : m_suff ⊔ m_anc = m₀) :
    ∀ m' : MeasurableSpace Ω, IsAncillarySubσAlg m₀ P m' →
      IsEssentialSubσAlg m₀ P m_anc m' → m' ≤ m_anc := by
  intro m' hm' hsub e he
  have hmax := basu_third_essential (m₀ := m₀) hac hsuff hcomp hanc hsup
  obtain ⟨a, ha, hae⟩ := hmax.2 m' hm' hsub e he
  have hdiff_null : MeasurableSet[m_anc] (e ∆ a) :=
    hnull (e ∆ a) ((hm'.1 e he).symmDiff (hanc.1 a ha)) hae
  have he_eq : e = a ∆ (e ∆ a) := by
    ext ω
    by_cases h1 : ω ∈ e <;> by_cases h2 : ω ∈ a <;> simp [symmDiff, h1, h2]
  rw [he_eq]
  exact ha.symmDiff hdiff_null

end Basu

/-! ### Minimal Sufficiency of the Likelihood-Ratio $\sigma$-Algebra -/

section LikelihoodRatioSufficiency

variable {Θ Ω : Type*}

/-- The $\sigma$-algebra generated by the Radon–Nikodym likelihood ratios
`ω ↦ ((P θ).rnDeriv (P θ₀) ω).toReal` as `θ` ranges over `Θ`. -/
@[expose, instance_reducible]
noncomputable def lrSubσAlg [MeasurableSpace Ω] (P : Θ → Measure Ω) (θ₀ : Θ) :
    MeasurableSpace Ω :=
  ⨆ θ : Θ, MeasurableSpace.comap (fun ω ↦ ((P θ).rnDeriv (P θ₀) ω).toReal) inferInstance

/-- Definitional unfolding of `lrSubσAlg`. -/
theorem lrSubσAlg_def [MeasurableSpace Ω] (P : Θ → Measure Ω) (θ₀ : Θ) :
    lrSubσAlg P θ₀ =
      ⨆ θ : Θ, MeasurableSpace.comap (fun ω ↦ ((P θ).rnDeriv (P θ₀) ω).toReal) inferInstance :=
  rfl

/-- The likelihood-ratio sub-$\sigma$-algebra `lrSubσAlg P θ₀` is contained in the ambient
$\sigma$-algebra `m₀`. -/
theorem lrSubσAlg_le [m₀ : MeasurableSpace Ω] (P : Θ → Measure Ω) (θ₀ : Θ) :
    lrSubσAlg P θ₀ ≤ m₀ := by
  refine iSup_le fun θ ↦ ?_
  exact ((Measure.measurable_rnDeriv (P θ) (P θ₀)).ennreal_toReal).comap_le

/-- Each real-valued Radon–Nikodym likelihood ratio `ω ↦ ((P θ).rnDeriv (P θ₀) ω).toReal` is
measurable with respect to `lrSubσAlg P θ₀`. -/
@[fun_prop]
theorem measurable_toReal_rnDeriv_lrSubσAlg [m₀ : MeasurableSpace Ω]
    (P : Θ → Measure Ω) (θ₀ θ : Θ) :
    Measurable[lrSubσAlg P θ₀] (fun ω ↦ ((P θ).rnDeriv (P θ₀) ω).toReal) :=
  Measurable.mono (comap_measurable _) (le_iSup (fun θ' ↦ MeasurableSpace.comap
    (fun ω ↦ ((@Measure.rnDeriv Ω m₀ (P θ') (P θ₀)) ω).toReal) inferInstance) θ) le_rfl

/-- Minimal sufficiency of the likelihood-ratio $\sigma$-algebra `lrSubσAlg P θ₀` whenever every
probability measure `P θ` is dominated by `P θ₀`. -/
theorem isMinimalSufficientSubσAlg_lrSubσAlg [m₀ : MeasurableSpace Ω]
    {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {θ₀ : Θ} (hAC : ∀ θ : Θ, P θ ≪ P θ₀) :
    IsMinimalSufficientSubσAlg m₀ P (lrSubσAlg P θ₀) := by
  set m_lr := lrSubσAlg P θ₀
  have hm_lr : m_lr ≤ m₀ := lrSubσAlg_le (m₀ := m₀) P θ₀
  -- Step 1: Prove sufficiency of `m_lr` by pulling `dP θ / dP θ₀` through `P θ₀[· | m_lr]`.
  have hsuff : IsSufficientSubσAlg m₀ P m_lr := by
    refine ⟨hm_lr, fun s hs ↦ ?_⟩
    let g : Ω → ℝ := (P θ₀)[s.indicator (fun _ ↦ (1 : ℝ)) | m_lr]
    have hg_meas : StronglyMeasurable[m_lr] g := stronglyMeasurable_condExp
    refine ⟨g, hg_meas, fun θ ↦ ?_⟩
    have hf_int₀ : Integrable (s.indicator (fun _ ↦ (1 : ℝ))) (P θ₀) :=
      (integrable_const 1).indicator hs
    have hf_intθ : Integrable (s.indicator (fun _ ↦ (1 : ℝ))) (P θ) :=
      (integrable_const 1).indicator hs
    have hg_intθ : Integrable g (P θ) :=
      integrable_of_ae_condExp_indicator (hAC θ) hm_lr hs hg_meas Filter.EventuallyEq.rfl
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm_lr hf_intθ
      (fun _ _ _ ↦ hg_intθ.integrableOn) (fun a ha _ ↦ ?_)
      hg_meas.aestronglyMeasurable).symm
    let d : Ω → ℝ := fun ω ↦ ((P θ).rnDeriv (P θ₀) ω).toReal
    have hd_meas : StronglyMeasurable[m_lr] d :=
      Measurable.stronglyMeasurable (measurable_toReal_rnDeriv_lrSubσAlg (m₀ := m₀) P θ₀ θ)
    have ha₀ : MeasurableSet[m₀] a := hm_lr a ha
    have hdf_int₀ : Integrable (fun ω ↦ s.indicator (fun _ ↦ (1 : ℝ)) ω * d ω) (P θ₀) := by
      have : Integrable (fun ω ↦ d ω * s.indicator (fun _ ↦ (1 : ℝ)) ω) (P θ₀) :=
        (integrable_toReal_rnDeriv_mul_iff (hAC θ)).mpr hf_intθ
      simpa [mul_comm] using this
    calc
      ∫ ω in a, g ω ∂(P θ)
        = ∫ ω in a, d ω * g ω ∂(P θ₀) := (setIntegral_toReal_rnDeriv_mul (hAC θ) ha₀).symm
      _ = ∫ ω in a, (P θ₀)[fun ω ↦ s.indicator (fun _ ↦ (1 : ℝ)) ω * d ω | m_lr] ω ∂(P θ₀) := by
          refine setIntegral_congr_ae ha₀ ?_
          have hpull : (P θ₀)[(fun ω ↦ s.indicator (fun _ ↦ (1 : ℝ)) ω * d ω) | m_lr] =ᵐ[P θ₀]
              fun ω ↦ g ω * d ω :=
            condExp_mul_of_stronglyMeasurable_right hd_meas hdf_int₀ hf_int₀
          filter_upwards [hpull] with ω hω _
          rw [hω, mul_comm]
      _ = ∫ ω in a, s.indicator (fun _ ↦ (1 : ℝ)) ω * d ω ∂(P θ₀) :=
          setIntegral_condExp hm_lr hdf_int₀ ha
      _ = ∫ ω in a, d ω * s.indicator (fun _ ↦ (1 : ℝ)) ω ∂(P θ₀) := by
          simp_rw [mul_comm]
      _ = ∫ ω in a, s.indicator (fun _ ↦ (1 : ℝ)) ω ∂(P θ) :=
          setIntegral_toReal_rnDeriv_mul (hAC θ) ha₀
  refine ⟨hsuff, fun m' hm' ↦ ?_⟩
  -- Step 2: Show each generator `dP θ / dP θ₀` agrees `P θ₀`-a.e. with its conditional
  -- expectation given any sufficient sub-σ-algebra `m'`.
  have hgen_ess : ∀ θ : Θ, (fun ω ↦ ((P θ).rnDeriv (P θ₀) ω).toReal) =ᵐ[P θ₀]
      (P θ₀)[fun ω ↦ ((P θ).rnDeriv (P θ₀) ω).toReal | m'] := fun θ ↦ by
    let d : Ω → ℝ := fun ω ↦ ((P θ).rnDeriv (P θ₀) ω).toReal
    let cd : Ω → ℝ := (P θ₀)[d | m']
    have hd_int₀ : Integrable d (P θ₀) := by
      have : Integrable (fun ω ↦ d ω * (1 : ℝ)) (P θ₀) :=
        (integrable_toReal_rnDeriv_mul_iff (hAC θ)).mpr (integrable_const 1)
      simpa using this
    have hcd_int₀ : Integrable cd (P θ₀) := integrable_condExp
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ _ ↦ hd_int₀.integrableOn) (fun _ _ _ ↦ hcd_int₀.integrableOn)
      (fun b hb _ ↦ ?_)
    obtain ⟨g_b, hg_b_meas, hg_b_cond⟩ := hm'.2 b hb
    have hcd_meas : StronglyMeasurable[m'] cd := stronglyMeasurable_condExp
    have hgb_bd_int : ∀ θ', Integrable g_b (P θ') := fun θ' ↦
      integrable_of_ae_condExp_indicator (hAC θ') hm'.1 hb hg_b_meas (hg_b_cond θ₀)
    have hgb_d_int : Integrable (fun ω ↦ g_b ω * d ω) (P θ₀) := by
      have : Integrable (fun ω ↦ d ω * g_b ω) (P θ₀) :=
        (integrable_toReal_rnDeriv_mul_iff (hAC θ)).mpr (hgb_bd_int θ)
      simpa [mul_comm] using this
    have hb_cd_int : Integrable (fun ω ↦ b.indicator (fun _ ↦ (1 : ℝ)) ω * cd ω) (P θ₀) :=
      (hcd_int₀.indicator hb).congr (ae_of_all _ fun ω ↦ by
        by_cases hω : ω ∈ b <;> simp [hω])
    have h1 : ∫ ω in b, cd ω ∂(P θ₀) = ∫ ω, g_b ω * cd ω ∂(P θ₀) := by
      rw [← integral_indicator hb]
      have heq_ind : (fun ω ↦ b.indicator cd ω) =
          (fun ω ↦ b.indicator (fun _ ↦ (1 : ℝ)) ω * cd ω) := by
        ext ω; by_cases hω : ω ∈ b <;> simp [hω]
      rw [heq_ind, ← integral_condExp hm'.1]
      have hpull1 : (P θ₀)[fun ω ↦ b.indicator (fun _ ↦ (1 : ℝ)) ω * cd ω | m'] =ᵐ[P θ₀]
          fun ω ↦ (P θ₀)[b.indicator (fun _ ↦ (1 : ℝ)) | m'] ω * cd ω :=
        condExp_mul_of_stronglyMeasurable_right hcd_meas hb_cd_int
          ((integrable_const 1).indicator hb)
      rw [integral_congr_ae hpull1]
      refine integral_congr_ae ?_
      filter_upwards [hg_b_cond θ₀] with ω hω
      rw [hω]
    have h2 : ∫ ω, g_b ω * cd ω ∂(P θ₀) = ∫ ω, g_b ω * d ω ∂(P θ₀) := by
      rw [← integral_condExp hm'.1 (f := fun ω ↦ g_b ω * d ω)]
      have hpull2 : (P θ₀)[fun ω ↦ g_b ω * d ω | m'] =ᵐ[P θ₀] fun ω ↦ g_b ω * cd ω :=
        condExp_mul_of_stronglyMeasurable_left hg_b_meas hgb_d_int hd_int₀
      exact integral_congr_ae hpull2.symm
    have h3 : ∫ ω, g_b ω * d ω ∂(P θ₀) = ∫ ω in b, d ω ∂(P θ₀) := by
      simp_rw [mul_comm (g_b _)]
      rw [integral_toReal_rnDeriv_mul (hAC θ)]
      have hg_cond : ∫ ω, g_b ω ∂(P θ) = ∫ _ in b, (1 : ℝ) ∂(P θ) := by
        rw [← integral_congr_ae (hg_b_cond θ), integral_condExp hm'.1, integral_indicator hb]
      rw [hg_cond, ← setIntegral_toReal_rnDeriv_mul (hAC θ) hb]
      simp [d]
    exact (h1.trans (h2.trans h3)).symm
  -- Step 3: Events agreeing `P θ₀`-a.e. with `m'`-sets form a σ-algebra containing `m_lr`.
  let m_ess : MeasurableSpace Ω :=
    { MeasurableSet' := fun s ↦ ∃ t : Set Ω, MeasurableSet[m'] t ∧ P θ₀ (s ∆ t) = 0
      measurableSet_empty := ⟨∅, MeasurableSet.empty, by simp⟩
      measurableSet_compl := fun s ⟨t, ht, hst⟩ ↦
        ⟨tᶜ, ht.compl, by simpa [Set.symmDiff_def] using hst⟩
      measurableSet_iUnion := fun f hf ↦ by
        choose t ht hft using hf
        refine ⟨⋃ i, t i, MeasurableSet.iUnion ht, ?_⟩
        refine measure_mono_null (fun ω hω ↦ ?_) (measure_iUnion_null hft)
        simp only [Set.mem_iUnion, Set.mem_symmDiff] at hω ⊢
        rcases hω with ⟨⟨i, hi⟩, hnt⟩ | ⟨⟨i, hi⟩, hnf⟩
        · exact ⟨i, Or.inl ⟨hi, fun h ↦ hnt ⟨i, h⟩⟩⟩
        · exact ⟨i, Or.inr ⟨hi, fun h ↦ hnf ⟨i, h⟩⟩⟩ }
  have hle_ess : m_lr ≤ m_ess := by
    refine iSup_le fun θ ↦ ?_
    rintro _ ⟨u, hu, rfl⟩
    let d : Ω → ℝ := fun ω ↦ ((P θ).rnDeriv (P θ₀) ω).toReal
    let cd : Ω → ℝ := (P θ₀)[d | m']
    refine ⟨cd ⁻¹' u, (stronglyMeasurable_condExp (m := m')).measurable hu, ?_⟩
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp (hgen_ess θ))
    change d ω ≠ cd ω
    intro heq
    dsimp only [d] at heq
    simp only [Set.mem_symmDiff, Set.mem_preimage] at hω
    rcases hω with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (heq ▸ h1)
    · exact h2 (heq.symm ▸ h1)
  intro s hs
  obtain ⟨t, ht, hst⟩ := hle_ess s hs
  exact ⟨t, ht, fun θ ↦ hAC θ hst⟩

end LikelihoodRatioSufficiency

/-! ### Farrell–Hallin–Werker–Zhou $L^1$-Denseness Criterion and Filtration Completeness -/

section FarrellL1Denseness

variable {Θ Ω : Type*}

/-- Conditional likelihood ratio `ω ↦ P θ₀[dP θ / dP θ₀ | m] ω`. -/
@[expose] noncomputable def condLR {m₀ : MeasurableSpace Ω} (P : Θ → Measure Ω) (θ₀ : Θ)
    (m : MeasurableSpace Ω) (θ : Θ) : Ω → ℝ :=
  MeasureTheory.condExp m (m₀ := m₀) (P θ₀)
    (fun ω ↦ ((@Measure.rnDeriv Ω m₀ (P θ) (P θ₀)) ω).toReal)

/-- Definitional unfolding of `condLR`. -/
theorem condLR_def {m₀ : MeasurableSpace Ω} (P : Θ → Measure Ω) (θ₀ : Θ)
    (m : MeasurableSpace Ω) (θ : Θ) :
    condLR (m₀ := m₀) P θ₀ m θ =
      MeasureTheory.condExp m (m₀ := m₀) (P θ₀)
        (fun ω ↦ ((@Measure.rnDeriv Ω m₀ (P θ) (P θ₀)) ω).toReal) :=
  rfl

private lemma stronglyMeasurable_condLR {m₀ : MeasurableSpace Ω} (P : Θ → Measure Ω) (θ₀ : Θ)
    (m : MeasurableSpace Ω) (θ : Θ) :
    StronglyMeasurable[m] (condLR (m₀ := m₀) P θ₀ m θ) :=
  MeasureTheory.stronglyMeasurable_condExp

private lemma integrable_condLR {m₀ : MeasurableSpace Ω} (P : Θ → Measure Ω) (θ₀ : Θ)
    (m : MeasurableSpace Ω) (θ : Θ) :
    Integrable (condLR (m₀ := m₀) P θ₀ m θ) (P θ₀) :=
  MeasureTheory.integrable_condExp

/-- Every conditional likelihood ratio `condLR P θ₀ m θ` lies in `L¹(m, P θ₀)`. -/
lemma memLp_condLR_trim {m₀ : MeasurableSpace Ω} (P : Θ → Measure Ω) (θ₀ : Θ)
    {m : MeasurableSpace Ω} (hm : m ≤ m₀) (θ : Θ) :
    MemLp (condLR (m₀ := m₀) P θ₀ m θ) 1 ((P θ₀).trim hm) :=
  memLp_one_iff_integrable.mpr
    ((integrable_condLR P θ₀ m θ).trim hm (stronglyMeasurable_condLR P θ₀ m θ))

/-- The linear span inside `L¹(m, P θ₀)` of the conditional likelihood ratios
`P θ₀[dP θ / dP θ₀ | m]` (equivalently `d(P θ|_m) / d(P θ₀|_m)`). -/
@[expose] noncomputable def lrSubmodule {m₀ : MeasurableSpace Ω} (P : Θ → Measure Ω) (θ₀ : Θ)
    {m : MeasurableSpace Ω} (hm : m ≤ m₀) :
    Submodule ℝ (Lp ℝ 1 ((P θ₀).trim hm)) :=
  Submodule.span ℝ (Set.range fun θ : Θ ↦ (memLp_condLR_trim P θ₀ hm θ).toLp _)

/-- Definitional unfolding of `lrSubmodule`. -/
theorem lrSubmodule_def {m₀ : MeasurableSpace Ω} (P : Θ → Measure Ω) (θ₀ : Θ)
    {m : MeasurableSpace Ω} (hm : m ≤ m₀) :
    lrSubmodule P θ₀ hm =
      Submodule.span ℝ (Set.range fun θ : Θ ↦ (memLp_condLR_trim P θ₀ hm θ).toLp _) :=
  rfl

private lemma isBoundedlyCompleteSubσAlg_iff_dense_lrSubmodule_aux {m₀ : MeasurableSpace Ω}
    {P : Θ → Measure Ω} [∀ θ, @IsFiniteMeasure Ω m₀ (P θ)]
    {θ₀ : Θ} (hAC : ∀ θ : Θ, P θ ≪ P θ₀) {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    [∀ θ, @IsFiniteMeasure Ω m ((P θ).trim hm)] :
    IsBoundedlyCompleteSubσAlg m₀ P m ↔
      Dense (lrSubmodule P θ₀ hm : Set (Lp ℝ 1 ((P θ₀).trim hm))) := by
  have hint_trim : ∀ (θ : Θ) (g : Ω → ℝ), StronglyMeasurable[m] g →
      ∫ ω, g ω ∂(P θ) = ∫ ω, g ω * condLR (m₀ := m₀) P θ₀ m θ ω ∂((P θ₀).trim hm) := by
    intro θ g hg
    have hcond_ae : condLR (m₀ := m₀) P θ₀ m θ =ᵐ[(P θ₀).trim hm]
        fun ω ↦ (((@Measure.rnDeriv Ω m ((P θ).trim hm) ((P θ₀).trim hm)) ω)).toReal :=
      (@toReal_rnDeriv_trim Ω m m₀ (P θ) (P θ₀) hm inferInstance
        inferInstance (hAC θ)).symm
    have hmul_eq : ∫ ω, g ω * condLR (m₀ := m₀) P θ₀ m θ ω ∂((P θ₀).trim hm) =
        ∫ ω, (((@Measure.rnDeriv Ω m ((P θ).trim hm) ((P θ₀).trim hm)) ω)).toReal * g ω
          ∂((P θ₀).trim hm) := by
      refine integral_congr_ae ?_
      filter_upwards [hcond_ae] with ω hω
      rw [hω, mul_comm]
    rw [hmul_eq, integral_toReal_rnDeriv_mul ((hAC θ).trim hm), ← integral_trim hm hg]
  constructor
  · -- Step 1 (`→`): Separate a point outside the closure of `lrSubmodule` via Hahn–Banach
    -- and dualize via `L¹(m, P θ₀)* ≃ L^∞(m, P θ₀)` to contradict bounded completeness.
    intro hcomp
    by_contra hnot
    let K : Submodule ℝ (Lp ℝ 1 ((P θ₀).trim hm)) :=
      (lrSubmodule P θ₀ hm).topologicalClosure
    have hK_ne : K ≠ ⊤ := by
      intro htop
      apply hnot
      rw [dense_iff_closure_eq]
      exact congrArg SetLike.coe htop
    obtain ⟨x, hx⟩ : ∃ x : Lp ℝ 1 ((P θ₀).trim hm),
        x ∉ (K : Set (Lp ℝ 1 ((P θ₀).trim hm))) :=
      not_forall.mp (mt (fun h ↦ Submodule.eq_top_iff'.mpr h) hK_ne)
    obtain ⟨φ, u, hK_lt, hx_gt⟩ := geometric_hahn_banach_closed_point
      K.convex (Submodule.isClosed_topologicalClosure (lrSubmodule P θ₀ hm)) hx
    have h0_lt : 0 < u := by
      simpa using hK_lt 0 K.zero_mem
    have hφ_span : ∀ y ∈ K, φ y = 0 := by
      intro y hy
      by_contra hne
      let t : ℝ := (u + 1) / φ y
      have ht_mem : t • y ∈ (K : Set (Lp ℝ 1 ((P θ₀).trim hm))) := K.smul_mem t hy
      have hlt : φ (t • y) < u := hK_lt (t • y) ht_mem
      simp only [map_smul, smul_eq_mul, t, div_mul_cancel₀ _ hne] at hlt
      linarith
    have hφ_ne : φ ≠ 0 := by
      intro h0
      rw [h0, zero_apply] at hx_gt
      linarith
    let gLp : Lp ℝ ∞ ((P θ₀).trim hm) := (Lp.dualOneEquiv ℝ ((P θ₀).trim hm)).symm φ
    let C : ℝ := ‖gLp‖
    let g : Ω → ℝ := fun ω ↦ max (-C) (min C (gLp ω))
    have hg_meas : StronglyMeasurable[m] g :=
      (continuous_const.max (continuous_const.min continuous_id)).comp_stronglyMeasurable
        (Lp.stronglyMeasurable gLp)
    have hg_bd : ∀ ω, |g ω| ≤ C := by
      intro ω
      have hC0 : 0 ≤ C := norm_nonneg gLp
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hg_ae : g =ᵐ[(P θ₀).trim hm] gLp := by
      have hle : ∀ᵐ ω ∂((P θ₀).trim hm),
          ‖gLp ω‖ₑ ≤ eLpNorm (gLp : Ω → ℝ) ∞ ((P θ₀).trim hm) := by
        rw [eLpNorm_exponent_top]
        · exact ae_le_eLpNormEssSup
        · exact (Lp.stronglyMeasurable gLp).aestronglyMeasurable
      filter_upwards [hle] with ω hω
      have hbd : |gLp ω| ≤ C := by
        have h1 : ‖gLp ω‖ₑ ≤ ‖gLp‖ₑ := by
          simpa [Lp.eNorm_def] using hω
        have h2 : (‖gLp ω‖ₑ).toReal ≤ (‖gLp‖ₑ).toReal :=
          ENNReal.toReal_mono (by finiteness) h1
        simpa [Real.norm_eq_abs, C] using h2
      rcases abs_le.mp hbd with ⟨hl, hr⟩
      simp [g, min_eq_right hr, max_eq_right hl]
    have hg_zero : ∀ θ : Θ, ∫ ω, g ω ∂(P θ) = 0 := fun θ ↦ by
      rw [hint_trim θ g hg_meas]
      have h1 : ∫ ω, g ω * condLR (m₀ := m₀) P θ₀ m θ ω ∂((P θ₀).trim hm) =
          ∫ ω, gLp ω * (memLp_condLR_trim P θ₀ hm θ).toLp _ ω ∂((P θ₀).trim hm) := by
        refine integral_congr_ae ?_
        filter_upwards [hg_ae, (memLp_condLR_trim P θ₀ hm θ).coeFn_toLp] with ω hω₁ hω₂
        rw [hω₁, hω₂]
      rw [h1, Lp.integral_dualOneEquiv_symm_mul]
      refine hφ_span _ (Submodule.le_topologicalClosure _ ?_)
      exact Submodule.subset_span ⟨θ, rfl⟩
    have hg_ae₀ : g =ᵐ[P θ₀] 0 := hcomp.2 g hg_meas ⟨C, hg_bd⟩ hg_zero θ₀
    have hgLp_zero : gLp = 0 := by
      ext
      have hg_trim₀ : g =ᵐ[(P θ₀).trim hm] 0 :=
        (hg_meas.ae_eq_trim_iff hm stronglyMeasurable_zero).mpr hg_ae₀
      filter_upwards [hg_ae.symm.trans hg_trim₀, Lp.coeFn_zero ℝ ∞ ((P θ₀).trim hm)]
        with x hx₁ hx₂
      exact hx₁.trans hx₂.symm
    have hφ0 : φ = 0 := by
      have : (Lp.dualOneEquiv ℝ ((P θ₀).trim hm)) gLp = φ :=
        LinearIsometryEquiv.apply_symm_apply _ φ
      rw [← this, hgLp_zero, map_zero]
    exact hφ_ne hφ0
  · -- Step 2 (`←`): Pair any bounded zero-mean `m`-measurable `g` with the dense span.
    intro hdense
    refine ⟨hm, fun g hg ⟨C, hC⟩ hzero θ ↦ ?_⟩
    have hg_mem : MemLp g ∞ ((P θ₀).trim hm) :=
      memLp_top_of_bound hg.aestronglyMeasurable C
        (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hC ω)
    let gLp : Lp ℝ ∞ ((P θ₀).trim hm) := hg_mem.toLp g
    let φ : StrongDual ℝ (Lp ℝ 1 ((P θ₀).trim hm)) :=
      (Lp.dualOneEquiv ℝ ((P θ₀).trim hm)) gLp
    have hφ_zero : φ = 0 := by
      refine ContinuousLinearMap.ext_on hdense (g := 0) ?_
      rintro _ ⟨θ', rfl⟩
      have h0 : ∫ ω, g ω ∂(P θ') = 0 := hzero θ'
      rw [hint_trim θ' g hg] at h0
      have h1 : φ ((memLp_condLR_trim P θ₀ hm θ').toLp _) =
          ∫ ω, gLp ω * ((memLp_condLR_trim P θ₀ hm θ').toLp _) ω ∂((P θ₀).trim hm) := by
        simp [φ, Lp.coe_dualOneEquiv, Lp.toDual_apply]
      rw [h1]
      have h2 : ∫ ω, gLp ω * ((memLp_condLR_trim P θ₀ hm θ').toLp _) ω ∂((P θ₀).trim hm) =
          ∫ ω, g ω * condLR (m₀ := m₀) P θ₀ m θ' ω ∂((P θ₀).trim hm) := by
        refine integral_congr_ae ?_
        filter_upwards [hg_mem.coeFn_toLp, (memLp_condLR_trim P θ₀ hm θ').coeFn_toLp]
          with ω hω₁ hω₂
        rw [hω₁, hω₂]
      exact h2.trans h0
    have hgLp_zero : gLp = 0 := by
      have : (Lp.dualOneEquiv ℝ ((P θ₀).trim hm)).symm φ = gLp :=
        LinearIsometryEquiv.symm_apply_apply _ gLp
      rw [← this, hφ_zero, map_zero]
    have hg_ae_trim : g =ᵐ[(P θ₀).trim hm] 0 := by
      have hcoe : (gLp : Ω → ℝ) =ᵐ[(P θ₀).trim hm] 0 := by
        rw [hgLp_zero]; exact Lp.coeFn_zero _ _ _
      exact hg_mem.coeFn_toLp.symm.trans hcoe
    exact hAC θ (ae_of_ae_trim hm hg_ae_trim)

/-- **Farrell–Hallin–Werker–Zhou $L^1$-denseness criterion**: for a family `P` of finite measures
dominated by `P θ₀`, a sub-$\sigma$-algebra `m ≤ m₀` is boundedly complete if and only if the
linear span of the conditional likelihood ratios `P θ₀[dP θ / dP θ₀ | m]` is dense in
`L¹(m, P θ₀)`. -/
theorem isBoundedlyCompleteSubσAlg_iff_dense_lrSubmodule {m₀ : MeasurableSpace Ω}
    {P : Θ → Measure Ω} [∀ θ, @IsFiniteMeasure Ω m₀ (P θ)]
    {θ₀ : Θ} (hAC : ∀ θ : Θ, P θ ≪ P θ₀) {m : MeasurableSpace Ω} (hm : m ≤ m₀) :
    IsBoundedlyCompleteSubσAlg m₀ P m ↔
      Dense (lrSubmodule P θ₀ hm : Set (Lp ℝ 1 ((P θ₀).trim hm))) :=
  @isBoundedlyCompleteSubσAlg_iff_dense_lrSubmodule_aux Θ Ω m₀ P _ θ₀ hAC m hm
    (fun _ ↦ isFiniteMeasure_trim hm)

private lemma coeFn_sum_condLR {m₀ : MeasurableSpace Ω} {P : Θ → Measure Ω} {θ₀ : Θ}
    {m : MeasurableSpace Ω} (hm : m ≤ m₀) (s : Finset Θ) (c : Θ → ℝ) :
    (⇑(∑ θ ∈ s, c θ • (memLp_condLR_trim P θ₀ hm θ).toLp _) : Ω → ℝ)
      =ᵐ[(P θ₀).trim hm] fun ω ↦ ∑ θ ∈ s, c θ * condLR (m₀ := m₀) P θ₀ m θ ω := by
  have h1 := Lp.coeFn_finsetSum s (fun θ ↦ c θ • (memLp_condLR_trim P θ₀ hm θ).toLp _)
  have h2 : ∀ θ ∈ s,
      (⇑(c θ • (memLp_condLR_trim P θ₀ hm θ).toLp _) : Ω → ℝ) =ᵐ[(P θ₀).trim hm]
        fun ω ↦ c θ * condLR (m₀ := m₀) P θ₀ m θ ω := fun θ _ ↦ by
    filter_upwards [Lp.coeFn_smul (c θ) ((memLp_condLR_trim P θ₀ hm θ).toLp _),
      (memLp_condLR_trim P θ₀ hm θ).coeFn_toLp] with ω hω₁ hω₂
    simp [hω₁, hω₂, smul_eq_mul]
  have h2all : ∀ᵐ ω ∂((P θ₀).trim hm), ∀ θ ∈ s,
      (c θ • (memLp_condLR_trim P θ₀ hm θ).toLp _) ω = c θ * condLR (m₀ := m₀) P θ₀ m θ ω :=
    (ae_ball_iff s.countable_toSet).mpr h2
  filter_upwards [h1, h2all] with ω hω₁ hω₂
  simpa only [Finset.sum_apply, hω₁] using Finset.sum_congr rfl hω₂

/-- Equivalent $L^1$-approximation formulation of
`isBoundedlyCompleteSubσAlg_iff_dense_lrSubmodule` directly in terms of `eLpNorm` under `P θ₀`. -/
theorem isBoundedlyCompleteSubσAlg_iff_condLR_dense {m₀ : MeasurableSpace Ω}
    {P : Θ → Measure Ω} [∀ θ, @IsFiniteMeasure Ω m₀ (P θ)]
    {θ₀ : Θ} (hAC : ∀ θ : Θ, P θ ≪ P θ₀) {m : MeasurableSpace Ω} (hm : m ≤ m₀) :
    IsBoundedlyCompleteSubσAlg m₀ P m ↔
      ∀ g : Ω → ℝ, StronglyMeasurable[m] g → Integrable g (P θ₀) →
        ∀ ε : ℝ, 0 < ε → ∃ (s : Finset Θ) (c : Θ → ℝ),
          eLpNorm (fun ω ↦ g ω - ∑ θ ∈ s, c θ * condLR (m₀ := m₀) P θ₀ m θ ω)
            1 (P θ₀) < ENNReal.ofReal ε := by
  rw [isBoundedlyCompleteSubσAlg_iff_dense_lrSubmodule hAC hm]
  constructor
  · intro hdense g hg hint ε hε
    have hg_mem : MemLp g 1 ((P θ₀).trim hm) :=
      memLp_one_iff_integrable.mpr (hint.trim hm hg)
    rw [Metric.dense_iff] at hdense
    obtain ⟨y, hy_ball, hy_span⟩ := hdense (hg_mem.toLp g) ε hε
    have hex : ∀ z ∈ lrSubmodule P θ₀ hm, ∃ (s : Finset Θ) (c : Θ → ℝ),
        z = ∑ θ ∈ s, c θ • (memLp_condLR_trim P θ₀ hm θ).toLp _ := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨θ, rfl⟩
        exact ⟨{θ}, fun _ ↦ 1, by simp⟩
      | zero => exact ⟨∅, fun _ ↦ 0, by simp⟩
      | add x₁ x₂ _ _ hx₁ hx₂ =>
        rcases hx₁ with ⟨s₁, c₁, rfl⟩
        rcases hx₂ with ⟨s₂, c₂, rfl⟩
        classical
        refine ⟨s₁ ∪ s₂, fun θ ↦ (if θ ∈ s₁ then c₁ θ else 0) + (if θ ∈ s₂ then c₂ θ else 0), ?_⟩
        simp_rw [add_smul, Finset.sum_add_distrib]
        congr 1
        · calc
            ∑ θ ∈ s₁, c₁ θ • (memLp_condLR_trim P θ₀ hm θ).toLp _
              = ∑ θ ∈ s₁, (if θ ∈ s₁ then c₁ θ else 0) •
                  (memLp_condLR_trim P θ₀ hm θ).toLp _ :=
                Finset.sum_congr rfl fun θ hθ ↦ by simp [hθ]
            _ = ∑ θ ∈ s₁ ∪ s₂, (if θ ∈ s₁ then c₁ θ else 0) •
                  (memLp_condLR_trim P θ₀ hm θ).toLp _ :=
                Finset.sum_subset Finset.subset_union_left fun θ _ hθ ↦ by simp [hθ]
        · calc
            ∑ θ ∈ s₂, c₂ θ • (memLp_condLR_trim P θ₀ hm θ).toLp _
              = ∑ θ ∈ s₂, (if θ ∈ s₂ then c₂ θ else 0) •
                  (memLp_condLR_trim P θ₀ hm θ).toLp _ :=
                Finset.sum_congr rfl fun θ hθ ↦ by simp [hθ]
            _ = ∑ θ ∈ s₁ ∪ s₂, (if θ ∈ s₂ then c₂ θ else 0) •
                  (memLp_condLR_trim P θ₀ hm θ).toLp _ :=
                Finset.sum_subset Finset.subset_union_right fun θ _ hθ ↦ by simp [hθ]
      | smul a x _ hx =>
        rcases hx with ⟨s, c, rfl⟩
        refine ⟨s, fun θ ↦ a * c θ, ?_⟩
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun θ _ ↦ smul_smul a (c θ) _
    obtain ⟨s, c, rfl⟩ := hex y hy_span
    refine ⟨s, c, ?_⟩
    have hnorm : ‖hg_mem.toLp g - ∑ θ ∈ s, c θ • (memLp_condLR_trim P θ₀ hm θ).toLp _‖ < ε := by
      simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy_ball
    have hsum_meas : StronglyMeasurable[m]
        (fun ω ↦ ∑ θ ∈ s, c θ * condLR (m₀ := m₀) P θ₀ m θ ω) :=
      Finset.stronglyMeasurable_fun_sum s fun θ _ ↦
        stronglyMeasurable_const.mul (stronglyMeasurable_condLR P θ₀ m θ)
    have hcoe_sub : (⇑(hg_mem.toLp g - ∑ θ ∈ s, c θ • (memLp_condLR_trim P θ₀ hm θ).toLp _) :
        Ω → ℝ) =ᵐ[(P θ₀).trim hm]
          (g - fun ω ↦ ∑ θ ∈ s, c θ * condLR (m₀ := m₀) P θ₀ m θ ω) := by
      filter_upwards [Lp.coeFn_sub (hg_mem.toLp g) _, hg_mem.coeFn_toLp,
        coeFn_sum_condLR hm s c] with ω hω₁ hω₂ hω₃
      change (hg_mem.toLp g - ∑ θ ∈ s, c θ • (memLp_condLR_trim P θ₀ hm θ).toLp _) ω =
        g ω - ∑ θ ∈ s, c θ * condLR (m₀ := m₀) P θ₀ m θ ω
      rw [hω₁, Pi.sub_apply, hω₂, hω₃]
    change eLpNorm (g - fun ω ↦ ∑ θ ∈ s, c θ * condLR (m₀ := m₀) P θ₀ m θ ω) 1 (P θ₀) <
      ENNReal.ofReal ε
    rw [← eLpNorm_trim hm (hg.sub hsum_meas), ← eLpNorm_congr_ae hcoe_sub, ← Lp.eNorm_def,
      ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr hnorm
  · intro happrox
    rw [Metric.dense_iff]
    intro x ε hε
    let g : Ω → ℝ := x
    have hg : StronglyMeasurable[m] g := Lp.stronglyMeasurable x
    have hint : Integrable g (P θ₀) :=
      integrable_of_integrable_trim hm (memLp_one_iff_integrable.mp (Lp.memLp x))
    obtain ⟨s, c, hs_lt⟩ := happrox g hg hint ε hε
    refine ⟨∑ θ ∈ s, c θ • (memLp_condLR_trim P θ₀ hm θ).toLp _, ?_,
      Submodule.sum_mem _ fun θ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨θ, rfl⟩)⟩
    have hsum_meas : StronglyMeasurable[m]
        (fun ω ↦ ∑ θ ∈ s, c θ * condLR (m₀ := m₀) P θ₀ m θ ω) :=
      Finset.stronglyMeasurable_fun_sum s fun θ _ ↦
        stronglyMeasurable_const.mul (stronglyMeasurable_condLR P θ₀ m θ)
    have hcoe_sub : (⇑(∑ θ ∈ s, c θ • (memLp_condLR_trim P θ₀ hm θ).toLp _ - x) : Ω → ℝ)
        =ᵐ[(P θ₀).trim hm] ((fun ω ↦ ∑ θ ∈ s, c θ * condLR (m₀ := m₀) P θ₀ m θ ω) - g) := by
      filter_upwards [Lp.coeFn_sub (∑ θ ∈ s, c θ • (memLp_condLR_trim P θ₀ hm θ).toLp _) x,
        coeFn_sum_condLR hm s c] with ω hω₁ hω₂
      change (∑ θ ∈ s, c θ • (memLp_condLR_trim P θ₀ hm θ).toLp _ - x) ω =
        ∑ θ ∈ s, c θ * condLR (m₀ := m₀) P θ₀ m θ ω - g ω
      rw [hω₁, Pi.sub_apply, hω₂]
    rw [Metric.mem_ball, dist_eq_norm, ← ENNReal.ofReal_lt_ofReal_iff hε,
      ofReal_norm, Lp.eNorm_def, eLpNorm_congr_ae hcoe_sub, eLpNorm_sub_comm,
      eLpNorm_trim hm (hg.sub hsum_meas)]
    exact hs_lt

/-- **Convergent-filtration bounded completeness**: if `ℱ` is a filtration with supremum
`m_sup = ⨆ k, ℱ k ≤ m₀`, each `ℱ k` is boundedly complete, and every finite-stage conditional
likelihood ratio `condLR P θ₀ (ℱ k) θ` lies in the `L¹(P θ₀)`-closure of the span of
`{condLR P θ₀ m_sup η : η ∈ Θ}`, then `m_sup` is boundedly complete. -/
theorem isBoundedlyCompleteSubσAlg_iSup_iff [m₀ : MeasurableSpace Ω]
    {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {θ₀ : Θ} (hAC : ∀ θ : Θ, P θ ≪ P θ₀)
    (ℱ : Filtration ℕ m₀)
    (hclosure : ∀ (k : ℕ) (θ : Θ) (ε : ℝ), 0 < ε → ∃ (s : Finset Θ) (c : Θ → ℝ),
      eLpNorm (fun ω ↦ condLR P θ₀ (ℱ k) θ ω - ∑ η ∈ s, c η * condLR P θ₀ (⨆ n, ℱ n) η ω)
        1 (P θ₀) < ENNReal.ofReal ε) :
    IsBoundedlyCompleteSubσAlg m₀ P (⨆ k, ℱ k) ↔
      ∀ k : ℕ, IsBoundedlyCompleteSubσAlg m₀ P (ℱ k) := by
  have hm_sup : (⨆ k, ℱ k) ≤ m₀ := iSup_le fun k ↦ ℱ.le k
  constructor
  · intro hsup k
    exact isBoundedlyCompleteSubσAlg_of_le (le_iSup (fun n ↦ ℱ n) k) hsup
  · intro hk
    rw [isBoundedlyCompleteSubσAlg_iff_condLR_dense hAC hm_sup]
    intro g hg hint ε hε
    -- Step 1: Approximate `g` in `L¹` by `(P θ₀)[g | ℱ k]` via Lévy's upward convergence.
    have htend : Tendsto (fun k ↦ eLpNorm ((P θ₀)[g | ℱ k] - (P θ₀)[g | ⨆ n, ℱ n]) 1 (P θ₀))
        atTop (𝓝 0) := tendsto_eLpNorm_condExp g
    have hg_cond : (P θ₀)[g | ⨆ n, ℱ n] =ᵐ[P θ₀] g :=
      Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable hm_sup hg hint)
    have hlt_eps2 : ∃ k : ℕ, eLpNorm (fun ω ↦ g ω - (P θ₀)[g | ℱ k] ω) 1 (P θ₀) <
        ENNReal.ofReal (ε / 2) := by
      have hnhds : Iio (ENNReal.ofReal (ε / 2)) ∈ 𝓝 (0 : ℝ≥0∞) :=
        Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by linarith))
      obtain ⟨k, hk_lt⟩ := (htend.eventually hnhds).exists
      refine ⟨k, ?_⟩
      have hcongr : eLpNorm (fun ω ↦ g ω - (P θ₀)[g | ℱ k] ω) 1 (P θ₀) =
          eLpNorm ((P θ₀)[g | ℱ k] - (P θ₀)[g | ⨆ n, ℱ n]) 1 (P θ₀) := by
        rw [eLpNorm_sub_comm]
        refine eLpNorm_congr_ae ?_
        filter_upwards [hg_cond] with ω hω
        simp [hω]
      rwa [hcongr]
    obtain ⟨k, hk_approx⟩ := hlt_eps2
    -- Step 2: Approximate `(P θ₀)[g | ℱ k]` within `ε / 4` using bounded completeness of `ℱ k`.
    have hdense_k := (isBoundedlyCompleteSubσAlg_iff_condLR_dense hAC (ℱ.le k)).mp (hk k)
    obtain ⟨s, c, hs_approx⟩ := hdense_k ((P θ₀)[g | ℱ k]) stronglyMeasurable_condExp
      integrable_condExp (ε / 4) (by linarith)
    -- Step 3: Approximate each `condLR P θ₀ (ℱ k) θ` by a finite `m_sup`-span via `hclosure`.
    classical
    let δ : Θ → ℝ := fun θ ↦ ε / (4 * ((s.card : ℝ) + 1) * (|c θ| + 1))
    have hδ_pos : ∀ θ : Θ, 0 < δ θ := fun θ ↦ by positivity
    choose s' c' hclosure_lt using fun θ ↦ hclosure k θ (δ θ) (hδ_pos θ)
    let U : Finset Θ := s.biUnion s'
    let d : Θ → ℝ := fun η ↦ ∑ θ ∈ s, if η ∈ s' θ then c θ * c' θ η else 0
    refine ⟨U, d, ?_⟩
    have hsum_eq : ∀ ω, ∑ η ∈ U, d η * condLR P θ₀ (⨆ n, ℱ n) η ω =
        ∑ θ ∈ s, c θ * ∑ η ∈ s' θ, c' θ η * condLR P θ₀ (⨆ n, ℱ n) η ω := fun ω ↦ by
      simp_rw [d, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun θ hθ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr (by
        ext η
        simp only [U, Finset.mem_filter, Finset.mem_biUnion]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨θ, hθ, h⟩, h⟩⟩) fun η _ ↦ ?_
      ring
    have hterm_le : ∀ θ ∈ s, eLpNorm (fun ω ↦ c θ * (condLR P θ₀ (ℱ k) θ ω -
        ∑ η ∈ s' θ, c' θ η * condLR P θ₀ (⨆ n, ℱ n) η ω)) 1 (P θ₀) ≤
        ENNReal.ofReal (ε / (4 * ((s.card : ℝ) + 1))) := fun θ _ ↦ by
      have hsmul : eLpNorm (fun ω ↦ c θ * (condLR P θ₀ (ℱ k) θ ω -
          ∑ η ∈ s' θ, c' θ η * condLR P θ₀ (⨆ n, ℱ n) η ω)) 1 (P θ₀) =
          ‖c θ‖ₑ * eLpNorm (fun ω ↦ condLR P θ₀ (ℱ k) θ ω -
          ∑ η ∈ s' θ, c' θ η * condLR P θ₀ (⨆ n, ℱ n) η ω) 1 (P θ₀) := by
        change eLpNorm (c θ • fun ω ↦ condLR P θ₀ (ℱ k) θ ω -
            ∑ η ∈ s' θ, c' θ η * condLR P θ₀ (⨆ n, ℱ n) η ω) 1 (P θ₀) = _
        exact eLpNorm_const_smul (c θ)
          (fun ω ↦ condLR P θ₀ (ℱ k) θ ω -
            ∑ η ∈ s' θ, c' θ η * condLR P θ₀ (⨆ n, ℱ n) η ω) 1 (P θ₀)
      rw [hsmul]
      have hle1 : ‖c θ‖ₑ ≤ ENNReal.ofReal (|c θ| + 1) := by
        rw [← ofReal_norm, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      have hle2 : eLpNorm (fun ω ↦ condLR P θ₀ (ℱ k) θ ω -
          ∑ η ∈ s' θ, c' θ η * condLR P θ₀ (⨆ n, ℱ n) η ω) 1 (P θ₀) ≤
          ENNReal.ofReal (δ θ) := (hclosure_lt θ).le
      refine (mul_le_mul' hle1 hle2).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [δ]
      field_simp
    have htail_lt : eLpNorm (fun ω ↦ ∑ θ ∈ s, c θ * condLR P θ₀ (ℱ k) θ ω -
        ∑ η ∈ U, d η * condLR P θ₀ (⨆ n, ℱ n) η ω) 1 (P θ₀) < ENNReal.ofReal (ε / 4) := by
      have hdiff_eq : (fun ω ↦ ∑ θ ∈ s, c θ * condLR P θ₀ (ℱ k) θ ω -
          ∑ η ∈ U, d η * condLR P θ₀ (⨆ n, ℱ n) η ω) =
          ∑ θ ∈ s, fun ω ↦ c θ * (condLR P θ₀ (ℱ k) θ ω -
            ∑ η ∈ s' θ, c' θ η * condLR P θ₀ (⨆ n, ℱ n) η ω) := by
        ext ω
        rw [hsum_eq, ← Finset.sum_sub_distrib, Finset.sum_apply]
        refine Finset.sum_congr rfl fun θ _ ↦ ?_
        ring
      rw [hdiff_eq]
      refine (eLpNorm_sum_le le_rfl).trans_lt ?_
      refine (Finset.sum_le_sum hterm_le).trans_lt ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr ?_
      have hpos : (0 : ℝ) < (s.card : ℝ) + 1 := by positivity
      calc
        (s.card : ℝ) * (ε / (4 * ((s.card : ℝ) + 1)))
          < ((s.card : ℝ) + 1) * (ε / (4 * ((s.card : ℝ) + 1))) := by
            gcongr; linarith
        _ = ε / 4 := by field_simp
    -- Step 4: Combine the three `L¹` bounds via the triangle inequality.
    let f₁ : Ω → ℝ := fun ω ↦ g ω - (P θ₀)[g | ℱ k] ω
    let f₂ : Ω → ℝ := fun ω ↦ (P θ₀)[g | ℱ k] ω - ∑ θ ∈ s, c θ * condLR P θ₀ (ℱ k) θ ω
    let f₃ : Ω → ℝ := fun ω ↦ ∑ θ ∈ s, c θ * condLR P θ₀ (ℱ k) θ ω -
      ∑ η ∈ U, d η * condLR P θ₀ (⨆ n, ℱ n) η ω
    have hsplit : (fun ω ↦ g ω - ∑ η ∈ U, d η * condLR P θ₀ (⨆ n, ℱ n) η ω) =
        (f₁ + f₂) + f₃ := by
      ext ω; simp [f₁, f₂, f₃]
    have htri1 := eLpNorm_add_le (f := f₁ + f₂) (g := f₃) (μ := P θ₀) le_rfl
    have htri2 := eLpNorm_add_le (f := f₁) (g := f₂) (μ := P θ₀) le_rfl
    have hsum_eps : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) =
        ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith),
        ← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1; ring
    rw [hsplit]
    refine htri1.trans_lt ?_
    calc
      eLpNorm (f₁ + f₂) 1 (P θ₀) + eLpNorm f₃ 1 (P θ₀)
        ≤ (eLpNorm f₁ 1 (P θ₀) + eLpNorm f₂ 1 (P θ₀)) + eLpNorm f₃ 1 (P θ₀) :=
          add_le_add htri2 le_rfl
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) := by
          exact ENNReal.add_lt_add (ENNReal.add_lt_add hk_approx hs_approx) htail_lt
      _ = ENNReal.ofReal ε := hsum_eps

end FarrellL1Denseness

end ProbabilityTheory
