/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import PaperLib.MeasureTheory.Constructions.MeasurableSelection

import PaperLib.MeasureTheory.Constructions.MeasureDisintegration
import TauCeti.Probability.Kernel.Disintegration.SigmaFinite

/-!
# Constrained Markov Kernel Disintegration for Closed Correspondences

This module establishes Valadier's constrained disintegration theorem (Valadier, 1973, Theorem 1)
for finite measures supported on the graph of a measurable correspondence into a Polish Borel
space: if $(\Omega, \mathcal{F})$ is a measurable space, $S$ is a Polish space equipped with its
Borel $\sigma$-algebra, $\Phi : \Omega \to \mathcal{P}(S)$ is an Effros-measurable correspondence
with nonempty closed values, and $\mu$ is a finite measure on $\Omega \times S$ satisfying
$\mu\bigl((\mathrm{graph}(\Phi))^c\bigr) = 0$, then there exists a Markov kernel
$\kappa : \Omega \rightsquigarrow S$ such that $\mu_1 \otimes \kappa = \mu$ (where $\mu_1$ is the
first marginal of $\mu$) and $\kappa(\omega, \Phi(\omega)) = 1$ for every $\omega \in \Omega$.

The proof combines regular conditional probability disintegration with Castaing representations
and Kuratowski–Ryll-Nardzewski measurable selection: any regular conditional Markov kernel
$\kappa_0$ of $\mu$ satisfies $\kappa_0(\omega, \Phi(\omega)) = 1$ for $\mu_1$-almost every
$\omega$, and modifying $\kappa_0$ on the $\mu_1$-null measurable exceptional set via a globally
measurable selector $\sigma_0(\omega) \in \Phi(\omega)$ produces a Markov kernel supported on
$\Phi(\omega)$ everywhere on $\Omega$ while preserving the composition-product law. All results
are proved under standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.constrainedDisintegrationKernel`: extracted constrained Markov
  kernel disintegrating a finite measure $\mu$ on $\Omega \times S$ along its first marginal
  $\mu_1$ while concentrating full mass on $\Phi(\omega)$ for every $\omega \in \Omega$.

## Main results

* `PaperLib.ProbabilityTheory.measurableSet_graph_of_isEffrosMeasurable`: Borel–product
  measurability of `SetValuedMap.graph Φ` for any Effros-measurable correspondence
  `Φ : Ω → Set S` with nonempty closed values in a Polish Borel space `S`.
* `PaperLib.ProbabilityTheory.exists_isMarkovKernel_compProd_eq_and_forall_mem`: Valadier's
  constrained disintegration theorem guaranteeing a Markov kernel `κ` with `μ.fst ⊗ₘ κ = μ` and
  `∀ ω, κ ω (Φ ω) = 1`.
* `PaperLib.ProbabilityTheory.compProd_fst_constrainedDisintegrationKernel`,
  `PaperLib.ProbabilityTheory.constrainedDisintegrationKernel_apply_mem_eq_one`,
  `PaperLib.ProbabilityTheory.constrainedDisintegrationKernel_apply_compl_eq_zero`,
  `PaperLib.ProbabilityTheory.constrainedDisintegrationKernel_ae_eq`: composition-product identity,
  fiber concentration, and $\mu_1$-almost-everywhere uniqueness API for
  `PaperLib.ProbabilityTheory.constrainedDisintegrationKernel`.
* `PaperLib.ProbabilityTheory.exists_isMarkovKernel_compProd_eq_and_forall_mem_finiteMeasure`:
  specialized formulation for `MeasureTheory.FiniteMeasure (Ω × S)`.
* `PaperLib.ProbabilityTheory.not_exists_isMarkovKernel_forall_mem_of_exists_empty`: necessity of
  nonempty fibers for constrained Markov kernel disintegration.

## References

* M. Valadier, *Désintégration d'une mesure sur un produit*, C. R. Acad. Sci. Paris Sér. A–B
  **276** (1973), 33–35.
* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics **156**,
  Springer, New York, 1995, doi:10.1007/978-1-4612-4190-4.
* V. I. Bogachev, *Measure Theory*, Vol. II, Springer, Berlin, 2007,
  doi:10.1007/978-3-540-34514-5.
* J. T. Chang and D. Pollard, *Conditioning as disintegration*, Statist. Neerlandica **51**
  (1997), no. 3, 287–317, doi:10.1111/1467-9574.00056.

## Tags

disintegration, Markov kernel, Effros measurability, Castaing representation, Polish space
-/

public section

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

open MeasureTheory Set
open scoped ENNReal

section ConstrainedDisintegration

variable {Ω S : Type*} [MeasurableSpace Ω] [TopologicalSpace S] [PolishSpace S]
  [MeasurableSpace S] [BorelSpace S]

/-- Let $(\Omega, \mathcal{F})$ be a measurable space and let $S$ be a Polish space equipped with
its Borel $\sigma$-algebra. If $\Phi : \Omega \to \mathcal{P}(S)$ is Effros-measurable with
nonempty closed values, then its graph $\mathrm{graph}(\Phi) = \{(\omega, s) \in \Omega \times S
\mid s \in \Phi(\omega)\}$ is measurable in the product $\sigma$-algebra. -/
theorem measurableSet_graph_of_isEffrosMeasurable {Φ : Ω → Set S}
    (h_ne : ∀ ω, (Φ ω).Nonempty) (h_closed : ∀ ω, IsClosed (Φ ω))
    (h_meas : IsEffrosMeasurable Φ) :
    MeasurableSet (SetValuedMap.graph Φ) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable S
  let σ : ℕ → Ω → S := castaingSeq h_ne h_closed h_meas
  have h_graph_eq : SetValuedMap.graph Φ =
      ⋂ n : ℕ, ⋃ k : ℕ, {p : Ω × S | dist p.2 (σ k p.1) < 1 / ((n : ℝ) + 1)} := by
    ext ⟨ω, s⟩
    simp only [SetValuedMap.mem_graph_iff, mem_iInter, mem_iUnion, mem_ofPred_eq]
    rw [← closure_range_castaingSeq_eq h_ne h_closed h_meas ω, Metric.mem_closure_range_iff]
    refine ⟨fun h n ↦ h (1 / ((n : ℝ) + 1)) (by positivity), fun h ε hε ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    obtain ⟨k, hk⟩ := h n
    refine ⟨k, lt_trans hk ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hn_pos]
    have h1 : 1 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
    nlinarith
  rw [h_graph_eq]
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun k ↦ ?_
  have h_dist : Measurable fun p : Ω × S ↦ dist p.2 (σ k p.1) :=
    continuous_dist.measurable.comp
      (measurable_snd.prodMk ((measurable_castaingSeq h_ne h_closed h_meas k).comp measurable_fst))
  exact measurableSet_lt h_dist measurable_const

/-- **Valadier's Constrained Disintegration Theorem.** Let $(\Omega, \mathcal{F})$ be a measurable
space, let $S$ be a Polish space with its Borel $\sigma$-algebra, and let
$\Phi : \Omega \to \mathcal{P}(S)$ be an Effros-measurable correspondence with nonempty closed
values. For every finite measure $\mu$ on $\Omega \times S$ such that
$\mu\bigl((\mathrm{graph}(\Phi))^c\bigr) = 0$, there exists a Markov kernel
$\kappa : \Omega \rightsquigarrow S$ satisfying $\mu_1 \otimes \kappa = \mu$ and
$\kappa(\omega, \Phi(\omega)) = 1$ for every $\omega \in \Omega$. -/
theorem exists_isMarkovKernel_compProd_eq_and_forall_mem {Φ : Ω → Set S}
    (h_ne : ∀ ω, (Φ ω).Nonempty) (h_closed : ∀ ω, IsClosed (Φ ω))
    (h_meas : IsEffrosMeasurable Φ) (μ : Measure (Ω × S)) [IsFiniteMeasure μ]
    (hμ : μ (SetValuedMap.graph Φ)ᶜ = 0) :
    ∃ κ : Kernel Ω S, IsMarkovKernel κ ∧ μ.fst ⊗ₘ κ = μ ∧ ∀ ω : Ω, κ ω (Φ ω) = 1 := by
  rcases isEmpty_or_nonempty Ω with _ | ⟨⟨ω₀⟩⟩
  · refine ⟨0, ⟨fun ω ↦ isEmptyElim ω⟩, ?_, fun ω ↦ isEmptyElim ω⟩
    ext s _
    have hs : s = ∅ := Set.eq_empty_of_isEmpty s
    simp [hs]
  · -- Step 1: Obtain an unconstrained regular conditional Markov kernel `κ₀` for `μ`.
    have : Nonempty S := (h_ne ω₀).nonempty
    obtain ⟨κ₀, hκ₀_markov, hκ₀_comp⟩ := Measure.exists_isMarkovKernel_compProd_eq μ
    have h_graph : MeasurableSet (SetValuedMap.graph Φ) :=
      measurableSet_graph_of_isEffrosMeasurable h_ne h_closed h_meas
    -- Step 2: Show the exceptional set `N = {ω | κ₀ ω (Φ ω)ᶜ ≠ 0}` is measurable and `μ.fst`-null.
    have h_preimage : ∀ ω : Ω, Prod.mk ω ⁻¹' (SetValuedMap.graph Φ)ᶜ = (Φ ω)ᶜ := by
      intro ω
      ext s
      simp
    have h_lintegral_zero : ∫⁻ ω, κ₀ ω (Φ ω)ᶜ ∂μ.fst = 0 := by
      have h_comp := Measure.compProd_apply (μ := μ.fst) (κ := κ₀) h_graph.compl
      simp_rw [h_preimage] at h_comp
      rw [← h_comp, hκ₀_comp, hμ]
    have h_meas_compl : Measurable fun ω : Ω ↦ κ₀ ω (Φ ω)ᶜ := by
      have h_ind : Measurable ((SetValuedMap.graph Φ)ᶜ.indicator (1 : Ω × S → ℝ≥0∞)) :=
        measurable_const.indicator h_graph.compl
      have h_eq : (fun ω : Ω ↦ κ₀ ω (Φ ω)ᶜ) =
          fun ω : Ω ↦ ∫⁻ s, (SetValuedMap.graph Φ)ᶜ.indicator 1 (ω, s) ∂(κ₀ ω) := by
        ext ω
        have h_ind_eq :
            (fun s : S ↦ (SetValuedMap.graph Φ)ᶜ.indicator (1 : Ω × S → ℝ≥0∞) (ω, s)) =
              (Φ ω)ᶜ.indicator (1 : S → ℝ≥0∞) := by
          ext s
          rfl
        simp [h_ind_eq, lintegral_indicator (h_closed ω).measurableSet.compl]
      rw [h_eq]
      exact h_ind.lintegral_kernel_prod_right'
    have h_ae_compl : (fun ω : Ω ↦ κ₀ ω (Φ ω)ᶜ) =ᵐ[μ.fst] 0 :=
      (lintegral_eq_zero_iff h_meas_compl).mp h_lintegral_zero
    let N : Set Ω := {ω : Ω | κ₀ ω (Φ ω)ᶜ ≠ 0}
    have hN_meas : MeasurableSet N := h_meas_compl (measurableSet_singleton 0).compl
    have hN_null : μ.fst N = 0 := ae_iff.mp h_ae_compl
    -- Step 3: Patch `κ₀` on `N` with a Kuratowski–Ryll-Nardzewski measurable selector `s₀`.
    let s₀ : Ω → S := measurableSelection h_ne h_closed h_meas
    have hs₀_meas : Measurable s₀ := measurable_measurableSelection h_ne h_closed h_meas
    have hs₀_mem : ∀ ω : Ω, s₀ ω ∈ Φ ω := measurableSelection_mem h_ne h_closed h_meas
    let κ : Kernel Ω S := Kernel.piecewise hN_meas (Kernel.deterministic s₀ hs₀_meas) κ₀
    refine ⟨κ, inferInstance, ?_, fun ω ↦ ?_⟩
    · have h_ae_eq : κ =ᵐ[μ.fst] κ₀ := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN_null] with ω hω
        simp [κ, Kernel.piecewise_apply, hω]
      rw [Measure.compProd_congr h_ae_eq, hκ₀_comp]
    · simp only [κ, Kernel.piecewise_apply']
      split_ifs with hω
      · rw [Kernel.deterministic_apply', indicator_of_mem (hs₀_mem ω)]
        exact (h_closed ω).measurableSet
      · have h_compl_zero : κ₀ ω (Φ ω)ᶜ = 0 := not_not.mp hω
        exact (prob_compl_eq_zero_iff (h_closed ω).measurableSet).mp h_compl_zero

/-- Extracted constrained Markov kernel $\kappa : \Omega \rightsquigarrow S$ disintegrating a
finite measure $\mu$ on $\Omega \times S$ along its first marginal $\mu_1$ while satisfying
$\kappa(\omega, \Phi(\omega)) = 1$ for every $\omega \in \Omega$. -/
noncomputable def constrainedDisintegrationKernel {Φ : Ω → Set S}
    (h_ne : ∀ ω, (Φ ω).Nonempty) (h_closed : ∀ ω, IsClosed (Φ ω))
    (h_meas : IsEffrosMeasurable Φ) (μ : Measure (Ω × S)) [IsFiniteMeasure μ]
    (hμ : μ (SetValuedMap.graph Φ)ᶜ = 0) : Kernel Ω S :=
  (exists_isMarkovKernel_compProd_eq_and_forall_mem h_ne h_closed h_meas μ hμ).choose

/-- `PaperLib.ProbabilityTheory.constrainedDisintegrationKernel` is a Markov kernel. -/
instance instIsMarkovKernel_constrainedDisintegrationKernel {Φ : Ω → Set S}
    (h_ne : ∀ ω, (Φ ω).Nonempty) (h_closed : ∀ ω, IsClosed (Φ ω))
    (h_meas : IsEffrosMeasurable Φ) (μ : Measure (Ω × S)) [IsFiniteMeasure μ]
    (hμ : μ (SetValuedMap.graph Φ)ᶜ = 0) :
    IsMarkovKernel (constrainedDisintegrationKernel h_ne h_closed h_meas μ hμ) :=
  (exists_isMarkovKernel_compProd_eq_and_forall_mem h_ne h_closed h_meas μ hμ).choose_spec.1

/-- Composition-product disintegration identity $\mu_1 \otimes \kappa = \mu$ for
`PaperLib.ProbabilityTheory.constrainedDisintegrationKernel`. -/
@[simp]
theorem compProd_fst_constrainedDisintegrationKernel {Φ : Ω → Set S}
    (h_ne : ∀ ω, (Φ ω).Nonempty) (h_closed : ∀ ω, IsClosed (Φ ω))
    (h_meas : IsEffrosMeasurable Φ) (μ : Measure (Ω × S)) [IsFiniteMeasure μ]
    (hμ : μ (SetValuedMap.graph Φ)ᶜ = 0) :
    μ.fst ⊗ₘ constrainedDisintegrationKernel h_ne h_closed h_meas μ hμ = μ :=
  (exists_isMarkovKernel_compProd_eq_and_forall_mem h_ne h_closed h_meas μ hμ).choose_spec.2.1

/-- Everywhere fiber concentration $\kappa(\omega, \Phi(\omega)) = 1$ for
`PaperLib.ProbabilityTheory.constrainedDisintegrationKernel`. -/
@[simp, grind =]
theorem constrainedDisintegrationKernel_apply_mem_eq_one {Φ : Ω → Set S}
    (h_ne : ∀ ω, (Φ ω).Nonempty) (h_closed : ∀ ω, IsClosed (Φ ω))
    (h_meas : IsEffrosMeasurable Φ) (μ : Measure (Ω × S)) [IsFiniteMeasure μ]
    (hμ : μ (SetValuedMap.graph Φ)ᶜ = 0) (ω : Ω) :
    constrainedDisintegrationKernel h_ne h_closed h_meas μ hμ ω (Φ ω) = 1 :=
  (exists_isMarkovKernel_compProd_eq_and_forall_mem h_ne h_closed h_meas μ hμ).choose_spec.2.2 ω

/-- Everywhere nullity of the fiber complement $\kappa(\omega, \Phi(\omega)^c) = 0$ for
`PaperLib.ProbabilityTheory.constrainedDisintegrationKernel`. -/
@[simp]
theorem constrainedDisintegrationKernel_apply_compl_eq_zero {Φ : Ω → Set S}
    (h_ne : ∀ ω, (Φ ω).Nonempty) (h_closed : ∀ ω, IsClosed (Φ ω))
    (h_meas : IsEffrosMeasurable Φ) (μ : Measure (Ω × S)) [IsFiniteMeasure μ]
    (hμ : μ (SetValuedMap.graph Φ)ᶜ = 0) (ω : Ω) :
    constrainedDisintegrationKernel h_ne h_closed h_meas μ hμ ω (Φ ω)ᶜ = 0 :=
  (prob_compl_eq_zero_iff (h_closed ω).measurableSet).mpr
    (constrainedDisintegrationKernel_apply_mem_eq_one h_ne h_closed h_meas μ hμ ω)

/-- Almost-everywhere uniqueness of constrained disintegration kernels: any finite kernel
$\kappa : \Omega \rightsquigarrow S$ satisfying $\mu_1 \otimes \kappa = \mu$ agrees
$\mu_1$-almost everywhere with `PaperLib.ProbabilityTheory.constrainedDisintegrationKernel`. -/
theorem constrainedDisintegrationKernel_ae_eq {Φ : Ω → Set S}
    (h_ne : ∀ ω, (Φ ω).Nonempty) (h_closed : ∀ ω, IsClosed (Φ ω))
    (h_meas : IsEffrosMeasurable Φ) (μ : Measure (Ω × S)) [IsFiniteMeasure μ]
    (hμ : μ (SetValuedMap.graph Φ)ᶜ = 0) (κ : Kernel Ω S) [IsFiniteKernel κ]
    (hκ : μ.fst ⊗ₘ κ = μ) :
    κ =ᵐ[μ.fst] constrainedDisintegrationKernel h_ne h_closed h_meas μ hμ := by
  rcases isEmpty_or_nonempty Ω with _ | ⟨⟨ω₀⟩⟩
  · exact Filter.Eventually.of_forall fun ω ↦ isEmptyElim ω
  · have : Nonempty S := (h_ne ω₀).nonempty
    have h1 := Measure.eq_sigmaFiniteCondKernel_of_measure_eq_compProd μ κ hκ
    have h2 := Measure.eq_sigmaFiniteCondKernel_of_measure_eq_compProd μ
      (constrainedDisintegrationKernel h_ne h_closed h_meas μ hμ)
      (compProd_fst_constrainedDisintegrationKernel h_ne h_closed h_meas μ hμ)
    exact h1.trans h2.symm

/-- Bundled `MeasureTheory.FiniteMeasure` corollary of Valadier's constrained disintegration
theorem: for any finite measure $\mu$ on $\Omega \times S$ assigning zero mass to
$(\mathrm{graph}(\Phi))^c$, there exists a Markov kernel $\kappa : \Omega \rightsquigarrow S$
with $\mu_1 \otimes \kappa = \mu$ and $\kappa(\omega, \Phi(\omega)) = 1$ for all
$\omega \in \Omega$. -/
theorem exists_isMarkovKernel_compProd_eq_and_forall_mem_finiteMeasure {Φ : Ω → Set S}
    (h_ne : ∀ ω, (Φ ω).Nonempty) (h_closed : ∀ ω, IsClosed (Φ ω))
    (h_meas : IsEffrosMeasurable Φ) (μ : FiniteMeasure (Ω × S))
    (hμ : μ (SetValuedMap.graph Φ)ᶜ = 0) :
    ∃ κ : Kernel Ω S, IsMarkovKernel κ ∧
      (μ : Measure (Ω × S)).fst ⊗ₘ κ = μ ∧ ∀ ω : Ω, κ ω (Φ ω) = 1 :=
  exists_isMarkovKernel_compProd_eq_and_forall_mem h_ne h_closed h_meas (μ : Measure (Ω × S))
    ((FiniteMeasure.null_iff_toMeasure_null μ (SetValuedMap.graph Φ)ᶜ).mp hμ)

end ConstrainedDisintegration

section Witnesses

private def unitIntervalBandCorrespondence (x : ℝ) : Set ℝ :=
  Set.Icc (x - 1) (x + 1)

private lemma unitIntervalBandCorrespondence_nonempty (x : ℝ) :
    (unitIntervalBandCorrespondence x).Nonempty :=
  ⟨x, by dsimp [unitIntervalBandCorrespondence]; rw [Set.mem_Icc]; constructor <;> linarith⟩

private lemma isClosed_unitIntervalBandCorrespondence (x : ℝ) :
    IsClosed (unitIntervalBandCorrespondence x) :=
  isClosed_Icc

private lemma isEffrosMeasurable_unitIntervalBandCorrespondence :
    IsEffrosMeasurable unitIntervalBandCorrespondence := by
  rw [isEffrosMeasurable_iff_exists_castaing_seq
    unitIntervalBandCorrespondence_nonempty isClosed_unitIntervalBandCorrespondence]
  have : CompactSpace (Set.Icc (-1 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have : Nonempty (Set.Icc (-1 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (Set.Icc (-1 : ℝ) 1)
  refine ⟨fun k x ↦ x + (d k).1, fun k ↦ (continuous_id.add continuous_const).measurable,
    fun k x ↦ ?_, fun x ↦ ?_⟩
  · dsimp [unitIntervalBandCorrespondence]
    rw [Set.mem_Icc]
    have hk := (d k).2
    rw [Set.mem_Icc] at hk
    constructor <;> linarith
  · have h_range : Set.range (fun k : ℕ ↦ x + (d k).1) =
        (Homeomorph.addLeft x) '' (Subtype.val '' Set.range d) := by
      ext z
      simp only [Homeomorph.coe_addLeft, Set.mem_range, Set.mem_image, exists_exists_eq_and]
    have h_dense_val : closure (Subtype.val '' Set.range d) = Set.Icc (-1 : ℝ) 1 := by
      have h_emb : Topology.IsInducing (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) :=
        Topology.IsInducing.subtypeVal
      have h_cl := hd.closure_eq
      rw [h_emb.closure_eq_preimage_closure_image] at h_cl
      have h_sub : Subtype.val '' Set.range d ⊆ Set.Icc (-1 : ℝ) 1 := Subtype.coe_image_subset _ _
      refine Subset.antisymm (isClosed_Icc.closure_subset_iff.mpr h_sub) fun y hy ↦ ?_
      have h_mem : (⟨y, hy⟩ : Set.Icc (-1 : ℝ) 1) ∈
          (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) ⁻¹' closure (Subtype.val '' Set.range d) := by
        rw [h_cl]
        exact trivial
      exact h_mem
    dsimp [unitIntervalBandCorrespondence]
    rw [h_range, ← (Homeomorph.addLeft x).image_closure, h_dense_val]
    ext z
    simp only [Homeomorph.coe_addLeft, Set.mem_Icc, Set.mem_image]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨z - x, ⟨by linarith [h1], by linarith [h2]⟩, add_sub_cancel x z⟩,
      ?_⟩
    rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
    constructor <;> linarith

private lemma unitSquareLebesgue_graph_unitIntervalBandCorrespondence_compl_eq_zero :
    unitSquareLebesgue (SetValuedMap.graph unitIntervalBandCorrespondence)ᶜ = 0 := by
  have h_sub : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ⊆
      SetValuedMap.graph unitIntervalBandCorrespondence := by
    rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    rw [SetValuedMap.mem_graph_iff]
    dsimp [unitIntervalBandCorrespondence]
    rw [Set.mem_Icc]
    constructor <;> linarith
  refine measure_mono_null (Set.compl_subset_compl.mpr h_sub) ?_
  rw [unitSquareLebesgue_def, Set.compl_prod_eq_union]
  refine measure_union_null ?_ ?_
  · rw [Measure.prod_prod, unitIntervalLebesgue_def,
      Measure.restrict_apply' measurableSet_Icc]
    simp
  · rw [Measure.prod_prod, unitIntervalLebesgue_def,
      Measure.restrict_apply' measurableSet_Icc]
    simp

/-- Non-vacuity witness: on $\mathbb{R} \times \mathbb{R}$, the unit-square Lebesgue measure
$\lambda|_{[0,1]} \otimes \lambda|_{[0,1]}$ and the closed-interval correspondence
$x \mapsto [x - 1, x + 1]$ admit a Markov disintegration kernel. -/
example :
    ∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧
      unitSquareLebesgue.fst ⊗ₘ κ = unitSquareLebesgue ∧
      ∀ x : ℝ, κ x (Set.Icc (x - 1) (x + 1)) = 1 :=
  exists_isMarkovKernel_compProd_eq_and_forall_mem
    unitIntervalBandCorrespondence_nonempty
    isClosed_unitIntervalBandCorrespondence
    isEffrosMeasurable_unitIntervalBandCorrespondence
    unitSquareLebesgue
    unitSquareLebesgue_graph_unitIntervalBandCorrespondence_compl_eq_zero

/-- Sharpness (necessity of nonempty fibers): if $\Phi(\omega_0) = \emptyset$ for some
$\omega_0 \in \Omega$, then no Markov kernel $\kappa : \Omega \rightsquigarrow S$ can satisfy
$\kappa(\omega, \Phi(\omega)) = 1$ for every $\omega \in \Omega$. -/
theorem not_exists_isMarkovKernel_forall_mem_of_exists_empty {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] {Φ : Ω → Set S}
    (h_empty : ∃ ω₀ : Ω, Φ ω₀ = ∅) :
    ¬ ∃ κ : Kernel Ω S, IsMarkovKernel κ ∧ ∀ ω : Ω, κ ω (Φ ω) = 1 := by
  rintro ⟨κ, _, hκ⟩
  obtain ⟨ω₀, hω₀⟩ := h_empty
  have h1 := hκ ω₀
  rw [hω₀, measure_empty] at h1
  exact zero_ne_one h1

/-- Concrete sharpness witness on $\mathbb{R}$: for the empty-valued correspondence
$\Phi(x) = \emptyset$, no Markov kernel $\kappa : \mathbb{R} \rightsquigarrow \mathbb{R}$
satisfies $\kappa(x, \emptyset) = 1$ for all $x \in \mathbb{R}$. -/
example :
    ¬ ∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧ ∀ x : ℝ, κ x (∅ : Set ℝ) = 1 :=
  not_exists_isMarkovKernel_forall_mem_of_exists_empty ⟨0, rfl⟩

end Witnesses

end PaperLib.ProbabilityTheory
