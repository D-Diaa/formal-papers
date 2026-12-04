/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Convex.Subdifferential
public import TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Basic

import PaperLib.Analysis.Convex.NondifferentiableHausdorff
import PaperLib.MeasureTheory.OptimalTransport.McCannMonotone
import Mathlib.Analysis.Calculus.Deriv.Abs
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.OptimalTransport.CTransform.Quadratic

/-!
# McCann's Monotone Transport Uniqueness and Existence Without Moments

This module establishes McCann's (1995) uniqueness theorem for monotone (convex-gradient) optimal
transport maps on finite-dimensional real inner product spaces without finite-moment assumptions,
together with graph-plan uniqueness, existence, and uniqueness under codimension-one Hausdorff
nullity (`dimH ≤ d - 1`) and under absolute continuity with respect to additive Haar measure:

1. **Gluing uniqueness without moment assumptions**
   (`PaperLib.MeasureTheory.gradient_ae_eq_gradient_of_map_eq`,
   `PaperLib.MeasureTheory.gradient_ae_eq_gradient_of_hasLaw`): If `u, v : E → EReal` have convex
   real epigraphs, never take `⊥`, are `μ`-almost everywhere finite on a neighborhood with
   differentiable real representatives, and satisfy
   `μ.map (∇ (toReal ∘ u)) = μ.map (∇ (toReal ∘ v))` for a finite Borel measure `μ`, then
   `∇ (toReal ∘ u) =ᵐ[μ] ∇ (toReal ∘ v)`. The proof glues the inverse graph plans
   `(∇ (toReal ∘ u), id)_# μ` and `(∇ (toReal ∘ v), id)_# μ` over their shared first marginal,
   converts the subdifferential inequalities into
   `Real.arctan (u₀ x - v₀ x) ≤ Real.arctan (u₀ x' - v₀ x')` almost surely under the glued
   measure, and deduces almost sure equality from identical bounded integrals.
2. **Corollaries under Hausdorff nullity and Haar absolute continuity**: Combining gluing
   uniqueness with `MeasureTheory.ae_eventually_ne_top_and_differentiableAt_toReal_of_dimH_le` and
   `TauCeti.ae_eventually_ne_top_and_differentiableAt_toReal` yields uniqueness assuming only
   `∀ᵐ x ∂μ, u x ≠ ⊤` and `∀ᵐ x ∂μ, v x ≠ ⊤` whenever `μ` vanishes on Borel sets of Hausdorff
   dimension at most `finrank ℝ E - 1` or `μ ≪ ρ`.
3. **Graph-plan identification and existence/uniqueness for `dimH ≤ d - 1`**
   (`PaperLib.MeasureTheory.eq_graphPlan_gradient_of_ae_mem_subdifferential_of_dimH_le`,
   `PaperLib.MeasureTheory.exists_convex_lsc_gradient_hasLaw_of_dimH_le`,
   `PaperLib.MeasureTheory.existsUnique_convex_lsc_gradient_hasLaw_of_dimH_le`,
   `PaperLib.MeasureTheory.existsUnique_convex_lsc_gradient_hasLaw_of_ac`): Using convex frontier
   nullity and radial truncation limits, any probability measure `μ` vanishing on Borel sets of
   Hausdorff dimension at most `d - 1` admits an essentially unique convex-gradient transport map
   pushing `μ` forward to any target probability measure `ν`, without any moment hypotheses or
   Lebesgue density assumption.
4. **Non-vacuity and sharpness witnesses**: Application to `ProbabilityTheory.paretoMeasure 1 1`
   on `ℝ` (infinite second moment), and a `1`-dimensional line measure in
   `EuclideanSpace ℝ (Fin 2)` showing failure of `μ`-almost everywhere differentiability when
   `dimH ≤ d - 1` nullity fails.

All results are proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.MeasureTheory.measurable_indicator_of_continuousOn_isOpen`,
  `PaperLib.MeasureTheory.measurable_interior_indicator_toReal`: Borel measurability of
  open-set indicators of continuous functions and interior-restricted real representatives of
  extended-real convex functions.
* `PaperLib.MeasureTheory.gradient_ae_eq_gradient_of_map_eq`: gluing uniqueness of convex-gradient
  transport maps without moment assumptions (`map` equality form).
* `PaperLib.MeasureTheory.gradient_ae_eq_gradient_of_hasLaw`: gluing uniqueness in `HasLaw` form.
* `PaperLib.MeasureTheory.gradient_ae_eq_gradient_of_map_eq_of_dimH_le`,
  `PaperLib.MeasureTheory.gradient_ae_eq_gradient_of_hasLaw_of_dimH_le`: uniqueness under
  codimension-one Hausdorff nullity (`dimH ≤ finrank ℝ E - 1`).
* `PaperLib.MeasureTheory.gradient_ae_eq_gradient_of_map_eq_of_ac`,
  `PaperLib.MeasureTheory.gradient_ae_eq_gradient_of_hasLaw_of_ac`: uniqueness under Haar
  absolute continuity without moment assumptions.
* `PaperLib.MeasureTheory.eq_graphPlan_gradient_of_ae_mem_subdifferential_of_dimH_le`: graph-plan
  identification for subdifferential plans under codimension-one Hausdorff nullity.
* `PaperLib.MeasureTheory.exists_convex_lsc_gradient_hasLaw_of_dimH_le`,
  `PaperLib.MeasureTheory.existsUnique_convex_lsc_gradient_hasLaw_of_dimH_le`: McCann existence and
  uniqueness under codimension-one Hausdorff nullity without moment assumptions.
* `PaperLib.MeasureTheory.existsUnique_convex_lsc_gradient_hasLaw_of_ac`: McCann existence and
  uniqueness under Haar absolute continuity without moment assumptions.
* `PaperLib.MeasureTheory.exists_convex_lsc_gradient_hasLaw_unique_pareto_real`,
  `PaperLib.MeasureTheory.exists_not_ae_differentiableAt_dimH_le_fin2`: non-vacuity on
  `ProbabilityTheory.paretoMeasure 1 1` and codimension-one Hausdorff sharpness on
  `EuclideanSpace ℝ (Fin 2)`.

## References

* R. J. McCann, *Existence and uniqueness of monotone measure-preserving maps*, Duke Math. J. 80
  (1995), 309--323.
* R. T. Rockafellar, *Convex Analysis* (1970), Princeton Mathematical Series 28, Sections 10, 23,
  and 25, ISBN 978-0-691-08069-7.
* C. Villani, *Topics in Optimal Transportation* (2003), Graduate Studies in Mathematics 58, Chapter
  2, Sections 2.1 and 2.3; Lemma 7.6, doi:10.1090/gsm/058, ISBN 978-0-8218-3312-4.
* C. Villani, *Optimal Transport: Old and New* (2009), Grundlehren der mathematischen Wissenschaften
  338, Chapter 10, doi:10.1007/978-3-540-71050-9, ISBN 978-3-540-71050-9.

## Tags

optimal transport, McCann theorem, monotone transport, Hausdorff dimension, convex gradient
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal Topology Gradient RealInnerProductSpace

namespace PaperLib.MeasureTheory

section IndicatorMeasurability

section Topological

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- A real-valued function continuous on an open set `D` yields a Borel measurable indicator
function `D.indicator f` without assuming measurability of `f` outside `D`. -/
theorem measurable_indicator_of_continuousOn_isOpen {D : Set E} {f : E → ℝ}
    (hD : IsOpen D) (hf : ContinuousOn f D) : Measurable (D.indicator f) := by
  refine measurable_of_isOpen fun U hU ↦ ?_
  have h1 : IsOpen (D ∩ f ⁻¹' U) := by
    rw [isOpen_iff_mem_nhds]
    intro x ⟨hxD, hxU⟩
    have hnhds : D ∈ 𝓝 x := hD.mem_nhds hxD
    have hcont : ContinuousAt f x := (hf x hxD).continuousAt hnhds
    exact Filter.inter_mem hnhds (hcont.preimage_mem_nhds (hU.mem_nhds hxU))
  by_cases h0 : (0 : ℝ) ∈ U
  · have hpre : D.indicator f ⁻¹' U = (D ∩ f ⁻¹' U) ∪ Dᶜ := by
      ext x
      by_cases hx : x ∈ D <;> simp [Set.indicator, hx, h0]
    rw [hpre]
    exact h1.measurableSet.union hD.isClosed_compl.measurableSet
  · have hpre : D.indicator f ⁻¹' U = D ∩ f ⁻¹' U := by
      ext x
      by_cases hx : x ∈ D <;> simp [Set.indicator, hx, h0]
    rw [hpre]
    exact h1.measurableSet

end Topological

section FiniteDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

/-- If `u : E → EReal` has convex real epigraph and never takes `⊥` on a finite-dimensional real
normed space `E`, then the indicator of `fun x ↦ (u x).toReal` on the interior of its effective
domain `{x | u x ≠ ⊤}` is measurable. -/
theorem measurable_interior_indicator_toReal {u : E → EReal}
    (hu : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2}) (hubot : ∀ x, u x ≠ ⊥) :
    Measurable ((interior {x | u x ≠ ⊤}).indicator fun x ↦ (u x).toReal) :=
  measurable_indicator_of_continuousOn_isOpen isOpen_interior
    (convexOn_toReal hu hubot).continuousOn_interior

end FiniteDim

end IndicatorMeasurability

section GluingUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma map_snd_proj_eq_of_glue {γ : Measure (E × E × E)} {π : Measure (E × E)}
    {μ : Measure E} {T : E → E} {proj : E × E → E} (hproj : Measurable proj)
    (hγ : γ.map (Prod.map id proj) = π) (hmT : Measurable T)
    (hπ : π = μ.map fun x ↦ (T x, x)) :
    γ.map (fun q ↦ proj q.2) = μ := by
  have hm : Measurable fun x ↦ (T x, x) := hmT.prodMk measurable_id
  have hcomp : (fun q : E × E × E ↦ proj q.2) = Prod.snd ∘ Prod.map id proj := rfl
  rw [hcomp, ← Measure.map_map measurable_snd (by fun_prop), hγ, hπ,
    Measure.map_map measurable_snd hm]
  exact Measure.map_id

private lemma ae_fst_eq_of_glue {γ : Measure (E × E × E)} {π : Measure (E × E)}
    {μ : Measure E} {T : E → E} {proj : E × E → E} (hproj : Measurable proj)
    (hγ : γ.map (Prod.map id proj) = π) (hmT : Measurable T)
    (hπ : π = μ.map fun x ↦ (T x, x)) :
    ∀ᵐ q ∂γ, q.1 = T (proj q.2) := by
  have hm : Measurable fun x ↦ (T x, x) := hmT.prodMk measurable_id
  have hs : MeasurableSet {w : E × E | w.1 = T w.2} :=
    measurableSet_eq_fun measurable_fst (hmT.comp measurable_snd)
  have hπ_ae : ∀ᵐ w ∂π, w.1 = T w.2 := by
    rw [hπ]
    exact (ae_map_iff hm.aemeasurable hs).2 (.of_forall fun _ ↦ rfl)
  have hmp : MeasurePreserving (Prod.map id proj) γ π := ⟨by fun_prop, hγ⟩
  exact hmp.quasiMeasurePreserving.ae hπ_ae

/-- **McCann's uniqueness theorem without moment assumptions.** Let `μ` be a finite Borel measure
on a finite-dimensional real inner product space `E`, and let `u, v : E → EReal` have convex real
epigraphs and never take `⊥`. Assume that at `μ`-almost every `x`, both `u` and `v` are finite in
a neighborhood of `x` and their `.toReal` representatives are differentiable at `x`. If the
gradients `∇ (fun x ↦ (u x).toReal)` and `∇ (fun x ↦ (v x).toReal)` push `μ` forward to the same
measure, then they agree `μ`-almost everywhere. -/
theorem gradient_ae_eq_gradient_of_map_eq {μ : Measure E} [IsFiniteMeasure μ] {u v : E → EReal}
    (hu : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2}) (hubot : ∀ x, u x ≠ ⊥)
    (hudiff : ∀ᵐ x ∂μ, (∀ᶠ x' in 𝓝 x, u x' ≠ ⊤) ∧ DifferentiableAt ℝ (fun x' ↦ (u x').toReal) x)
    (hv : Convex ℝ {p : E × ℝ | v p.1 ≤ p.2}) (hvbot : ∀ x, v x ≠ ⊥)
    (hvdiff : ∀ᵐ x ∂μ, (∀ᶠ x' in 𝓝 x, v x' ≠ ⊤) ∧ DifferentiableAt ℝ (fun x' ↦ (v x').toReal) x)
    (hmap : μ.map (∇ fun x ↦ (u x).toReal) = μ.map (∇ fun x ↦ (v x).toReal)) :
    (∇ fun x ↦ (u x).toReal) =ᵐ[μ] ∇ fun x ↦ (v x).toReal := by
  -- Step 1: Glue the inverse graph plans `(T₁, id)_# μ` and `(T₂, id)_# μ` over `μ.map T₁`.
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : PolishSpace E := inferInstance
  have : StandardBorelSpace E := inferInstance
  let T₁ : E → E := ∇ fun x ↦ (u x).toReal
  let T₂ : E → E := ∇ fun x ↦ (v x).toReal
  have hmT₁ : Measurable T₁ := measurable_gradient _
  have hmT₂ : Measurable T₂ := measurable_gradient _
  let f₁ : E → E × E := fun x ↦ (T₁ x, x)
  let f₂ : E → E × E := fun x ↦ (T₂ x, x)
  have hmf₁ : Measurable f₁ := hmT₁.prodMk measurable_id
  have hmf₂ : Measurable f₂ := hmT₂.prodMk measurable_id
  let π : Measure (E × E) := μ.map f₁
  let ρ : Measure (E × E) := μ.map f₂
  have hπ_fin : IsFiniteMeasure π := inferInstance
  have hρ_fin : IsFiniteMeasure ρ := inferInstance
  have hfst : π.fst = ρ.fst := by
    change (μ.map f₁).map Prod.fst = (μ.map f₂).map Prod.fst
    rw [Measure.map_map measurable_fst hmf₁, Measure.map_map measurable_fst hmf₂]
    exact hmap
  obtain ⟨γ, hγπ, hγρ⟩ := Measure.exists_glue_of_fst_eq (π := π) (ρ := ρ) hfst
  let p₁ : E × E × E → E := fun q ↦ q.2.1
  let p₂ : E × E × E → E := fun q ↦ q.2.2
  have hmp₁ : Measurable p₁ := measurable_fst.comp measurable_snd
  have hmp₂ : Measurable p₂ := measurable_snd.comp measurable_snd
  have hmap_p₁ : γ.map p₁ = μ := map_snd_proj_eq_of_glue measurable_fst hγπ hmT₁ rfl
  have hmap_p₂ : γ.map p₂ = μ := map_snd_proj_eq_of_glue measurable_snd hγρ hmT₂ rfl
  have hmp_p₁ : MeasurePreserving p₁ γ μ := ⟨hmp₁, hmap_p₁⟩
  have hmp_p₂ : MeasurePreserving p₂ γ μ := ⟨hmp₂, hmap_p₂⟩
  have hae_y₁ : ∀ᵐ q ∂γ, q.1 = T₁ q.2.1 := ae_fst_eq_of_glue measurable_fst hγπ hmT₁ rfl
  have hae_y₂ : ∀ᵐ q ∂γ, q.1 = T₂ q.2.2 := ae_fst_eq_of_glue measurable_snd hγρ hmT₂ rfl
  have hae_u₁ := hmp_p₁.quasiMeasurePreserving.ae hudiff
  have hae_u₂ := hmp_p₂.quasiMeasurePreserving.ae hudiff
  have hae_v₁ := hmp_p₁.quasiMeasurePreserving.ae hvdiff
  have hae_v₂ := hmp_p₂.quasiMeasurePreserving.ae hvdiff
  -- Step 2: Convert subgradient inequalities for `u` and `v` into `φ(x) ≤ φ(x')` `γ`-a.e.
  let Du : Set E := interior {x | u x ≠ ⊤}
  let Dv : Set E := interior {x | v x ≠ ⊤}
  let u₀ : E → ℝ := Du.indicator fun x ↦ (u x).toReal
  let v₀ : E → ℝ := Dv.indicator fun x ↦ (v x).toReal
  have hmu₀ : Measurable u₀ := measurable_interior_indicator_toReal hu hubot
  have hmv₀ : Measurable v₀ := measurable_interior_indicator_toReal hv hvbot
  let φ : E → ℝ := fun z ↦ Real.arctan (u₀ z - v₀ z)
  have hmφ : Measurable φ := Real.continuous_arctan.measurable.comp (hmu₀.sub hmv₀)
  have hae_ineq_u : ∀ᵐ q ∂γ, (u q.2.1).toReal + ⟪q.2.2 - q.2.1, q.1⟫ ≤ (u q.2.2).toReal := by
    filter_upwards [hae_y₁, hae_u₁, hae_u₂] with q hy₁ hu₁ hu₂
    have hsub_u : q.1 ∈ subdifferential (innerₗ E) u q.2.1 := by
      rw [hy₁]
      exact gradient_toReal_mem_subdifferential hu hubot hu₁.1.self_of_nhds hu₁.2
    simpa only [innerₗ_apply_apply] using
      toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hsub_u hu₂.1.self_of_nhds
  have hae_sub_v : ∀ᵐ q ∂γ, q.1 ∈ subdifferential (innerₗ E) v q.2.2 := by
    filter_upwards [hae_y₂, hae_v₂] with q hy₂ hv₂
    rw [hy₂]
    exact gradient_toReal_mem_subdifferential hv hvbot hv₂.1.self_of_nhds hv₂.2
  have hae_le : ∀ᵐ q ∂γ, φ q.2.1 ≤ φ q.2.2 := by
    filter_upwards [hae_ineq_u, hae_sub_v, hae_u₁, hae_u₂, hae_v₁, hae_v₂] with
      q hineq_u hsub_v hu₁ hu₂ hv₁ hv₂
    have hx₁_Du : q.2.1 ∈ Du := mem_interior_iff_mem_nhds.2 hu₁.1
    have hx₂_Du : q.2.2 ∈ Du := mem_interior_iff_mem_nhds.2 hu₂.1
    have hx₁_Dv : q.2.1 ∈ Dv := mem_interior_iff_mem_nhds.2 hv₁.1
    have hx₂_Dv : q.2.2 ∈ Dv := mem_interior_iff_mem_nhds.2 hv₂.1
    have hineq_v : (v q.2.2).toReal + ⟪q.2.1 - q.2.2, q.1⟫ ≤ (v q.2.1).toReal := by
      simpa only [innerₗ_apply_apply] using
        toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hsub_v hv₁.1.self_of_nhds
    have hneg : ⟪q.2.1 - q.2.2, q.1⟫ = -⟪q.2.2 - q.2.1, q.1⟫ := by
      rw [← neg_sub q.2.2 q.2.1, inner_neg_left]
    have hdiff_le : u₀ q.2.1 - v₀ q.2.1 ≤ u₀ q.2.2 - v₀ q.2.2 := by
      simp only [u₀, v₀, Set.indicator_of_mem hx₁_Du, Set.indicator_of_mem hx₂_Du,
        Set.indicator_of_mem hx₁_Dv, Set.indicator_of_mem hx₂_Dv]
      linarith
    exact Real.arctan_mono hdiff_le
  -- Step 3: Compare equal bounded integrals of `φ` on both marginals to upgrade `≤` to `=` `γ`-a.e.
  have hintφ : Integrable φ μ := by
    refine Integrable.of_bound hmφ.aestronglyMeasurable (Real.pi / 2) (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  have hint_φ₁ : Integrable (fun q ↦ φ q.2.1) γ := hmp_p₁.integrable_comp_of_integrable hintφ
  have hint_φ₂ : Integrable (fun q ↦ φ q.2.2) γ := hmp_p₂.integrable_comp_of_integrable hintφ
  have hI₁ : ∫ q, φ (p₁ q) ∂γ = ∫ x, φ x ∂μ := by
    rw [← hmap_p₁, integral_map hmp₁.aemeasurable hmφ.aestronglyMeasurable]
  have hI₂ : ∫ q, φ (p₂ q) ∂γ = ∫ x, φ x ∂μ := by
    rw [← hmap_p₂, integral_map hmp₂.aemeasurable hmφ.aestronglyMeasurable]
  have hint_eq : ∫ q, (φ q.2.2 - φ q.2.1) ∂γ = 0 := by
    rw [integral_sub hint_φ₂ hint_φ₁]
    change (∫ q, φ (p₂ q) ∂γ) - (∫ q, φ (p₁ q) ∂γ) = 0
    rw [hI₁, hI₂, sub_self]
  have hae_nonneg : 0 ≤ᵐ[γ] fun q ↦ φ q.2.2 - φ q.2.1 :=
    hae_le.mono fun q hq ↦ sub_nonneg.2 hq
  have hae_eq_phi : ∀ᵐ q ∂γ, φ q.2.1 = φ q.2.2 := by
    have hzero := (integral_eq_zero_iff_of_nonneg_ae hae_nonneg (hint_φ₂.sub hint_φ₁)).1 hint_eq
    exact hzero.mono fun q hq ↦ (sub_eq_zero.1 hq).symm
  -- Step 4: Transfer `q.1 ∈ ∂v(q.2.2)` to `q.1 ∈ ∂v(q.2.1)` and conclude `T₁ =ᵐ[μ] T₂`.
  have hae_grad_eq : ∀ᵐ q ∂γ, T₁ q.2.1 = T₂ q.2.1 := by
    filter_upwards [hae_y₁, hae_ineq_u, hae_sub_v, hae_u₁, hae_u₂, hae_v₁, hae_v₂,
      hae_eq_phi] with q hy₁ hineq_u hsub_v hu₁ hu₂ hv₁ hv₂ hφeq
    have hx₁_Du : q.2.1 ∈ Du := mem_interior_iff_mem_nhds.2 hu₁.1
    have hx₂_Du : q.2.2 ∈ Du := mem_interior_iff_mem_nhds.2 hu₂.1
    have hx₁_Dv : q.2.1 ∈ Dv := mem_interior_iff_mem_nhds.2 hv₁.1
    have hx₂_Dv : q.2.2 ∈ Dv := mem_interior_iff_mem_nhds.2 hv₂.1
    have hdiff_eq :
        (u q.2.1).toReal - (v q.2.1).toReal = (u q.2.2).toReal - (v q.2.2).toReal := by
      have hinj := Real.arctan_injective hφeq
      simpa only [u₀, v₀, Set.indicator_of_mem hx₁_Du, Set.indicator_of_mem hx₂_Du,
        Set.indicator_of_mem hx₁_Dv, Set.indicator_of_mem hx₂_Dv] using hinj
    have hv_le : (v q.2.1).toReal + ⟪q.2.2 - q.2.1, q.1⟫ ≤ (v q.2.2).toReal := by linarith
    have hsub_vx₁ : q.1 ∈ subdifferential (innerₗ E) v q.2.1 := by
      rw [mem_subdifferential_iff_forall_toReal_add_le (innerₗ E) hvbot hv₁.1.self_of_nhds]
      intro z hz
      have hzx₂ : (v q.2.2).toReal + ⟪z - q.2.2, q.1⟫ ≤ (v z).toReal := by
        simpa only [innerₗ_apply_apply] using
          toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hsub_v hz
      have hlin : ⟪z - q.2.1, q.1⟫ = ⟪q.2.2 - q.2.1, q.1⟫ + ⟪z - q.2.2, q.1⟫ := by
        rw [← inner_add_left]
        congr 1
        abel
      rw [innerₗ_apply_apply, hlin]
      linarith
    have hT₂_eq : T₂ q.2.1 = q.1 :=
      gradient_toReal_eq_of_mem_subdifferential hsub_vx₁ hv₁.1 hv₁.2
    exact hy₁.symm.trans hT₂_eq.symm
  have hs_eq : MeasurableSet {x : E | T₁ x = T₂ x} := measurableSet_eq_fun hmT₁ hmT₂
  rw [← hmap_p₁]
  exact (ae_map_iff hmp₁.aemeasurable hs_eq).2 hae_grad_eq

/-- **McCann's uniqueness theorem in `HasLaw` form without moment assumptions.** If
`u, v : E → EReal` satisfy the differentiability hypotheses of
`PaperLib.MeasureTheory.gradient_ae_eq_gradient_of_map_eq` and both gradients have law `ν` under a
finite Borel measure `μ`, then `∇ (fun x ↦ (u x).toReal) =ᵐ[μ] ∇ (fun x ↦ (v x).toReal)`. -/
theorem gradient_ae_eq_gradient_of_hasLaw {μ ν : Measure E} [IsFiniteMeasure μ]
    {u v : E → EReal}
    (hu : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2}) (hubot : ∀ x, u x ≠ ⊥)
    (hudiff : ∀ᵐ x ∂μ, (∀ᶠ x' in 𝓝 x, u x' ≠ ⊤) ∧ DifferentiableAt ℝ (fun x' ↦ (u x').toReal) x)
    (huν : HasLaw (∇ fun x ↦ (u x).toReal) ν μ)
    (hv : Convex ℝ {p : E × ℝ | v p.1 ≤ p.2}) (hvbot : ∀ x, v x ≠ ⊥)
    (hvdiff : ∀ᵐ x ∂μ, (∀ᶠ x' in 𝓝 x, v x' ≠ ⊤) ∧ DifferentiableAt ℝ (fun x' ↦ (v x').toReal) x)
    (hvν : HasLaw (∇ fun x ↦ (v x).toReal) ν μ) :
    (∇ fun x ↦ (u x).toReal) =ᵐ[μ] ∇ fun x ↦ (v x).toReal :=
  gradient_ae_eq_gradient_of_map_eq hu hubot hudiff hv hvbot hvdiff
    (huν.map_eq.trans hvν.map_eq.symm)

end GluingUniqueness

section DimHAndACCorollaries

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma ae_eventually_ne_top_and_differentiableAt_toReal_of_ac
    {ρ μ : Measure E} [ρ.IsAddHaarMeasure] (hμ : μ ≪ ρ) {u : E → EReal}
    (hu : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2}) (hubot : ∀ x, u x ≠ ⊥)
    (hudom : ∀ᵐ x ∂μ, u x ≠ ⊤) :
    ∀ᵐ x ∂μ, (∀ᶠ x' in 𝓝 x, u x' ≠ ⊤) ∧ DifferentiableAt ℝ (fun x' ↦ (u x').toReal) x := by
  have hρ : ∀ᵐ x ∂ρ, u x ≠ ⊤ →
      (∀ᶠ x' in 𝓝 x, u x' ≠ ⊤) ∧ DifferentiableAt ℝ (fun x' ↦ (u x').toReal) x :=
    ae_eventually_ne_top_and_differentiableAt_toReal hu hubot
  filter_upwards [hμ hρ, hudom] with x hx hxtop using hx hxtop

/-- **McCann uniqueness under codimension-one Hausdorff nullity (`map` form).** If a finite Borel
measure `μ` assigns zero mass to every Borel set of Hausdorff dimension at most `finrank ℝ E - 1`,
and `u, v : E → EReal` are proper convex functions finite `μ`-almost everywhere whose gradients
push `μ` forward to the same measure, then `∇ (toReal ∘ u) =ᵐ[μ] ∇ (toReal ∘ v)`. -/
theorem gradient_ae_eq_gradient_of_map_eq_of_dimH_le {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : ∀ B : Set E, MeasurableSet B →
      dimH B ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0∞) → μ B = 0)
    {u v : E → EReal}
    (hu : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2}) (hubot : ∀ x, u x ≠ ⊥) (hudom : ∀ᵐ x ∂μ, u x ≠ ⊤)
    (hv : Convex ℝ {p : E × ℝ | v p.1 ≤ p.2}) (hvbot : ∀ x, v x ≠ ⊥) (hvdom : ∀ᵐ x ∂μ, v x ≠ ⊤)
    (hmap : μ.map (∇ fun x ↦ (u x).toReal) = μ.map (∇ fun x ↦ (v x).toReal)) :
    (∇ fun x ↦ (u x).toReal) =ᵐ[μ] ∇ fun x ↦ (v x).toReal :=
  gradient_ae_eq_gradient_of_map_eq hu hubot
    (ae_eventually_ne_top_and_differentiableAt_toReal_of_dimH_le hμ hu hubot hudom)
    hv hvbot
    (ae_eventually_ne_top_and_differentiableAt_toReal_of_dimH_le hμ hv hvbot hvdom)
    hmap

/-- **McCann uniqueness under codimension-one Hausdorff nullity (`HasLaw` form).** -/
theorem gradient_ae_eq_gradient_of_hasLaw_of_dimH_le {μ ν : Measure E} [IsFiniteMeasure μ]
    (hμ : ∀ B : Set E, MeasurableSet B →
      dimH B ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0∞) → μ B = 0)
    {u v : E → EReal}
    (hu : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2}) (hubot : ∀ x, u x ≠ ⊥) (hudom : ∀ᵐ x ∂μ, u x ≠ ⊤)
    (huν : HasLaw (∇ fun x ↦ (u x).toReal) ν μ)
    (hv : Convex ℝ {p : E × ℝ | v p.1 ≤ p.2}) (hvbot : ∀ x, v x ≠ ⊥) (hvdom : ∀ᵐ x ∂μ, v x ≠ ⊤)
    (hvν : HasLaw (∇ fun x ↦ (v x).toReal) ν μ) :
    (∇ fun x ↦ (u x).toReal) =ᵐ[μ] ∇ fun x ↦ (v x).toReal :=
  gradient_ae_eq_gradient_of_map_eq_of_dimH_le hμ hu hubot hudom hv hvbot hvdom
    (huν.map_eq.trans hvν.map_eq.symm)

/-- **McCann uniqueness under Haar absolute continuity without moments (`map` form).** -/
theorem gradient_ae_eq_gradient_of_map_eq_of_ac {ρ μ : Measure E} [ρ.IsAddHaarMeasure]
    [IsFiniteMeasure μ] (hμ : μ ≪ ρ) {u v : E → EReal}
    (hu : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2}) (hubot : ∀ x, u x ≠ ⊥) (hudom : ∀ᵐ x ∂μ, u x ≠ ⊤)
    (hv : Convex ℝ {p : E × ℝ | v p.1 ≤ p.2}) (hvbot : ∀ x, v x ≠ ⊥) (hvdom : ∀ᵐ x ∂μ, v x ≠ ⊤)
    (hmap : μ.map (∇ fun x ↦ (u x).toReal) = μ.map (∇ fun x ↦ (v x).toReal)) :
    (∇ fun x ↦ (u x).toReal) =ᵐ[μ] ∇ fun x ↦ (v x).toReal :=
  gradient_ae_eq_gradient_of_map_eq hu hubot
    (ae_eventually_ne_top_and_differentiableAt_toReal_of_ac hμ hu hubot hudom)
    hv hvbot
    (ae_eventually_ne_top_and_differentiableAt_toReal_of_ac hμ hv hvbot hvdom)
    hmap

/-- **McCann uniqueness under Haar absolute continuity without moments (`HasLaw` form).** -/
theorem gradient_ae_eq_gradient_of_hasLaw_of_ac {ρ μ ν : Measure E} [ρ.IsAddHaarMeasure]
    [IsFiniteMeasure μ] (hμ : μ ≪ ρ) {u v : E → EReal}
    (hu : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2}) (hubot : ∀ x, u x ≠ ⊥) (hudom : ∀ᵐ x ∂μ, u x ≠ ⊤)
    (huν : HasLaw (∇ fun x ↦ (u x).toReal) ν μ)
    (hv : Convex ℝ {p : E × ℝ | v p.1 ≤ p.2}) (hvbot : ∀ x, v x ≠ ⊥) (hvdom : ∀ᵐ x ∂μ, v x ≠ ⊤)
    (hvν : HasLaw (∇ fun x ↦ (v x).toReal) ν μ) :
    (∇ fun x ↦ (u x).toReal) =ᵐ[μ] ∇ fun x ↦ (v x).toReal :=
  gradient_ae_eq_gradient_of_map_eq_of_ac hμ hu hubot hudom hv hvbot hvdom
    (huν.map_eq.trans hvν.map_eq.symm)

end DimHAndACCorollaries

section ExistenceAndUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Subdifferential plan identification under codimension-one Hausdorff nullity.** Let `π` be
a measure on `E × E` with first marginal `μ`, where `μ` vanishes on Borel sets of Hausdorff
dimension at most `finrank ℝ E - 1`. If `u : E → EReal` has convex real epigraph, never takes `⊥`,
and satisfies `z.2 ∈ ∂u(z.1)` for `π`-almost every `z`, then `u` is finite near `μ`-almost every
point with differentiable real representative there, and
`π = TauCeti.graphPlan (∇ fun x ↦ (u x).toReal) μ`. -/
theorem eq_graphPlan_gradient_of_ae_mem_subdifferential_of_dimH_le
    {π : Measure (E × E)} {μ : Measure E} (hπ : π.fst = μ)
    (hμ : ∀ B : Set E, MeasurableSet B →
      dimH B ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0∞) → μ B = 0)
    {u : E → EReal} (hconv : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2}) (hbot : ∀ x, u x ≠ ⊥)
    (hsub : ∀ᵐ z ∂π, z.2 ∈ subdifferential (innerₗ E) u z.1) :
    (∀ᵐ x ∂μ, (∀ᶠ x' in 𝓝 x, u x' ≠ ⊤) ∧ DifferentiableAt ℝ (fun x' ↦ (u x').toReal) x) ∧
      π = graphPlan (∇ fun x ↦ (u x).toReal) μ := by
  let D : Set E := {x | u x ≠ ⊤}
  have hDc : Convex ℝ D := convex_setOf_ne_top hconv
  obtain ⟨B, hBm, hfr_sub, hBdim⟩ := hDc.exists_measurableSet_frontier_dimH_le
  have hB_null : μ B = 0 := hμ B hBm hBdim
  have hcompl_cl : μ (closure D)ᶜ = 0 := by
    rw [← hπ, Measure.fst_apply isClosed_closure.isOpen_compl.measurableSet]
    refine measure_mono_null (fun z hz ↦ ?_) (ae_iff.1 hsub)
    intro hmem
    exact hz (subset_closure (ne_top_of_mem_subdifferential (innerₗ E) hmem))
  have hD_compl_sub : Dᶜ ⊆ (closure D)ᶜ ∪ B := by
    intro x hx
    by_cases hxcl : x ∈ closure D
    · exact Or.inr (hfr_sub ⟨hxcl, fun hxint ↦ hx (interior_subset hxint)⟩)
    · exact Or.inl hxcl
  have hdom : ∀ᵐ x ∂μ, u x ≠ ⊤ := by
    rw [ae_iff]
    exact measure_mono_null hD_compl_sub (measure_union_null hcompl_cl hB_null)
  have hdiff : ∀ᵐ x ∂μ,
      (∀ᶠ x' in 𝓝 x, u x' ≠ ⊤) ∧ DifferentiableAt ℝ (fun x' ↦ (u x').toReal) x :=
    ae_eventually_ne_top_and_differentiableAt_toReal_of_dimH_le hμ hconv hbot hdom
  have hdiff_π : ∀ᵐ z ∂π,
      (∀ᶠ x' in 𝓝 z.1, u x' ≠ ⊤) ∧ DifferentiableAt ℝ (fun x' ↦ (u x').toReal) z.1 := by
    have hqmp : QuasiMeasurePreserving Prod.fst π μ :=
      ⟨measurable_fst.aemeasurable, hπ ▸ Measure.AbsolutelyContinuous.rfl⟩
    exact hqmp.ae hdiff
  have hae_snd : ∀ᵐ z ∂π, z.2 = (∇ fun x ↦ (u x).toReal) z.1 := by
    filter_upwards [hsub, hdiff_π] with z hz hzdiff
    exact (gradient_toReal_eq_of_mem_subdifferential hz hzdiff.1 hzdiff.2).symm
  refine ⟨hdiff, ?_⟩
  rw [← hπ]
  exact eq_graphPlan_of_ae_snd_eq
    (by rw [hπ]; exact (measurable_gradient _).aemeasurable) hae_snd

/-- **McCann's existence theorem under codimension-one Hausdorff nullity without moments.**
If `μ` and `ν` are probability measures on `E` and `μ` assigns zero mass to every Borel set of
Hausdorff dimension at most `finrank ℝ E - 1`, then there exists a convex, lower semicontinuous
function `u : E → EReal` never taking `⊥` such that `u` is finite near `μ`-almost every point,
`(u ·).toReal` is differentiable `μ`-almost everywhere, and `∇ (fun x ↦ (u x).toReal)` pushes `μ`
forward to `ν`. -/
theorem exists_convex_lsc_gradient_hasLaw_of_dimH_le
    {μ : Measure E} (ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ B : Set E, MeasurableSet B →
      dimH B ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0∞) → μ B = 0) :
    ∃ u : E → EReal, Convex ℝ {p : E × ℝ | u p.1 ≤ p.2} ∧ LowerSemicontinuous u ∧
      (∀ x, u x ≠ ⊥) ∧
      (∀ᵐ x ∂μ, (∀ᶠ x' in 𝓝 x, u x' ≠ ⊤) ∧ DifferentiableAt ℝ (fun x' ↦ (u x').toReal) x) ∧
      HasLaw (∇ fun x ↦ (u x).toReal) ν μ := by
  -- Step 1: Radially truncate `μ` and `ν` onto balls of radius `k` and take optimal couplings.
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  let μs : ℕ → ProbabilityMeasure E :=
    fun k ↦ μ.toProbabilityMeasure.map (radialTrunc (k : ℝ))
  let νs : ℕ → ProbabilityMeasure E :=
    fun k ↦ ν.toProbabilityMeasure.map (radialTrunc (k : ℝ))
  have hμ_lim : Tendsto μs atTop (𝓝 μ.toProbabilityMeasure) := tendsto_map_radialTrunc μ
  have hν_lim : Tendsto νs atTop (𝓝 ν.toProbabilityMeasure) := tendsto_map_radialTrunc ν
  have hopt_exists : ∀ k : ℕ, ∃ γ : ProbabilityMeasure (E × E),
      IsOptimalCoupling (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        (γ : Measure (E × E)) (μs k : Measure E) (νs k : Measure E) := by
    intro k
    obtain ⟨γ, hγ⟩ := exists_isOptimalCoupling (μs k : Measure E) (νs k : Measure E)
      (continuous_ofReal_norm_sub_sq_div_two (F := E)).lowerSemicontinuous
    exact ⟨⟨γ, hγ.toIsCoupling.isProbabilityMeasure⟩, hγ⟩
  choose γs hγs using hopt_exists
  -- Step 2: Extract a weak limit coupling `γ` and inherit cyclical monotonicity on `γ.support`.
  have hcm_k : ∀ k : ℕ, IsCyclicallyMonotone
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      (γs k : Measure (E × E)).support := fun k ↦
    (hγs k).isCyclicallyMonotone_support (continuous_ofReal_norm_sub_sq_div_two (F := E))
      (transportCost_norm_sub_sq_div_two_map_radialTrunc_ne_top μ ν
        (Nat.cast_nonneg k) (Nat.cast_nonneg k))
  have hμt : ∃ s ∈ (atTop : Filter ℕ),
      IsTightMeasureSet ((fun k ↦ (μs k : Measure E)) '' s) :=
    ⟨Set.univ, Filter.univ_mem, Set.image_univ ▸ isTightMeasureSet_range_of_tendsto hμ_lim⟩
  have hνt : ∃ s ∈ (atTop : Filter ℕ),
      IsTightMeasureSet ((fun k ↦ (νs k : Measure E)) '' s) :=
    ⟨Set.univ, Filter.univ_mem, Set.image_univ ▸ isTightMeasureSet_range_of_tendsto hν_lim⟩
  obtain ⟨l, γ, hl_ne, _, hγ_lim, hγ_coup⟩ :=
    exists_isCoupling_tendsto_of_isTightMeasureSet hμt hνt hμ_lim hν_lim
      (.of_forall fun k ↦ (hγs k).toIsCoupling)
  have hcm_enn : IsCyclicallyMonotone
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      (γ : Measure (E × E)).support :=
    IsCyclicallyMonotone.of_tendsto_support
      (continuous_ofReal_norm_sub_sq_div_two (F := E)) hγ_lim (.of_forall hcm_k)
  have hcm : IsCyclicallyMonotone (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2 / 2)
      (γ : Measure (E × E)).support :=
    (isCyclicallyMonotone_ofReal_iff fun _ ↦ by positivity).1 hcm_enn
  -- Step 3: Apply Rockafellar's theorem to realize `γ.support ⊆ graph(∂u)`.
  obtain ⟨g, hg⟩ := hcm.exists_fenchelConjugate_innerₗ_subset_subdifferential
  let u := fenchelConjugate (innerₗ E) g
  have hconv : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2} := convex_epigraph_fenchelConjugate (innerₗ E) g
  have hlsc : LowerSemicontinuous u := lowerSemicontinuous_fenchelConjugate_innerₗ g
  obtain ⟨z₀, hz₀⟩ :=
    Measure.nonempty_support (IsProbabilityMeasure.ne_zero (γ : Measure (E × E)))
  have hbot : ∀ x, u x ≠ ⊥ := apply_ne_bot_of_mem_subdifferential (innerₗ E) (hg hz₀)
  have hsub : ∀ᵐ z ∂(γ : Measure (E × E)), z.2 ∈ subdifferential (innerₗ E) u z.1 :=
    (ae_iff.2 Measure.support_mem_ae).mono fun z hz ↦ hg hz
  -- Step 4: Identify `γ` with `graphPlan (∇ (toReal ∘ u)) μ` via `dimH ≤ d - 1` nullity.
  obtain ⟨hdiff, hgraph⟩ :=
    eq_graphPlan_gradient_of_ae_mem_subdifferential_of_dimH_le hγ_coup.fst_eq hμ hconv hbot hsub
  have hlaw : HasLaw (∇ fun x ↦ (u x).toReal) ν μ :=
    (isCoupling_graphPlan_iff (measurable_gradient _).aemeasurable).1 (hgraph ▸ hγ_coup)
  exact ⟨u, hconv, hlsc, hbot, hdiff, hlaw⟩

/-- **McCann's existence and uniqueness theorem under codimension-one Hausdorff nullity without
moments.** -/
theorem existsUnique_convex_lsc_gradient_hasLaw_of_dimH_le
    {μ : Measure E} (ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ B : Set E, MeasurableSet B →
      dimH B ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0∞) → μ B = 0) :
    ∃ u : E → EReal, Convex ℝ {p : E × ℝ | u p.1 ≤ p.2} ∧ LowerSemicontinuous u ∧
      (∀ x, u x ≠ ⊥) ∧
      (∀ᵐ x ∂μ, (∀ᶠ x' in 𝓝 x, u x' ≠ ⊤) ∧ DifferentiableAt ℝ (fun x' ↦ (u x').toReal) x) ∧
      HasLaw (∇ fun x ↦ (u x).toReal) ν μ ∧
      ∀ v : E → EReal, Convex ℝ {p : E × ℝ | v p.1 ≤ p.2} → (∀ x, v x ≠ ⊥) →
        (∀ᵐ x ∂μ, v x ≠ ⊤) → HasLaw (∇ fun x ↦ (v x).toReal) ν μ →
        (∇ fun x ↦ (v x).toReal) =ᵐ[μ] ∇ fun x ↦ (u x).toReal := by
  obtain ⟨u, hconv, hlsc, hbot, hdiff, hlaw⟩ :=
    exists_convex_lsc_gradient_hasLaw_of_dimH_le ν hμ
  refine ⟨u, hconv, hlsc, hbot, hdiff, hlaw, fun v hv hvbot hvdom hvlaw ↦ ?_⟩
  exact gradient_ae_eq_gradient_of_hasLaw_of_dimH_le hμ hv hvbot hvdom hvlaw hconv hbot
    (hdiff.mono fun x hx ↦ hx.1.self_of_nhds) hlaw

/-- **McCann's existence and uniqueness theorem under Haar absolute continuity without
moments.** -/
theorem existsUnique_convex_lsc_gradient_hasLaw_of_ac
    {ρ μ : Measure E} [ρ.IsAddHaarMeasure] (ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : μ ≪ ρ) :
    ∃ u : E → EReal, Convex ℝ {p : E × ℝ | u p.1 ≤ p.2} ∧ LowerSemicontinuous u ∧
      (∀ x, u x ≠ ⊥) ∧
      (∀ᵐ x ∂μ, (∀ᶠ x' in 𝓝 x, u x' ≠ ⊤) ∧ DifferentiableAt ℝ (fun x' ↦ (u x').toReal) x) ∧
      HasLaw (∇ fun x ↦ (u x).toReal) ν μ ∧
      ∀ v : E → EReal, Convex ℝ {p : E × ℝ | v p.1 ≤ p.2} → (∀ x, v x ≠ ⊥) →
        (∀ᵐ x ∂μ, v x ≠ ⊤) → HasLaw (∇ fun x ↦ (v x).toReal) ν μ →
        (∇ fun x ↦ (v x).toReal) =ᵐ[μ] ∇ fun x ↦ (u x).toReal := by
  obtain ⟨u, hconv, hlsc, hbot, hdiff, hlaw⟩ := exists_convex_lsc_gradient_hasLaw ν hμ
  refine ⟨u, hconv, hlsc, hbot, hdiff, hlaw, fun v hv hvbot hvdom hvlaw ↦ ?_⟩
  exact gradient_ae_eq_gradient_of_hasLaw_of_ac hμ hv hvbot hvdom hvlaw hconv hbot
    (hdiff.mono fun x hx ↦ hx.1.self_of_nhds) hlaw

end ExistenceAndUniqueness

section Witnesses

/-- Non-vacuity witness without finite second moments: `ProbabilityTheory.paretoMeasure 1 1` on
`ℝ` admits an almost surely unique convex-gradient transport map pushing it to itself. -/
theorem exists_convex_lsc_gradient_hasLaw_unique_pareto_real :
    let μ : Measure ℝ := ProbabilityTheory.paretoMeasure 1 1
    ∃ u : ℝ → EReal, Convex ℝ {p : ℝ × ℝ | u p.1 ≤ p.2} ∧ LowerSemicontinuous u ∧
      (∀ x, u x ≠ ⊥) ∧
      (∀ᵐ x ∂μ, (∀ᶠ x' in 𝓝 x, u x' ≠ ⊤) ∧ DifferentiableAt ℝ (fun x' ↦ (u x').toReal) x) ∧
      HasLaw (∇ fun x ↦ (u x).toReal) μ μ ∧
      ∀ v : ℝ → EReal, Convex ℝ {p : ℝ × ℝ | v p.1 ≤ p.2} → (∀ x, v x ≠ ⊥) →
        (∀ᵐ x ∂μ, v x ≠ ⊤) → HasLaw (∇ fun x ↦ (v x).toReal) μ μ →
        (∇ fun x ↦ (v x).toReal) =ᵐ[μ] ∇ fun x ↦ (u x).toReal := by
  intro μ
  have : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_one
  exact existsUnique_convex_lsc_gradient_hasLaw_of_ac μ
    (withDensity_absolutelyContinuous volume _)

/-- Sharpness witness for the codimension-one Hausdorff nullity hypothesis: on
`EuclideanSpace ℝ (Fin 2)`, let `μ` be the uniform probability measure on the vertical segment
`{0} × [0, 1]` (so `μ` concentrates on a set of Hausdorff dimension `1 = 2 - 1`). Then the convex
finite function `u x = |x 0|` fails `μ`-almost everywhere differentiability, demonstrating that
`dimH ≤ d - 1` nullity cannot be weakened to `dimH < d - 1` nullity. -/
theorem exists_not_ae_differentiableAt_dimH_le_fin2 :
    let ι : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![0, t]
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := (volume.restrict (Set.Icc (0 : ℝ) 1)).map ι
    let u : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ ((|x 0| : ℝ) : EReal)
    IsProbabilityMeasure μ ∧
      dimH {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} = 1 ∧
      μ {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0}ᶜ = 0 ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | u p.1 ≤ p.2} ∧
      (∀ x, u x ≠ ⊥) ∧ (∀ x, u x ≠ ⊤) ∧
      ¬ (∀ᵐ x ∂μ, DifferentiableAt ℝ (fun x' ↦ (u x').toReal) x) := by
  intro ι μ u
  -- Step 1: Verify `μ` is a probability measure supported on the vertical line `{x 0 = 0}`.
  have hι_cont : Continuous ι := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_const
    · exact continuous_id
  have hIcc_prob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
    norm_num
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hι_cont.measurable.aemeasurable).2 hIcc_prob
  -- Step 2: Compute `dimH {x 0 = 0} = 1` via the isometric embedding `ι`.
  have hι_iso : Isometry ι := by
    rw [isometry_iff_dist_eq]
    intro t₁ t₂
    rw [dist_eq_norm, dist_eq_norm]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [ι]
  have hrange : {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} = ι '' Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
    constructor
    · intro hx0
      refine ⟨x 1, ?_⟩
      ext i
      fin_cases i
      · simp [ι, hx0]
      · simp [ι]
    · rintro ⟨t, rfl⟩
      simp [ι]
  have hdim : dimH {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} = 1 := by
    rw [hrange, hι_iso.dimH_image, Real.dimH_univ_eq_finrank, Module.finrank_self, Nat.cast_one]
  have hnull_compl : μ {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0}ᶜ = 0 := by
    have hs : MeasurableSet ({x : EuclideanSpace ℝ (Fin 2) | x 0 = 0}ᶜ) := by
      have hcl : IsClosed {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} :=
        isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const
      exact hcl.measurableSet.compl
    rw [Measure.map_apply hι_cont.measurable hs]
    have hpre : ι ⁻¹' ({x : EuclideanSpace ℝ (Fin 2) | x 0 = 0}ᶜ) = ∅ := by
      ext t
      simp [ι]
    rw [hpre, measure_empty]
  -- Step 3: Show `u(x) = |x 0|` has convex real epigraph.
  have hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | u p.1 ≤ p.2} := by
    have hconv_f : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0|) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc |a * x 0 + b * y 0|
          ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
        _ = a * |x 0| + b * |y 0| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have h := convexOn_iff_convex_epigraph_ite.1 hconv_f
    simpa only [Set.mem_univ, ite_true] using h
  -- Step 4: Rule out `μ`-a.e. differentiability along horizontal lines through `{x 0 = 0}`.
  have hnot_diff : ¬ (∀ᵐ x ∂μ, DifferentiableAt ℝ (fun x' ↦ (u x').toReal) x) := by
    intro hdiff
    have hae_x0 : ∀ᵐ x ∂μ, x 0 = 0 := by
      rw [ae_iff]
      exact hnull_compl
    have hae_both : ∀ᵐ x ∂μ, x 0 = 0 ∧ DifferentiableAt ℝ (fun x' ↦ |x' 0|) x := by
      filter_upwards [hae_x0, hdiff] with x hx0 hdx
      refine ⟨hx0, ?_⟩
      simpa only [u, EReal.toReal_coe] using hdx
    obtain ⟨x, hx0, hdx⟩ := hae_both.exists
    let v0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ x + t • v0
    have hγ : DifferentiableAt ℝ γ 0 :=
      (differentiableAt_const x).add
        ((differentiableAt_id : DifferentiableAt ℝ (fun t : ℝ ↦ t) (0 : ℝ)).smul_const v0)
    have hdx' : DifferentiableAt ℝ (fun x' : EuclideanSpace ℝ (Fin 2) ↦ |x' 0|) (γ 0) := by
      simpa only [γ, zero_smul, add_zero] using hdx
    have hcomp : DifferentiableAt ℝ ((fun x' : EuclideanSpace ℝ (Fin 2) ↦ |x' 0|) ∘ γ) 0 :=
      hdx'.comp 0 hγ
    have hcomp_eq : (fun x' : EuclideanSpace ℝ (Fin 2) ↦ |x' 0|) ∘ γ = (abs : ℝ → ℝ) := by
      ext t
      simp [γ, v0, hx0]
    rw [hcomp_eq] at hcomp
    exact not_differentiableAt_abs_zero hcomp
  exact ⟨hμ_prob, hdim, hnull_compl, hconv,
    fun _ ↦ EReal.coe_ne_bot _, fun _ ↦ EReal.coe_ne_top _, hnot_diff⟩

end Witnesses

end PaperLib.MeasureTheory

end
