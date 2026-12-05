module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Affine.Convex
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Convex Cores of Probability Measures and Bounded-Density Barycentric Realizations

Csiszár–Matúš theory of the convex core `ProbabilityTheory.convexCore` of a measure $\mu$ on a
real vector, normed, or inner-product space $E$ (Csiszár & Matúš, *Studia Sci. Math. Hungar.*
**38** (2001), 177–190): convexity, Dirac and translation laws, topological sandwich
$\mathrm{ri}(K) \subseteq \mathrm{cc}(\mu) \subseteq K$ and closure/interior identities for
$K = \overline{\mathrm{conv}}(\mathrm{supp}(\mu))$ (with compact-support specializations),
Theorem 3 on bounded-density barycentric realizations, uniform compact-interior Radon–Nikodym and
concave-potential lower bounds, and real uniform benchmark witnesses.

## Main declarations

* `convexCore`, `convexCore_def`, `mem_convexCore_iff`, `convexCore_subset`, `convex_convexCore`,
  `convexCore_dirac`, `convexCore_map_add_const`, `convexCore_map_sub_const`,
  `mem_convexCore_map_sub_const_iff`.
* `convexCore_subset_closure_convexHull_support`, `closure_convexHull_support_eq_of_isCompact`,
  `intrinsicInterior_closure_convexHull_support_subset_convexCore`, `closure_convexCore_eq`,
  `interior_closure_convexHull_support_subset_convexCore`, `interior_convexCore_eq`,
  `convexCore_subset_convexHull_support_of_isCompact`,
  `closure_convexCore_eq_convexHull_support_of_isCompact`,
  `interior_convexHull_support_subset_convexCore_of_isCompact`,
  `interior_convexCore_eq_interior_convexHull_support_of_isCompact`.
* `exists_bounded_density_integral_id_eq_of_mem_convexCore`,
  `exists_absolutelyContinuous_integral_id_eq_of_mem_convexCore`.
* `exists_uniform_absolutelyContinuous_integral_id_eq_of_isCompact_subset_interior`,
  `le_apply_of_concaveOn_of_rnDeriv_le`, `exists_uniform_lower_bound_of_isCompact_subset_interior`,
  `exists_uniform_lower_bound_of_isCompact_support_subset_interior`.
* `convexCore_uniformMeasure`, `zero_mem_convexCore_uniformMeasure_neg_one_one`,
  `exists_absolutelyContinuous_integral_id_eq_zero_uniformMeasure`,
  `one_notMem_convexCore_uniformMeasure_neg_one_one`,
  `not_exists_absolutelyContinuous_integral_id_eq_one_uniformMeasure`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Definition and Algebraic Properties of the Convex Core -/

section Defs
variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E]

/-- The **convex core** $\mathrm{cc}(\mu)$ of a measure $\mu$ on a real vector space $E$: the
intersection of all measurable convex subsets $C \subseteq E$ satisfying $\mu(C) = 1$. -/
def convexCore (μ : Measure E) : Set E :=
  ⋂ (C : Set E) (_ : Convex ℝ C) (_ : MeasurableSet C) (_ : μ C = 1), C

/-- Definitional unfolding of `ProbabilityTheory.convexCore`. -/
theorem convexCore_def (μ : Measure E) :
    convexCore μ = ⋂ (C : Set E) (_ : Convex ℝ C) (_ : MeasurableSet C) (_ : μ C = 1), C := by rfl

@[simp, grind =]
theorem mem_convexCore_iff {μ : Measure E} {x : E} :
    x ∈ convexCore μ ↔ ∀ C : Set E, Convex ℝ C → MeasurableSet C → μ C = 1 → x ∈ C := by
  simp [convexCore]

/-- Every measurable convex set $C \subseteq E$ with $\mu(C) = 1$ contains `convexCore μ`. -/
theorem convexCore_subset {μ : Measure E} {C : Set E} (hC : Convex ℝ C) (hCm : MeasurableSet C)
    (hCμ : μ C = 1) : convexCore μ ⊆ C := fun _ hx ↦ mem_convexCore_iff.mp hx C hC hCm hCμ

/-- The convex core `convexCore μ` is convex over $\mathbb{R}$ for every measure $\mu$. -/
theorem convex_convexCore (μ : Measure E) : Convex ℝ (convexCore μ) :=
  convex_iInter fun _ ↦ convex_iInter fun hC ↦ convex_iInter fun _ ↦ convex_iInter fun _ ↦ hC

/-- The convex core of a Dirac measure $\delta_x$ is $\{x\}$ when singletons are measurable. -/
@[simp, grind =]
theorem convexCore_dirac [MeasurableSingletonClass E] (x : E) :
    convexCore (Measure.dirac x) = {x} := by
  refine Subset.antisymm (convexCore_subset (convex_singleton x) (measurableSet_singleton x)
    (Measure.dirac_apply_of_mem (mem_singleton x))) fun y hy ↦ ?_
  rw [mem_singleton_iff.mp hy, mem_convexCore_iff]; intro C _ hCm hCμ; by_contra hxC
  rw [Measure.dirac_apply' x hCm, indicator_of_notMem hxC] at hCμ; exact zero_ne_one hCμ
end Defs

section Translation
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E] [MeasurableAdd E]

private lemma image_add_const_subset_convexCore (μ : Measure E) (a : E) :
    (fun y ↦ y + a) '' convexCore μ ⊆ convexCore (μ.map fun y ↦ y + a) := by
  rintro _ ⟨x, hx, rfl⟩; rw [mem_convexCore_iff]; intro C hC hCm hCμ
  exact mem_convexCore_iff.mp hx _ (hC.affine_preimage (AffineMap.id ℝ E + AffineMap.const ℝ E a))
    (hCm.preimage (measurable_add_const a))
    (by rwa [Measure.map_apply (measurable_add_const a) hCm] at hCμ)

/-- Translation equivariance of `ProbabilityTheory.convexCore` under $y \mapsto y + a$. -/
theorem convexCore_map_add_const (μ : Measure E) (a : E) :
    convexCore (μ.map fun y ↦ y + a) = (fun y ↦ y + a) '' convexCore μ := by
  refine Subset.antisymm (fun z hz ↦ ?_) (image_add_const_subset_convexCore μ a)
  have hz' := image_add_const_subset_convexCore (μ.map fun y ↦ y + a) (-a) ⟨z, hz, rfl⟩
  have hmap : (μ.map fun y ↦ y + a).map (fun y ↦ y + -a) = μ := by
    rw [Measure.map_map (measurable_add_const (-a)) (measurable_add_const a)]
    simp [Function.comp_def]
  exact ⟨z + -a, hmap ▸ hz', neg_add_cancel_right z a⟩

/-- Pushing $\mu$ forward along $y \mapsto y - a$ shifts `convexCore μ` by $-a$. -/
theorem convexCore_map_sub_const (μ : Measure E) (a : E) :
    convexCore (μ.map fun y ↦ y - a) = (fun y ↦ y - a) '' convexCore μ := by
  simpa only [sub_eq_add_neg] using convexCore_map_add_const μ (-a)

/-- Centering characterization: $0 \in \mathrm{cc}((y \mapsto y - x)_\#\mu) \iff x \in
\mathrm{cc}(\mu)$. -/
theorem mem_convexCore_map_sub_const_iff (μ : Measure E) (x : E) :
    (0 : E) ∈ convexCore (μ.map fun y ↦ y - x) ↔ x ∈ convexCore μ := by
  rw [convexCore_map_sub_const]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ sub_eq_zero.mp hyx ▸ hy, fun hx ↦ ⟨x, hx, sub_self x⟩⟩
end Translation

/-! ### 2. Topological and Convex-Hull Structure of the Convex Core -/

section TopologicalStructure
private lemma measure_eq_one_of_support_subset {E : Type*} [TopologicalSpace E]
    [HereditarilyLindelofSpace E] [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {s : Set E} (hsm : MeasurableSet s) (hsub : μ.support ⊆ s) : μ s = 1 :=
  (prob_compl_eq_zero_iff hsm).mp
    (measure_mono_null (compl_subset_compl.mpr hsub) Measure.measure_compl_support)

/-- On a second-countable Borel real normed space, $\mathrm{cc}(\mu) \subseteq
\overline{\mathrm{conv}}(\mathrm{supp}(\mu))$ for every Borel probability measure $\mu$. -/
theorem convexCore_subset_closure_convexHull_support {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] :
    convexCore μ ⊆ closure (convexHull ℝ μ.support) :=
  convexCore_subset (convex_convexHull ℝ μ.support).closure isClosed_closure.measurableSet
    (measure_eq_one_of_support_subset isClosed_closure.measurableSet
      ((subset_convexHull ℝ μ.support).trans subset_closure))

section CompactSupportClosure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]
/-- When $\mathrm{supp}(\mu)$ is compact in finite dimensions,
$\overline{\mathrm{conv}}(\mathrm{supp}(\mu)) = \mathrm{conv}(\mathrm{supp}(\mu))$. -/
theorem closure_convexHull_support_eq_of_isCompact {μ : Measure E} (hsupp : IsCompact μ.support) :
    closure (convexHull ℝ μ.support) = convexHull ℝ μ.support :=
  (hsupp.convexHull (𝕜 := ℝ)).isClosed.closure_eq
end CompactSupportClosure

section FiniteDimensional
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- In a finite-dimensional Borel real normed space, the intrinsic interior of
$\overline{\mathrm{conv}}(\mathrm{supp}(\mu))$ is contained in `convexCore μ`. -/
theorem intrinsicInterior_closure_convexHull_support_subset_convexCore
    (μ : Measure E) [IsProbabilityMeasure μ] :
    intrinsicInterior ℝ (closure (convexHull ℝ μ.support)) ⊆ convexCore μ := by
  set K : Set E := closure (convexHull ℝ μ.support); set A : AffineSubspace ℝ E := affineSpan ℝ K
  have hA_closed : IsClosed (A : Set E) := A.isClosed_of_finiteDimensional
  have hA_compl : μ (A : Set E)ᶜ = 0 := (prob_compl_eq_zero_iff hA_closed.measurableSet).mpr
    (measure_eq_one_of_support_subset hA_closed.measurableSet
      (((subset_convexHull ℝ μ.support).trans subset_closure).trans (subset_affineSpan ℝ K)))
  intro x hxK; rw [mem_convexCore_iff]; intro C hC hCm hCμ
  set D : Set E := C ∩ (A : Set E); have hD_conv : Convex ℝ D := hC.inter A.convex
  have hD_compl : μ Dᶜ = 0 := by
    rw [show Dᶜ = Cᶜ ∪ (A : Set E)ᶜ from compl_inter C (A : Set E)]
    exact measure_union_null ((prob_compl_eq_zero_iff hCm).mpr hCμ) hA_compl
  have hD_μ : μ D = 1 := (prob_compl_eq_zero_iff (hCm.inter hA_closed.measurableSet)).mp hD_compl
  have hK_sub_clD : K ⊆ closure D := closure_minimal (convexHull_min
    (Measure.support_subset_of_isClosed isClosed_closure
      (mem_ae_iff.mpr (measure_mono_null (compl_subset_compl.mpr subset_closure) hD_compl)))
    hD_conv.closure) isClosed_closure
  have hspan_clD : affineSpan ℝ (closure D) = A :=
    le_antisymm (affineSpan_le.mpr (closure_minimal inter_subset_right hA_closed))
      (affineSpan_mono ℝ hK_sub_clD)
  have hx_clD : x ∈ intrinsicInterior ℝ (closure D) :=
    TauCeti.intrinsicInterior_mono_of_affineSpan_eq hK_sub_clD hspan_clD.symm hxK
  obtain ⟨p, hp⟩ := (nonempty_of_measure_ne_zero (hD_μ ▸ one_ne_zero)).intrinsicInterior hD_conv
  have hv : x - p ∈ (affineSpan ℝ (closure D)).direction := by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hx_clD)
      (subset_closure (intrinsicInterior_subset hp))
  obtain ⟨ε, hε, hεpos⟩ :=
    (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx_clD hv).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  replace hεpos : 0 < ε := mem_Ioi.mp hεpos
  have hw_ic : x + ε • (x - p) ∈ intrinsicClosure ℝ D := by rwa [intrinsicClosure_eq_closure ℝ D]
  have hx_riD : x ∈ intrinsicInterior ℝ D := by
    refine hD_conv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hp hw_ic
      ⟨ε / (1 + ε), 1 / (1 + ε), by positivity, by positivity, by field_simp; ring, ?_⟩
    match_scalars
    · field_simp; ring
    · field_simp
  exact (intrinsicInterior_subset hx_riD).1

/-- In finite dimensions, $\mathrm{int}(\overline{\mathrm{conv}}(\mathrm{supp}(\mu))) \subseteq
\mathrm{cc}(\mu)$ for every Borel probability measure $\mu$. -/
theorem interior_closure_convexHull_support_subset_convexCore (μ : Measure E)
    [IsProbabilityMeasure μ] : interior (closure (convexHull ℝ μ.support)) ⊆ convexCore μ :=
  interior_subset_intrinsicInterior.trans
    (intrinsicInterior_closure_convexHull_support_subset_convexCore μ)

/-- Closure identity (Csiszár–Matúš): $\overline{\mathrm{cc}(\mu)} =
\overline{\mathrm{conv}}(\mathrm{supp}(\mu))$ in finite dimensions. -/
theorem closure_convexCore_eq (μ : Measure E) [IsProbabilityMeasure μ] :
    closure (convexCore μ) = closure (convexHull ℝ μ.support) := by
  set K : Set E := closure (convexHull ℝ μ.support)
  refine Subset.antisymm
    (closure_minimal (convexCore_subset_closure_convexHull_support μ) isClosed_closure) ?_
  have hK_conv : Convex ℝ K := (convex_convexHull ℝ μ.support).closure
  obtain ⟨x₀, hx₀⟩ := (((Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)).mono
    (subset_convexHull ℝ μ.support)).mono subset_closure).intrinsicInterior hK_conv
  intro y hy
  have hy_ic : y ∈ intrinsicClosure ℝ K := by rwa [intrinsicClosure_eq_closure ℝ K, closure_closure]
  have hseg : openSegment ℝ x₀ y ⊆ convexCore μ :=
    (hK_conv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hx₀ hy_ic).trans (intrinsicInterior_closure_convexHull_support_subset_convexCore μ)
  exact closure_mono hseg (segment_subset_closure_openSegment (right_mem_segment ℝ x₀ y))

/-- Interior identity (Csiszár–Matúš): $\mathrm{int}(\mathrm{cc}(\mu)) =
\mathrm{int}(\overline{\mathrm{conv}}(\mathrm{supp}(\mu)))$ in finite dimensions. -/
theorem interior_convexCore_eq (μ : Measure E) [IsProbabilityMeasure μ] :
    interior (convexCore μ) = interior (closure (convexHull ℝ μ.support)) :=
  Subset.antisymm (interior_mono (convexCore_subset_closure_convexHull_support μ))
    (interior_maximal (interior_closure_convexHull_support_subset_convexCore μ) isOpen_interior)

/-- Compact-support inclusion $\mathrm{cc}(\mu) \subseteq \mathrm{conv}(\mathrm{supp}(\mu))$. -/
theorem convexCore_subset_convexHull_support_of_isCompact {μ : Measure E} [IsProbabilityMeasure μ]
    (hsupp : IsCompact μ.support) : convexCore μ ⊆ convexHull ℝ μ.support :=
  closure_convexHull_support_eq_of_isCompact hsupp ▸ convexCore_subset_closure_convexHull_support μ

/-- Compact-support closure identity $\overline{\mathrm{cc}(\mu)} =
\mathrm{conv}(\mathrm{supp}(\mu))$. -/
theorem closure_convexCore_eq_convexHull_support_of_isCompact {μ : Measure E}
    [IsProbabilityMeasure μ] (hsupp : IsCompact μ.support) :
    closure (convexCore μ) = convexHull ℝ μ.support := by
  rw [closure_convexCore_eq μ, closure_convexHull_support_eq_of_isCompact hsupp]

/-- Compact-support interior inclusion $\mathrm{int}(\mathrm{conv}(\mathrm{supp}(\mu))) \subseteq
\mathrm{cc}(\mu)$. -/
theorem interior_convexHull_support_subset_convexCore_of_isCompact {μ : Measure E}
    [IsProbabilityMeasure μ] (hsupp : IsCompact μ.support) :
    interior (convexHull ℝ μ.support) ⊆ convexCore μ :=
  closure_convexHull_support_eq_of_isCompact hsupp ▸
    interior_closure_convexHull_support_subset_convexCore μ

/-- Compact-support interior identity $\mathrm{int}(\mathrm{cc}(\mu)) =
\mathrm{int}(\mathrm{conv}(\mathrm{supp}(\mu)))$. -/
theorem interior_convexCore_eq_interior_convexHull_support_of_isCompact {μ : Measure E}
    [IsProbabilityMeasure μ] (hsupp : IsCompact μ.support) :
    interior (convexCore μ) = interior (convexHull ℝ μ.support) := by
  rw [interior_convexCore_eq μ, closure_convexHull_support_eq_of_isCompact hsupp]
end FiniteDimensional
end TopologicalStructure

/-! ### 3. Csiszár–Matúš Theorem 3: Bounded-Density Barycentric Realization -/

section CsiszarMatus
section DensityHelpers
variable {E : Type*} [MeasurableSpace E]
private lemma integrable_of_bounded_density {μ : Measure E} [IsFiniteMeasure μ] {w : E → ℝ} {B : ℝ}
    (hw_meas : Measurable w) (hw_nn : ∀ y, 0 ≤ w y) (hw_le : ∀ y, w y ≤ B) : Integrable w μ :=
  (integrable_const B).mono' hw_meas.aestronglyMeasurable (ae_of_all μ fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hw_nn y)]; exact hw_le y)

private lemma isProbabilityMeasure_withDensity_ofReal {μ : Measure E} {w : E → ℝ}
    (hw_int : Integrable w μ) (hw_nn : ∀ y, 0 ≤ w y) (hint : ∫ y, w y ∂μ = 1) :
    IsProbabilityMeasure (μ.withDensity fun y ↦ ENNReal.ofReal (w y)) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hw_int (ae_of_all μ hw_nn), hint, ENNReal.ofReal_one]⟩

private lemma withDensity_ofReal_le_smul (μ : Measure E) [SFinite μ] {w : E → ℝ} {B : ℝ}
    (hw_le : ∀ y, w y ≤ B) :
    (μ.withDensity fun y ↦ ENNReal.ofReal (w y)) ≤ ENNReal.ofReal B • μ := fun s ↦
  (withDensity_apply' _ s).trans_le ((lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (hw_le y)
    ).trans_eq (by simp))

private lemma integral_withDensity_ofReal_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E) {w : E → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ y, 0 ≤ w y) (g : E → F) :
    ∫ y, g y ∂(μ.withDensity fun y ↦ ENNReal.ofReal (w y)) = ∫ y, w y • g y ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
    (ae_of_all μ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all μ fun y ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (hw_nn y)]

private lemma eLpNorm_rnDeriv_withDensity_ofReal (μ : Measure E) [SigmaFinite μ] {w : E → ℝ}
    (hw_meas : Measurable w) (hw_nn : ∀ y, 0 ≤ w y) :
    eLpNorm ((μ.withDensity fun y ↦ ENNReal.ofReal (w y)).rnDeriv μ) ⊤ μ = eLpNorm w ⊤ μ ∧
      ∀ᵐ y ∂μ, ((μ.withDensity fun y ↦ ENNReal.ofReal (w y)).rnDeriv μ y).toReal = w y := by
  set ν := μ.withDensity fun y ↦ ENNReal.ofReal (w y)
  have hrn : ν.rnDeriv μ =ᵐ[μ] fun y ↦ ENNReal.ofReal (w y) :=
    Measure.rnDeriv_withDensity μ hw_meas.ennreal_ofReal
  refine ⟨?_, hrn.mono fun y hy ↦ by rw [hy, ENNReal.toReal_ofReal (hw_nn y)]⟩
  rw [eLpNorm_exponent_top (Measure.measurable_rnDeriv ν μ).aestronglyMeasurable,
    eLpNorm_exponent_top hw_meas.aestronglyMeasurable, eLpNormEssSup, eLpNormEssSup]
  refine essSup_congr_ae (hrn.mono fun y hy ↦ ?_); dsimp only
  rw [hy, Real.eNorm_eq_ofReal (hw_nn y)]; rfl
end DensityHelpers

section ParametricLaplaceScalar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
private lemma integrableOn_exp_inner_ball (μ : Measure E) [IsFiniteMeasure μ] (R : ℝ) (θ : E) :
    IntegrableOn (fun y : E ↦ Real.exp ⟪θ, y⟫) (ball 0 R) μ := by
  refine (integrable_const (Real.exp (‖θ‖ * R))).mono'
    (by fun_prop : Continuous fun y : E ↦ Real.exp ⟪θ, y⟫).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm θ y).trans
    (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hy).le (norm_nonneg θ)))
end ParametricLaplaceScalar

section ParametricLaplaceHelpers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]
private lemma integrableOn_exp_inner_smul_ball (μ : Measure E) [IsFiniteMeasure μ] (R : ℝ)
    (θ : E) : IntegrableOn (fun y : E ↦ Real.exp ⟪θ, y⟫ • y) (ball 0 R) μ := by
  refine (integrable_const (Real.exp (‖θ‖ * R) * R)).mono'
    (by fun_prop : Continuous fun y : E ↦ Real.exp ⟪θ, y⟫ • y).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  have hyR : ‖y‖ ≤ R := (mem_ball_zero_iff.mp hy).le
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_real_inner_le_norm θ y).trans
    (mul_le_mul_of_nonneg_left hyR (norm_nonneg θ))))) hyR (norm_nonneg y) (Real.exp_pos _).le

private lemma hasFDerivAt_integral_exp_inner_ball (μ : Measure E) [IsFiniteMeasure μ] (R : ℝ)
    (θ₀ : E) : HasFDerivAt (fun θ : E ↦ ∫ y in ball 0 R, Real.exp ⟪θ, y⟫ ∂μ)
      (∫ y in ball 0 R, Real.exp ⟪θ₀, y⟫ • innerSL ℝ y ∂μ) θ₀ := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ.restrict (ball 0 R))
    (F := fun θ y ↦ Real.exp ⟪θ, y⟫) (F' := fun θ y ↦ Real.exp ⟪θ, y⟫ • innerSL ℝ y)
    (s := ball θ₀ 1) (bound := fun _ : E ↦ Real.exp ((‖θ₀‖ + 1) * R) * R)
    (ball_mem_nhds θ₀ zero_lt_one) (Eventually.of_forall fun θ ↦
      (by fun_prop : Continuous fun y : E ↦ Real.exp ⟪θ, y⟫).aestronglyMeasurable)
    (integrableOn_exp_inner_ball μ R θ₀)
    (by fun_prop : Continuous fun y : E ↦ Real.exp ⟪θ₀, y⟫ • innerSL ℝ y).aestronglyMeasurable
    ?_ (integrable_const _) ?_
  · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy θ hθ
    have hyR : ‖y‖ ≤ R := (mem_ball_zero_iff.mp hy).le
    have hθ_norm : ‖θ‖ ≤ ‖θ₀‖ + 1 := by
      have hd : ‖θ - θ₀‖ < 1 := by simpa [dist_eq_norm] using mem_ball.mp hθ
      linarith [norm_le_norm_sub_add θ θ₀]
    have hop : ‖innerSL ℝ y‖ ≤ ‖y‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg y) fun v ↦ abs_real_inner_le_norm y v
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_real_inner_le_norm θ y).trans
      (mul_le_mul hθ_norm hyR (norm_nonneg y) (by positivity)))))
      (hop.trans hyR) (norm_nonneg _) (Real.exp_pos _).le
  · refine ae_of_all _ fun y θ _ ↦ ?_
    have hlin : HasFDerivAt (fun z : E ↦ ⟪z, y⟫) (innerSL ℝ y) θ := by
      rw [show (fun z : E ↦ ⟪z, y⟫) = ⇑(innerSL ℝ y) from funext fun z ↦ real_inner_comm y z]
      exact (innerSL ℝ y).hasFDerivAt
    exact hlin.exp
end ParametricLaplaceHelpers

section OmnidirectionalSphereCap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]
/-- Uniform spherical-cap lower bound under omnidirectional half-space positivity: if $E$ is a
nontrivial finite-dimensional real inner product space and $\mu$ is a Borel probability measure on
$E$ with $\mu(\{y : \langle u, y \rangle > 0\}) > 0$ for every unit vector $u$, then there exist
$R, \varepsilon, \delta > 0$ such that
$\mu(B_R(0) \cap \{y : \langle u, y \rangle \ge \varepsilon\}) \ge \delta$ for all unit vectors $u$.
-/
theorem exists_uniform_ball_cap_measure_pos [Nontrivial E] {μ : Measure E}
    [IsProbabilityMeasure μ] (hpos : ∀ u ∈ sphere (0 : E) 1, 0 < μ {y : E | 0 < ⟪u, y⟫}) :
    ∃ (R ε δ : ℝ), 0 < R ∧ 0 < ε ∧ 0 < δ ∧
      ∀ u ∈ sphere (0 : E) 1, δ ≤ μ.real (ball 0 R ∩ {y : E | ε ≤ ⟪u, y⟫}) := by
  classical
  let A : E → ℕ → Set E := fun u k ↦ {y : E | ‖y‖ < (k : ℝ) + 1 ∧ 2 / ((k : ℝ) + 1) < ⟪u, y⟫}
  have hmono : ∀ u : E, Monotone (A u) := fun u j k hjk y hy ↦ by
    have hjk' : (j : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hjk 1
    exact ⟨hy.1.trans_le hjk',
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hjk').trans_lt hy.2⟩
  have hunion : ∀ u : E, (⋃ k : ℕ, A u k) = {y : E | 0 < ⟪u, y⟫} := fun u ↦ by
    ext y; simp only [mem_iUnion, mem_ofPred_eq, A]
    refine ⟨fun ⟨k, _, hk⟩ ↦ (by positivity : (0 : ℝ) < 2 / ((k : ℝ) + 1)).trans hk, fun hy ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (max ‖y‖ (2 / ⟪u, y⟫))
    have hk1 : max ‖y‖ (2 / ⟪u, y⟫) < (k : ℝ) + 1 := hk.trans (lt_add_one (k : ℝ))
    have hdiv : 2 / ⟪u, y⟫ < (k : ℝ) + 1 := (le_max_right _ _).trans_lt hk1
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    exact ⟨k, (le_max_left _ _).trans_lt hk1,
      by rwa [div_lt_iff₀ hy, mul_comm, ← div_lt_iff₀ hk_pos] at hdiv⟩
  choose k hk using fun (u : sphere (0 : E) 1) ↦ by
    have htend := tendsto_measure_iUnion_atTop (μ := μ) (hmono u.1)
    rw [hunion u.1] at htend; exact (htend.eventually (isOpen_Ioi.mem_nhds (hpos u.1 u.2))).exists
  let Ru : sphere (0 : E) 1 → ℝ := fun u ↦ (k u : ℝ) + 1
  let εu : sphere (0 : E) 1 → ℝ := fun u ↦ 1 / ((k u : ℝ) + 1)
  have hRu_pos : ∀ u, 0 < Ru u := fun _ ↦ by dsimp [Ru]; positivity
  have hεu_pos : ∀ u, 0 < εu u := fun _ ↦ by dsimp [εu]; positivity
  obtain ⟨t, ht_cover⟩ := (isCompact_sphere (0 : E) 1).elim_finite_subcover
    (fun u : sphere (0 : E) 1 ↦ ball u.1 (εu u / Ru u)) (fun _ ↦ isOpen_ball) fun v hv ↦
      mem_iUnion.mpr ⟨⟨v, hv⟩, mem_ball_self (div_pos (hεu_pos _) (hRu_pos _))⟩
  obtain ⟨v₀, hv₀⟩ := (NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1)).mpr zero_le_one
  obtain ⟨u₀, hu₀t, -⟩ := mem_iUnion₂.mp (ht_cover hv₀)
  have ht_ne : t.Nonempty := ⟨u₀, hu₀t⟩
  let R : ℝ := t.sup' ht_ne Ru; let ε : ℝ := t.inf' ht_ne εu
  let δ : ℝ := t.inf' ht_ne fun u ↦ μ.real (A u.1 (k u))
  refine ⟨R, ε, δ, (hRu_pos u₀).trans_le (Finset.le_sup' Ru hu₀t),
    (Finset.lt_inf'_iff ht_ne).mpr fun u _ ↦ hεu_pos u,
    (Finset.lt_inf'_iff ht_ne).mpr fun u _ ↦ ENNReal.toReal_pos (hk u).ne' (measure_ne_top μ _),
    fun v hv ↦ ?_⟩
  obtain ⟨u, hut, hvu⟩ := mem_iUnion₂.mp (ht_cover hv)
  have hsub : A u.1 (k u) ⊆ ball 0 R ∩ {y : E | ε ≤ ⟪v, y⟫} := fun y hy ↦ by
    refine ⟨mem_ball_zero_iff.mpr (hy.1.trans_le (Finset.le_sup' Ru hut)), ?_⟩
    have hdist : ‖v - u.1‖ < εu u / Ru u := by simpa [dist_eq_norm] using mem_ball.mp hvu
    have hcs : |⟪v - u.1, y⟫| ≤ εu u :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_mul hdist.le hy.1.le (norm_nonneg y)
        (div_pos (hεu_pos u) (hRu_pos u)).le).trans_eq (div_mul_cancel₀ (εu u) (hRu_pos u).ne'))
    have hsplit : ⟪v, y⟫ = ⟪u.1, y⟫ + ⟪v - u.1, y⟫ := by rw [inner_sub_left]; ring
    have h2 : 2 * εu u < ⟪u.1, y⟫ := by simpa [εu, div_eq_mul_inv] using hy.2
    change ε ≤ ⟪v, y⟫; linarith [Finset.inf'_le εu hut, (abs_le.mp hcs).1]
  exact (Finset.inf'_le _ hut).trans (measureReal_mono hsub (measure_ne_top μ _))
end OmnidirectionalSphereCap

section OmnidirectionalAndHyperplane
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Bounded truncated exponential tilting density with zero barycenter under omnidirectional
half-space positivity on a nontrivial finite-dimensional real inner product space $E$. -/
theorem exists_omnidirectional_tilted_density [Nontrivial E] {μ : Measure E}
    [IsProbabilityMeasure μ] (hpos : ∀ u ∈ sphere (0 : E) 1, 0 < μ {y : E | 0 < ⟪u, y⟫}) :
    ∃ (w : E → ℝ) (B : ℝ), Measurable w ∧ 0 ≤ B ∧ (∀ y, 0 ≤ w y ∧ w y ≤ B) ∧
      Integrable (fun y : E ↦ w y • y) μ ∧
      IsProbabilityMeasure (μ.withDensity fun y ↦ ENNReal.ofReal (w y)) ∧
      ∫ y, y ∂(μ.withDensity fun y ↦ ENNReal.ofReal (w y)) = 0 := by
  obtain ⟨R, ε, δ, hR, hε, hδ, hcap⟩ := exists_uniform_ball_cap_measure_pos hpos
  let g : E → ℝ := fun θ ↦ ∫ y in ball 0 R, Real.exp ⟪θ, y⟫ ∂μ
  have hg_fderiv := hasFDerivAt_integral_exp_inner_ball μ R
  have hg_cont : Continuous g := Differentiable.continuous fun θ ↦ (hg_fderiv θ).differentiableAt
  have hg_coercive : ∀ θ : E, θ ≠ 0 → δ * Real.exp (ε * ‖θ‖) ≤ g θ := fun θ hθ ↦ by
    have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ; let u : E := ‖θ‖⁻¹ • θ
    have hu : u ∈ sphere (0 : E) 1 := by simp [u, norm_smul, inv_mul_cancel₀ hθ_pos.ne']
    let Su : Set E := ball 0 R ∩ {y : E | ε ≤ ⟪u, y⟫}
    have hSu_meas : MeasurableSet Su := measurableSet_ball.inter
      (measurableSet_le measurable_const (continuous_const.inner continuous_id).measurable)
    calc δ * Real.exp (ε * ‖θ‖) ≤ μ.real Su * Real.exp (ε * ‖θ‖) :=
          mul_le_mul_of_nonneg_right (hcap u hu) (Real.exp_pos _).le
      _ = ∫ _ in Su, Real.exp (ε * ‖θ‖) ∂μ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ y in Su, Real.exp ⟪θ, y⟫ ∂μ := setIntegral_mono_on (integrable_const _)
          ((integrableOn_exp_inner_ball μ R θ).mono_set inter_subset_left) hSu_meas fun y hy ↦ by
            rw [Real.exp_le_exp]
            have hθy : ⟪θ, y⟫ = ‖θ‖ * ⟪u, y⟫ := by
              simp [u, real_inner_smul_left, mul_inv_cancel_left₀ hθ_pos.ne']
            rw [hθy, mul_comm ε]; exact mul_le_mul_of_nonneg_left hy.2 hθ_pos.le
      _ ≤ g θ := setIntegral_mono_set (integrableOn_exp_inner_ball μ R θ)
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) (Eventually.of_forall fun _ h ↦ h.1)
  obtain ⟨u₀, hu₀⟩ := (NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1)).mpr zero_le_one
  have hg0_pos : 0 < g 0 := by
    simpa [g] using (hδ.trans_le (hcap u₀ hu₀)).trans_le
      (measureReal_mono inter_subset_left (measure_ne_top μ _))
  let M₀ : ℝ := max 1 ((Real.log (g 0 / δ) + 1) / ε)
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨θs, _, hθs_min⟩ := (isCompact_closedBall (0 : E) M₀).exists_isMinOn
    ⟨0, mem_closedBall_self hM₀_pos.le⟩ hg_cont.continuousOn
  have hθs_global : IsMinOn g univ θs := fun θ _ ↦ by
    by_cases hθM : ‖θ‖ ≤ M₀
    · exact hθs_min (mem_closedBall_zero_iff.mpr hθM)
    · push Not at hθM; have hθ_ne : θ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hθM; linarith
      have h1 : Real.log (g 0 / δ) + 1 ≤ ε * M₀ := by
        simpa [div_le_iff₀ hε, mul_comm] using le_max_right 1 ((Real.log (g 0 / δ) + 1) / ε)
      have h2 : g 0 / δ < Real.exp (ε * ‖θ‖) := by
        rw [← Real.exp_log (div_pos hg0_pos hδ), Real.exp_lt_exp]
        linarith [mul_lt_mul_of_pos_left hθM hε]
      exact (hθs_min (mem_closedBall_self hM₀_pos.le)).trans
        (((div_lt_iff₀ hδ).mp h2 |>.trans_eq (mul_comm _ _)).le.trans (hg_coercive θ hθ_ne))
  have hfderiv_zero : (∫ y in ball 0 R, Real.exp ⟪θs, y⟫ • innerSL ℝ y ∂μ) = 0 :=
    (hθs_global.isLocalMin univ_mem).hasFDerivAt_eq_zero (hg_fderiv θs)
  have hint_clm : IntegrableOn (fun y : E ↦ Real.exp ⟪θs, y⟫ • innerSL ℝ y) (ball 0 R) μ :=
    ((innerSL ℝ).integrable_comp (integrableOn_exp_inner_smul_ball μ R θs)).congr
      (ae_of_all _ fun y ↦ map_smul (innerSL ℝ) (Real.exp ⟪θs, y⟫) y)
  have hbary_zero : (∫ y in ball 0 R, Real.exp ⟪θs, y⟫ • y ∂μ) = 0 := by
    set m : E := ∫ y in ball 0 R, Real.exp ⟪θs, y⟫ • y ∂μ
    refine inner_self_eq_zero (𝕜 := ℝ).mp ?_
    have hcomm : ⟪m, m⟫ = ∫ y in ball 0 R, (innerSL ℝ m) (Real.exp ⟪θs, y⟫ • y) ∂μ := by
      rw [real_inner_comm]
      exact ((innerSL ℝ m).integral_comp_comm (integrableOn_exp_inner_smul_ball μ R θs)).symm
    have heval := congrArg (fun L : E →L[ℝ] ℝ ↦ L m) hfderiv_zero
    simp only [zero_apply] at heval; rw [ContinuousLinearMap.integral_apply hint_clm m] at heval
    rw [hcomm, ← heval]
    exact setIntegral_congr_fun measurableSet_ball fun y _ ↦ by
      rw [smul_apply, innerSL_apply_apply ℝ, innerSL_apply_apply ℝ, real_inner_smul_right,
        smul_eq_mul, real_inner_comm y m]
  have hμR_ne : NeZero (μ.restrict (ball 0 R)) := ⟨fun h0 ↦ hg0_pos.ne' (by simp [g, h0])⟩
  have hZ_pos : 0 < g θs := integral_exp_pos (integrableOn_exp_inner_ball μ R θs)
  let Z : ℝ := g θs; let B : ℝ := Z⁻¹ * Real.exp (‖θs‖ * R)
  let w : E → ℝ := (ball 0 R).indicator fun y ↦ Z⁻¹ * Real.exp ⟪θs, y⟫
  have hw_meas : Measurable w :=
    (by fun_prop : Continuous fun y : E ↦ Z⁻¹ * Real.exp ⟪θs, y⟫).measurable.indicator
      measurableSet_ball
  have hB_nn : 0 ≤ B := by positivity
  have hw_bounds : ∀ y, 0 ≤ w y ∧ w y ≤ B := fun y ↦ by
    by_cases hy : y ∈ ball (0 : E) R
    · simp only [w, indicator_of_mem hy]
      exact ⟨by positivity, mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((le_abs_self _).trans
        ((abs_real_inner_le_norm θs y).trans
          (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hy).le (norm_nonneg θs)))))
        (by positivity)⟩
    · simp [w, indicator_of_notMem hy, hB_nn]
  have hw_smul_int : Integrable (fun y : E ↦ w y • y) μ := by
    refine (integrable_const (B * R)).mono'
      (hw_meas.aestronglyMeasurable.smul continuous_id.aestronglyMeasurable)
      (ae_of_all μ fun y ↦ ?_)
    by_cases hy : y ∈ ball (0 : E) R
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_bounds y).1]
      exact mul_le_mul (hw_bounds y).2 (mem_ball_zero_iff.mp hy).le (norm_nonneg y) hB_nn
    · simp [w, indicator_of_notMem hy, mul_nonneg hB_nn hR.le]
  have hprob : IsProbabilityMeasure (μ.withDensity fun y ↦ ENNReal.ofReal (w y)) :=
    isProbabilityMeasure_withDensity_ofReal
      (integrable_of_bounded_density hw_meas (fun y ↦ (hw_bounds y).1) (fun y ↦ (hw_bounds y).2))
      (fun y ↦ (hw_bounds y).1) (by
        dsimp only [w]; rw [integral_indicator measurableSet_ball, integral_const_mul]
        exact inv_mul_cancel₀ hZ_pos.ne')
  have hint_zero : ∫ y, y ∂(μ.withDensity fun y ↦ ENNReal.ofReal (w y)) = 0 := by
    rw [integral_withDensity_ofReal_eq μ hw_meas (fun y ↦ (hw_bounds y).1)]
    have hEq : (fun y : E ↦ w y • y) =
        (ball 0 R).indicator (fun y ↦ Z⁻¹ • (Real.exp ⟪θs, y⟫ • y)) := by
      ext y; by_cases hy : y ∈ ball (0 : E) R <;> simp [w, hy, mul_smul]
    rw [hEq, integral_indicator measurableSet_ball, integral_smul, hbary_zero, smul_zero]
  exact ⟨w, B, hw_meas, hB_nn, hw_bounds, hw_smul_int, hprob, hint_zero⟩

private lemma hyperplane_cond_mem_convexCore_zero {μ : Measure E} [IsProbabilityMeasure μ]
    (h0 : (0 : E) ∈ convexCore μ) {u : E} (hu_sph : u ∈ sphere (0 : E) 1)
    (hu_zero : μ {y : E | 0 < ⟪u, y⟫} = 0) :
    let H : Submodule ℝ E := LinearMap.ker (innerSL ℝ u).toLinearMap
    μ (H : Set E) ≠ 0 ∧ Module.finrank ℝ H < Module.finrank ℝ E ∧
      ∃ P : E →L[ℝ] H, (∀ {y : E}, y ∈ H → (P y : E) = y) ∧
        IsProbabilityMeasure (((μ (H : Set E))⁻¹ • μ.restrict (H : Set E)).map P) ∧
        (0 : H) ∈ convexCore (((μ (H : Set E))⁻¹ • μ.restrict (H : Set E)).map P) := by
  intro H; have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_sph
  have hu_inner : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  have hH_mem : ∀ y : E, y ∈ H ↔ ⟪u, y⟫ = 0 := fun _ ↦ Iff.rfl
  have hH_meas : MeasurableSet (H : Set E) := H.isClosed_of_finiteDimensional.measurableSet
  have hH_ne_top_sub : H ≠ ⊤ := fun htop ↦
    one_ne_zero (hu_inner ▸ (hH_mem u).mp (htop ▸ Submodule.mem_top))
  let Uneg : Set E := {y : E | ⟪u, y⟫ < 0}
  have hUneg_meas : MeasurableSet Uneg :=
    measurableSet_lt (continuous_const.inner continuous_id).measurable measurable_const
  have hUneg_conv : Convex ℝ Uneg := (convex_Iio (0 : ℝ)).linear_preimage (innerSL ℝ u).toLinearMap
  have hUneg_H_one : μ (Uneg ∪ (H : Set E)) = 1 := by
    rw [← prob_compl_eq_zero_iff (hUneg_meas.union hH_meas)]
    have hcompl : (Uneg ∪ (H : Set E))ᶜ = {y : E | 0 < ⟪u, y⟫} := by
      ext y; simp only [mem_compl_iff, mem_union, SetLike.mem_coe, hH_mem, Uneg, mem_ofPred_eq,
        not_or]
      exact ⟨fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2),
        fun h ↦ ⟨not_lt_of_gt h, h.ne'⟩⟩
    rwa [hcompl]
  have hdisj_Uneg_H : Disjoint Uneg (H : Set E) :=
    Set.disjoint_left.mpr fun y hy1 hy2 ↦ (ne_of_lt hy1) ((hH_mem y).mp hy2)
  have hH_pos : μ (H : Set E) ≠ 0 := fun hH0 ↦ by
    rw [measure_union hdisj_Uneg_H hH_meas, hH0, add_zero] at hUneg_H_one
    have h0_in := mem_convexCore_iff.mp h0 Uneg hUneg_conv hUneg_meas hUneg_H_one
    simp [Uneg] at h0_in
  have hH_fin : μ (H : Set E) ≠ ⊤ := measure_ne_top μ _
  let P : E →L[ℝ] H := (ContinuousLinearMap.id ℝ E - (innerSL ℝ u).smulRight u).codRestrict H
    fun y ↦ by rw [hH_mem]; simp [inner_sub_right, real_inner_smul_right, hu_norm]
  have hP_coe : ∀ {y : E}, y ∈ H → (P y : E) = y := fun {y} hy ↦ by
    change y - ⟪u, y⟫ • u = y; rw [(hH_mem y).mp hy, zero_smul, sub_zero]
  let μH : Measure E := (μ (H : Set E))⁻¹ • μ.restrict (H : Set E)
  have hμH_prob : IsProbabilityMeasure μH := ⟨by simp [μH, ENNReal.inv_mul_cancel hH_pos hH_fin]⟩
  let ν : Measure H := μH.map P
  refine ⟨hH_pos, Submodule.finrank_lt hH_ne_top_sub, P, hP_coe,
    (Measure.isProbabilityMeasure_map_iff P.measurable.aemeasurable).mpr hμH_prob, ?_⟩
  rw [mem_convexCore_iff]; intro C₀ hC₀ hC₀m hC₀ν
  have himg_eq : ((↑) : H → E) '' C₀ = P ⁻¹' C₀ ∩ (H : Set E) := by
    ext y; simp only [mem_image, mem_inter_iff, mem_preimage, SetLike.mem_coe]
    refine ⟨?_, fun ⟨hyP, hyH⟩ ↦ ⟨P y, hyP, hP_coe hyH⟩⟩
    rintro ⟨z, hz, rfl⟩; have hPz : P (z : E) = z := Subtype.ext (hP_coe z.2)
    rw [hPz]; exact ⟨hz, z.2⟩
  have himg_meas : MeasurableSet (((↑) : H → E) '' C₀) :=
    himg_eq ▸ (hC₀m.preimage P.measurable).inter hH_meas
  have himg_μ : μ (((↑) : H → E) '' C₀) = μ (H : Set E) := by
    have h1 : (μ (H : Set E))⁻¹ * μ (P ⁻¹' C₀ ∩ (H : Set E)) = 1 := by
      simpa [ν, μH, Measure.map_apply P.measurable hC₀m,
        Measure.restrict_apply (hC₀m.preimage P.measurable)] using hC₀ν
    rw [himg_eq, ← mul_one (μ (H : Set E)), ← h1, ← mul_assoc,
      ENNReal.mul_inv_cancel hH_pos hH_fin, one_mul]
  let C : Set E := ((↑) : H → E) '' C₀ ∪ Uneg
  have hmix : ∀ {z : H} {y : E} {a b : ℝ}, z ∈ C₀ → y ∈ Uneg → 0 ≤ b → a + b = 1 →
      a • (z : E) + b • y ∈ C := fun {z y a b} hz hy hb hab ↦ by
    rcases hb.eq_or_lt with rfl | hb_pos
    · rw [add_zero] at hab; subst hab; rw [one_smul, zero_smul, add_zero]; exact Or.inl ⟨z, hz, rfl⟩
    · refine Or.inr ?_; change ⟪u, a • (z : E) + b • y⟫ < 0
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, (hH_mem z).mp z.2,
        mul_zero, zero_add]
      exact mul_neg_of_pos_of_neg hb_pos hy
  have hC_conv : Convex ℝ C := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    rcases hy₁ with ⟨z₁, hz₁, rfl⟩ | hy₁_neg <;> rcases hy₂ with ⟨z₂, hz₂, rfl⟩ | hy₂_neg
    · exact Or.inl ⟨a • z₁ + b • z₂, hC₀ hz₁ hz₂ ha hb hab, by simp⟩
    · exact hmix hz₁ hy₂_neg hb hab
    · rw [add_comm]; exact hmix hz₂ hy₁_neg ha (add_comm a b ▸ hab)
    · exact Or.inr (hUneg_conv hy₁_neg hy₂_neg ha hb hab)
  have hdisj_C : Disjoint (((↑) : H → E) '' C₀) Uneg :=
    Set.disjoint_left.mpr fun y ⟨z, _, hyz⟩ hy_neg ↦ (ne_of_lt hy_neg) (hyz ▸ (hH_mem z).mp z.2)
  have hC_μ : μ C = 1 := by
    rw [measure_union hdisj_C hUneg_meas, himg_μ, add_comm,
      ← measure_union hdisj_Uneg_H hH_meas, hUneg_H_one]
  rcases mem_convexCore_iff.mp h0 C hC_conv (himg_meas.union hUneg_meas) hC_μ with
      ⟨z, hz, hz0⟩ | h0_neg
  · exact (Subtype.ext hz0 : z = 0) ▸ hz
  · simp [Uneg] at h0_neg
end OmnidirectionalAndHyperplane

section InductionAndTheorem
private lemma exists_bounded_density_barycenter_zero_aux :
    ∀ (d : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E], Module.finrank ℝ E = d →
      ∀ {μ : Measure E} [IsProbabilityMeasure μ], (0 : E) ∈ convexCore μ →
      ∃ (w : E → ℝ) (B : ℝ), Measurable w ∧ 0 ≤ B ∧ (∀ y, 0 ≤ w y ∧ w y ≤ B) ∧
        Integrable (fun y : E ↦ w y • y) μ ∧
        IsProbabilityMeasure (μ.withDensity fun y ↦ ENNReal.ofReal (w y)) ∧
        ∫ y, y ∂(μ.withDensity fun y ↦ ENNReal.ofReal (w y)) = 0 := by
  intro d; induction d using Nat.strong_induction_on with | _ d ih =>
  intro E _ _ _ _ _ hd μ _ h0
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hsub : Subsingleton E := Module.finrank_zero_iff.mp hd
    refine ⟨fun _ ↦ 1, 1, measurable_const, zero_le_one, fun _ ↦ ⟨zero_le_one, le_rfl⟩, ?_,
      by simpa using (inferInstance : IsProbabilityMeasure μ), Subsingleton.elim _ _⟩
    rw [Subsingleton.elim (fun y : E ↦ (1 : ℝ) • y) 0]; exact integrable_zero E E μ
  · have h_nontriv : Nontrivial E := Module.nontrivial_of_finrank_pos (hd ▸ hd_pos)
    by_cases hpos : ∀ u ∈ sphere (0 : E) 1, 0 < μ {y : E | 0 < ⟪u, y⟫}
    · exact exists_omnidirectional_tilted_density hpos
    · push Not at hpos; obtain ⟨u, hu_sph, hu_le⟩ := hpos
      have hcond := hyperplane_cond_mem_convexCore_zero h0 hu_sph (nonpos_iff_eq_zero.mp hu_le)
      set H : Submodule ℝ E := LinearMap.ker (innerSL ℝ u).toLinearMap
      rcases hcond with ⟨hH_pos, hdim_lt, P, hP_coe, hν_prob, h0_ν⟩
      have hH_meas : MeasurableSet (H : Set E) := H.isClosed_of_finiteDimensional.measurableSet
      have hH_fin : μ (H : Set E) ≠ ⊤ := measure_ne_top μ _
      set μH : Measure E := (μ (H : Set E))⁻¹ • μ.restrict (H : Set E)
      set ν : Measure H := μH.map P
      obtain ⟨w₀, B₀, hw₀_meas, hB₀_nn, hw₀_bounds, hw₀_smul_int, hν₀_prob, hν₀_zero⟩ :=
        ih (Module.finrank ℝ H) (hd ▸ hdim_lt) rfl h0_ν
      have hH_real_pos : 0 < μ.real (H : Set E) := ENNReal.toReal_pos hH_pos hH_fin
      let cH : ℝ := (μ.real (H : Set E))⁻¹; have hcH_pos : 0 < cH := inv_pos.mpr hH_real_pos
      let w : E → ℝ := (H : Set E).indicator fun y ↦ cH * w₀ (P y); let B : ℝ := cH * B₀
      have hw_meas : Measurable w := ((hw₀_meas.comp P.measurable).const_mul cH).indicator hH_meas
      have hB_nn : 0 ≤ B := mul_nonneg hcH_pos.le hB₀_nn
      have hw_bounds : ∀ y, 0 ≤ w y ∧ w y ≤ B := fun y ↦ by
        by_cases hy : y ∈ (H : Set E)
        · simp only [w, indicator_of_mem hy]
          exact ⟨mul_nonneg hcH_pos.le (hw₀_bounds (P y)).1,
            mul_le_mul_of_nonneg_left (hw₀_bounds (P y)).2 hcH_pos.le⟩
        · simp [w, indicator_of_notMem hy, hB_nn]
      have haestr : AEStronglyMeasurable (fun z : H ↦ w₀ z • H.subtypeL z) ν :=
        hw₀_meas.aestronglyMeasurable.smul H.subtypeL.continuous.aestronglyMeasurable
      have hint_μH : Integrable (fun y : E ↦ w₀ (P y) • H.subtypeL (P y)) μH :=
        (integrable_map_measure haestr P.measurable.aemeasurable).mp
          (by simpa only [map_smul] using H.subtypeL.integrable_comp hw₀_smul_int)
      have hw_smul_eq : (fun y : E ↦ w y • y) =
          (H : Set E).indicator fun y ↦ cH • (w₀ (P y) • H.subtypeL (P y)) := by
        ext y; by_cases hy : y ∈ (H : Set E)
        · dsimp only [w]
          rw [indicator_of_mem hy, indicator_of_mem hy, mul_smul, Submodule.subtypeL_apply,
            hP_coe hy]
        · simp [w, hy]
      have hw_smul_int : Integrable (fun y : E ↦ w y • y) μ := by
        rw [hw_smul_eq, integrable_indicator_iff hH_meas, IntegrableOn]
        have hres : μ.restrict (H : Set E) = μ (H : Set E) • μH := by
          dsimp only [μH]; rw [smul_smul, ENNReal.mul_inv_cancel hH_pos hH_fin, one_smul]
        rw [hres]; exact (hint_μH.smul cH).smul_measure hH_fin
      have hprob_w : IsProbabilityMeasure (μ.withDensity fun y ↦ ENNReal.ofReal (w y)) := by
        refine ⟨?_⟩; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        have hind_eq : (fun y : E ↦ ENNReal.ofReal (w y)) =
            (H : Set E).indicator fun y ↦ (μ (H : Set E))⁻¹ * ENNReal.ofReal (w₀ (P y)) := by
          ext y; by_cases hy : y ∈ (H : Set E)
          · dsimp only [w, cH]
            rw [indicator_of_mem hy, indicator_of_mem hy, ENNReal.ofReal_mul hcH_pos.le,
              ENNReal.ofReal_inv_of_pos hH_real_pos, measureReal_def, ENNReal.ofReal_toReal hH_fin]
          · simp [w, hy]
        rw [hind_eq, lintegral_indicator hH_meas, lintegral_const_mul (μ (H : Set E))⁻¹
            (f := fun y ↦ ENNReal.ofReal (w₀ (P y))) (hw₀_meas.ennreal_ofReal.comp P.measurable),
          ← smul_eq_mul, ← lintegral_smul_measure,
          ← lintegral_map hw₀_meas.ennreal_ofReal P.measurable]
        simpa [withDensity_apply _ MeasurableSet.univ] using hν₀_prob.measure_univ
      have hint_w : ∫ y, y ∂(μ.withDensity fun y ↦ ENNReal.ofReal (w y)) = 0 := by
        rw [integral_withDensity_ofReal_eq μ hw_meas (fun y ↦ (hw_bounds y).1), hw_smul_eq,
          integral_indicator hH_meas]
        have hsmul : ∫ y in (H : Set E), cH • (w₀ (P y) • H.subtypeL (P y)) ∂μ =
            ∫ y, w₀ (P y) • H.subtypeL (P y) ∂μH := by
          rw [integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def, integral_smul]
        have hsubL : ∫ z, w₀ z • H.subtypeL z ∂ν = H.subtypeL (∫ z, w₀ z • z ∂ν) := by
          rw [← H.subtypeL.integral_comp_comm hw₀_smul_int]
          exact integral_congr_ae (ae_of_all ν fun z ↦ (map_smul H.subtypeL (w₀ z) z).symm)
        rw [hsmul, ← integral_map P.measurable.aemeasurable haestr, hsubL,
          ← integral_withDensity_ofReal_eq ν hw₀_meas (fun z ↦ (hw₀_bounds z).1),
          hν₀_zero, map_zero]
      exact ⟨w, B, hw_meas, hB_nn, hw_bounds, hw_smul_int, hprob_w, hint_w⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Bounded-density barycentric realization in the convex core (Csiszár–Matúš): for any Borel
probability measure $\mu$ on a finite-dimensional real inner product space $E$ with integrable
identity and $x \in \mathrm{cc}(\mu)$, there exist a measurable density $w : E \to \mathbb{R}$ and
$L > 0$ with $0 \le w < L$, $\lVert w \rVert_{L^\infty(\mu)} < L$, and barycenter $x$ under
$\mu.\mathrm{withDensity}(\mathrm{ENNReal.ofReal} \circ w)$. -/
theorem exists_bounded_density_integral_id_eq_of_mem_convexCore {μ : Measure E}
    [IsProbabilityMeasure μ] (hμ : Integrable (id : E → E) μ) {x : E} (hx : x ∈ convexCore μ) :
    ∃ (w : E → ℝ) (L : ℝ), Measurable w ∧ 0 < L ∧ (∀ y, 0 ≤ w y ∧ w y < L) ∧
      eLpNorm w ⊤ μ < ENNReal.ofReal L ∧
      IsProbabilityMeasure (μ.withDensity fun y ↦ ENNReal.ofReal (w y)) ∧
      Integrable (id : E → E) (μ.withDensity fun y ↦ ENNReal.ofReal (w y)) ∧
      ∫ y, y ∂(μ.withDensity fun y ↦ ENNReal.ofReal (w y)) = x := by
  let μ₀ : Measure E := μ.map fun y ↦ y - x
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_sub_const x).aemeasurable).mpr inferInstance
  obtain ⟨w₀, B, hw₀_meas, hB_nn, hw₀_bounds, _, hν₀_prob, hν₀_zero⟩ :=
    exists_bounded_density_barycenter_zero_aux (Module.finrank ℝ E) rfl
      ((mem_convexCore_map_sub_const_iff μ x).mpr hx)
  let w : E → ℝ := fun y ↦ w₀ (y - x); let L : ℝ := B + 1
  have hw_meas : Measurable w := hw₀_meas.comp (measurable_sub_const x)
  have hL_pos : 0 < L := by linarith
  have hw_lt : ∀ y, 0 ≤ w y ∧ w y < L := fun y ↦
    ⟨(hw₀_bounds (y - x)).1, (hw₀_bounds (y - x)).2.trans_lt (lt_add_one B)⟩
  have heLp : eLpNorm w ⊤ μ < ENNReal.ofReal L := by
    rw [eLpNorm_exponent_top hw_meas.aestronglyMeasurable]
    exact (eLpNormEssSup_le_of_ae_bound (ae_of_all μ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw₀_bounds (y - x)).1]
      exact (hw₀_bounds (y - x)).2)).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff hL_pos).mpr (lt_add_one B))
  let ν : Measure E := μ.withDensity fun y ↦ ENNReal.ofReal (w y)
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change ∫⁻ y, ENNReal.ofReal (w₀ (y - x)) ∂μ = 1
    rw [← lintegral_map hw₀_meas.ennreal_ofReal (measurable_sub_const x)]
    simpa [withDensity_apply _ MeasurableSet.univ] using hν₀_prob.measure_univ
  have hν_int : Integrable (id : E → E) ν := (hμ.smul_measure ENNReal.ofReal_ne_top).mono_measure
    (withDensity_ofReal_le_smul μ fun y ↦ (hw₀_bounds (y - x)).2)
  have hν_sub_zero : ∫ y, (y - x) ∂ν = 0 := by
    rw [integral_withDensity_ofReal_eq μ hw_meas (fun y ↦ (hw₀_bounds (y - x)).1)]
    have haestr : AEStronglyMeasurable (fun z : E ↦ w₀ z • z) μ₀ :=
      hw₀_meas.aestronglyMeasurable.smul continuous_id.aestronglyMeasurable
    change ∫ y, w₀ (y - x) • (y - x) ∂μ = 0
    rw [← integral_map (measurable_sub_const x).aemeasurable haestr,
      ← integral_withDensity_ofReal_eq μ₀ hw₀_meas (fun z ↦ (hw₀_bounds z).1), hν₀_zero]
  have hν_bary : ∫ y, y ∂ν = x := by
    have hν_int' : Integrable (fun y : E ↦ y) ν := hν_int
    rwa [integral_sub hν_int' (integrable_const x), integral_const, probReal_univ, one_smul,
      sub_eq_zero] at hν_sub_zero
  exact ⟨w, L, hw_meas, hL_pos, hw_lt, heLp, hν_prob, hν_int, hν_bary⟩

/-- Csiszár–Matúš bounded-density barycentric realization (Csiszár & Matúš, *Studia Sci. Math.
Hungar.* **38** (2001)): if $\mu$ is a Borel probability measure with integrable identity on a
finite-dimensional real inner product space $E$ and $x \in \mathrm{cc}(\mu)$, then there exist a
Borel probability measure $\nu \ll \mu$ and $L > 0$ with integrable identity,
$\int_E y\,\mathrm{d}\nu(y) = x$, $\lVert \mathrm{d}\nu / \mathrm{d}\mu \rVert_{L^\infty(\mu)} < L$,
and $(\mathrm{d}\nu / \mathrm{d}\mu)(y) < L$ for $\mu$-almost every $y \in E$. -/
theorem exists_absolutelyContinuous_integral_id_eq_of_mem_convexCore {μ : Measure E}
    [IsProbabilityMeasure μ] (hμ : Integrable (id : E → E) μ) {x : E} (hx : x ∈ convexCore μ) :
    ∃ (ν : Measure E) (L : ℝ), IsProbabilityMeasure ν ∧ ν ≪ μ ∧
      Integrable (id : E → E) ν ∧ ∫ y, y ∂ν = x ∧ 0 < L ∧
      eLpNorm (ν.rnDeriv μ) ⊤ μ < ENNReal.ofReal L ∧ ∀ᵐ y ∂μ, (ν.rnDeriv μ y).toReal < L := by
  obtain ⟨w, L, hw_meas, hL_pos, hw_lt, heLp_w, hν_prob, hν_int, hν_bary⟩ :=
    exists_bounded_density_integral_id_eq_of_mem_convexCore hμ hx
  obtain ⟨heLp_eq, hrn_eq⟩ := eLpNorm_rnDeriv_withDensity_ofReal μ hw_meas fun y ↦ (hw_lt y).1
  exact ⟨_, L, hν_prob, withDensity_absolutelyContinuous μ _, hν_int, hν_bary, hL_pos,
    heLp_eq ▸ heLp_w, hrn_eq.mono fun y hy ↦ hy ▸ (hw_lt y).2⟩
end InductionAndTheorem
end CsiszarMatus

/-! ### 4. Uniform Compact-Interior Bound and Concave Lower Bound -/

section UniformAndConcaveBounds
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Uniform bounded-density barycentric realization on compact subsets
$M \subseteq \mathrm{int}(\overline{\mathrm{conv}}(\mathrm{supp}(\mu)))$: there exists $L_M > 0$
such that every $x \in M$ admits a Borel probability measure $\beta_x \ll \mu$ with integrable
identity, $\int_E y\,\mathrm{d}\beta_x(y) = x$, and $\mu$-essentially bounded Radon–Nikodym
derivative $\le L_M$. -/
theorem exists_uniform_absolutelyContinuous_integral_id_eq_of_isCompact_subset_interior
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : Integrable (id : E → E) μ) {M : Set E}
    (hM : IsCompact M) (hMK : M ⊆ interior (closure (convexHull ℝ μ.support))) :
    ∃ L_M : ℝ, 0 < L_M ∧ ∀ x ∈ M, ∃ β : Measure E, IsProbabilityMeasure β ∧ β ≪ μ ∧
      Integrable (id : E → E) β ∧ ∫ y, y ∂β = x ∧
      eLpNorm (β.rnDeriv μ) ⊤ μ ≤ ENNReal.ofReal L_M ∧ ∀ᵐ y ∂μ, (β.rnDeriv μ y).toReal ≤ L_M := by
  classical
  rcases M.eq_empty_or_nonempty with rfl | hM_ne
  · exact ⟨1, zero_lt_one, fun _ hx ↦ False.elim hx⟩
  choose b hb_mem hb_sub using fun (z : M) ↦
    exists_mem_interior_convexHull_affineBasis (isOpen_interior.mem_nhds (hMK z.2))
  obtain ⟨t, ht_cover⟩ := hM.elim_finite_subcover
    (fun z : M ↦ interior (convexHull ℝ (range (b z)))) (fun _ ↦ isOpen_interior) fun x hx ↦
      mem_iUnion.mpr ⟨⟨x, hx⟩, hb_mem ⟨x, hx⟩⟩
  obtain ⟨x₀, hx₀M⟩ := hM_ne; obtain ⟨z₀, hz₀t, -⟩ := mem_iUnion₂.mp (ht_cover hx₀M)
  let F : Finset E := t.biUnion fun z ↦ Finset.univ.image (b z)
  have hF_ne : F.Nonempty :=
    ⟨b z₀ 0, Finset.mem_biUnion.mpr ⟨z₀, hz₀t, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩⟩
  have hF_sub_cc : (F : Set E) ⊆ convexCore μ := by
    refine Subset.trans (fun a ha ↦ ?_) (interior_closure_convexHull_support_subset_convexCore μ)
    rw [Finset.mem_coe, Finset.mem_biUnion] at ha
    obtain ⟨z, _, haz⟩ := ha; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp haz
    exact hb_sub z (subset_convexHull ℝ (range (b z)) (mem_range_self i))
  have hM_sub_convF : M ⊆ convexHull ℝ (F : Set E) := fun x hx ↦ by
    obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.mp (ht_cover hx)
    have hrange_sub : range (b z) ⊆ (F : Set E) := by
      rintro _ ⟨i, rfl⟩
      exact Finset.mem_coe.mpr
        (Finset.mem_biUnion.mpr ⟨z, hzt, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    exact convexHull_mono hrange_sub (interior_subset hxz)
  choose wF LF hwF_meas hLF_pos hwF_lt _ hνF_prob _ hνF_bary using
    fun (a : F) ↦ exists_bounded_density_integral_id_eq_of_mem_convexCore hμ (hF_sub_cc a.2)
  have hFsub_ne : (Finset.univ : Finset F).Nonempty :=
    ⟨⟨hF_ne.choose, hF_ne.choose_spec⟩, Finset.mem_univ _⟩
  let L_M : ℝ := Finset.univ.sup' hFsub_ne LF
  refine ⟨L_M, (hLF_pos hFsub_ne.choose).trans_le (Finset.le_sup' LF (Finset.mem_univ _)),
    fun x hxM ↦ ?_⟩
  have hx_conv : x ∈ convexHull ℝ (F : Set E) := hM_sub_convF hxM
  simp only [F.convexHull_eq, mem_ofPred_eq] at hx_conv
  obtain ⟨α, hα_nn, hα_sum, hα_cm⟩ := hx_conv; rw [F.centerMass_eq_of_sum_1 id hα_sum] at hα_cm
  let wx : E → ℝ := fun y ↦ ∑ a : F, α a.1 * wF a y
  have hwx_meas : Measurable wx :=
    Finset.measurable_sum Finset.univ fun a _ ↦ (hwF_meas a).const_mul (α a.1)
  have hwx_nn : ∀ y, 0 ≤ wx y := fun y ↦
    Finset.sum_nonneg fun a _ ↦ mul_nonneg (hα_nn a.1 a.2) (hwF_lt a y).1
  have hwx_le : ∀ y, wx y ≤ L_M := fun y ↦ by
    calc wx y ≤ ∑ a : F, α a.1 * L_M := Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left
            ((hwF_lt a y).2.le.trans (Finset.le_sup' LF (Finset.mem_univ a))) (hα_nn a.1 a.2)
      _ = L_M := by rw [← Finset.sum_mul, Finset.sum_coe_sort F α, hα_sum, one_mul]
  let β : Measure E := μ.withDensity fun y ↦ ENNReal.ofReal (wx y)
  have hwx_int_a : ∀ a : F, Integrable (wF a) μ := fun a ↦
    integrable_of_bounded_density (hwF_meas a) (fun y ↦ (hwF_lt a y).1) (fun y ↦ (hwF_lt a y).2.le)
  have hint_a : ∀ a : F, ∫ y, wF a y ∂μ = 1 := fun a ↦ by
    have h1 : ∫⁻ y, ENNReal.ofReal (wF a y) ∂μ = 1 := by
      simpa [withDensity_apply _ MeasurableSet.univ] using (hνF_prob a).measure_univ
    rw [← ofReal_integral_eq_lintegral_ofReal (hwx_int_a a)
      (ae_of_all μ fun y ↦ (hwF_lt a y).1)] at h1
    simpa [ENNReal.toReal_ofReal (integral_nonneg fun y ↦ (hwF_lt a y).1)] using
      congrArg ENNReal.toReal h1
  have hβ_prob : IsProbabilityMeasure β :=
    isProbabilityMeasure_withDensity_ofReal
      (integrable_finsetSum Finset.univ fun a _ ↦ (hwx_int_a a).const_mul (α a.1)) hwx_nn (by
        dsimp only [wx]
        rw [integral_finsetSum Finset.univ fun a _ ↦ (hwx_int_a a).const_mul (α a.1)]
        simp_rw [integral_const_mul, hint_a, mul_one]; rw [Finset.sum_coe_sort F α, hα_sum])
  have hβ_int : Integrable (id : E → E) β :=
    (hμ.smul_measure ENNReal.ofReal_ne_top).mono_measure (withDensity_ofReal_le_smul μ hwx_le)
  have hint_a_id : ∀ a : F, Integrable (fun y : E ↦ wF a y • y) μ := fun a ↦
    (hμ.norm.const_mul (LF a)).mono'
      ((hwF_meas a).aestronglyMeasurable.smul continuous_id.aestronglyMeasurable)
      (ae_of_all μ fun y ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hwF_lt a y).1]
        exact mul_le_mul_of_nonneg_right (hwF_lt a y).2.le (norm_nonneg y))
  have hβ_bary : ∫ y, y ∂β = x := by
    rw [integral_withDensity_ofReal_eq μ hwx_meas hwx_nn]
    have hEq : (fun y : E ↦ wx y • y) = fun y ↦ ∑ a : F, α a.1 • (wF a y • y) := funext fun y ↦ by
      rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun a _ ↦ mul_smul (α a.1) (wF a y) y
    rw [hEq, integral_finsetSum Finset.univ (f := fun (a : F) (y : E) ↦ α a.1 • (wF a y • y))
      fun a _ ↦ (hint_a_id a).smul (α a.1)]
    have hbary_a : ∀ a : F, ∫ y, wF a y • y ∂μ = a.1 := fun a ↦ by
      simpa [← integral_withDensity_ofReal_eq μ (hwF_meas a) (fun y ↦ (hwF_lt a y).1)] using
        hνF_bary a
    simp_rw [integral_smul, hbary_a]; rwa [Finset.sum_coe_sort F (fun a ↦ α a • a)]
  obtain ⟨heLp_eq, hrn_eq⟩ := eLpNorm_rnDeriv_withDensity_ofReal μ hwx_meas hwx_nn
  have heLp_wx : eLpNorm wx ⊤ μ ≤ ENNReal.ofReal L_M := by
    rw [eLpNorm_exponent_top hwx_meas.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound (ae_of_all μ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hwx_nn y)]; exact hwx_le y)
  exact ⟨β, hβ_prob, withDensity_absolutelyContinuous μ _, hβ_int, hβ_bary, heLp_eq ▸ heLp_wx,
    hrn_eq.mono fun y hy ↦ hy ▸ hwx_le y⟩
end UniformAndConcaveBounds

section DeterministicConcaveLowerBound
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Deterministic concave lower bound from a bounded-density barycentric realization: if
$K = \overline{\mathrm{conv}}(\mathrm{supp}(\mu))$, $\varphi : E \to \mathbb{R}$ is concave on $K$,
$\mu$-integrable on $K$, and bounded above on $K$ by $A$, and $x \in \mathrm{int}(K)$ admits a
probability measure $\beta \ll \mu$ with integrable identity, $\int_E y\,\mathrm{d}\beta(y) = x$,
and $(\mathrm{d}\beta / \mathrm{d}\mu)(y) \le L$ $\mu$-a.e., then
$\varphi(x) \ge A - L (A - \int_K \varphi\,\mathrm{d}\mu)$. -/
theorem le_apply_of_concaveOn_of_rnDeriv_le {μ β : Measure E} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure β] (hβμ : β ≪ μ) (hβ_int : Integrable (id : E → E) β)
    {x : E} (hx_bary : ∫ y, y ∂β = x)
    (hx_int : x ∈ interior (closure (convexHull ℝ μ.support))) {L A : ℝ}
    (hrn : ∀ᵐ y ∂μ, (β.rnDeriv μ y).toReal ≤ L) {φ : E → ℝ}
    (hφ_conc : ConcaveOn ℝ (closure (convexHull ℝ μ.support)) φ)
    (hφ_int : IntegrableOn φ (closure (convexHull ℝ μ.support)) μ)
    (hφ_le : ∀ y ∈ closure (convexHull ℝ μ.support), φ y ≤ A) :
    A - L * (A - ∫ y in closure (convexHull ℝ μ.support), φ y ∂μ) ≤ φ x := by
  classical
  set K : Set E := closure (convexHull ℝ μ.support)
  have hK_compl_μ : μ Kᶜ = 0 := measure_mono_null
    (compl_subset_compl.mpr ((subset_convexHull ℝ μ.support).trans subset_closure))
    Measure.measure_compl_support
  have hμ_restrict : μ.restrict K = μ :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hK_compl_μ)
  have hφ_int_μ : Integrable φ μ := hμ_restrict ▸ hφ_int
  have hβ_le : β ≤ ENNReal.ofReal L • μ := fun s ↦ by
    rw [← Measure.withDensity_rnDeriv_eq β μ hβμ, withDensity_apply' _ s]
    have hae_le : ∀ᵐ y ∂μ.restrict s, β.rnDeriv μ y ≤ ENNReal.ofReal L :=
      ae_restrict_of_ae ((hrn.and (Measure.rnDeriv_lt_top β μ)).mono fun y ⟨h1, h2⟩ ↦ by
        rw [← ENNReal.ofReal_toReal h2.ne]; exact ENNReal.ofReal_le_ofReal h1)
    exact (lintegral_mono_ae hae_le).trans_eq (by simp)
  have hφ_int_β : Integrable φ β :=
    (hφ_int_μ.smul_measure ENNReal.ofReal_ne_top).mono_measure hβ_le
  obtain ⟨p, hp⟩ : ∃ p : E, ∀ y ∈ K, φ y ≤ φ x - ⟪y - x, p⟫ := by
    obtain ⟨p, hp_sub⟩ := TauCeti.nonempty_subdifferential_of_mem_interior
      (TauCeti.convexOn_iff_convex_epigraph_ite.mp hφ_conc.neg) TauCeti.ite_ne_bot
      (by simpa [TauCeti.setOf_ite_ne_top] using hx_int)
    have hp_ineq :=
      (TauCeti.mem_subdifferential_ite_iff (innerₗ E) (interior_subset hx_int)).mp hp_sub
    refine ⟨p, fun y hy ↦ ?_⟩
    have h := hp_ineq y hy; simp only [innerₗ_apply_apply, Pi.neg_apply] at h; linarith
  have hβ_id : Integrable (fun y : E ↦ y) β := hβ_int
  have hβ_sub : Integrable (fun y : E ↦ y - x) β := hβ_id.sub (integrable_const x)
  have hint_ip : Integrable (fun y : E ↦ ⟪y - x, p⟫) β :=
    ((innerSL ℝ p).integrable_comp hβ_sub).congr (ae_of_all β fun y ↦ real_inner_comm (y - x) p)
  have hK_ae_β : ∀ᵐ y ∂β, y ∈ K := mem_ae_iff.mpr (hβμ hK_compl_μ)
  have h0 : ∫ y, ⟪y - x, p⟫ ∂β = 0 := by
    calc ∫ y, ⟪y - x, p⟫ ∂β = ∫ y, (innerSL ℝ p) (y - x) ∂β :=
          integral_congr_ae (ae_of_all β fun y ↦ real_inner_comm p (y - x))
      _ = (innerSL ℝ p) (∫ y, (y - x) ∂β) := (innerSL ℝ p).integral_comp_comm hβ_sub
      _ = 0 := by
          rw [integral_sub (f := fun y : E ↦ y) (g := fun _ : E ↦ x) hβ_id (integrable_const x),
            hx_bary, integral_const, probReal_univ, one_smul, sub_self, map_zero]
  have hjensen : ∫ y, φ y ∂β ≤ φ x := by
    have hle := integral_mono_ae hφ_int_β ((integrable_const (φ x)).sub hint_ip) (hK_ae_β.mono hp)
    change ∫ y, φ y ∂β ≤ ∫ y, (φ x - ⟪y - x, p⟫) ∂β at hle
    rw [integral_sub (integrable_const (φ x)) hint_ip, integral_const, probReal_univ, one_smul, h0,
      sub_zero] at hle
    exact hle
  have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg.trans hrn.exists.choose_spec
  have hK_ae_μ : ∀ᵐ y ∂μ, y ∈ K := mem_ae_iff.mpr hK_compl_μ
  have h_ae_nn : ∀ᵐ y ∂(ENNReal.ofReal L • μ), 0 ≤ A - φ y :=
    Measure.AbsolutelyContinuous.ae_le Measure.smul_absolutelyContinuous
      (hK_ae_μ.mono fun y hy ↦ sub_nonneg.mpr (hφ_le y hy))
  have hmono := integral_mono_measure hβ_le h_ae_nn
    (((integrable_const A).sub hφ_int_μ).smul_measure ENNReal.ofReal_ne_top)
  rw [integral_sub (integrable_const A) hφ_int_β, integral_smul_measure,
    ENNReal.toReal_ofReal hL_nn, smul_eq_mul, integral_sub (integrable_const A) hφ_int_μ,
    integral_const, probReal_univ, one_smul, integral_const, probReal_univ, one_smul] at hmono
  rw [hμ_restrict]
  linarith
end DeterministicConcaveLowerBound

section UniformConcaveCorollaries
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Uniform compact-interior concave lower bound: for any Borel probability measure $\mu$ on $E$
with integrable identity and compact $M \subseteq \mathrm{int}(K)$
($K = \overline{\mathrm{conv}}(\mathrm{supp}(\mu))$), there exists $L_M > 0$ depending only on
$\mu$ and $M$ such that $\varphi(x) \ge A - L_M (A - \int_K \varphi\,\mathrm{d}\mu)$ for all
$x \in M$ and every $\mu$-integrable concave $\varphi$ bounded above by $A$ on $K$. -/
theorem exists_uniform_lower_bound_of_isCompact_subset_interior {μ : Measure E}
    [IsProbabilityMeasure μ] (hμ : Integrable (id : E → E) μ) {M : Set E} (hM : IsCompact M)
    (hMK : M ⊆ interior (closure (convexHull ℝ μ.support))) :
    ∃ L_M : ℝ, 0 < L_M ∧ ∀ (φ : E → ℝ) (A : ℝ),
      ConcaveOn ℝ (closure (convexHull ℝ μ.support)) φ →
      IntegrableOn φ (closure (convexHull ℝ μ.support)) μ →
      (∀ y ∈ closure (convexHull ℝ μ.support), φ y ≤ A) →
      ∀ x ∈ M, A - L_M * (A - ∫ y in closure (convexHull ℝ μ.support), φ y ∂μ) ≤ φ x := by
  obtain ⟨L_M, hL_M, hβ⟩ :=
    exists_uniform_absolutelyContinuous_integral_id_eq_of_isCompact_subset_interior hμ hM hMK
  refine ⟨L_M, hL_M, fun φ A hφ_conc hφ_int hφ_le x hxM ↦ ?_⟩
  obtain ⟨β, _, hβμ, hβ_int, hβ_bary, -, hrn⟩ := hβ x hxM
  exact le_apply_of_concaveOn_of_rnDeriv_le hβμ hβ_int hβ_bary (hMK hxM) hrn hφ_conc hφ_int hφ_le

/-- Compact-support specialization of
`ProbabilityTheory.exists_uniform_lower_bound_of_isCompact_subset_interior` where
$K = \mathrm{conv}(\mathrm{supp}(\mu))$. -/
theorem exists_uniform_lower_bound_of_isCompact_support_subset_interior {μ : Measure E}
    [IsProbabilityMeasure μ] (hsupp : IsCompact μ.support) {M : Set E} (hM : IsCompact M)
    (hMK : M ⊆ interior (convexHull ℝ μ.support)) :
    ∃ L_M : ℝ, 0 < L_M ∧ ∀ (φ : E → ℝ) (A : ℝ),
      ConcaveOn ℝ (convexHull ℝ μ.support) φ →
      IntegrableOn φ (convexHull ℝ μ.support) μ →
      (∀ y ∈ convexHull ℝ μ.support, φ y ≤ A) →
      ∀ x ∈ M, A - L_M * (A - ∫ y in convexHull ℝ μ.support, φ y ∂μ) ≤ φ x := by
  have hμ_int : Integrable (id : E → E) μ := by
    obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall 0
    refine (integrable_const R).mono' continuous_id.aestronglyMeasurable ?_
    filter_upwards [Measure.support_mem_ae (μ := μ)] with y hy
    simpa [mem_closedBall_zero_iff] using hR hy
  have hcl := closure_convexHull_support_eq_of_isCompact hsupp
  obtain ⟨L_M, hL_M, hbound⟩ :=
    exists_uniform_lower_bound_of_isCompact_subset_interior hμ_int hM (hcl.symm ▸ hMK)
  exact ⟨L_M, hL_M, by simpa only [hcl] using hbound⟩
end UniformConcaveCorollaries

/-! ### 5. Positive and Negative Benchmark Witnesses on `ℝ` -/

section UniformBenchmarks
private lemma support_uniformMeasure_eq_Icc {a b : ℝ} (hab : a < b) :
    (TauCeti.Probability.uniformMeasure a b).support = Icc a b := by
  refine Subset.antisymm (Measure.support_subset_of_isClosed isClosed_Icc
    (TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ hx ↦ Ioc_subset_Icc_self hx)) ?_
  have hIoo_sub : Ioo a b ⊆ (TauCeti.Probability.uniformMeasure a b).support := fun x hx ↦ by
    have hax : a < x := hx.1; have hxb : x < b := hx.2
    rw [Measure.mem_support_iff_forall]; intro U hU
    obtain ⟨r, hr_pos, hrU⟩ := Metric.mem_nhds_iff.mp hU
    let l : ℝ := max a (x - r / 2); let u : ℝ := min b (x + r / 2)
    have hlu : l < u := by
      simp only [l, u, lt_min_iff, max_lt_iff]
      exact ⟨⟨hab, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hsub : Ioo l u ⊆ U ∩ Ioc a b := fun y hy ↦ ⟨hrU (mem_ball.mpr (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1, le_max_right a (x - r / 2)],
        by linarith [hy.2, min_le_right b (x + r / 2)]⟩)),
      (le_max_left a _).trans_lt hy.1, hy.2.le.trans (min_le_left b _)⟩
    rw [TauCeti.Probability.uniformMeasure_apply]
    have hvol_pos : 0 < volume (U ∩ Ioc a b) :=
      lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlu))
        (measure_mono hsub)
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) hvol_pos.ne'
  simpa only [closure_Ioo hab.ne] using closure_minimal hIoo_sub Measure.isClosed_support

/-- For any $a < b$ in $\mathbb{R}$, the convex core of `TauCeti.Probability.uniformMeasure a b`
is $(a, b)$. -/
theorem convexCore_uniformMeasure {a b : ℝ} (hab : a < b) :
    convexCore (TauCeti.Probability.uniformMeasure a b) = Ioo a b := by
  have hprob := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  refine Subset.antisymm (convexCore_subset (convex_Ioo a b) measurableSet_Ioo ?_) ?_
  · rw [TauCeti.Probability.uniformMeasure_apply, inter_eq_left.mpr Ioo_subset_Ioc_self,
      Real.volume_Ioo]
    exact ENNReal.inv_mul_cancel
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' ENNReal.ofReal_ne_top
  · have hsupp := support_uniformMeasure_eq_Icc hab
    have hint := interior_convexHull_support_subset_convexCore_of_isCompact (hsupp ▸ isCompact_Icc)
    rwa [hsupp, (convex_Icc a b).convexHull_eq, interior_Icc] at hint

/-- Positive benchmark witness on $\mathbb{R}$: $0$ lies in the convex core of
`uniformMeasure (-1) 1`. -/
theorem zero_mem_convexCore_uniformMeasure_neg_one_one :
    (0 : ℝ) ∈ convexCore (TauCeti.Probability.uniformMeasure (-1) 1) := by
  rw [convexCore_uniformMeasure (by norm_num : (-1 : ℝ) < 1)]; norm_num

/-- Positive barycentric benchmark witness on $\mathbb{R}$: $0$ admits a bounded-density
probability measure $\nu \ll \mathrm{uniformMeasure}\;(-1)\;1$ with expectation $0$. -/
theorem exists_absolutelyContinuous_integral_id_eq_zero_uniformMeasure :
    ∃ (ν : Measure ℝ) (L : ℝ), IsProbabilityMeasure ν ∧
      ν ≪ TauCeti.Probability.uniformMeasure (-1) 1 ∧
      Integrable (id : ℝ → ℝ) ν ∧ ∫ y, y ∂ν = 0 ∧ 0 < L ∧
      eLpNorm (ν.rnDeriv (TauCeti.Probability.uniformMeasure (-1) 1)) ⊤
        (TauCeti.Probability.uniformMeasure (-1) 1) < ENNReal.ofReal L ∧
      ∀ᵐ y ∂TauCeti.Probability.uniformMeasure (-1) 1,
        (ν.rnDeriv (TauCeti.Probability.uniformMeasure (-1) 1) y).toReal < L := by
  have hprob :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)
  exact exists_absolutelyContinuous_integral_id_eq_of_mem_convexCore
    (TauCeti.Probability.integrable_uniformMeasure
      (continuousOn_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self))
    zero_mem_convexCore_uniformMeasure_neg_one_one

/-- Negative benchmark witness on $\mathbb{R}$: $1$ does not lie in the convex core of
`uniformMeasure (-1) 1`. -/
theorem one_notMem_convexCore_uniformMeasure_neg_one_one :
    (1 : ℝ) ∉ convexCore (TauCeti.Probability.uniformMeasure (-1) 1) := by
  rw [convexCore_uniformMeasure (by norm_num : (-1 : ℝ) < 1)]; norm_num

/-- Negative barycentric benchmark witness on $\mathbb{R}$: no probability measure
$\nu \ll \mathrm{uniformMeasure}\;(-1)\;1$ with integrable identity has expectation $1$. -/
theorem not_exists_absolutelyContinuous_integral_id_eq_one_uniformMeasure :
    ¬ ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      ν ≪ TauCeti.Probability.uniformMeasure (-1) 1 ∧
      Integrable (id : ℝ → ℝ) ν ∧ ∫ y, y ∂ν = 1 := by
  rintro ⟨ν, hν_prob, hν_ac, hν_int, hν_mean⟩
  have hIoo_compl : TauCeti.Probability.uniformMeasure (-1) 1 (Ioo (-1 : ℝ) 1)ᶜ = 0 := by
    have hprob :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)
    rw [prob_compl_eq_zero_iff measurableSet_Ioo, TauCeti.Probability.uniformMeasure_apply,
      inter_eq_left.mpr Ioo_subset_Ioc_self, Real.volume_Ioo]
    exact ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofReal_ne_top
  have hae_mem : ∀ᵐ y ∂ν, y ∈ Ioo (-1 : ℝ) 1 := mem_ae_iff.mpr (hν_ac hIoo_compl)
  have hae_lt : ∀ᵐ y ∂ν, 0 < 1 - y := hae_mem.mono fun y hy ↦ sub_pos.mpr hy.2
  have hν_id : Integrable (fun y : ℝ ↦ y) ν := hν_int
  have hint_zero : ∫ y, (1 - y) ∂ν = 0 := by
    rw [integral_sub (integrable_const 1) hν_id, integral_const, probReal_univ, one_smul,
      hν_mean, sub_self]
  have hae_zero : ∀ᵐ y ∂ν, 1 - y = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (hae_lt.mono fun _ h ↦ h.le)
      ((integrable_const 1).sub hν_id)).mp hint_zero
  obtain ⟨y, hy_pos, hy_eq⟩ := (hae_lt.and hae_zero).exists
  exact hy_pos.ne' hy_eq
end UniformBenchmarks
end ProbabilityTheory
