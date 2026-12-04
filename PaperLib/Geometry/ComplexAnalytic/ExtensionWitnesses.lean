module

public import PaperLib.Geometry.Complex.Analytic.AnalyticSet

import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Analytic.Submanifold.Graph

/-!
# Complex-Analytic Extension Base Cases and Sharpness Witnesses (under standard Lean axioms)

Provides standard Lean axioms removable-singularity base cases and sharpness counterexamples for
Bishop's and Shiffman's complex-analytic continuation theorems:

- **Disjoint-closure and dimension-zero base cases**
  (`TauCeti.IsPureDimComplexAnalyticSetIn.closure_inter_eq_of_disjoint`,
  `TauCeti.IsPureDimComplexAnalyticSetIn.closure_inter_of_disjoint`,
  `TauCeti.IsPureDimComplexAnalyticSetIn.closure_inter_eq_of_zero`,
  `TauCeti.IsPureDimComplexAnalyticSetIn.closure_inter_of_zero`,
  `TauCeti.IsPureDimComplexAnalyticSetIn.closure_inter_of_null_zero`).
- **Bounded holomorphic graph across a complex line**
  (`TauCeti.isComplexAnalyticSet_coordZero_eq`,
  `TauCeti.isMComplexAnalyticSetIn_coordZero_eq`,
  `TauCeti.isPureDimComplexAnalyticSetIn_holomorphicGraph_punctured`,
  `TauCeti.closure_holomorphicGraph_inter_coordZero_eq`,
  `TauCeti.isChartHausdorffNull_two_closure_holomorphicGraph_inter`,
  `TauCeti.isChartHausdorffNull_one_closure_holomorphicGraph_inter`,
  `TauCeti.closure_holomorphicGraph_inter_eq`,
  `TauCeti.isPureDimComplexAnalyticSetIn_closure_holomorphicGraph`).
- **Sharpness of complex-analyticity of `B` in Bishop and exponent `2k - 1` in Shiffman**
  (`TauCeti.isClosed_setOf_im_eq_zero`,
  `TauCeti.isPureDimComplexAnalyticSetIn_setOf_zero_lt_im`,
  `TauCeti.closure_setOf_zero_lt_im_eq`,
  `TauCeti.closure_setOf_zero_lt_im_inter_im_eq_zero`,
  `TauCeti.hausdorffMeasure_two_closure_setOf_zero_lt_im_inter`,
  `TauCeti.isChartHausdorffNull_two_closure_setOf_zero_lt_im_inter`,
  `TauCeti.hausdorffMeasure_one_closure_setOf_zero_lt_im_inter_ne_zero`,
  `TauCeti.not_isChartHausdorffNull_one_closure_setOf_zero_lt_im_inter`,
  `TauCeti.not_complexAnalyticAt_closure_setOf_zero_lt_im`,
  `TauCeti.not_complexAnalyticAt_setOf_im_eq_zero`).
- **Sharpness of `2k`-Hausdorff nullity in Bishop via `e^(1/z)`**
  (`TauCeti.isComplexAnalyticSet_coordZero_eq_zero`,
  `TauCeti.isMComplexAnalyticSet_coordZero_eq_zero`,
  `TauCeti.isPureDimComplexAnalyticSetIn_expInvGraph`,
  `TauCeti.closure_expInvGraph_eq`,
  `TauCeti.closure_expInvGraph_inter_coordZero_eq`,
  `TauCeti.hausdorffMeasure_two_closure_expInvGraph_inter_ne_zero`,
  `TauCeti.not_isChartHausdorffNull_two_closure_expInvGraph_inter`,
  `TauCeti.not_complexAnalyticAt_closure_expInvGraph`).

## Main declarations

* `TauCeti.IsPureDimComplexAnalyticSetIn.closure_inter_eq_of_disjoint`,
  `TauCeti.IsPureDimComplexAnalyticSetIn.closure_inter_of_disjoint`,
  `TauCeti.IsPureDimComplexAnalyticSetIn.closure_inter_eq_of_zero`,
  `TauCeti.IsPureDimComplexAnalyticSetIn.closure_inter_of_zero`,
  `TauCeti.IsPureDimComplexAnalyticSetIn.closure_inter_of_null_zero`
* `TauCeti.isComplexAnalyticSet_coordZero_eq`,
  `TauCeti.isMComplexAnalyticSetIn_coordZero_eq`,
  `TauCeti.isPureDimComplexAnalyticSetIn_holomorphicGraph_punctured`,
  `TauCeti.closure_holomorphicGraph_inter_coordZero_eq`,
  `TauCeti.isChartHausdorffNull_two_closure_holomorphicGraph_inter`,
  `TauCeti.isChartHausdorffNull_one_closure_holomorphicGraph_inter`,
  `TauCeti.closure_holomorphicGraph_inter_eq`,
  `TauCeti.isPureDimComplexAnalyticSetIn_closure_holomorphicGraph`
* `TauCeti.isClosed_setOf_im_eq_zero`,
  `TauCeti.isPureDimComplexAnalyticSetIn_setOf_zero_lt_im`,
  `TauCeti.closure_setOf_zero_lt_im_eq`,
  `TauCeti.closure_setOf_zero_lt_im_inter_im_eq_zero`,
  `TauCeti.hausdorffMeasure_two_closure_setOf_zero_lt_im_inter`,
  `TauCeti.isChartHausdorffNull_two_closure_setOf_zero_lt_im_inter`,
  `TauCeti.hausdorffMeasure_one_closure_setOf_zero_lt_im_inter_ne_zero`,
  `TauCeti.not_isChartHausdorffNull_one_closure_setOf_zero_lt_im_inter`,
  `TauCeti.not_complexAnalyticAt_closure_setOf_zero_lt_im`,
  `TauCeti.not_complexAnalyticAt_setOf_im_eq_zero`
* `TauCeti.isComplexAnalyticSet_coordZero_eq_zero`,
  `TauCeti.isMComplexAnalyticSet_coordZero_eq_zero`,
  `TauCeti.isPureDimComplexAnalyticSetIn_expInvGraph`,
  `TauCeti.closure_expInvGraph_eq`,
  `TauCeti.closure_expInvGraph_inter_coordZero_eq`,
  `TauCeti.hausdorffMeasure_two_closure_expInvGraph_inter_ne_zero`,
  `TauCeti.not_isChartHausdorffNull_two_closure_expInvGraph_inter`,
  `TauCeti.not_complexAnalyticAt_closure_expInvGraph`
-/

public section

open Filter Function IsManifold MeasureTheory Measure Metric
  PaperLib.Geometry.Complex.Analytic Set Topology
open scoped ContDiff ENNReal Manifold NNReal Real

namespace TauCeti

/-! ### Disjoint-closure and dimension-zero base cases -/

section BaseCases

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n k : ℕ}
  {e : E ≃L[ℂ] Fin n → ℂ} {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- If `A` is a pure `k`-dimensional complex-analytic subset of `U \ S` and
`closure A ∩ S ∩ U = ∅`, then `closure A ∩ U = A`. -/
theorem IsPureDimComplexAnalyticSetIn.closure_inter_eq_of_disjoint {U S A : Set M}
    (hA : IsPureDimComplexAnalyticSetIn e k A (U \ S)) (hdisj : closure A ∩ S ∩ U = ∅) :
    closure A ∩ U = A := by
  have hcl := (isPureDimComplexAnalyticSetIn_iff.1 hA).1.closure_inter_eq
  refine Subset.antisymm (fun x ⟨hxcl, hxU⟩ ↦ ?_) (subset_inter subset_closure
    ((isMComplexAnalyticSetIn_iff.1 (isPureDimComplexAnalyticSetIn_iff.1 hA).1).1.trans
      sdiff_subset))
  by_cases hxS : x ∈ S
  · exfalso; have hmem : x ∈ closure A ∩ S ∩ U := ⟨⟨hxcl, hxS⟩, hxU⟩
    rw [hdisj] at hmem; exact hmem
  · exact hcl ▸ ⟨hxcl, hxU, hxS⟩

/-- If `A` is a pure `k`-dimensional complex-analytic subset of `U \ S` and
`closure A ∩ S ∩ U = ∅`, then `closure A ∩ U` is a pure `k`-dimensional complex-analytic subset
of `U`. -/
theorem IsPureDimComplexAnalyticSetIn.closure_inter_of_disjoint {U S A : Set M}
    (hA : IsPureDimComplexAnalyticSetIn e k A (U \ S)) (hdisj : closure A ∩ S ∩ U = ∅) :
    IsPureDimComplexAnalyticSetIn e k (closure A ∩ U) U := by
  have hA' := isPureDimComplexAnalyticSetIn_iff.1 hA
  have hclUS : closure A ∩ (U \ S) = A := hA'.1.closure_inter_eq
  have hclU : closure A ∩ U = A :=
    IsPureDimComplexAnalyticSetIn.closure_inter_eq_of_disjoint hA hdisj
  have hreg : A ⊆ closure (complexAnalyticRegLocus e k (closure A ∩ U) U) :=
    hA'.2.trans (closure_mono (complexAnalyticRegLocus_subset_closure_inter sdiff_subset hclUS))
  refine isPureDimComplexAnalyticSetIn_iff.2 ⟨?_, fun x hx ↦ hreg (hclU ▸ hx)⟩
  rw [hclU, isMComplexAnalyticSetIn_iff_closure_inter_eq_and_forall_mem]
  refine ⟨hclU, fun x hxA ↦ ?_⟩
  exact (isMComplexAnalyticSetIn_iff.1 hA'.1).2 x
    ((isMComplexAnalyticSetIn_iff.1 hA'.1).1 hxA)

/-- Dimension-zero specialization: if `A` is a pure `0`-dimensional complex-analytic subset of
`U \ S` and `closure A ∩ S ∩ U` is chart `0`-Hausdorff null, then `closure A ∩ U = A`. -/
theorem IsPureDimComplexAnalyticSetIn.closure_inter_eq_of_zero {U S A : Set M}
    (hA : IsPureDimComplexAnalyticSetIn e 0 A (U \ S))
    (hnull : IsChartHausdorffNull E (2 * ((0 : ℕ) : ℝ)) (closure A ∩ S ∩ U)) :
    closure A ∩ U = A := by
  have h0 : IsChartHausdorffNull E 0 (closure A ∩ S ∩ U) := by simpa using hnull
  exact IsPureDimComplexAnalyticSetIn.closure_inter_eq_of_disjoint hA
    (isChartHausdorffNull_zero_iff.1 h0)

/-- Dimension-zero Bishop base case: if `A` is a pure `0`-dimensional complex-analytic subset of
`U \ S` and `closure A ∩ S ∩ U` is chart `2 * (0 : ℕ)`-Hausdorff null, then `closure A ∩ U` is a
pure `0`-dimensional complex-analytic subset of `U`. -/
theorem IsPureDimComplexAnalyticSetIn.closure_inter_of_zero {U S A : Set M}
    (hA : IsPureDimComplexAnalyticSetIn e 0 A (U \ S))
    (hnull : IsChartHausdorffNull E (2 * ((0 : ℕ) : ℝ)) (closure A ∩ S ∩ U)) :
    IsPureDimComplexAnalyticSetIn e 0 (closure A ∩ U) U := by
  have h0 : IsChartHausdorffNull E 0 (closure A ∩ S ∩ U) := by simpa using hnull
  exact IsPureDimComplexAnalyticSetIn.closure_inter_of_disjoint hA
    (isChartHausdorffNull_zero_iff.1 h0)

/-- Variant of `IsPureDimComplexAnalyticSetIn.closure_inter_of_zero` taking
`IsChartHausdorffNull E 0 (closure A ∩ S ∩ U)` directly. -/
theorem IsPureDimComplexAnalyticSetIn.closure_inter_of_null_zero {U S A : Set M}
    (hA : IsPureDimComplexAnalyticSetIn e 0 A (U \ S))
    (hnull : IsChartHausdorffNull E 0 (closure A ∩ S ∩ U)) :
    IsPureDimComplexAnalyticSetIn e 0 (closure A ∩ U) U :=
  IsPureDimComplexAnalyticSetIn.closure_inter_of_disjoint hA
    (isChartHausdorffNull_zero_iff.1 hnull)

end BaseCases

/-! ### Helper lemmas for graphs and 1D identity-principle arguments -/

private lemma isPureDimComplexAnalyticSetIn_graph_of_analyticOnNhd {V : Set ℂ} {g : ℂ → ℂ}
    (hV : IsOpen V) (hVne : V.Nonempty) (hg : AnalyticOnNhd ℂ g V) :
    IsPureDimComplexAnalyticSetIn (ContinuousLinearEquiv.refl ℂ (Fin 2 → ℂ)) 1
      {p : Fin 2 → ℂ | p 0 ∈ V ∧ p 1 = g (p 0)} {p : Fin 2 → ℂ | p 0 ∈ V} := by
  let S₁ : Set (Fin 1 → ℂ) := {u | u 0 ∈ V}
  have hS₁_open : IsOpen S₁ := hV.preimage (continuous_apply 0)
  have hS₁_ne : S₁.Nonempty := by obtain ⟨v, hv⟩ := hVne; exact ⟨fun _ ↦ v, hv⟩
  have hS₁_sub : IsAnalyticSubmanifold 1 S₁ := hS₁_open.isAnalyticSubmanifold hS₁_ne
  have hg₁_nhd : AnalyticOnNhd ℂ (fun u : Fin 1 → ℂ ↦ g (u 0)) S₁ := fun u hu ↦
    (hg (u 0) hu).comp_of_eq
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).analyticAt u) rfl
  have hgr := hS₁_sub.graph (hg₁_nhd.analyticOnSubmanifold hS₁_sub)
  have hgr_swap : IsAnalyticSubmanifold 1 {p : Fin 2 → ℂ | p 0 ∈ V ∧ p 1 = g (p 0)} := by
    have heq : (fun p : Fin 2 → ℂ ↦ p ∘ Equiv.swap (0 : Fin 2) 1) ⁻¹'
        {v : Fin 2 → ℂ | Fin.tail v ∈ S₁ ∧ v 0 = g (Fin.tail v 0)} =
        {p : Fin 2 → ℂ | p 0 ∈ V ∧ p 1 = g (p 0)} := by
      ext p; simp [S₁, Fin.tail]
    rw [← heq]; exact hgr.preimage_comp_equiv (Equiv.swap (0 : Fin 2) 1)
  have hMsub : IsMAnalyticSubmanifold 𝓘(ℂ, Fin 2 → ℂ)
      (ContinuousLinearEquiv.refl ℂ (Fin 2 → ℂ)) 1
      {p : Fin 2 → ℂ | p 0 ∈ V ∧ p 1 = g (p 0)} :=
    isMAnalyticSubmanifold_model_refl_iff.2 hgr_swap
  have hcl : closure {p : Fin 2 → ℂ | p 0 ∈ V ∧ p 1 = g (p 0)} ∩ {p : Fin 2 → ℂ | p 0 ∈ V} =
      {p : Fin 2 → ℂ | p 0 ∈ V ∧ p 1 = g (p 0)} := by
    refine Subset.antisymm ?_ (subset_inter subset_closure fun _ hp ↦ hp.1)
    rintro p ⟨hpcl, hpV⟩
    refine ⟨hpV, ?_⟩
    by_contra hne
    have hcont : ContinuousAt (fun q : Fin 2 → ℂ ↦ q 1 - g (q 0)) p :=
      (continuous_apply 1).continuousAt.sub
        (((hg (p 0) hpV).continuousAt).comp_of_eq (continuous_apply 0).continuousAt rfl)
    have hnhds : {q : Fin 2 → ℂ | q 1 - g (q 0) ≠ 0} ∈ 𝓝 p :=
      hcont.eventually_ne (sub_ne_zero.2 hne)
    obtain ⟨q, hq_ne, _, hq_eq⟩ := mem_closure_iff_nhds.1 hpcl _ hnhds
    exact hq_ne (sub_eq_zero.2 hq_eq)
  exact PaperLib.Geometry.Complex.Analytic.IsMAnalyticSubmanifold.isPureDimComplexAnalyticSetIn
    hMsub (hV.preimage (continuous_apply 0)) (fun _ hp ↦ hp.1) hcl

private lemma eqOn_zero_ball_of_tendsto_ne_zero {r : ℝ} (hr : 0 < r) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (ball 0 r)) {z : ℕ → ℂ} (hz_lim : Tendsto z atTop (𝓝 0))
    (hz_ne : ∀ᶠ m in atTop, z m ≠ 0) (hz_eq : ∀ᶠ m in atTop, g (z m) = 0) :
    EqOn g 0 (ball 0 r) := by
  rcases (hg 0 (mem_ball_self hr)).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · exact hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 r).isPreconnected
      (mem_ball_self hr) h0
  · exfalso
    have hlim' : Tendsto z atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨hz_lim, hz_ne⟩
    obtain ⟨m, hm1, hm2⟩ := ((hlim'.eventually hne).and hz_eq).exists
    exact hm1 hm2

private lemma differentiableOn_update_limUnder_of_bdd {D s : Set ℂ} {z₀ : ℂ} {f : ℂ → ℂ}
    (hD : IsOpen D) (hz₀ : z₀ ∈ D) (hf : DifferentiableOn ℂ f (D \ {z₀})) (hs : s ∈ 𝓝 z₀)
    (hbdd : BddAbove ((fun z ↦ ‖f z‖) '' (s \ {z₀}))) :
    DifferentiableOn ℂ (Function.update f z₀ (limUnder (𝓝[≠] z₀) f)) D := by
  have hDs : D ∩ s ∈ 𝓝 z₀ := inter_mem (hD.mem_nhds hz₀) hs
  have hd_loc := Complex.differentiableOn_update_limUnder_of_bddAbove hDs
    (hf.mono (sdiff_subset_sdiff_left inter_subset_left))
    (hbdd.mono (image_mono (sdiff_subset_sdiff_left inter_subset_right)))
  intro z hzD
  rcases eq_or_ne z z₀ with rfl | hne
  · exact (hd_loc.differentiableAt hDs).differentiableWithinAt
  · refine ((hf.congr fun w hw ↦ Function.update_of_ne hw.2 _ f).differentiableAt
      ((hD.sdiff isClosed_singleton).mem_nhds ⟨hzD, hne⟩)).differentiableWithinAt

private lemma half_pos_mul_I_mem_ball {r : ℝ} (hr : 0 < r) :
    (r / 2 : ℝ) * Complex.I ∈ ball (0 : ℂ) r := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (half_pos hr).le]
  exact half_lt_self hr

private lemma tendsto_ofReal_inv_nat :
    Tendsto (fun m : ℕ ↦ Complex.ofReal ((m + 1 : ℝ)⁻¹)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun m : ℕ ↦ (m + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp h0

private lemma tendsto_ofReal_div_nat {r : ℝ} :
    Tendsto (fun k : ℕ ↦ Complex.ofReal (r / (k + 2 : ℝ))) atTop (𝓝 0) := by
  have h0 : Tendsto (fun k : ℕ ↦ r / (k + 2 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp h0

/-! ### Bounded holomorphic graph across a complex line -/

section BoundedGraph

/-- Every complex coordinate hyperplane `{p : Fin 2 → ℂ | p 0 = z₀}` is a global complex-analytic
set in `ℂ²`. -/
theorem isComplexAnalyticSet_coordZero_eq (z₀ : ℂ) :
    IsComplexAnalyticSet {p : Fin 2 → ℂ | p 0 = z₀} := by
  have han : AnalyticOnNhd ℂ (fun p : Fin 2 → ℂ ↦ p 0 - z₀) univ := fun p _ ↦
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).analyticAt p).sub
      analyticAt_const
  simpa [sub_eq_zero] using
    PaperLib.Geometry.Complex.Analytic.AnalyticOnNhd.isComplexAnalyticSet_setOf_eq_zero han

/-- For `z₀ ∈ D`, the complex line `{p : Fin 2 → ℂ | p 0 = z₀}` is a manifold complex-analytic
subset of `{p : Fin 2 → ℂ | p 0 ∈ D}`. -/
theorem isMComplexAnalyticSetIn_coordZero_eq {D : Set ℂ} {z₀ : ℂ} (hz₀ : z₀ ∈ D) :
    IsMComplexAnalyticSetIn (Fin 2 → ℂ) {p : Fin 2 → ℂ | p 0 = z₀}
      {p : Fin 2 → ℂ | p 0 ∈ D} := by
  rw [isMComplexAnalyticSetIn_model_iff, isComplexAnalyticSetIn_iff]
  refine ⟨fun p hp ↦ ?_, fun p _ ↦ (isComplexAnalyticSet_coordZero_eq z₀).complexAnalyticAt p⟩
  change p 0 ∈ D; rw [show p 0 = z₀ from hp]; exact hz₀

/-- The graph of a holomorphic function `f` on `D \ {z₀}` is a pure `1`-dimensional complex-analytic
subset of `{p : Fin 2 → ℂ | p 0 ∈ D} \ {p : Fin 2 → ℂ | p 0 = z₀}`. -/
theorem isPureDimComplexAnalyticSetIn_holomorphicGraph_punctured {D : Set ℂ} {z₀ : ℂ} {f : ℂ → ℂ}
    (hD : IsOpen D) (hz₀ : z₀ ∈ D) (hf : DifferentiableOn ℂ f (D \ {z₀})) :
    IsPureDimComplexAnalyticSetIn (ContinuousLinearEquiv.refl ℂ (Fin 2 → ℂ)) 1
      {p : Fin 2 → ℂ | p 0 ∈ D \ {z₀} ∧ p 1 = f (p 0)}
      ({p : Fin 2 → ℂ | p 0 ∈ D} \ {p : Fin 2 → ℂ | p 0 = z₀}) := by
  have hDo : IsOpen (D \ {z₀}) := hD.sdiff isClosed_singleton
  have hDne : (D \ {z₀}).Nonempty := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hD z₀ hz₀
    refine ⟨z₀ + ((r / 2 : ℝ) : ℂ), hball ?_, fun h ↦ ?_⟩
    · rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hr).le]
      exact half_lt_self hr
    · have hre := congrArg Complex.re (sub_eq_zero.2 h)
      simp at hre; linarith
  have heq : {p : Fin 2 → ℂ | p 0 ∈ D} \ {p : Fin 2 → ℂ | p 0 = z₀} =
      {p : Fin 2 → ℂ | p 0 ∈ D \ {z₀}} := by
    ext p; rfl
  rw [heq]
  exact isPureDimComplexAnalyticSetIn_graph_of_analyticOnNhd hDo hDne (hf.analyticOnNhd hDo)

/-- The closure of a locally bounded holomorphic graph on `D \ {z₀}` intersects `{p | p 0 = z₀}`
in the single Riemann-extension point `![z₀, limUnder (𝓝[≠] z₀) f]`. -/
theorem closure_holomorphicGraph_inter_coordZero_eq {D s : Set ℂ} {z₀ : ℂ} {f : ℂ → ℂ}
    (hD : IsOpen D) (hz₀ : z₀ ∈ D) (hf : DifferentiableOn ℂ f (D \ {z₀})) (hs : s ∈ 𝓝 z₀)
    (hbdd : BddAbove ((fun z ↦ ‖f z‖) '' (s \ {z₀}))) :
    closure {p : Fin 2 → ℂ | p 0 ∈ D \ {z₀} ∧ p 1 = f (p 0)} ∩ {p : Fin 2 → ℂ | p 0 = z₀} =
      {![z₀, limUnder (𝓝[≠] z₀) f]} := by
  let fExt := Function.update f z₀ (limUnder (𝓝[≠] z₀) f)
  have hd := differentiableOn_update_limUnder_of_bdd hD hz₀ hf hs hbdd
  have hcont : ContinuousAt fExt z₀ := (hd.differentiableAt (hD.mem_nhds hz₀)).continuousAt
  refine Subset.antisymm ?_ ?_
  · rintro p ⟨hpcl, hp0⟩
    have hp0' : p 0 = z₀ := hp0
    have hcont_sub : ContinuousAt (fun q : Fin 2 → ℂ ↦ q 1 - fExt (q 0)) p :=
      (continuous_apply 1).continuousAt.sub
        ((hp0'.symm ▸ hcont).comp_of_eq (continuous_apply 0).continuousAt rfl)
    have hp1 : p 1 = fExt z₀ := by
      by_contra hne
      have hnhds : {q : Fin 2 → ℂ | q 1 - fExt (q 0) ≠ 0} ∈ 𝓝 p :=
        hcont_sub.eventually_ne (sub_ne_zero.2 (hp0' ▸ hne))
      obtain ⟨q, hq_ne, hqD, hq1⟩ := mem_closure_iff_nhds.1 hpcl _ hnhds
      exact hq_ne (sub_eq_zero.2 (hq1.trans (Function.update_of_ne hqD.2 _ f).symm))
    rw [mem_singleton_iff]; ext i; fin_cases i
    · exact hp0'
    · simpa [fExt] using hp1
  · rintro _ rfl
    refine ⟨?_, rfl⟩
    let z : ℕ → ℂ := fun m ↦ z₀ + Complex.ofReal ((m + 1 : ℝ)⁻¹)
    have hz_ne (m : ℕ) : z m ≠ z₀ := fun h ↦ by
      have hre : Complex.ofReal ((m + 1 : ℝ)⁻¹) = 0 := add_eq_left.1 h
      have hpos : (0 : ℝ) < (m + 1 : ℝ)⁻¹ := by positivity
      exact hpos.ne' (Complex.ofReal_eq_zero.1 hre)
    have hz_lim : Tendsto z atTop (𝓝 z₀) := by
      simpa [z] using tendsto_const_nhds.add tendsto_ofReal_inv_nat
    have hmem : ∀ᶠ m in atTop, ![z m, f (z m)] ∈
        {p : Fin 2 → ℂ | p 0 ∈ D \ {z₀} ∧ p 1 = f (p 0)} := by
      filter_upwards [hz_lim.eventually (hD.mem_nhds hz₀)] with m hmD
      exact ⟨⟨hmD, hz_ne m⟩, rfl⟩
    have hval_lim : Tendsto (fun m ↦ ![z m, f (z m)]) atTop
        (𝓝 ![z₀, limUnder (𝓝[≠] z₀) f]) := by
      have hf_lim : Tendsto (fun m ↦ f (z m)) atTop (𝓝 (fExt z₀)) :=
        (hcont.tendsto.comp hz_lim).congr fun m ↦ Function.update_of_ne (hz_ne m) _ f
      rw [tendsto_pi_nhds]
      intro i; fin_cases i
      · exact hz_lim
      · simpa [fExt] using hf_lim
    exact mem_closure_of_tendsto hval_lim hmem

/-- Consequently, the intersection of the closure of a locally bounded holomorphic graph with the
obstacle line `{p | p 0 = z₀}` is chart `2`-Hausdorff null in `ℂ²`. -/
theorem isChartHausdorffNull_two_closure_holomorphicGraph_inter {D s : Set ℂ} {z₀ : ℂ}
    {f : ℂ → ℂ} (hD : IsOpen D) (hz₀ : z₀ ∈ D) (hf : DifferentiableOn ℂ f (D \ {z₀}))
    (hs : s ∈ 𝓝 z₀) (hbdd : BddAbove ((fun z ↦ ‖f z‖) '' (s \ {z₀}))) :
    IsChartHausdorffNull (Fin 2 → ℂ) 2
      (closure {p : Fin 2 → ℂ | p 0 ∈ D \ {z₀} ∧ p 1 = f (p 0)} ∩ {p : Fin 2 → ℂ | p 0 = z₀}) := by
  borelize (Fin 2 → ℂ)
  rw [closure_holomorphicGraph_inter_coordZero_eq hD hz₀ hf hs hbdd, isChartHausdorffNull_model_iff]
  have := Measure.nullSingletonClass_hausdorff (Fin 2 → ℂ) (by positivity : (0 : ℝ) < 2)
  exact measure_singleton _

/-- Consequently, the intersection of the closure of a locally bounded holomorphic graph with the
obstacle line `{p | p 0 = z₀}` is chart `1`-Hausdorff null in `ℂ²`. -/
theorem isChartHausdorffNull_one_closure_holomorphicGraph_inter {D s : Set ℂ} {z₀ : ℂ}
    {f : ℂ → ℂ} (hD : IsOpen D) (hz₀ : z₀ ∈ D) (hf : DifferentiableOn ℂ f (D \ {z₀}))
    (hs : s ∈ 𝓝 z₀) (hbdd : BddAbove ((fun z ↦ ‖f z‖) '' (s \ {z₀}))) :
    IsChartHausdorffNull (Fin 2 → ℂ) 1
      (closure {p : Fin 2 → ℂ | p 0 ∈ D \ {z₀} ∧ p 1 = f (p 0)} ∩ {p : Fin 2 → ℂ | p 0 = z₀}) := by
  borelize (Fin 2 → ℂ)
  rw [closure_holomorphicGraph_inter_coordZero_eq hD hz₀ hf hs hbdd, isChartHausdorffNull_model_iff]
  have := Measure.nullSingletonClass_hausdorff (Fin 2 → ℂ) (by positivity : (0 : ℝ) < 1)
  exact measure_singleton _

/-- Inside `{p : Fin 2 → ℂ | p 0 ∈ D}`, the closure of a locally bounded holomorphic graph on
`D \ {z₀}` equals the graph of its Riemann holomorphic extension. -/
theorem closure_holomorphicGraph_inter_eq {D s : Set ℂ} {z₀ : ℂ} {f : ℂ → ℂ}
    (hD : IsOpen D) (hz₀ : z₀ ∈ D) (hf : DifferentiableOn ℂ f (D \ {z₀})) (hs : s ∈ 𝓝 z₀)
    (hbdd : BddAbove ((fun z ↦ ‖f z‖) '' (s \ {z₀}))) :
    closure {p : Fin 2 → ℂ | p 0 ∈ D \ {z₀} ∧ p 1 = f (p 0)} ∩ {p : Fin 2 → ℂ | p 0 ∈ D} =
      {p : Fin 2 → ℂ | p 0 ∈ D ∧ p 1 = Function.update f z₀ (limUnder (𝓝[≠] z₀) f) (p 0)} := by
  let A := {p : Fin 2 → ℂ | p 0 ∈ D \ {z₀} ∧ p 1 = f (p 0)}
  let B := {p : Fin 2 → ℂ | p 0 = z₀}
  let U := {p : Fin 2 → ℂ | p 0 ∈ D}
  have hA := isPureDimComplexAnalyticSetIn_holomorphicGraph_punctured hD hz₀ hf
  have hcl_diff := (isPureDimComplexAnalyticSetIn_iff.1 hA).1.closure_inter_eq
  have hcl_B := closure_holomorphicGraph_inter_coordZero_eq hD hz₀ hf hs hbdd
  ext p
  by_cases hp0 : p 0 = z₀
  · have hmem : p ∈ closure A ∩ U ↔ p ∈ closure A ∩ B := by
      simp [B, U, hp0, hz₀]
    rw [hmem, hcl_B]
    simp only [mem_singleton_iff, mem_ofPred_eq, hp0, hz₀, Function.update_self, true_and]
    constructor
    · intro hp; rw [hp]; rfl
    · intro hp1; ext i; fin_cases i
      · exact hp0
      · exact hp1
  · have hmem : p ∈ closure A ∩ U ↔ p ∈ closure A ∩ (U \ B) := by
      simp [B, U, hp0]
    rw [hmem, hcl_diff]
    simp [hp0]

/-- Standard Lean axioms Bishop/Riemann witness: the closure in `{p : Fin 2 → ℂ | p 0 ∈ D}` of a
  locally
bounded holomorphic graph on `D \ {z₀}` is a pure `1`-dimensional complex-analytic subset of
`{p : Fin 2 → ℂ | p 0 ∈ D}`. -/
theorem isPureDimComplexAnalyticSetIn_closure_holomorphicGraph {D s : Set ℂ} {z₀ : ℂ}
    {f : ℂ → ℂ} (hD : IsOpen D) (hz₀ : z₀ ∈ D) (hf : DifferentiableOn ℂ f (D \ {z₀}))
    (hs : s ∈ 𝓝 z₀) (hbdd : BddAbove ((fun z ↦ ‖f z‖) '' (s \ {z₀}))) :
    IsPureDimComplexAnalyticSetIn (ContinuousLinearEquiv.refl ℂ (Fin 2 → ℂ)) 1
      (closure {p : Fin 2 → ℂ | p 0 ∈ D \ {z₀} ∧ p 1 = f (p 0)} ∩ {p : Fin 2 → ℂ | p 0 ∈ D})
      {p : Fin 2 → ℂ | p 0 ∈ D} := by
  rw [closure_holomorphicGraph_inter_eq hD hz₀ hf hs hbdd]
  have hd := differentiableOn_update_limUnder_of_bdd hD hz₀ hf hs hbdd
  exact isPureDimComplexAnalyticSetIn_graph_of_analyticOnNhd hD ⟨z₀, hz₀⟩ (hd.analyticOnNhd hD)

end BoundedGraph

/-! ### Sharpness of complex-analyticity of `B` in Bishop and exponent `2k - 1` in Shiffman -/

section UpperHalfPlaneWitness

/-- The real axis `{z : ℂ | z.im = 0}` is closed in `ℂ`. -/
theorem isClosed_setOf_im_eq_zero : IsClosed {z : ℂ | z.im = 0} :=
  isClosed_eq Complex.continuous_im continuous_const

/-- The open upper half-plane `{z : ℂ | 0 < z.im}` is a pure `1`-dimensional complex-analytic
subset of `univ \ {z : ℂ | z.im = 0}`. -/
theorem isPureDimComplexAnalyticSetIn_setOf_zero_lt_im :
    IsPureDimComplexAnalyticSetIn (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm 1
      {z : ℂ | 0 < z.im} (univ \ {z : ℂ | z.im = 0}) := by
  let e₁ := (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
  let A : Set ℂ := {z | 0 < z.im}
  have hAo : IsOpen A := isOpen_lt continuous_const Complex.continuous_im
  have hAne : A.Nonempty := ⟨Complex.I, by simp [A]⟩
  have himg_sub : IsAnalyticSubmanifold 1 (e₁ '' A) :=
    (e₁.toHomeomorph.isOpenMap A hAo).isAnalyticSubmanifold (hAne.image e₁)
  have hMsub : IsMAnalyticSubmanifold 𝓘(ℂ, ℂ) e₁ 1 A :=
    (isMAnalyticSubmanifold_model_iff e₁).2 himg_sub
  have hcl_sub : closure A ⊆ {z : ℂ | 0 ≤ z.im} :=
    closure_minimal (fun _ (hz : 0 < _) ↦ hz.le)
      (isClosed_le continuous_const Complex.continuous_im)
  have hcl : closure A ∩ (univ \ {z : ℂ | z.im = 0}) = A := by
    refine Subset.antisymm (fun z ⟨hzcl, _, hzne⟩ ↦ ?_)
      (subset_inter subset_closure fun z hz ↦ ⟨trivial, hz.ne'⟩)
    exact lt_of_le_of_ne (hcl_sub hzcl) (Ne.symm hzne)
  exact PaperLib.Geometry.Complex.Analytic.IsMAnalyticSubmanifold.isPureDimComplexAnalyticSetIn
    hMsub (isOpen_univ.sdiff isClosed_setOf_im_eq_zero) (fun _ hz ↦ ⟨trivial, hz.ne'⟩) hcl

/-- The closure of the open upper half-plane in `ℂ` is `{z : ℂ | 0 ≤ z.im}`. -/
theorem closure_setOf_zero_lt_im_eq :
    closure {z : ℂ | 0 < z.im} = {z : ℂ | 0 ≤ z.im} := by
  refine Subset.antisymm
    (closure_minimal (fun _ (hz : 0 < _) ↦ hz.le)
      (isClosed_le continuous_const Complex.continuous_im)) ?_
  intro z (hz : 0 ≤ z.im)
  rcases lt_or_eq_of_le hz with hpos | heq
  · exact subset_closure hpos
  · let seq : ℕ → ℂ := fun m ↦ z + Complex.ofReal ((m + 1 : ℝ)⁻¹) * Complex.I
    have hlim : Tendsto seq atTop (𝓝 z) := by
      simpa [seq] using tendsto_const_nhds.add (tendsto_ofReal_inv_nat.mul tendsto_const_nhds)
    refine mem_closure_of_tendsto hlim (Eventually.of_forall fun m ↦ ?_)
    have hpos : (0 : ℝ) < (m + 1 : ℝ)⁻¹ := by positivity
    change 0 < (seq m).im
    dsimp only [seq]
    rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im,
      Complex.I_re, mul_one, mul_zero, add_zero, ← heq, zero_add]
    exact hpos

/-- The closure of `{z : ℂ | 0 < z.im}` intersects `{z : ℂ | z.im = 0}` in `{z : ℂ | z.im = 0}`. -/
theorem closure_setOf_zero_lt_im_inter_im_eq_zero :
    closure {z : ℂ | 0 < z.im} ∩ {z : ℂ | z.im = 0} = {z : ℂ | z.im = 0} := by
  rw [closure_setOf_zero_lt_im_eq, inter_eq_right]
  intro z (hz : z.im = 0)
  change 0 ≤ z.im
  exact hz.symm.le

/-- The intersection of the closure of `{z : ℂ | 0 < z.im}` with `{z : ℂ | z.im = 0}` has
`2`-dimensional Hausdorff measure zero. -/
theorem hausdorffMeasure_two_closure_setOf_zero_lt_im_inter :
    μH[2] (closure {z : ℂ | 0 < z.im} ∩ {z : ℂ | z.im = 0}) = 0 := by
  rw [closure_setOf_zero_lt_im_inter_im_eq_zero]
  have himg : {z : ℂ | z.im = 0} = Complex.ofRealCLM '' univ := by
    ext z; constructor
    · intro hz; exact ⟨z.re, trivial, Complex.ext rfl hz.symm⟩
    · rintro ⟨r, -, rfl⟩; simp
  have hnull : IsChartHausdorffNull ℂ 2 (Complex.ofRealCLM '' univ) := by
    refine PaperLib.Geometry.Complex.Analytic.ContMDiffOn.isChartHausdorffNull_image_of_finrank_lt
      (Complex.ofRealCLM.contDiff.contMDiff.contMDiffOn (s := univ)) ?_
    simp
  rw [himg]
  exact isChartHausdorffNull_model_iff.1 hnull

/-- The intersection of the closure of `{z : ℂ | 0 < z.im}` with `{z : ℂ | z.im = 0}` is chart
`2`-Hausdorff null in `ℂ`. -/
theorem isChartHausdorffNull_two_closure_setOf_zero_lt_im_inter :
    IsChartHausdorffNull ℂ 2 (closure {z : ℂ | 0 < z.im} ∩ {z : ℂ | z.im = 0}) :=
  isChartHausdorffNull_model_iff.2 hausdorffMeasure_two_closure_setOf_zero_lt_im_inter

/-- The intersection of the closure of `{z : ℂ | 0 < z.im}` with `{z : ℂ | z.im = 0}` has nonzero
`1`-dimensional Hausdorff measure. -/
theorem hausdorffMeasure_one_closure_setOf_zero_lt_im_inter_ne_zero :
    μH[1] (closure {z : ℂ | 0 < z.im} ∩ {z : ℂ | z.im = 0}) ≠ 0 := by
  rw [closure_setOf_zero_lt_im_inter_im_eq_zero]
  have hseg : segment ℝ (0 : ℂ) 1 ⊆ {z : ℂ | z.im = 0} := by
    rintro z ⟨a, b, -, -, -, rfl⟩; simp
  have h1 : (1 : ℝ≥0∞) ≤ μH[1] {z : ℂ | z.im = 0} := by
    calc (1 : ℝ≥0∞) = edist (0 : ℂ) 1 := by simp [edist_zero_left]
      _ = μH[1] (segment ℝ (0 : ℂ) 1) := (MeasureTheory.hausdorffMeasure_segment (0 : ℂ) 1).symm
      _ ≤ μH[1] {z : ℂ | z.im = 0} := measure_mono hseg
  exact ne_of_gt (lt_of_lt_of_le zero_lt_one h1)

/-- The intersection of the closure of `{z : ℂ | 0 < z.im}` with `{z : ℂ | z.im = 0}` is not chart
`1`-Hausdorff null in `ℂ`. -/
theorem not_isChartHausdorffNull_one_closure_setOf_zero_lt_im_inter :
    ¬ IsChartHausdorffNull ℂ 1 (closure {z : ℂ | 0 < z.im} ∩ {z : ℂ | z.im = 0}) := by
  rw [isChartHausdorffNull_model_iff]
  exact hausdorffMeasure_one_closure_setOf_zero_lt_im_inter_ne_zero

/-- The closed upper half-plane `closure {z : ℂ | 0 < z.im}` is not complex-analytic at `0`. -/
theorem not_complexAnalyticAt_closure_setOf_zero_lt_im :
    ¬ ComplexAnalyticAt (closure {z : ℂ | 0 < z.im}) 0 := by
  intro hca
  obtain ⟨W, hWo, h0W, m, f, hf, hW⟩ := hca.exists_isOpen
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hWo 0 h0W
  have hzero (i : Fin m) : EqOn (f i) 0 (ball 0 r) := by
    have hpt : (r / 2 : ℝ) * Complex.I ∈ ball (0 : ℂ) r ∩ {z : ℂ | 0 < z.im} :=
      ⟨half_pos_mul_I_mem_ball hr, by simpa using half_pos hr⟩
    have hnhds : ball (0 : ℂ) r ∩ {z : ℂ | 0 < z.im} ∈ 𝓝 ((r / 2 : ℝ) * Complex.I) :=
      (isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)).mem_nhds hpt
    refine ((hf i).mono hball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball 0 r).isPreconnected hpt.1 ?_
    filter_upwards [hnhds] with z ⟨hzb, hzim⟩
    have hzmem : z ∈ closure {w : ℂ | 0 < w.im} ∩ W := ⟨subset_closure hzim, hball hzb⟩
    exact (Set.ext_iff.1 hW z |>.1 hzmem).1 i
  have hneg_ball : -((r / 2 : ℝ) * Complex.I) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, norm_neg, ← mem_ball_zero_iff]
    exact half_pos_mul_I_mem_ball hr
  have hneg : -((r / 2 : ℝ) * Complex.I) ∈ {y | ∀ i, f i y = 0} ∩ W :=
    ⟨fun i ↦ hzero i hneg_ball, hball hneg_ball⟩
  rw [← hW] at hneg
  have hmem := hneg.1
  rw [closure_setOf_zero_lt_im_eq] at hmem
  have hle : (0 : ℝ) ≤ (-((r / 2 : ℝ) * Complex.I)).im := hmem
  simp at hle
  linarith

/-- The real axis `{z : ℂ | z.im = 0}` is not complex-analytic at `0`. -/
theorem not_complexAnalyticAt_setOf_im_eq_zero :
    ¬ ComplexAnalyticAt {z : ℂ | z.im = 0} 0 := by
  intro hca
  obtain ⟨W, hWo, h0W, m, f, hf, hW⟩ := hca.exists_isOpen
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hWo 0 h0W
  let z : ℕ → ℂ := fun k ↦ Complex.ofReal (r / (k + 2 : ℝ))
  have hz_ne : ∀ᶠ k in atTop, z k ≠ 0 := Eventually.of_forall fun k h ↦ by
    have hpos : (0 : ℝ) < r / (k + 2 : ℝ) := by positivity
    exact hpos.ne' (Complex.ofReal_eq_zero.1 h)
  have hz_ball (k : ℕ) : z k ∈ ball (0 : ℂ) r := by
    have hpos : (0 : ℝ) < r / (k + 2 : ℝ) := by positivity
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    exact div_lt_self hr (by linarith)
  have hzero (i : Fin m) : EqOn (f i) 0 (ball 0 r) :=
    eqOn_zero_ball_of_tendsto_ne_zero hr ((hf i).mono hball) tendsto_ofReal_div_nat hz_ne
      (Eventually.of_forall fun k ↦ (Set.ext_iff.1 hW (z k) |>.1
        ⟨Complex.ofReal_im _, hball (hz_ball k)⟩).1 i)
  have hpt_ball : (r / 2 : ℝ) * Complex.I ∈ ball (0 : ℂ) r := half_pos_mul_I_mem_ball hr
  have hmem : (r / 2 : ℝ) * Complex.I ∈ {y | ∀ i, f i y = 0} ∩ W :=
    ⟨fun i ↦ hzero i hpt_ball, hball hpt_ball⟩
  rw [← hW] at hmem
  have him : ((r / 2 : ℝ) * Complex.I).im = 0 := hmem.1
  simp at him
  linarith

end UpperHalfPlaneWitness

/-! ### Sharpness of `2k`-Hausdorff nullity in Bishop via `e^(1/z)` -/

section ExpInvWitness

/-- The coordinate line `{p : Fin 2 → ℂ | p 0 = 0}` is a global complex-analytic set in `ℂ²`. -/
theorem isComplexAnalyticSet_coordZero_eq_zero :
    IsComplexAnalyticSet {p : Fin 2 → ℂ | p 0 = 0} :=
  isComplexAnalyticSet_coordZero_eq 0

/-- The coordinate line `{p : Fin 2 → ℂ | p 0 = 0}` is a global manifold complex-analytic set in
`ℂ²`. -/
theorem isMComplexAnalyticSet_coordZero_eq_zero :
    IsMComplexAnalyticSet (Fin 2 → ℂ) {p : Fin 2 → ℂ | p 0 = 0} :=
  isMComplexAnalyticSet_model_iff.2 isComplexAnalyticSet_coordZero_eq_zero

/-- The graph `A = {p : Fin 2 → ℂ | p 0 ≠ 0 ∧ p 1 = Complex.exp (1 / p 0)}` is a pure
`1`-dimensional complex-analytic subset of `univ \ {p : Fin 2 → ℂ | p 0 = 0}`. -/
theorem isPureDimComplexAnalyticSetIn_expInvGraph :
    IsPureDimComplexAnalyticSetIn (ContinuousLinearEquiv.refl ℂ (Fin 2 → ℂ)) 1
      {p : Fin 2 → ℂ | p 0 ≠ 0 ∧ p 1 = Complex.exp (1 / p 0)}
      (univ \ {p : Fin 2 → ℂ | p 0 = 0}) := by
  have han : AnalyticOnNhd ℂ (fun z : ℂ ↦ Complex.exp (1 / z)) ({0}ᶜ : Set ℂ) := fun z hz ↦
    (Complex.differentiable_exp.analyticAt _).comp (analyticAt_const.div analyticAt_id hz)
  have heq_set : {p : Fin 2 → ℂ | p 0 ≠ 0 ∧ p 1 = Complex.exp (1 / p 0)} =
      {p : Fin 2 → ℂ | p 0 ∈ ({0}ᶜ : Set ℂ) ∧ p 1 = Complex.exp (1 / p 0)} := rfl
  have heq_dom : univ \ {p : Fin 2 → ℂ | p 0 = 0} = {p : Fin 2 → ℂ | p 0 ∈ ({0}ᶜ : Set ℂ)} := by
    ext p; simp
  rw [heq_set, heq_dom]
  exact isPureDimComplexAnalyticSetIn_graph_of_analyticOnNhd isOpen_compl_singleton
    ⟨1, one_ne_zero⟩ han

private lemma expInvGraph_log_seq_spec {w : ℂ} (hw : w ≠ 0) :
    let z : ℕ → ℂ := fun m ↦ (Complex.log w + 2 * (π : ℂ) * Complex.I * (m : ℂ))⁻¹
    Tendsto z atTop (𝓝 0) ∧
    (∀ᶠ m in atTop, z m ≠ 0) ∧
    (∀ᶠ m in atTop, Complex.exp (1 / z m) = w) := by
  intro z
  have hnorm_tend : Tendsto (fun m : ℕ ↦ ‖Complex.log w + 2 * (π : ℂ) * Complex.I * (m : ℂ)‖)
      atTop atTop := by
    have hlin : Tendsto (fun m : ℕ ↦ 2 * π * (m : ℝ) - ‖Complex.log w‖) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-‖Complex.log w‖)
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by positivity : 0 < 2 * π))
    refine tendsto_atTop_mono (fun m ↦ ?_) hlin
    have hm : ‖2 * (π : ℂ) * Complex.I * (m : ℂ)‖ = 2 * π * (m : ℝ) := by
      simp [abs_of_pos Real.pi_pos, mul_assoc]
    calc 2 * π * (m : ℝ) - ‖Complex.log w‖
        = ‖2 * (π : ℂ) * Complex.I * (m : ℂ)‖ - ‖-Complex.log w‖ := by rw [hm, norm_neg]
      _ ≤ ‖2 * (π : ℂ) * Complex.I * (m : ℂ) - (-Complex.log w)‖ :=
        norm_sub_norm_le (2 * (π : ℂ) * Complex.I * (m : ℂ)) (-Complex.log w)
      _ = ‖Complex.log w + 2 * (π : ℂ) * Complex.I * (m : ℂ)‖ := by rw [sub_neg_eq_add, add_comm]
  have hinv_tend : Tendsto (fun m : ℕ ↦ ‖z m‖) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun m : ℕ ↦ ‖Complex.log w + 2 * (π : ℂ) * Complex.I * (m : ℂ)‖⁻¹)
        atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hnorm_tend
    simpa [z, norm_inv] using hcomp
  have hz_lim : Tendsto z atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 hinv_tend
  have hne_denom : ∀ᶠ m : ℕ in atTop,
      Complex.log w + 2 * (π : ℂ) * Complex.I * (m : ℂ) ≠ 0 := by
    filter_upwards [hnorm_tend.eventually (eventually_gt_atTop (0 : ℝ))] with m hm
    exact norm_pos_iff.1 hm
  refine ⟨hz_lim, hne_denom.mono fun m hm ↦ inv_ne_zero hm, hne_denom.mono fun m hm ↦ ?_⟩
  rw [one_div, inv_inv, Complex.exp_add, Complex.exp_log hw]
  have hexp1 : Complex.exp (2 * (π : ℂ) * Complex.I * (m : ℂ)) = 1 := by
    rw [show 2 * (π : ℂ) * Complex.I * (m : ℂ) = ((m : ℤ) : ℂ) * (2 * (π : ℂ) * Complex.I) by
      push_cast; ring]
    exact Complex.exp_eq_one_iff.2 ⟨(m : ℤ), rfl⟩
  rw [hexp1, mul_one]

/-- The closure of `{p : Fin 2 → ℂ | p 0 ≠ 0 ∧ p 1 = Complex.exp (1 / p 0)}` in `ℂ²` is its
union with `{p : Fin 2 → ℂ | p 0 = 0}`. -/
theorem closure_expInvGraph_eq :
    closure {p : Fin 2 → ℂ | p 0 ≠ 0 ∧ p 1 = Complex.exp (1 / p 0)} =
      {p : Fin 2 → ℂ | p 0 ≠ 0 ∧ p 1 = Complex.exp (1 / p 0)} ∪ {p : Fin 2 → ℂ | p 0 = 0} := by
  let A : Set (Fin 2 → ℂ) := {p | p 0 ≠ 0 ∧ p 1 = Complex.exp (1 / p 0)}
  let B : Set (Fin 2 → ℂ) := {p | p 0 = 0}
  have hA := isPureDimComplexAnalyticSetIn_expInvGraph
  have hcl_diff : closure A ∩ (univ \ B) = A :=
    (isPureDimComplexAnalyticSetIn_iff.1 hA).1.closure_inter_eq
  refine Subset.antisymm (fun p hp ↦ ?_) ?_
  · by_cases hp0 : p 0 = 0
    · exact Or.inr hp0
    · refine Or.inl ?_
      change p ∈ A
      rw [← hcl_diff]
      exact ⟨hp, trivial, hp0⟩
  · rintro p (hpA | hpB)
    · exact subset_closure hpA
    · have hnonzero (w : ℂ) (hw : w ≠ 0) : ![0, w] ∈ closure A := by
        obtain ⟨hz_lim, hz_ne, hz_exp⟩ := expInvGraph_log_seq_spec hw
        let seq : ℕ → Fin 2 → ℂ := fun m ↦
          ![(Complex.log w + 2 * (π : ℂ) * Complex.I * (m : ℂ))⁻¹, w]
        have hseq_lim : Tendsto seq atTop (𝓝 ![0, w]) := by
          rw [tendsto_pi_nhds]; intro i; fin_cases i
          · exact hz_lim
          · exact tendsto_const_nhds
        refine mem_closure_of_tendsto hseq_lim ?_
        filter_upwards [hz_ne, hz_exp] with m hm_ne hm_exp
        exact ⟨hm_ne, hm_exp.symm⟩
      rcases eq_or_ne (p 1) 0 with hp1 | hp1
      · have hseq : Tendsto (fun m : ℕ ↦ ![(0 : ℂ), Complex.ofReal ((m + 1 : ℝ)⁻¹)])
            atTop (𝓝 p) := by
          rw [tendsto_pi_nhds]; intro i; fin_cases i
          · simp [show p 0 = 0 from hpB]
          · simpa [hp1] using tendsto_ofReal_inv_nat
        refine closure_closure (s := A) ▸
          mem_closure_of_tendsto hseq (Eventually.of_forall fun m ↦ ?_)
        have hpos : (0 : ℝ) < (m + 1 : ℝ)⁻¹ := by positivity
        exact hnonzero _ (Complex.ofReal_ne_zero.2 hpos.ne')
      · convert hnonzero (p 1) hp1
        ext i; fin_cases i
        · exact hpB
        · rfl

/-- The closure of `{p : Fin 2 → ℂ | p 0 ≠ 0 ∧ p 1 = Complex.exp (1 / p 0)}` intersects
`{p : Fin 2 → ℂ | p 0 = 0}` in `{p : Fin 2 → ℂ | p 0 = 0}`. -/
theorem closure_expInvGraph_inter_coordZero_eq :
    closure {p : Fin 2 → ℂ | p 0 ≠ 0 ∧ p 1 = Complex.exp (1 / p 0)} ∩ {p : Fin 2 → ℂ | p 0 = 0} =
      {p : Fin 2 → ℂ | p 0 = 0} := by
  rw [closure_expInvGraph_eq, union_inter_distrib_right, inter_self]
  have hdisj : {p : Fin 2 → ℂ | p 0 ≠ 0 ∧ p 1 = Complex.exp (1 / p 0)} ∩
      {p : Fin 2 → ℂ | p 0 = 0} = ∅ := by
    ext p; simp; tauto
  rw [hdisj, empty_union]

/-- The intersection of `closure {p : Fin 2 → ℂ | p 0 ≠ 0 ∧ p 1 = Complex.exp (1 / p 0)}` with
`{p : Fin 2 → ℂ | p 0 = 0}` has nonzero `2`-dimensional Hausdorff measure. -/
theorem hausdorffMeasure_two_closure_expInvGraph_inter_ne_zero :
    μH[2] (closure {p : Fin 2 → ℂ | p 0 ≠ 0 ∧ p 1 = Complex.exp (1 / p 0)} ∩
      {p : Fin 2 → ℂ | p 0 = 0}) ≠ 0 := by
  rw [closure_expInvGraph_inter_coordZero_eq]
  let ι : ℂ → Fin 2 → ℂ := fun w ↦ ![0, w]
  have hiso : Isometry ι := by
    refine Isometry.of_dist_eq fun w₁ w₂ ↦ ?_
    rw [dist_pi_def, Fin.univ_succ]
    simp [ι]
  have himg : ι '' univ = {p : Fin 2 → ℂ | p 0 = 0} := by
    ext p; constructor
    · rintro ⟨w, -, rfl⟩; rfl
    · intro hp; refine ⟨p 1, trivial, ?_⟩
      ext i; fin_cases i
      · exact hp.symm
      · rfl
  rw [← himg, hiso.hausdorffMeasure_image (Or.inl (by positivity))]
  have hfin : Module.finrank ℝ ℂ = 2 := by
    rw [Complex.equivRealProdLm.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hpos : 0 < (μH[(Module.finrank ℝ ℂ : ℝ)] : Measure ℂ) univ :=
    isOpen_univ.measure_pos (μ := μH[(Module.finrank ℝ ℂ : ℝ)]) univ_nonempty
  rw [hfin] at hpos
  exact hpos.ne'

/-- The intersection of `closure {p : Fin 2 → ℂ | p 0 ≠ 0 ∧ p 1 = Complex.exp (1 / p 0)}` with
`{p : Fin 2 → ℂ | p 0 = 0}` is not chart `2`-Hausdorff null in `ℂ²`. -/
theorem not_isChartHausdorffNull_two_closure_expInvGraph_inter :
    ¬ IsChartHausdorffNull (Fin 2 → ℂ) 2
      (closure {p : Fin 2 → ℂ | p 0 ≠ 0 ∧ p 1 = Complex.exp (1 / p 0)} ∩
        {p : Fin 2 → ℂ | p 0 = 0}) := by
  rw [isChartHausdorffNull_model_iff]
  exact hausdorffMeasure_two_closure_expInvGraph_inter_ne_zero

/-- The closure of `{p : Fin 2 → ℂ | p 0 ≠ 0 ∧ p 1 = Complex.exp (1 / p 0)}` is not
complex-analytic at `0 ∈ ℂ²`. -/
theorem not_complexAnalyticAt_closure_expInvGraph :
    ¬ ComplexAnalyticAt (closure {p : Fin 2 → ℂ | p 0 ≠ 0 ∧ p 1 = Complex.exp (1 / p 0)}) 0 := by
  intro hca
  obtain ⟨W, hWo, h0W, m, f, hf, hW⟩ := hca.exists_isOpen
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hWo 0 h0W
  have hslice (i : Fin m) {w : ℂ} (hw_ball : w ∈ ball (0 : ℂ) r) (hw_ne : w ≠ 0) :
      ∀ z ∈ ball (0 : ℂ) r, f i ![z, w] = 0 := by
    have hline_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ f i ![z, w]) (ball 0 r) := fun z hz ↦ by
      have hzw : ![z, w] ∈ ball (0 : Fin 2 → ℂ) r := by
        rw [mem_ball_zero_iff, pi_norm_lt_iff hr]
        intro j; fin_cases j
        · exact mem_ball_zero_iff.1 hz
        · exact mem_ball_zero_iff.1 hw_ball
      have harg : AnalyticAt ℂ (fun z' : ℂ ↦ z' • ![1, 0] + ![0, w]) z :=
        (analyticAt_id.smul analyticAt_const).add analyticAt_const
      have hcomp : (fun z' : ℂ ↦ f i ![z', w]) =
          (f i) ∘ (fun z' : ℂ ↦ z' • ![1, 0] + ![0, w]) := by
        ext z'; congr 1; ext j; fin_cases j <;> simp
      rw [hcomp]
      exact (hf i _ (hball hzw)).comp_of_eq harg (by ext j; fin_cases j <;> simp)
    obtain ⟨hz_lim, hz_ne, hz_exp⟩ := expInvGraph_log_seq_spec hw_ne
    let seq : ℕ → ℂ := fun k ↦ (Complex.log w + 2 * (π : ℂ) * Complex.I * (k : ℂ))⁻¹
    have hz_ball : ∀ᶠ k in atTop, seq k ∈ ball (0 : ℂ) r :=
      hz_lim.eventually (isOpen_ball.mem_nhds (mem_ball_self hr))
    have hz_eq : ∀ᶠ k in atTop, f i ![seq k, w] = 0 := by
      filter_upwards [hz_ne, hz_exp, hz_ball] with k hk_ne hk_exp hk_ball
      have hmem_ball : ![seq k, w] ∈ ball (0 : Fin 2 → ℂ) r := by
        rw [mem_ball_zero_iff, pi_norm_lt_iff hr]
        intro j; fin_cases j
        · exact mem_ball_zero_iff.1 hk_ball
        · exact mem_ball_zero_iff.1 hw_ball
      have hmem_A : ![seq k, w] ∈
          closure {p : Fin 2 → ℂ | p 0 ≠ 0 ∧ p 1 = Complex.exp (1 / p 0)} ∩ W :=
        ⟨subset_closure ⟨hk_ne, hk_exp.symm⟩, hball hmem_ball⟩
      exact (Set.ext_iff.1 hW ![seq k, w] |>.1 hmem_A).1 i
    exact eqOn_zero_ball_of_tendsto_ne_zero hr hline_an hz_lim hz_ne hz_eq
  have hr2_mem : Complex.ofReal (r / 2) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le]
    exact half_lt_self hr
  have hpt_ball : ![Complex.ofReal (r / 2), 0] ∈ ball (0 : Fin 2 → ℂ) r := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hr]
    intro j; fin_cases j
    · exact mem_ball_zero_iff.1 hr2_mem
    · simpa using hr
  have hzero (i : Fin m) : f i ![Complex.ofReal (r / 2), 0] = 0 := by
    have hcont : ContinuousAt (fun w : ℂ ↦ f i ![Complex.ofReal (r / 2), w]) 0 := by
      have hcomp : (fun w : ℂ ↦ f i ![Complex.ofReal (r / 2), w]) =
          (f i) ∘ (fun w : ℂ ↦ ![Complex.ofReal (r / 2), 0] + w • ![0, 1]) := by
        ext w; congr 1; ext j; fin_cases j <;> simp
      rw [hcomp]
      exact (hf i _ (hball hpt_ball)).continuousAt.comp_of_eq
        (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
        (by ext j; fin_cases j <;> simp)
    refine tendsto_nhds_unique (hcont.tendsto.comp (tendsto_ofReal_div_nat (r := r))) ?_
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards with k
    have hpos : (0 : ℝ) < r / (k + 2 : ℝ) := by positivity
    have hball_k : Complex.ofReal (r / (k + 2 : ℝ)) ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hpos.le]
      exact div_lt_self hr (by linarith)
    exact (hslice i hball_k (Complex.ofReal_ne_zero.2 hpos.ne') _ hr2_mem).symm
  have hmem : ![Complex.ofReal (r / 2), 0] ∈ {y | ∀ i, f i y = 0} ∩ W :=
    ⟨hzero, hball hpt_ball⟩
  rw [← hW, closure_expInvGraph_eq] at hmem
  rcases hmem.1 with ⟨-, h0⟩ | h0
  · exact Complex.exp_ne_zero _ h0.symm
  · have hre : r / 2 = 0 := Complex.ofReal_eq_zero.1 h0
    linarith

end ExpInvWitness

end TauCeti
