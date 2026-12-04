module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import PaperLib.Analysis.PDE.EpigraphFlux.Lipschitz

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.MeasureTheory.Function.AreaFormula.Graph

/-!
# Graph-Bounded Slabs, Hydrostatic Reduction, and Solenoidal Euclidean Bridges

This module develops graph-bounded slab domains `graphSlab b h B` in `WithLp 2 (ℝ × E)` bounded
between lower and upper Lipschitz graphs `b ≤ h` over a horizontal base `B ⊆ E`, establishes
the Fubini integration formula and the master slab divergence reduction separating vertical
boundary fluxes from the divergence of the depth-integrated horizontal flux, proves hydrostatic
vertical-gravity and divergence-free slab transport corollaries, and bridges the Lipschitz
epigraph divergence theorems to `TauCeti.PDE.IsClassicalDivergenceFreeOn`,
`TauCeti.PDE.IsWeakDivergenceFreeOn`, `DomainRegularity.euclideanSplitEquiv`, and
`MeasureTheory.fderivDivergence` together with positive and negative witnesses.

## Main declarations

* `TauCeti.PDE.graphSlab`, `TauCeti.PDE.closedGraphSlab`: open and closed slab regions bounded
  between two height functions `b, h : E → ℝ` over `B : Set E`, with `_def`, `@[simp, grind =]`
  membership, openness, measurability, closedness, compactness, boundedness, closure, and
  Fubini (`TauCeti.PDE.setIntegral_graphSlab`) identities.
* `TauCeti.PDE.pointwiseDiv_intervalIntegral_eq_of_differentiableAt`,
  `TauCeti.PDE.pointwiseDiv_intervalIntegral_sub_eq_of_differentiableAt`: Leibniz differentiation
  under the vertical integral for Lipschitz graph endpoints at differentiability points.
* `TauCeti.PDE.integral_pointwiseDiv_graphSlab_eq_flux_add_horizontalDiv`: master slab
  divergence reduction expressing `∫_{graphSlab b h B} div F` as top minus bottom normal fluxes
  plus the horizontal integral of `div_y (∫_{b y}^{h y} F_snd(z, y) dz)`.
* `TauCeti.PDE.setIntegral_graphSlab_hydrostatic`: hydrostatic vertical-gravity balance identity
  across a graph-bounded slab.
* `TauCeti.PDE.integral_horizontalFlux_eq_of_isClassicalDivergenceFreeOn_graphSlab`: vanishing
  mean horizontal divergence for divergence-free fields with zero top and bottom normal flux.
* `TauCeti.PDE.setIntegral_inner_gradient_normalEpigraph_eq_flux`: pairing of classically
  divergence-free fields against test gradients `∇ χ` on `normalEpigraph φ`.
* `TauCeti.PDE.integral_pointwiseDiv_euclideanEpigraph_of_lipschitz`: Euclidean-space
  epigraph divergence theorem via `euclideanSplitEquiv` and `MeasureTheory.fderivDivergence`.
* `TauCeti.PDE.integral_pointwiseDiv_vShapeSlab_witness`,
  `TauCeti.PDE.not_integral_pointwiseDiv_normalEpigraph_eq_zero`: positive V-shaped Lipschitz
  slab witness and negative non-zero-flux epigraph witness.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace intervalIntegral NNReal

/-! ### 1. Graph-Bounded Slab Domains and Fubini Integration -/

section SlabDomains

variable {E : Type*}

/-- The slab `{x : WithLp 2 (ℝ × E) | x.snd ∈ B ∧ b x.snd < x.fst ∧ x.fst < h x.snd}`
between a lower graph `b : E → ℝ` and an upper graph `h : E → ℝ` over a base `B : Set E`. -/
def graphSlab (b h : E → ℝ) (B : Set E) : Set (WithLp 2 (ℝ × E)) :=
  {x | x.snd ∈ B ∧ b x.snd < x.fst ∧ x.fst < h x.snd}

/-- The closed slab `{x : WithLp 2 (ℝ × E) | x.snd ∈ B ∧ b x.snd ≤ x.fst ∧ x.fst ≤ h x.snd}`
between a lower graph `b : E → ℝ` and an upper graph `h : E → ℝ` over a base `B : Set E`. -/
def closedGraphSlab (b h : E → ℝ) (B : Set E) : Set (WithLp 2 (ℝ × E)) :=
  {x | x.snd ∈ B ∧ b x.snd ≤ x.fst ∧ x.fst ≤ h x.snd}

/-- Definitional unfolding of `TauCeti.PDE.graphSlab`. -/
theorem graphSlab_def (b h : E → ℝ) (B : Set E) :
    graphSlab b h B = {x | x.snd ∈ B ∧ b x.snd < x.fst ∧ x.fst < h x.snd} := rfl

/-- Membership characterization for `TauCeti.PDE.graphSlab`. -/
@[simp, grind =]
theorem mem_graphSlab (b h : E → ℝ) (B : Set E) (x : WithLp 2 (ℝ × E)) :
    x ∈ graphSlab b h B ↔ x.snd ∈ B ∧ b x.snd < x.fst ∧ x.fst < h x.snd := Iff.rfl

/-- Definitional unfolding of `TauCeti.PDE.closedGraphSlab`. -/
theorem closedGraphSlab_def (b h : E → ℝ) (B : Set E) :
    closedGraphSlab b h B = {x | x.snd ∈ B ∧ b x.snd ≤ x.fst ∧ x.fst ≤ h x.snd} := rfl

/-- Membership characterization for `TauCeti.PDE.closedGraphSlab`. -/
@[simp, grind =]
theorem mem_closedGraphSlab (b h : E → ℝ) (B : Set E) (x : WithLp 2 (ℝ × E)) :
    x ∈ closedGraphSlab b h B ↔ x.snd ∈ B ∧ b x.snd ≤ x.fst ∧ x.fst ≤ h x.snd := Iff.rfl

/-- `graphSlab b h B` is always contained in `closedGraphSlab b h B`. -/
theorem graphSlab_subset_closedGraphSlab (b h : E → ℝ) (B : Set E) :
    graphSlab b h B ⊆ closedGraphSlab b h B := fun _ hx ↦
  ⟨hx.1, hx.2.1.le, hx.2.2.le⟩

section Topology

variable [TopologicalSpace E]

/-- `graphSlab b h B` is open when `b`, `h` are continuous and `B` is open. -/
theorem isOpen_graphSlab {b h : E → ℝ} {B : Set E} (hb : Continuous b) (hh : Continuous h)
    (hB : IsOpen B) : IsOpen (graphSlab b h B) := by
  have hsnd : Continuous (fun x : WithLp 2 (ℝ × E) ↦ x.snd) :=
    (WithLp.prod_continuous_ofLp 2 ℝ E).snd
  have hfst : Continuous (fun x : WithLp 2 (ℝ × E) ↦ x.fst) :=
    (WithLp.prod_continuous_ofLp 2 ℝ E).fst
  rw [graphSlab_def]
  exact (hB.preimage hsnd).inter ((isOpen_lt (hb.comp hsnd) hfst).inter
    (isOpen_lt hfst (hh.comp hsnd)))

/-- `closedGraphSlab b h B` is closed when `b`, `h` are continuous and `B` is closed. -/
theorem isClosed_closedGraphSlab {b h : E → ℝ} {B : Set E} (hb : Continuous b)
    (hh : Continuous h) (hB : IsClosed B) : IsClosed (closedGraphSlab b h B) := by
  have hsnd : Continuous (fun x : WithLp 2 (ℝ × E) ↦ x.snd) :=
    (WithLp.prod_continuous_ofLp 2 ℝ E).snd
  have hfst : Continuous (fun x : WithLp 2 (ℝ × E) ↦ x.fst) :=
    (WithLp.prod_continuous_ofLp 2 ℝ E).fst
  rw [closedGraphSlab_def]
  exact (hB.preimage hsnd).inter ((isClosed_le (hb.comp hsnd) hfst).inter
    (isClosed_le hfst (hh.comp hsnd)))

/-- `closedGraphSlab b h B` is compact when `b`, `h` are continuous and `B` is compact. -/
theorem isCompact_closedGraphSlab [T2Space E] {b h : E → ℝ} {B : Set E} (hb : Continuous b)
    (hh : Continuous h) (hB : IsCompact B) : IsCompact (closedGraphSlab b h B) := by
  rcases B.eq_empty_or_nonempty with rfl | hne
  · simp [closedGraphSlab_def]
  obtain ⟨ymin, _, hymin⟩ := hB.exists_isMinOn hne hb.continuousOn
  obtain ⟨ymax, _, hymax⟩ := hB.exists_isMaxOn hne hh.continuousOn
  let Kprod : Set (ℝ × E) := Icc (b ymin) (h ymax) ×ˢ B
  have hKcpt : IsCompact ((WithLp.homeomorphProd 2 ℝ E).symm '' Kprod) :=
    (isCompact_Icc.prod hB).image (WithLp.homeomorphProd 2 ℝ E).symm.continuous
  have hsub : closedGraphSlab b h B ⊆ (WithLp.homeomorphProd 2 ℝ E).symm '' Kprod := by
    intro x hx
    refine ⟨(x.fst, x.snd), ⟨⟨(hymin hx.1).trans hx.2.1, hx.2.2.trans (hymax hx.1)⟩, hx.1⟩, ?_⟩
    exact (WithLp.homeomorphProd 2 ℝ E).symm_apply_apply x
  exact hKcpt.of_isClosed_subset (isClosed_closedGraphSlab hb hh hB.isClosed) hsub

/-- When `b < h` on a set `B` and `b, h` are continuous, the closure of `graphSlab b h B`
equals `closedGraphSlab b h (closure B)`. -/
theorem closure_graphSlab_eq {b h : E → ℝ} {B : Set E} (hb : Continuous b) (hh : Continuous h)
    (hbh : ∀ y ∈ B, b y < h y) :
    closure (graphSlab b h B) = closedGraphSlab b h (closure B) := by
  refine subset_antisymm ?_ ?_
  · refine closure_minimal ?_ (isClosed_closedGraphSlab hb hh isClosed_closure)
    intro x hx
    exact ⟨subset_closure hx.1, hx.2.1.le, hx.2.2.le⟩
  · intro x hx
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨V, hVU, hVopen, hVx⟩ := mem_nhds_iff.mp hU
    have hx_eq : (WithLp.homeomorphProd 2 ℝ E).symm (x.fst, x.snd) = x :=
      (WithLp.homeomorphProd 2 ℝ E).symm_apply_apply x
    have hpre : (WithLp.homeomorphProd 2 ℝ E).symm ⁻¹' V ∈ 𝓝 (x.fst, x.snd) :=
      ((WithLp.homeomorphProd 2 ℝ E).symm.continuous.continuousAt.preimage_mem_nhds
        (hx_eq.symm ▸ hVopen.mem_nhds hVx))
    obtain ⟨I, hI, W, hW, hIW⟩ := mem_nhds_prod_iff.mp hpre
    obtain ⟨ε, hε, hIball⟩ := Metric.mem_nhds_iff.mp hI
    have hbx_le : b x.snd ≤ x.fst := hx.2.1
    have hx_le_h : x.fst ≤ h x.snd := hx.2.2
    have hW2 : W ∩ b ⁻¹' Iio (x.fst + ε / 2) ∩ h ⁻¹' Ioi (x.fst - ε / 2) ∈ 𝓝 x.snd :=
      Filter.inter_mem (Filter.inter_mem hW
        (hb.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by linarith))))
        (hh.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by linarith)))
    have hcl_snd : x.snd ∈ closure B := hx.1
    obtain ⟨y', hy'W, hy'B⟩ := mem_closure_iff_nhds.mp hcl_snd _ hW2
    rcases hy'W with ⟨⟨hy'W0, hy'b⟩, hy'h⟩
    have hy'lt : b y' < h y' := hbh y' hy'B
    have hlo : max (b y') (x.fst - ε / 2) < min (h y') (x.fst + ε / 2) := by
      simp only [lt_min_iff, max_lt_iff]
      have hy'b' : b y' < x.fst + ε / 2 := hy'b
      have hy'h' : x.fst - ε / 2 < h y' := hy'h
      exact ⟨⟨hy'lt, hy'h'⟩, ⟨hy'b', by linarith⟩⟩
    let t := (max (b y') (x.fst - ε / 2) + min (h y') (x.fst + ε / 2)) / 2
    have hbt : b y' < t :=
      (le_max_left (b y') (x.fst - ε / 2)).trans_lt (by dsimp [t]; linarith)
    have hth : t < h y' :=
      (by dsimp [t]; linarith : t < min (h y') (x.fst + ε / 2)).trans_le
        (min_le_left (h y') (x.fst + ε / 2))
    have htI : t ∈ I := by
      refine hIball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : x.fst - ε / 2 < t :=
        (le_max_right (b y') (x.fst - ε / 2)).trans_lt (by dsimp [t]; linarith)
      have h2 : t < x.fst + ε / 2 :=
        (by dsimp [t]; linarith : t < min (h y') (x.fst + ε / 2)).trans_le
          (min_le_right (h y') (x.fst + ε / 2))
      constructor <;> linarith
    refine ⟨WithLp.toLp 2 (t, y'), hVU (hIW ⟨htI, hy'W0⟩), hy'B, hbt, hth⟩

end Topology

section Bounded

variable {E : Type*}

/-- `graphSlab b h B` is bounded when `b`, `h` are continuous, `E` is finite-dimensional, and
`B` is bounded. -/
theorem isBounded_graphSlab [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {b h : E → ℝ} {B : Set E} (hb : Continuous b) (hh : Continuous h)
    (hB : Bornology.IsBounded B) : Bornology.IsBounded (graphSlab b h B) := by
  have hsub : graphSlab b h B ⊆ closedGraphSlab b h (closure B) := fun x hx ↦
    ⟨subset_closure hx.1, hx.2.1.le, hx.2.2.le⟩
  exact (isCompact_closedGraphSlab hb hh hB.isCompact_closure).isBounded.subset hsub

end Bounded

section MeasurableAndFubini

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `graphSlab b h B` is measurable whenever `b`, `h`, and `B` are measurable. -/
theorem measurableSet_graphSlab {b h : E → ℝ} {B : Set E} (hb : Measurable b)
    (hh : Measurable h) (hB : MeasurableSet B) : MeasurableSet (graphSlab b h B) := by
  have hsnd : Measurable (fun x : WithLp 2 (ℝ × E) ↦ x.snd) :=
    (WithLp.prod_continuous_ofLp 2 ℝ E).snd.measurable
  have hfst : Measurable (fun x : WithLp 2 (ℝ × E) ↦ x.fst) :=
    (WithLp.prod_continuous_ofLp 2 ℝ E).fst.measurable
  rw [graphSlab_def]
  exact (hB.preimage hsnd).inter ((measurableSet_lt (hb.comp hsnd) hfst).inter
    (measurableSet_lt hfst (hh.comp hsnd)))

/-- **Fubini theorem on a graph-bounded slab**: for `b ≤ h` on a measurable set `B` and any
integrable `g : WithLp 2 (ℝ × E) → F` on `graphSlab b h B`,
`∫ x in graphSlab b h B, g x = ∫ y in B, ∫ z in b y..h y, g (WithLp.toLp 2 (z, y))`. -/
theorem setIntegral_graphSlab {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {b h : E → ℝ} {B : Set E} (hb : Measurable b) (hh : Measurable h) (hB : MeasurableSet B)
    (hbh : ∀ y ∈ B, b y ≤ h y) {g : WithLp 2 (ℝ × E) → F}
    (hg : IntegrableOn g (graphSlab b h B) volume) :
    ∫ x in graphSlab b h B, g x =
      ∫ y in B, ∫ z in b y..h y, g (WithLp.toLp 2 (z, y)) := by
  let S : Set (ℝ × E) := (WithLp.toLp 2) ⁻¹' graphSlab b h B
  have hS_meas : MeasurableSet S :=
    (measurableSet_graphSlab hb hh hB).preimage
      (WithLp.homeomorphProd 2 ℝ E).symm.continuous.measurable
  have hvp := WithLp.volume_preserving_toLp ℝ E
  have hgS : IntegrableOn (fun p : ℝ × E ↦ g (WithLp.toLp 2 p)) S (volume.prod volume) := by
    have hemb : MeasurableEmbedding (WithLp.toLp 2 : ℝ × E → WithLp 2 (ℝ × E)) :=
      (WithLp.homeomorphProd 2 ℝ E).symm.measurableEmbedding
    rw [← Measure.volume_eq_prod]
    exact (hvp.integrableOn_comp_preimage hemb).mpr hg
  have hind : Integrable (S.indicator (fun p : ℝ × E ↦ g (WithLp.toLp 2 p))) (volume.prod volume) :=
    hgS.integrable_indicator hS_meas
  rw [← hvp.setIntegral_preimage_emb (WithLp.homeomorphProd 2 ℝ E).symm.measurableEmbedding
    g (graphSlab b h B), Measure.volume_eq_prod]
  change ∫ p in S, g (WithLp.toLp 2 p) ∂(volume.prod volume) = _
  rw [← integral_indicator hS_meas, integral_prod_symm _ hind, ← integral_indicator hB]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ B
  · rw [indicator_of_mem hy, intervalIntegral.integral_of_le (hbh y hy)]
    have hslice : (fun z : ℝ ↦ S.indicator (fun p : ℝ × E ↦ g (WithLp.toLp 2 p)) (z, y)) =
        (Ioo (b y) (h y)).indicator (fun z : ℝ ↦ g (WithLp.toLp 2 (z, y))) := by
      funext z
      by_cases hz : z ∈ Ioo (b y) (h y)
      · have hzS : (z, y) ∈ S := by simpa [S, mem_graphSlab] using ⟨hy, hz.1, hz.2⟩
        rw [indicator_of_mem hzS, indicator_of_mem hz]
      · have hzS : (z, y) ∉ S := fun hm ↦ by
          have hm' := hm
          simp only [S, mem_preimage, mem_graphSlab, WithLp.toLp_fst, WithLp.toLp_snd] at hm'
          exact hz ⟨hm'.2.1, hm'.2.2⟩
        rw [indicator_of_notMem hzS, indicator_of_notMem hz]
    dsimp only
    rw [hslice, integral_indicator measurableSet_Ioo]
    exact setIntegral_congr_set Ioo_ae_eq_Ioc
  · rw [indicator_of_notMem hy]
    have hzero : ∀ z : ℝ, S.indicator (fun p : ℝ × E ↦ g (WithLp.toLp 2 p)) (z, y) = 0 :=
      fun z ↦ indicator_of_notMem (fun hm ↦ by
        have hm' := hm
        simp only [S, mem_preimage, mem_graphSlab, WithLp.toLp_snd] at hm'
        exact hy hm'.1) _
    simp [hzero]

end MeasurableAndFubini

end SlabDomains

/-! ### 2. Master Graph-Bounded Slab Divergence Reduction and Hydrostatic Balance -/

section MasterSlabReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma hasFDerivAt_intervalIntegral_right_fst
    {g : WithLp 2 (ℝ × E) → E} (hg : ContDiff ℝ 1 g) (y₀ : E) (t₀ : ℝ) :
    HasFDerivAt
      (fun p : E × ℝ ↦ ∫ z in (0 : ℝ)..p.2, g (WithLp.toLp 2 (z, p.1)))
      ((∫ z in (0 : ℝ)..t₀,
          fderiv ℝ (fun w ↦ g (WithLp.toLp 2 (z, w))) y₀).comp
            (ContinuousLinearMap.fst ℝ E ℝ) +
        (ContinuousLinearMap.snd ℝ E ℝ).smulRight (g (WithLp.toLp 2 (t₀, y₀))))
      (y₀, t₀) := by
  let Φ : E × ℝ → E := fun p ↦ ∫ z in (0 : ℝ)..p.2, g (WithLp.toLp 2 (z, p.1))
  let Ay : E →L[ℝ] E := ∫ z in (0 : ℝ)..t₀, fderiv ℝ (fun w ↦ g (WithLp.toLp 2 (z, w))) y₀
  let L : (E × ℝ) →L[ℝ] E :=
    Ay.comp (ContinuousLinearMap.fst ℝ E ℝ) +
      (ContinuousLinearMap.snd ℝ E ℝ).smulRight (g (WithLp.toLp 2 (t₀, y₀)))
  have hprod_cd : ContDiff ℝ 1 (fun q : E × ℝ ↦ g (WithLp.toLp 2 (q.2, q.1))) :=
    hg.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff.comp
      (contDiff_snd.prodMk contDiff_fst))
  have hpart_y : HasFDerivAt (fun y : E ↦ ∫ z in (0 : ℝ)..t₀, g (WithLp.toLp 2 (z, y))) Ay y₀ :=
    intervalIntegral.hasFDerivAt_integral_of_contDiffOn (univ_mem : univ ∈ 𝓝 y₀)
      (hprod_cd.contDiffOn)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hy_bound : ∀ᶠ h : E × ℝ in 𝓝 0,
      ‖(∫ z in (0 : ℝ)..t₀, g (WithLp.toLp 2 (z, y₀ + h.1))) -
        (∫ z in (0 : ℝ)..t₀, g (WithLp.toLp 2 (z, y₀))) - Ay h.1‖ ≤ (c / 2) * ‖h.1‖ := by
    have hlo := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hpart_y).bound (half_pos hc)
    exact ((continuous_fst : Continuous fun p : E × ℝ ↦ p.1).tendsto 0).eventually hlo
  have ht_cont : ContinuousAt (fun q : ℝ × E ↦ g (WithLp.toLp 2 q)) (t₀, y₀) :=
    (hg.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff).continuous.continuousAt
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.1 ht_cont (c / 2) (half_pos hc)
  have ht_bound : ∀ᶠ h : E × ℝ in 𝓝 0, ‖h‖ < δ := by
    filter_upwards [Metric.ball_mem_nhds (0 : E × ℝ) hδ] with h hh
    simpa [Metric.mem_ball, dist_zero_right] using hh
  filter_upwards [hy_bound, ht_bound] with h hy_bd ht_bd
  have hsplit : Φ (y₀ + h.1, t₀ + h.2) - Φ (y₀, t₀) - L h =
      ((∫ z in t₀..(t₀ + h.2), (g (WithLp.toLp 2 (z, y₀ + h.1)) - g (WithLp.toLp 2 (t₀, y₀))))) +
        ((∫ z in (0 : ℝ)..t₀, g (WithLp.toLp 2 (z, y₀ + h.1))) -
          (∫ z in (0 : ℝ)..t₀, g (WithLp.toLp 2 (z, y₀))) - Ay h.1) := by
    have hcont_sub : Continuous (fun z : ℝ ↦ g (WithLp.toLp 2 (z, y₀ + h.1))) :=
      hg.continuous.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
        (continuous_id.prodMk continuous_const))
    have hadj : ∫ z in (0 : ℝ)..(t₀ + h.2), g (WithLp.toLp 2 (z, y₀ + h.1)) =
        (∫ z in (0 : ℝ)..t₀, g (WithLp.toLp 2 (z, y₀ + h.1))) +
          ∫ z in t₀..(t₀ + h.2), g (WithLp.toLp 2 (z, y₀ + h.1)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont_sub.intervalIntegrable 0 t₀)
        (hcont_sub.intervalIntegrable t₀ (t₀ + h.2))).symm
    have hsub_int :
        (∫ z in t₀..(t₀ + h.2), (g (WithLp.toLp 2 (z, y₀ + h.1)) - g (WithLp.toLp 2 (t₀, y₀)))) =
          (∫ z in t₀..(t₀ + h.2), g (WithLp.toLp 2 (z, y₀ + h.1))) -
            h.2 • g (WithLp.toLp 2 (t₀, y₀)) := by
      rw [intervalIntegral.integral_sub (hcont_sub.intervalIntegrable t₀ (t₀ + h.2))
        intervalIntegrable_const, intervalIntegral.integral_const]
      simp [add_sub_cancel_left]
    have hL_eval : L h = Ay h.1 + h.2 • g (WithLp.toLp 2 (t₀, y₀)) := rfl
    dsimp only [Φ]
    rw [hadj, hsub_int, hL_eval]
    abel
  have ht_norm : ‖∫ z in t₀..(t₀ + h.2),
      (g (WithLp.toLp 2 (z, y₀ + h.1)) - g (WithLp.toLp 2 (t₀, y₀)))‖ ≤ (c / 2) * |h.2| := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := c / 2)
      fun z hz ↦ ?_).trans_eq ?_
    · have hdist_z : dist z t₀ ≤ |h.2| := by
        rw [Real.dist_eq]
        rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hz) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (sub_nonneg.2 h1)]
          linarith [le_abs_self h.2]
        · rw [abs_of_nonpos (sub_nonpos.2 h2)]
          linarith [neg_le_abs h.2]
      have hdist_prod : dist (z, y₀ + h.1) (t₀, y₀) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        have h_fst : dist z t₀ < δ :=
          hdist_z.trans_lt ((le_max_right ‖h.1‖ ‖h.2‖ : |h.2| ≤ ‖h‖).trans_lt ht_bd)
        have h_snd : dist (y₀ + h.1) y₀ < δ := by
          rw [dist_eq_norm, add_sub_cancel_left]
          exact (le_max_left ‖h.1‖ ‖h.2‖ : ‖h.1‖ ≤ ‖h‖).trans_lt ht_bd
        exact ⟨h_fst, h_snd⟩
      rw [← dist_eq_norm]
      exact (hδ_ball hdist_prod).le
    · rw [add_sub_cancel_left, mul_comm]
  change ‖Φ (y₀ + h.1, t₀ + h.2) - Φ (y₀, t₀) - L h‖ ≤ c * ‖h‖
  rw [hsplit]
  calc ‖(∫ z in t₀..(t₀ + h.2), (g (WithLp.toLp 2 (z, y₀ + h.1)) - g (WithLp.toLp 2 (t₀, y₀)))) +
          ((∫ z in (0 : ℝ)..t₀, g (WithLp.toLp 2 (z, y₀ + h.1))) -
            (∫ z in (0 : ℝ)..t₀, g (WithLp.toLp 2 (z, y₀))) - Ay h.1)‖
      ≤ ‖∫ z in t₀..(t₀ + h.2), (g (WithLp.toLp 2 (z, y₀ + h.1)) - g (WithLp.toLp 2 (t₀, y₀)))‖ +
          ‖(∫ z in (0 : ℝ)..t₀, g (WithLp.toLp 2 (z, y₀ + h.1))) -
            (∫ z in (0 : ℝ)..t₀, g (WithLp.toLp 2 (z, y₀))) - Ay h.1‖ := norm_add_le _ _
    _ ≤ (c / 2) * |h.2| + (c / 2) * ‖h.1‖ := add_le_add ht_norm hy_bd
    _ ≤ (c / 2) * ‖h‖ + (c / 2) * ‖h‖ := by
        gcongr
        · exact le_max_right ‖h.1‖ ‖h.2‖
        · exact le_max_left ‖h.1‖ ‖h.2‖
    _ = c * ‖h‖ := by ring

omit [MeasurableSpace E] [BorelSpace E] in
private lemma linearMap_trace_rankOne_eq' (u : E) (L : E →L[ℝ] ℝ) :
    LinearMap.trace ℝ E ((L.smulRight u : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      ⟪u, (InnerProductSpace.toDual ℝ E).symm L⟫_ℝ := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply, inner_smul_right]
  have hsum : ∑ i : Fin (finrank ℝ E), L (b i) * ⟪b i, u⟫_ℝ =
      L (∑ i : Fin (finrank ℝ E), ⟪b i, u⟫_ℝ • b i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [hsum, b.sum_repr' u, real_inner_comm]
  exact (InnerProductSpace.toDual_symm_apply).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_fderiv_snd_slice {g : WithLp 2 (ℝ × E) → E} (hg : ContDiff ℝ 1 g)
    (y₀ : E) :
    Continuous (fun z : ℝ ↦ fderiv ℝ (fun w : E ↦ g (WithLp.toLp 2 (z, w))) y₀) := by
  have hprod : ContDiff ℝ 1 (fun q : ℝ × E ↦ g (WithLp.toLp 2 q)) :=
    hg.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff
  let inrL : E →L[ℝ] (ℝ × E) := ContinuousLinearMap.inr ℝ ℝ E
  have heq : (fun z : ℝ ↦ fderiv ℝ (fun w : E ↦ g (WithLp.toLp 2 (z, w))) y₀) =
      fun z : ℝ ↦ (fderiv ℝ (fun q : ℝ × E ↦ g (WithLp.toLp 2 q)) (z, y₀)).comp inrL := by
    funext z
    exact ((hprod.differentiable one_ne_zero (z, y₀)).hasFDerivAt.comp y₀
      ((hasFDerivAt_const z y₀).prodMk (hasFDerivAt_id y₀))).fderiv
  rw [heq]
  exact ((ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip inrL).continuous.comp
    ((hprod.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk continuous_const))

omit [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_pointwiseDiv_snd_slice {g : WithLp 2 (ℝ × E) → E} (hg : ContDiff ℝ 1 g)
    (y₀ : E) :
    Continuous (fun z : ℝ ↦ pointwiseDiv (fun w : E ↦ g (WithLp.toLp 2 (z, w))) y₀) := by
  let b := stdOrthonormalBasis ℝ E
  have htr : (fun z : ℝ ↦ pointwiseDiv (fun w : E ↦ g (WithLp.toLp 2 (z, w))) y₀) =
      fun z : ℝ ↦ ∑ i, ⟪b i, fderiv ℝ (fun w ↦ g (WithLp.toLp 2 (z, w))) y₀ (b i)⟫_ℝ :=
    funext fun z ↦ by rw [pointwiseDiv_apply, LinearMap.trace_eq_sum_inner _ b]; rfl
  rw [htr]
  exact continuous_finsetSum _ fun i _ ↦
    continuous_const.inner ((continuous_fderiv_snd_slice hg y₀).clm_apply continuous_const)

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Leibniz divergence rule under the vertical integral**: for a `C¹` horizontal vector field
`g : WithLp 2 (ℝ × E) → E` and a function `φ : E → ℝ` differentiable at `y₀`,
`div_y (∫_0^{φ(y)} g(z, y) dz)(y₀) = ∫_0^{φ(y₀)} div_y g(z, y₀) dz + ⟪g(φ(y₀), y₀), ∇ φ(y₀)⟫`. -/
theorem pointwiseDiv_intervalIntegral_eq_of_differentiableAt
    {g : WithLp 2 (ℝ × E) → E} (hg : ContDiff ℝ 1 g)
    {φ : E → ℝ} {y₀ : E} (hφ : DifferentiableAt ℝ φ y₀) :
    pointwiseDiv (fun y : E ↦ ∫ z in (0 : ℝ)..φ y, g (WithLp.toLp 2 (z, y))) y₀ =
      (∫ z in (0 : ℝ)..φ y₀, pointwiseDiv (fun w : E ↦ g (WithLp.toLp 2 (z, w))) y₀) +
        ⟪g (normalGraphEmbedding φ y₀), ∇ φ y₀⟫_ℝ := by
  have hcomp := (hasFDerivAt_intervalIntegral_right_fst hg y₀ (φ y₀)).comp y₀
    ((hasFDerivAt_id y₀).prodMk hφ.hasFDerivAt)
  change HasFDerivAt (fun y : E ↦ ∫ z in (0 : ℝ)..φ y, g (WithLp.toLp 2 (z, y))) _ y₀ at hcomp
  have hderiv_eq : fderiv ℝ (fun y : E ↦ ∫ z in (0 : ℝ)..φ y, g (WithLp.toLp 2 (z, y))) y₀ =
      (∫ z in (0 : ℝ)..φ y₀, fderiv ℝ (fun w ↦ g (WithLp.toLp 2 (z, w))) y₀) +
        (fderiv ℝ φ y₀).smulRight (g (normalGraphEmbedding φ y₀)) := by
    rw [hcomp.fderiv]
    ext v
    have hge : normalGraphEmbedding φ y₀ = WithLp.toLp 2 (φ y₀, y₀) :=
      (WithLp.ext_iff 2).2
        (Prod.ext (normalGraphEmbedding_fst φ y₀) (normalGraphEmbedding_snd φ y₀))
    simp [hge]
  rw [pointwiseDiv_apply, hderiv_eq, ContinuousLinearMap.toLinearMap_add, LinearMap.map_add,
    linearMap_trace_rankOne_eq']
  congr 1
  let b := stdOrthonormalBasis ℝ E
  let T_tr : (E →L[ℝ] E) →L[ℝ] ℝ :=
    ∑ i : Fin (finrank ℝ E),
      ((innerSL ℝ (b i)).comp (ContinuousLinearMap.apply ℝ E (b i)))
  have htr_T (A : E →L[ℝ] E) : LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) = T_tr A := by
    rw [LinearMap.trace_eq_sum_inner _ b]
    simp [T_tr]
  rw [htr_T, ← T_tr.intervalIntegral_comp_comm
    ((continuous_fderiv_snd_slice hg y₀).intervalIntegrable 0 (φ y₀))]
  refine intervalIntegral.integral_congr fun z _ ↦ ?_
  rw [← htr_T]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Two-sided Leibniz divergence rule under the vertical integral**: for a `C¹` horizontal
field `g : WithLp 2 (ℝ × E) → E` and functions `b, h : E → ℝ` differentiable at `y₀`,
`div_y (∫_{b(y)}^{h(y)} g(z, y) dz)(y₀) =
  ∫_{b(y₀)}^{h(y₀)} div_y g(z, y₀) dz + ⟪g(h(y₀), y₀), ∇ h(y₀)⟫ - ⟪g(b(y₀), y₀), ∇ b(y₀)⟫`. -/
theorem pointwiseDiv_intervalIntegral_sub_eq_of_differentiableAt
    {g : WithLp 2 (ℝ × E) → E} (hg : ContDiff ℝ 1 g)
    {b h : E → ℝ} {y₀ : E} (hb : DifferentiableAt ℝ b y₀) (hh : DifferentiableAt ℝ h y₀) :
    pointwiseDiv (fun y : E ↦ ∫ z in b y..h y, g (WithLp.toLp 2 (z, y))) y₀ =
      (∫ z in b y₀..h y₀, pointwiseDiv (fun w : E ↦ g (WithLp.toLp 2 (z, w))) y₀) +
        ⟪g (normalGraphEmbedding h y₀), ∇ h y₀⟫_ℝ -
        ⟪g (normalGraphEmbedding b y₀), ∇ b y₀⟫_ℝ := by
  let Jh : E → E := fun y ↦ ∫ z in (0 : ℝ)..h y, g (WithLp.toLp 2 (z, y))
  let Jb : E → E := fun y ↦ ∫ z in (0 : ℝ)..b y, g (WithLp.toLp 2 (z, y))
  have hsplit : (fun y : E ↦ ∫ z in b y..h y, g (WithLp.toLp 2 (z, y))) = Jh - Jb := by
    funext y
    have hcont : Continuous (fun z : ℝ ↦ g (WithLp.toLp 2 (z, y))) :=
      hg.continuous.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
        (continuous_id.prodMk continuous_const))
    exact (intervalIntegral.integral_interval_sub_left (hcont.intervalIntegrable 0 (h y))
      (hcont.intervalIntegrable 0 (b y))).symm
  have hJh_comp := (hasFDerivAt_intervalIntegral_right_fst hg y₀ (h y₀)).comp y₀
    ((hasFDerivAt_id y₀).prodMk hh.hasFDerivAt)
  change HasFDerivAt Jh _ y₀ at hJh_comp
  have hJh_d : DifferentiableAt ℝ Jh y₀ := hJh_comp.differentiableAt
  have hJb_comp := (hasFDerivAt_intervalIntegral_right_fst hg y₀ (b y₀)).comp y₀
    ((hasFDerivAt_id y₀).prodMk hb.hasFDerivAt)
  change HasFDerivAt Jb _ y₀ at hJb_comp
  have hJb_d : DifferentiableAt ℝ Jb y₀ := hJb_comp.differentiableAt
  have hdiv_sub : pointwiseDiv (Jh - Jb) y₀ = pointwiseDiv Jh y₀ - pointwiseDiv Jb y₀ := by
    rw [pointwiseDiv_apply, pointwiseDiv_apply, pointwiseDiv_apply,
      fderiv_sub hJh_d hJb_d, ContinuousLinearMap.toLinearMap_sub, LinearMap.map_sub]
  have hcont_div : Continuous
      (fun z : ℝ ↦ pointwiseDiv (fun w : E ↦ g (WithLp.toLp 2 (z, w))) y₀) :=
    continuous_pointwiseDiv_snd_slice hg y₀
  have hsub_int :
      (∫ z in (0 : ℝ)..h y₀, pointwiseDiv (fun w : E ↦ g (WithLp.toLp 2 (z, w))) y₀) -
        (∫ z in (0 : ℝ)..b y₀, pointwiseDiv (fun w : E ↦ g (WithLp.toLp 2 (z, w))) y₀) =
        ∫ z in b y₀..h y₀, pointwiseDiv (fun w : E ↦ g (WithLp.toLp 2 (z, w))) y₀ :=
    intervalIntegral.integral_interval_sub_left (hcont_div.intervalIntegrable 0 (h y₀))
      (hcont_div.intervalIntegrable 0 (b y₀))
  rw [hsplit, hdiv_sub, pointwiseDiv_intervalIntegral_eq_of_differentiableAt hg hh,
    pointwiseDiv_intervalIntegral_eq_of_differentiableAt hg hb]
  linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma hasCompactSupport_fst_pair_norm_le' {F : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)}
    (hFc : HasCompactSupport F) :
    ∃ R : ℝ, 0 < R ∧ ∀ (t : ℝ) (y : E), R ≤ ‖y‖ → F (WithLp.toLp 2 (t, y)) = 0 := by
  obtain ⟨R, hR, hbd⟩ := hFc.isBounded.exists_pos_norm_lt
  refine ⟨R, hR, fun t y hy ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ ?_⟩
  have hlt := hbd _ hm
  have hle : ‖y‖ ≤ ‖WithLp.toLp 2 (t, y)‖ := WithLp.norm_snd_le ℝ (WithLp.toLp 2 (t, y))
  linarith

private lemma integrable_of_continuous_of_vanish_outside_ball' {G : Type*} [NormedAddCommGroup G]
    {g : E → G} (hg : Continuous g) {R : ℝ}
    (hvan : ∀ y : E, R ≤ ‖y‖ → g y = 0) : Integrable g volume := by
  refine hg.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R) fun y hy ↦ ?_)
  by_contra hnot
  have hge : R ≤ ‖y‖ := by
    have : R < dist y 0 := not_le.mp (by simpa [mem_closedBall] using hnot)
    simpa [dist_zero_right] using this.le
  exact hy (hvan y hge)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_normalGraphEmbedding_slab {φ : E → ℝ} (hφ : Continuous φ) :
    Continuous (normalGraphEmbedding φ) := by
  have heq : normalGraphEmbedding φ =
      fun y ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm (φ y, y) := by
    funext y
    exact (WithLp.ext_iff 2).2
      (Prod.ext (normalGraphEmbedding_fst φ y) (normalGraphEmbedding_snd φ y))
  rw [heq]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp (hφ.prodMk continuous_id)

/-- **Master graph-bounded slab divergence reduction**: for `Kb`-Lipschitz `b : E → ℝ`,
`Kh`-Lipschitz `h : E → ℝ`, a measurable base `B : Set E` with `b ≤ h` on `B`, and any
compactly supported `C¹` vector field `F : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)`,
`∫_{graphSlab b h B} div F = (∫_B flux_h) - (∫_B flux_b) + ∫_B div_y (∫_b^h F_snd)`. -/
theorem integral_pointwiseDiv_graphSlab_eq_flux_add_horizontalDiv
    {Kb Kh : ℝ≥0} {b h : E → ℝ} (hb : LipschitzWith Kb b) (hh : LipschitzWith Kh h)
    {B : Set E} (hB : MeasurableSet B) (hbh : ∀ y ∈ B, b y ≤ h y)
    {F : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hF : ContDiff ℝ 1 F)
    (hFc : HasCompactSupport F) :
    ∫ x in graphSlab b h B, pointwiseDiv F x =
      (∫ y in B,
          (F (normalGraphEmbedding h y)).fst - ⟪(F (normalGraphEmbedding h y)).snd, ∇ h y⟫_ℝ) -
        (∫ y in B,
          (F (normalGraphEmbedding b y)).fst - ⟪(F (normalGraphEmbedding b y)).snd, ∇ b y⟫_ℝ) +
        ∫ y in B, pointwiseDiv (fun w ↦ ∫ z in b w..h w, (F (WithLp.toLp 2 (z, w))).snd) y := by
  let b₀ : OrthonormalBasis Unit ℝ ℝ := OrthonormalBasis.singleton Unit ℝ
  let b₁ := stdOrthonormalBasis ℝ E
  let be := b₀.prod b₁
  have hdiv_cont : Continuous (pointwiseDiv F) := by
    have htr : pointwiseDiv F = fun x ↦ ∑ i, ⟪be i, fderiv ℝ F x (be i)⟫_ℝ := funext fun x ↦ by
      rw [pointwiseDiv_apply, LinearMap.trace_eq_sum_inner _ be]; rfl
    rw [htr]
    exact continuous_finsetSum _ fun i _ ↦ continuous_const.inner
      ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hdiv_cpt : HasCompactSupport (pointwiseDiv F) :=
    HasCompactSupport.of_support_subset_isCompact hFc.isCompact fun x hx ↦ by
      by_contra hnot
      have h0 : fderiv ℝ F x = 0 := fderiv_of_notMem_tsupport ℝ hnot
      simp [pointwiseDiv_apply, h0] at hx
  have hdiv_int : Integrable (pointwiseDiv F) volume :=
    hdiv_cont.integrable_of_hasCompactSupport hdiv_cpt
  rw [setIntegral_graphSlab hb.continuous.measurable hh.continuous.measurable hB hbh
    hdiv_int.integrableOn]
  have hsplit_pt (z : ℝ) (y : E) :
      pointwiseDiv F (WithLp.toLp 2 (z, y)) =
        fderiv ℝ (fun w ↦ (F w).fst) (WithLp.toLp 2 (z, y)) (WithLp.toLp 2 (1, (0 : E))) +
          pointwiseDiv (fun w : E ↦ (F (WithLp.toLp 2 (z, w))).snd) y := by
    have hFd := hF.differentiable one_ne_zero (WithLp.toLp 2 (z, y))
    rw [pointwiseDiv_withLp_eq hFd, WithLp.toLp_fst, WithLp.toLp_snd]
  have hvert (y : E) :
      (∫ z in b y..h y,
          fderiv ℝ (fun w ↦ (F w).fst) (WithLp.toLp 2 (z, y)) (WithLp.toLp 2 (1, (0 : E)))) =
        (F (normalGraphEmbedding h y)).fst - (F (normalGraphEmbedding b y)).fst := by
    have hd (z : ℝ) (_ : z ∈ uIcc (b y) (h y)) :
        HasDerivAt (fun s : ℝ ↦ (F (WithLp.toLp 2 (s, y))).fst)
          (fderiv ℝ (fun w ↦ (F w).fst) (WithLp.toLp 2 (z, y)) (WithLp.toLp 2 (1, (0 : E)))) z :=
      TauCeti.hasDerivAt_comp_toLp_fst
        ((WithLp.fstL 2 ℝ ℝ E).differentiableAt.comp _ (hF.differentiable one_ne_zero _))
    have hc : Continuous (fun z : ℝ ↦
        fderiv ℝ (fun w ↦ (F w).fst) (WithLp.toLp 2 (z, y)) (WithLp.toLp 2 (1, (0 : E)))) :=
      ((((WithLp.fstL 2 ℝ ℝ E).contDiff.comp hF).continuous_fderiv one_ne_zero).comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
          (continuous_id.prodMk continuous_const))).clm_apply continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
    have hh_eq : normalGraphEmbedding h y = WithLp.toLp 2 (h y, y) :=
      (WithLp.ext_iff 2).2 (Prod.ext (normalGraphEmbedding_fst h y) (normalGraphEmbedding_snd h y))
    have hb_eq : normalGraphEmbedding b y = WithLp.toLp 2 (b y, y) :=
      (WithLp.ext_iff 2).2 (Prod.ext (normalGraphEmbedding_fst b y) (normalGraphEmbedding_snd b y))
    rwa [hh_eq, hb_eq]
  have hFsnd_cd : ContDiff ℝ 1 (fun w : WithLp 2 (ℝ × E) ↦ (F w).snd) :=
    (WithLp.sndL 2 ℝ ℝ E).contDiff.comp hF
  have hae_slice :
      (fun y : E ↦ ∫ z in b y..h y, pointwiseDiv F (WithLp.toLp 2 (z, y))) =ᵐ[volume.restrict B]
        fun y : E ↦
          ((F (normalGraphEmbedding h y)).fst - ⟪(F (normalGraphEmbedding h y)).snd, ∇ h y⟫_ℝ) -
          ((F (normalGraphEmbedding b y)).fst - ⟪(F (normalGraphEmbedding b y)).snd, ∇ b y⟫_ℝ) +
          pointwiseDiv (fun w ↦ ∫ z in b w..h w, (F (WithLp.toLp 2 (z, w))).snd) y := by
    filter_upwards [ae_restrict_of_ae (hb.ae_differentiableAt (μ := volume)),
      ae_restrict_of_ae (hh.ae_differentiableAt (μ := volume))] with y hyb hyh
    have hc1 : Continuous (fun z : ℝ ↦
        fderiv ℝ (fun w ↦ (F w).fst) (WithLp.toLp 2 (z, y)) (WithLp.toLp 2 (1, (0 : E)))) :=
      ((((WithLp.fstL 2 ℝ ℝ E).contDiff.comp hF).continuous_fderiv one_ne_zero).comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
          (continuous_id.prodMk continuous_const))).clm_apply continuous_const
    have hc2 : Continuous
        (fun z : ℝ ↦ pointwiseDiv (fun w : E ↦ (F (WithLp.toLp 2 (z, w))).snd) y) :=
      continuous_pointwiseDiv_snd_slice hFsnd_cd y
    simp_rw [hsplit_pt]
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      hvert y, pointwiseDiv_intervalIntegral_sub_eq_of_differentiableAt hFsnd_cd hyb hyh]
    ring
  rw [integral_congr_ae hae_slice]
  obtain ⟨R, _, hbd⟩ := hasCompactSupport_fst_pair_norm_le' hFc
  obtain ⟨M_F, hMF⟩ := hF.continuous.bounded_above_of_compact_support hFc
  have hflux_int {Kφ : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith Kφ φ) :
      Integrable (fun y : E ↦
        (F (normalGraphEmbedding φ y)).fst - ⟪(F (normalGraphEmbedding φ y)).snd, ∇ φ y⟫_ℝ) := by
    have hdom : Integrable ((closedBall (0 : E) R).indicator (fun _ ↦ M_F + M_F * Kφ)) :=
      (integrableOn_const (C := M_F + M_F * Kφ) measure_closedBall_lt_top.ne).integrable_indicator
        measurableSet_closedBall
    refine Integrable.mono' hdom ?_ ?_
    · have hc_fst : AEStronglyMeasurable (fun y : E ↦ (F (normalGraphEmbedding φ y)).fst) volume :=
        ((WithLp.fstL 2 ℝ ℝ E).continuous.comp
          (hF.continuous.comp
            (continuous_normalGraphEmbedding_slab hφ.continuous))).aestronglyMeasurable
      have hc_snd : AEStronglyMeasurable
          (fun y : E ↦ ⟪(F (normalGraphEmbedding φ y)).snd, ∇ φ y⟫_ℝ) volume :=
        continuous_inner.comp_aestronglyMeasurable
          (((WithLp.sndL 2 ℝ ℝ E).continuous.comp
            (hF.continuous.comp
              (continuous_normalGraphEmbedding_slab
                hφ.continuous))).aestronglyMeasurable.prodMk
            (aestronglyMeasurable_gradient_of_lipschitzWith hφ))
      exact hc_fst.sub hc_snd
    · refine Eventually.of_forall fun y ↦ ?_
      by_cases hy : y ∈ closedBall (0 : E) R
      · rw [indicator_of_mem hy, Real.norm_eq_abs]
        calc |(F (normalGraphEmbedding φ y)).fst - ⟪(F (normalGraphEmbedding φ y)).snd, ∇ φ y⟫_ℝ|
            ≤ ‖(F (normalGraphEmbedding φ y)).fst‖ +
                ‖(F (normalGraphEmbedding φ y)).snd‖ * ‖∇ φ y‖ :=
              (abs_sub _ _).trans (add_le_add le_rfl (abs_real_inner_le_norm _ _))
          _ ≤ M_F + M_F * Kφ := add_le_add ((WithLp.norm_fst_le ℝ _).trans (hMF _))
              (mul_le_mul ((WithLp.norm_snd_le ℝ _).trans (hMF _))
                (norm_gradient_le_of_lipschitzWith hφ y) (norm_nonneg _)
                ((norm_nonneg (F 0)).trans (hMF 0)))
      · rw [indicator_of_notMem hy]
        have hlt : R < ‖y‖ := by simpa [mem_closedBall, dist_zero_right] using hy
        have hge : normalGraphEmbedding φ y = WithLp.toLp 2 (φ y, y) :=
          (WithLp.ext_iff 2).2
            (Prod.ext (normalGraphEmbedding_fst φ y) (normalGraphEmbedding_snd φ y))
        rw [hge, hbd (φ y) y hlt.le]
        simp
  have hFh_int : IntegrableOn (fun y : E ↦
      (F (normalGraphEmbedding h y)).fst - ⟪(F (normalGraphEmbedding h y)).snd, ∇ h y⟫_ℝ) B :=
    (hflux_int hh).integrableOn
  have hFb_int : IntegrableOn (fun y : E ↦
      (F (normalGraphEmbedding b y)).fst - ⟪(F (normalGraphEmbedding b y)).snd, ∇ b y⟫_ℝ) B :=
    (hflux_int hb).integrableOn
  have hhoriz_int : IntegrableOn (fun y : E ↦
      pointwiseDiv (fun w ↦ ∫ z in b w..h w, (F (WithLp.toLp 2 (z, w))).snd) y) B := by
    have hae_J :
        (fun y : E ↦
            pointwiseDiv (fun w ↦ ∫ z in b w..h w, (F (WithLp.toLp 2 (z, w))).snd) y) =ᵐ[volume]
          fun y : E ↦
            (∫ z in b y..h y, pointwiseDiv (fun w : E ↦ (F (WithLp.toLp 2 (z, w))).snd) y) +
              ⟪(F (normalGraphEmbedding h y)).snd, ∇ h y⟫_ℝ -
              ⟪(F (normalGraphEmbedding b y)).snd, ∇ b y⟫_ℝ := by
      filter_upwards [hb.ae_differentiableAt (μ := volume),
        hh.ae_differentiableAt (μ := volume)] with y hyb hyh
      exact pointwiseDiv_intervalIntegral_sub_eq_of_differentiableAt hFsnd_cd hyb hyh
    have hint1 : Integrable (fun y : E ↦
        ∫ z in b y..h y, pointwiseDiv (fun w : E ↦ (F (WithLp.toLp 2 (z, w))).snd) y) := by
      have h_out (y : E) (hy : R < ‖y‖) :
          (∫ z in b y..h y, pointwiseDiv (fun w : E ↦ (F (WithLp.toLp 2 (z, w))).snd) y) = 0 := by
        have hz0 : ∀ z : ℝ, pointwiseDiv (fun w : E ↦ (F (WithLp.toLp 2 (z, w))).snd) y = 0 :=
          fun z ↦ by
            have hev : (fun w : E ↦ (F (WithLp.toLp 2 (z, w))).snd) =ᶠ[𝓝 y] 0 := by
              filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds hy] with w hw
              rw [hbd z w hw.le]; rfl
            rw [pointwiseDiv_apply, hev.fderiv_eq]; simp
        simp_rw [hz0]
        simp
      have hcont_int : Continuous (fun y : E ↦
          ∫ z in b y..h y, pointwiseDiv (fun w : E ↦ (F (WithLp.toLp 2 (z, w))).snd) y) := by
        have hprod : ContDiff ℝ 1 (fun q : ℝ × E ↦ (F (WithLp.toLp 2 q)).snd) :=
          hFsnd_cd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff
        let inrL : E →L[ℝ] (ℝ × E) := ContinuousLinearMap.inr ℝ ℝ E
        have hdiv_joint : Continuous (fun p : E × ℝ ↦
            pointwiseDiv (fun w : E ↦ (F (WithLp.toLp 2 (p.2, w))).snd) p.1) := by
          have hA : Continuous (fun p : E × ℝ ↦
              fderiv ℝ (fun w ↦ (F (WithLp.toLp 2 (p.2, w))).snd) p.1) := by
            have heq : (fun p : E × ℝ ↦
                  fderiv ℝ (fun w ↦ (F (WithLp.toLp 2 (p.2, w))).snd) p.1) =
                fun p : E × ℝ ↦
                  (fderiv ℝ (fun q : ℝ × E ↦ (F (WithLp.toLp 2 q)).snd) (p.2, p.1)).comp inrL := by
              funext p
              exact ((hprod.differentiable one_ne_zero (p.2, p.1)).hasFDerivAt.comp p.1
                ((hasFDerivAt_const p.2 p.1).prodMk (hasFDerivAt_id p.1))).fderiv
            rw [heq]
            exact ((ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip inrL).continuous.comp
              ((hprod.continuous_fderiv one_ne_zero).comp (continuous_snd.prodMk continuous_fst))
          have htr : (fun p : E × ℝ ↦
                pointwiseDiv (fun w : E ↦ (F (WithLp.toLp 2 (p.2, w))).snd) p.1) =
              fun p : E × ℝ ↦
                ∑ i, ⟪b₁ i, fderiv ℝ (fun w ↦ (F (WithLp.toLp 2 (p.2, w))).snd) p.1 (b₁ i)⟫_ℝ :=
            funext fun p ↦ by rw [pointwiseDiv_apply, LinearMap.trace_eq_sum_inner _ b₁]; rfl
          rw [htr]
          exact continuous_finsetSum _ fun i _ ↦
            continuous_const.inner (hA.clm_apply continuous_const)
        have hsplit_fn : (fun y : E ↦
              ∫ z in b y..h y, pointwiseDiv (fun w : E ↦ (F (WithLp.toLp 2 (z, w))).snd) y) =
            fun y : E ↦
              (∫ z in (0 : ℝ)..h y,
                  pointwiseDiv (fun w : E ↦ (F (WithLp.toLp 2 (z, w))).snd) y) -
                (∫ z in (0 : ℝ)..b y,
                  pointwiseDiv (fun w : E ↦ (F (WithLp.toLp 2 (z, w))).snd) y) := by
          funext y
          have hc_y : Continuous
              (fun z : ℝ ↦ pointwiseDiv (fun w : E ↦ (F (WithLp.toLp 2 (z, w))).snd) y) :=
            continuous_pointwiseDiv_snd_slice hFsnd_cd y
          exact (intervalIntegral.integral_interval_sub_left (hc_y.intervalIntegrable 0 (h y))
            (hc_y.intervalIntegrable 0 (b y))).symm
        rw [hsplit_fn]
        exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := 0)
            hdiv_joint hh.continuous).sub
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := 0)
            hdiv_joint hb.continuous)
      exact integrable_of_continuous_of_vanish_outside_ball' hcont_int (R := R + 1) fun y hy ↦
        h_out y (by linarith)
    have hint_bdy {Kφ : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith Kφ φ) :
        Integrable (fun y : E ↦ ⟪(F (normalGraphEmbedding φ y)).snd, ∇ φ y⟫_ℝ) := by
      have hdom : Integrable ((closedBall (0 : E) R).indicator (fun _ ↦ M_F * Kφ)) :=
        (integrableOn_const (C := M_F * Kφ) measure_closedBall_lt_top.ne).integrable_indicator
          measurableSet_closedBall
      refine Integrable.mono' hdom ?_ ?_
      · exact continuous_inner.comp_aestronglyMeasurable
          (((WithLp.sndL 2 ℝ ℝ E).continuous.comp
            (hF.continuous.comp
              (continuous_normalGraphEmbedding_slab hφ.continuous))).aestronglyMeasurable.prodMk
            (aestronglyMeasurable_gradient_of_lipschitzWith hφ))
      · refine Eventually.of_forall fun y ↦ ?_
        by_cases hy : y ∈ closedBall (0 : E) R
        · rw [indicator_of_mem hy, Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans <| mul_le_mul
            ((WithLp.norm_snd_le ℝ _).trans (hMF _))
            (norm_gradient_le_of_lipschitzWith hφ y) (norm_nonneg _)
            ((norm_nonneg (F 0)).trans (hMF 0))
        · rw [indicator_of_notMem hy]
          have hlt : R < ‖y‖ := by simpa [mem_closedBall, dist_zero_right] using hy
          have hge : normalGraphEmbedding φ y = WithLp.toLp 2 (φ y, y) :=
            (WithLp.ext_iff 2).2
              (Prod.ext (normalGraphEmbedding_fst φ y) (normalGraphEmbedding_snd φ y))
          rw [hge, hbd (φ y) y hlt.le]
          simp
    exact ((hint1.add (hint_bdy hh)).sub (hint_bdy hb)).congr hae_J.symm |>.integrableOn
  have h1 := integral_add (hFh_int.sub hFb_int) hhoriz_int
  have h2 := integral_sub hFh_int hFb_int
  exact h1.trans (congrArg (· + _) h2)

/-- **Hydrostatic vertical-gravity balance on a graph-bounded slab**: if a `C¹` pressure `p`
and continuous density `ρ` satisfy the vertical hydrostatic equation `∂_z p + ρ = 0` on
`graphSlab b h B` (`b ≤ h` on bounded measurable `B`), then the vertical pressure drop equals
the integrated vertical weight:
`∫_B (p(h(y), y) - p(b(y), y) + ∫_{b(y)}^{h(y)} ρ(z, y) dz) dy = 0`. -/
theorem setIntegral_graphSlab_hydrostatic
    {b h : E → ℝ} {B : Set E} (hb : Continuous b) (hh : Continuous h)
    (hB : MeasurableSet B) (hB_bdd : Bornology.IsBounded B) (hbh : ∀ y ∈ B, b y ≤ h y)
    {p ρ : WithLp 2 (ℝ × E) → ℝ} (hp : ContDiff ℝ 1 p) (hρ : Continuous ρ)
    (hhydro : ∀ x ∈ graphSlab b h B, fderiv ℝ p x (WithLp.toLp 2 (1, (0 : E))) + ρ x = 0) :
    ∫ y in B,
        (p (normalGraphEmbedding h y) - p (normalGraphEmbedding b y) +
          ∫ z in b y..h y, ρ (WithLp.toLp 2 (z, y))) = 0 := by
  have hKcpt : IsCompact (closedGraphSlab b h (closure B)) :=
    isCompact_closedGraphSlab hb hh hB_bdd.isCompact_closure
  have hint : IntegrableOn (fun x : WithLp 2 (ℝ × E) ↦
      fderiv ℝ p x (WithLp.toLp 2 (1, (0 : E))) + ρ x) (graphSlab b h B) volume := by
    have hcont : Continuous (fun x : WithLp 2 (ℝ × E) ↦
        fderiv ℝ p x (WithLp.toLp 2 (1, (0 : E))) + ρ x) :=
      ((hp.continuous_fderiv one_ne_zero).clm_apply continuous_const).add hρ
    exact (hcont.continuousOn.integrableOn_compact hKcpt).mono_set
      (fun _ hx ↦ ⟨subset_closure hx.1, hx.2.1.le, hx.2.2.le⟩)
  have hzero_slab : ∫ x in graphSlab b h B,
      (fderiv ℝ p x (WithLp.toLp 2 (1, (0 : E))) + ρ x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero hhydro
  rw [setIntegral_graphSlab hb.measurable hh.measurable hB hbh hint] at hzero_slab
  rw [← hzero_slab]
  refine setIntegral_congr_fun hB fun y _ ↦ ?_
  have hc_dp : Continuous (fun z : ℝ ↦
      fderiv ℝ p (WithLp.toLp 2 (z, y)) (WithLp.toLp 2 (1, (0 : E)))) :=
    ((hp.continuous_fderiv one_ne_zero).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
        (continuous_id.prodMk continuous_const))).clm_apply continuous_const
  have hc_ρ : Continuous (fun z : ℝ ↦ ρ (WithLp.toLp 2 (z, y))) :=
    hρ.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
      (continuous_id.prodMk continuous_const))
  have hd (z : ℝ) (_ : z ∈ uIcc (b y) (h y)) :
      HasDerivAt (fun s : ℝ ↦ p (WithLp.toLp 2 (s, y)))
        (fderiv ℝ p (WithLp.toLp 2 (z, y)) (WithLp.toLp 2 (1, (0 : E)))) z :=
    TauCeti.hasDerivAt_comp_toLp_fst (hp.differentiable one_ne_zero _)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc_dp.intervalIntegrable _ _)
  have hh_eq : normalGraphEmbedding h y = WithLp.toLp 2 (h y, y) :=
    (WithLp.ext_iff 2).2 (Prod.ext (normalGraphEmbedding_fst h y) (normalGraphEmbedding_snd h y))
  have hb_eq : normalGraphEmbedding b y = WithLp.toLp 2 (b y, y) :=
    (WithLp.ext_iff 2).2 (Prod.ext (normalGraphEmbedding_fst b y) (normalGraphEmbedding_snd b y))
  rw [intervalIntegral.integral_add (hc_dp.intervalIntegrable _ _) (hc_ρ.intervalIntegrable _ _),
    hftc, hh_eq, hb_eq]

/-- **Divergence-free slab transport identity**: if `F` is `C¹` with compact support and
classically divergence-free on `graphSlab b h B` (`b ≤ h` on measurable `B`), and if its normal
fluxes vanish `a.e.` on `B` along both the lower and upper Lipschitz graphs, then the integral
over `B` of the horizontal divergence of the depth-integrated horizontal flux vanishes. -/
theorem integral_horizontalFlux_eq_of_isClassicalDivergenceFreeOn_graphSlab
    {Kb Kh : ℝ≥0} {b h : E → ℝ} (hb : LipschitzWith Kb b) (hh : LipschitzWith Kh h)
    {B : Set E} (hB : MeasurableSet B) (hbh : ∀ y ∈ B, b y ≤ h y)
    {F : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hF : ContDiff ℝ 1 F)
    (hFc : HasCompactSupport F)
    (hdiv : IsClassicalDivergenceFreeOn (graphSlab b h B) F)
    (hflux_b : ∀ᵐ y ∂(volume.restrict B),
      (F (normalGraphEmbedding b y)).fst - ⟪(F (normalGraphEmbedding b y)).snd, ∇ b y⟫_ℝ = 0)
    (hflux_h : ∀ᵐ y ∂(volume.restrict B),
      (F (normalGraphEmbedding h y)).fst - ⟪(F (normalGraphEmbedding h y)).snd, ∇ h y⟫_ℝ = 0) :
    ∫ y in B, pointwiseDiv (fun w ↦ ∫ z in b w..h w, (F (WithLp.toLp 2 (z, w))).snd) y = 0 := by
  have hLHS : ∫ x in graphSlab b h B, pointwiseDiv F x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hdiv.pointwiseDiv_eq_zero hx
  have hred := integral_pointwiseDiv_graphSlab_eq_flux_add_horizontalDiv hb hh hB hbh hF hFc
  have hHb : (∫ y in B,
      (F (normalGraphEmbedding b y)).fst - ⟪(F (normalGraphEmbedding b y)).snd, ∇ b y⟫_ℝ) = 0 :=
    integral_eq_zero_of_ae hflux_b
  have hHh : (∫ y in B,
      (F (normalGraphEmbedding h y)).fst - ⟪(F (normalGraphEmbedding h y)).snd, ∇ h y⟫_ℝ) = 0 :=
    integral_eq_zero_of_ae hflux_h
  linarith

end MasterSlabReduction

/-! ### 3. Bridges to Solenoidal Fields, `euclideanSplitEquiv`, and Witnesses -/

section BridgesAndWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A Lipschitz vector field with compact support that is classically divergence-free on the
epigraph `{φ x.snd < x.fst}` has zero total boundary flux across the graph of `φ`. -/
theorem integral_normalGraphEmbedding_flux_eq_zero_of_isClassicalDivergenceFreeOn
    {K LF : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith K φ)
    {F : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hF : LipschitzWith LF F)
    (hFc : HasCompactSupport F)
    (hdiv : IsClassicalDivergenceFreeOn {x : WithLp 2 (ℝ × E) | φ x.snd < x.fst} F) :
    ∫ y : E,
        ⟪(F (normalGraphEmbedding φ y)).snd, ∇ φ y⟫_ℝ - (F (normalGraphEmbedding φ y)).fst = 0 := by
  rw [← integral_pointwiseDiv_normalEpigraph_of_lipschitz hφ hF hFc]
  exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hdiv.pointwiseDiv_eq_zero hx

/-- **Weak divergence pairing against test gradients on a Lipschitz epigraph**: for a `C¹`
vector field `u` classically divergence-free on `normalEpigraph φ` and any compactly supported
`C¹` scalar test function `χ`, pairing `u` against `∇ χ` over `normalEpigraph φ` equals the
boundary flux integral of `χ • u` across the Lipschitz graph. -/
theorem setIntegral_inner_gradient_normalEpigraph_eq_flux
    {K : ℝ≥0} {φ : C(E, ℝ)} (hφ : LipschitzWith K φ)
    {u : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hu : ContDiff ℝ 1 u)
    (hdiv : IsClassicalDivergenceFreeOn (normalEpigraph φ : Set (WithLp 2 (ℝ × E))) u)
    {χ : WithLp 2 (ℝ × E) → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) :
    ∫ x in (normalEpigraph φ : Set (WithLp 2 (ℝ × E))), ⟪∇ χ x, u x⟫_ℝ =
      ∫ y : E, χ (normalGraphEmbedding φ y) *
        (⟪(u (normalGraphEmbedding φ y)).snd, ∇ φ y⟫_ℝ - (u (normalGraphEmbedding φ y)).fst) := by
  have hF : ContDiff ℝ 1 (fun x ↦ χ x • u x) := hχ.smul hu
  have hFc : HasCompactSupport (fun x ↦ χ x • u x) := hχc.smul_right
  have hpt : ∀ x ∈ (normalEpigraph φ : Set (WithLp 2 (ℝ × E))),
      pointwiseDiv (fun z ↦ χ z • u z) x = ⟪∇ χ x, u x⟫_ℝ := by
    intro x hx
    let be := (OrthonormalBasis.singleton Unit ℝ).prod (stdOrthonormalBasis ℝ E)
    have hfd : fderiv ℝ (fun z ↦ χ z • u z) x =
        χ x • fderiv ℝ u x + (fderiv ℝ χ x).smulRight (u x) :=
      ((hχ.differentiable one_ne_zero x).hasFDerivAt.smul
        (hu.differentiable one_ne_zero x).hasFDerivAt).fderiv
    rw [pointwiseDiv_apply, hfd, ContinuousLinearMap.toLinearMap_add,
      ContinuousLinearMap.toLinearMap_smul, LinearMap.map_add, LinearMap.map_smul, smul_eq_mul]
    have htr1 : LinearMap.trace ℝ (WithLp 2 (ℝ × E))
        ((fderiv ℝ χ x).smulRight (u x) : _ →ₗ[ℝ] _) = ⟪∇ χ x, u x⟫_ℝ := by
      rw [LinearMap.trace_eq_sum_inner _ be]
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply, inner_smul_right]
      have hsum : ∑ i, fderiv ℝ χ x (be i) * ⟪be i, u x⟫_ℝ =
          fderiv ℝ χ x (∑ i, ⟪be i, u x⟫_ℝ • be i) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      rw [hsum, be.sum_repr' (u x), inner_gradient_left]
    have htr2 : LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (fderiv ℝ u x : _ →ₗ[ℝ] _) = 0 := by
      rw [← pointwiseDiv_apply]
      exact hdiv.pointwiseDiv_eq_zero hx
    rw [htr1, htr2, mul_zero, zero_add]
  have hLHS : ∫ x in (normalEpigraph φ : Set (WithLp 2 (ℝ × E))), ⟪∇ χ x, u x⟫_ℝ =
      ∫ x in {x : WithLp 2 (ℝ × E) | φ x.snd < x.fst}, pointwiseDiv (fun z ↦ χ z • u z) x := by
    rw [← coe_normalEpigraph]
    exact setIntegral_congr_fun (normalEpigraph φ).isOpen.measurableSet fun x hx ↦ (hpt x hx).symm
  rw [hLHS, integral_pointwiseDiv_normalEpigraph_of_contDiff hφ hF hFc]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [WithLp.smul_snd, WithLp.smul_fst, smul_eq_mul, real_inner_smul_left]
  ring

/-- **Euclidean-space Lipschitz epigraph divergence theorem**: for `0 < d`, a `K`-Lipschitz
function `φ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ`, and an `LF`-Lipschitz vector field
`F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` with compact support,
`∫_{φ(x_⊥) < x_d} pointwiseDiv F x =
  ∫_y (⟪tangentialCoord (F (euclideanSplitJoin y (φ y))), ∇ φ y⟫ -
    verticalCoord (F (euclideanSplitJoin y (φ y)))) dy`. -/
theorem integral_pointwiseDiv_euclideanEpigraph_of_lipschitz
    {d : ℕ} (hd : 0 < d) {K LF : ℝ≥0} {φ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ}
    (hφ : LipschitzWith K φ)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : LipschitzWith LF F) (hFc : HasCompactSupport F) :
    ∫ x in {x : EuclideanSpace ℝ (Fin d) | φ (tangentialCoord x) < verticalCoord x},
        pointwiseDiv F x =
      ∫ y : EuclideanSpace ℝ (Fin (d - 1)),
        ⟪tangentialCoord (F (euclideanSplitJoin y (φ y))), ∇ φ y⟫_ℝ -
          verticalCoord (F (euclideanSplitJoin y (φ y))) := by
  let e := euclideanSplitEquiv hd
  let G : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) →
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) := fun z ↦ e (F (e.symm z))
  have hG_lip : LipschitzWith LF G :=
    (e.lipschitzWith.comp (hF.comp e.symm.lipschitzWith)).weaken (by simp)
  have hG_cpt : HasCompactSupport G :=
    (hFc.comp_homeomorph e.toHomeomorph.symm).comp_left (map_zero e)
  have hdiv_eq (x : EuclideanSpace ℝ (Fin d)) : pointwiseDiv F x = pointwiseDiv G (e x) := by
    by_cases hFd : DifferentiableAt ℝ F x
    · have hGd : HasFDerivAt G (e.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((fderiv ℝ F x).comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)) (e x) := by
        have hF_ex : HasFDerivAt F (fderiv ℝ F x) (e.symm (e x)) := by
          simpa using hFd.hasFDerivAt
        exact e.toContinuousLinearEquiv.hasFDerivAt.comp (e x)
          (hF_ex.comp (e x) e.symm.toContinuousLinearEquiv.hasFDerivAt)
      rw [pointwiseDiv_apply, pointwiseDiv_apply, hGd.fderiv]
      exact (LinearMap.trace_conj' (fderiv ℝ F x : _ →ₗ[ℝ] _) e.toLinearEquiv).symm
    · have hGd : ¬ DifferentiableAt ℝ G (e x) := fun h ↦ by
        have hcomp : F = fun w ↦ e.symm (G (e w)) := by funext w; simp [G]
        have hF_at : DifferentiableAt ℝ F x := by
          rw [hcomp]
          exact e.symm.differentiableAt.comp _ (h.comp x e.differentiableAt)
        exact hFd hF_at
      rw [pointwiseDiv_apply, pointwiseDiv_apply, fderiv_zero_of_not_differentiableAt hGd,
        fderiv_zero_of_not_differentiableAt hFd]
      simp
  have hpre : e ⁻¹' {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) | φ z.snd < z.fst} =
      {x : EuclideanSpace ℝ (Fin d) | φ (tangentialCoord x) < verticalCoord x} := by
    ext x
    simp [e]
  have hcov :
      ∫ x in {x : EuclideanSpace ℝ (Fin d) | φ (tangentialCoord x) < verticalCoord x},
          pointwiseDiv F x =
        ∫ z in {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) | φ z.snd < z.fst},
          pointwiseDiv G z := by
    rw [← (measurePreserving_euclideanSplitEquiv hd).setIntegral_preimage_emb
      e.toHomeomorph.measurableEmbedding (pointwiseDiv G) _, hpre]
    have hopen_pre : IsOpen
        {x : EuclideanSpace ℝ (Fin d) | φ (tangentialCoord x) < verticalCoord x} := by
      rw [← hpre]
      exact (isOpen_lt (hφ.continuous.comp (WithLp.prod_continuous_ofLp 2 ℝ _).snd)
        (WithLp.prod_continuous_ofLp 2 ℝ _).fst).preimage e.continuous
    exact setIntegral_congr_fun hopen_pre.measurableSet fun x _ ↦ hdiv_eq x
  rw [hcov, integral_pointwiseDiv_normalEpigraph_of_lipschitz hφ hG_lip hG_cpt]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  have hsnd : (G (normalGraphEmbedding φ y)).snd =
      tangentialCoord (F (euclideanSplitJoin y (φ y))) := by
    simp [G, e, normalGraphEmbedding_fst, normalGraphEmbedding_snd]
  have hfst : (G (normalGraphEmbedding φ y)).fst =
      verticalCoord (F (euclideanSplitJoin y (φ y))) := by
    simp [G, e, normalGraphEmbedding_fst, normalGraphEmbedding_snd]
  dsimp only
  rw [hsnd, hfst]

/-- For a `C¹` compactly supported vector field `F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ
(Fin d)`, `TauCeti.PDE.pointwiseDiv F` agrees everywhere with `MeasureTheory.fderivDivergence F`. -/
theorem pointwiseDiv_eq_fderivDivergence {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F)
    (x : EuclideanSpace ℝ (Fin d)) :
    pointwiseDiv F x = fderivDivergence F x := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [pointwiseDiv_apply, LinearMap.trace_eq_sum_inner _ b, fderivDivergence_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hproj : HasFDerivAt (fun y ↦ F y j) (pj.comp (fderiv ℝ F x)) x :=
    pj.hasFDerivAt.comp x (hF.differentiable one_ne_zero x).hasFDerivAt
  rw [hproj.fderiv]
  simp [pj, b, EuclideanSpace.inner_single_left]

/-- **Positive V-shaped Lipschitz slab witness**: on `E = ℝ`, the non-smooth V-shaped upper
graph `h(y) = 1 + |y|` and lower graph `b(y) = 0` over `B = Ioo (-1) 1` satisfy `0 ≤ b ≤ h`
and admit a nontrivial positive-flux divergence integral for any `C¹` compactly supported field
taking `(1, 0)` on `closedGraphSlab (fun _ ↦ 0) (fun y ↦ 1 + |y|) (Icc (-1) 1)`. -/
theorem integral_pointwiseDiv_vShapeSlab_witness
    {F : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ)} (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F)
    (hF_top : ∀ y ∈ Ioo (-1 : ℝ) 1,
      F (normalGraphEmbedding (fun w : ℝ ↦ 1 + |w|) y) = WithLp.toLp 2 (1, (0 : ℝ)))
    (hF_bot : ∀ y ∈ Ioo (-1 : ℝ) 1,
      F (normalGraphEmbedding (fun _ : ℝ ↦ (0 : ℝ)) y) = WithLp.toLp 2 (0, (0 : ℝ)))
    (hF_horiz : ∀ y ∈ Ioo (-1 : ℝ) 1,
      pointwiseDiv (fun w : ℝ ↦ ∫ z in (0 : ℝ)..(1 + |w|), (F (WithLp.toLp 2 (z, w))).snd) y = 0) :
    ∫ x in graphSlab (fun _ : ℝ ↦ (0 : ℝ)) (fun y : ℝ ↦ 1 + |y|) (Ioo (-1) 1),
        pointwiseDiv F x = 2 := by
  have hb : LipschitzWith 0 (fun _ : ℝ ↦ (0 : ℝ)) := LipschitzWith.const 0
  have hh : LipschitzWith 1 (fun y : ℝ ↦ 1 + |y|) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y
  have hbh : ∀ y ∈ Ioo (-1 : ℝ) 1, (0 : ℝ) ≤ 1 + |y| := fun y _ ↦ by positivity
  rw [integral_pointwiseDiv_graphSlab_eq_flux_add_horizontalDiv hb hh measurableSet_Ioo hbh hF hFc]
  have htop : (∫ y in Ioo (-1 : ℝ) 1,
      (F (normalGraphEmbedding (fun w : ℝ ↦ 1 + |w|) y)).fst -
        ⟪(F (normalGraphEmbedding (fun w : ℝ ↦ 1 + |w|) y)).snd,
          ∇ (fun w : ℝ ↦ 1 + |w|) y⟫_ℝ) = 2 := by
    have hcongr : ∫ y in Ioo (-1 : ℝ) 1,
        (F (normalGraphEmbedding (fun w : ℝ ↦ 1 + |w|) y)).fst -
          ⟪(F (normalGraphEmbedding (fun w : ℝ ↦ 1 + |w|) y)).snd,
            ∇ (fun w : ℝ ↦ 1 + |w|) y⟫_ℝ = ∫ _ in Ioo (-1 : ℝ) 1, (1 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      rw [hF_top y hy]
      simp
    rw [hcongr, setIntegral_const, smul_eq_mul, Real.volume_real_Ioo]
    norm_num
  have hbot : (∫ y in Ioo (-1 : ℝ) 1,
      (F (normalGraphEmbedding (fun _ : ℝ ↦ (0 : ℝ)) y)).fst -
        ⟪(F (normalGraphEmbedding (fun _ : ℝ ↦ (0 : ℝ)) y)).snd,
          ∇ (fun _ : ℝ ↦ (0 : ℝ)) y⟫_ℝ) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    rw [hF_bot y hy]
    simp
  have hhoriz : (∫ y in Ioo (-1 : ℝ) 1,
      pointwiseDiv (fun w : ℝ ↦ ∫ z in (0 : ℝ)..(1 + |w|),
        (F (WithLp.toLp 2 (z, w))).snd) y) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero hF_horiz
  rw [htop, hbot, hhoriz]
  ring

/-- **Negative witness (non-vanishing epigraph boundary flux)**: on `E = ℝ` with the constant
graph `φ = 0`, there exists a `C¹` compactly supported vector field `F` whose epigraph
divergence integral is strictly nonzero (in fact `-∫_{(-1, 1)} 1 < 0`), demonstrating that the
boundary flux term in `integral_pointwiseDiv_normalEpigraph_of_lipschitz` cannot be omitted. -/
theorem not_integral_pointwiseDiv_normalEpigraph_eq_zero :
    ∃ (F : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ)),
      ContDiff ℝ 1 F ∧ HasCompactSupport F ∧
        ∫ x in {x : WithLp 2 (ℝ × ℝ) | (0 : ℝ) < x.fst}, pointwiseDiv F x ≠ 0 := by
  let η : ContDiffBump (0 : WithLp 2 (ℝ × ℝ)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let F : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ) := fun x ↦ η x • WithLp.toLp 2 (1, (0 : ℝ))
  refine ⟨F, (η.contDiff.of_le (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).smul contDiff_const,
    η.hasCompactSupport.smul_right, ?_⟩
  have hφ : LipschitzWith 0 (fun _ : ℝ ↦ (0 : ℝ)) := LipschitzWith.const 0
  have hF_cd : ContDiff ℝ 1 F :=
    (η.contDiff.of_le (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).smul contDiff_const
  have hF_cpt : HasCompactSupport F := η.hasCompactSupport.smul_right
  rw [integral_pointwiseDiv_normalEpigraph_of_contDiff hφ hF_cd hF_cpt]
  have hgrad0 : ∀ y : ℝ, ∇ (fun _ : ℝ ↦ (0 : ℝ)) y = 0 := fun y ↦ by
    change (InnerProductSpace.toDual ℝ ℝ).symm (fderiv ℝ (fun _ : ℝ ↦ (0 : ℝ)) y) = 0
    simp
  have hsimp : (∫ y : ℝ,
      ⟪(F (normalGraphEmbedding (fun _ : ℝ ↦ (0 : ℝ)) y)).snd,
        ∇ (fun _ : ℝ ↦ (0 : ℝ)) y⟫_ℝ -
        (F (normalGraphEmbedding (fun _ : ℝ ↦ (0 : ℝ)) y)).fst) =
      -∫ y : ℝ, η (WithLp.toLp 2 ((0 : ℝ), y)) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hge : normalGraphEmbedding (fun _ : ℝ ↦ (0 : ℝ)) y = WithLp.toLp 2 ((0 : ℝ), y) :=
      (WithLp.ext_iff 2).2 (Prod.ext (normalGraphEmbedding_fst _ y) (normalGraphEmbedding_snd _ y))
    dsimp only
    rw [hgrad0 y, inner_zero_right, zero_sub, hge]
    simp [F]
  rw [hsimp, neg_ne_zero]
  have hcont_η : Continuous (fun y : ℝ ↦ η (WithLp.toLp 2 ((0 : ℝ), y))) :=
    η.continuous.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous.comp
      (continuous_const.prodMk continuous_id))
  have hint_η : Integrable (fun y : ℝ ↦ η (WithLp.toLp 2 ((0 : ℝ), y))) :=
    integrable_of_continuous_of_vanish_outside_ball' hcont_η (R := 3) fun y hy ↦ by
      have hnot : WithLp.toLp 2 ((0 : ℝ), y) ∉ ball (0 : WithLp 2 (ℝ × ℝ)) 2 := by
        rw [mem_ball, dist_zero_right, not_lt]
        have hle : ‖y‖ ≤ ‖WithLp.toLp 2 ((0 : ℝ), y)‖ :=
          WithLp.norm_snd_le ℝ (WithLp.toLp 2 ((0 : ℝ), y))
        linarith
      exact Function.notMem_support.mp fun hm ↦ by
        rw [η.support_eq] at hm
        exact hnot hm
  have hpos : 0 < ∫ y : ℝ, η (WithLp.toLp 2 ((0 : ℝ), y)) := by
    have h0 : η (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) = 1 := by
      have hzero : WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) = 0 := by
        apply (WithLp.ext_iff 2).2; apply Prod.ext <;> simp
      rw [hzero]
      exact η.one_of_mem_closedBall (mem_closedBall_self zero_le_one)
    refine integral_pos_of_integrable_nonneg_ne_zero (x := (0 : ℝ)) hcont_η hint_η
      (fun y ↦ η.nonneg) (by simp [h0])
  exact hpos.ne'

end BridgesAndWitnesses

end TauCeti.PDE

end
