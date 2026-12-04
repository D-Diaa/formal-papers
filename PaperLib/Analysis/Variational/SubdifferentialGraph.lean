/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.PerspectiveRecession
public import PaperLib.Geometry.Euclidean.MedialAxis

import PaperLib.Analysis.Convex.ConjugateSmoothness
import PaperLib.Analysis.Convex.FenchelRockafellar
import PaperLib.Analysis.Convex.LinearImageClosure
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Topology.Semicontinuity.CompactInfimum

/-!
# Closed Subdifferential Graphs, Distance-Squared Projections, and Positive-Recession Infima

This module develops three reusable convex-variational primitives built on `TauCeti` and
`Metric.nearestPointProj`:

1. **Closedness of subdifferential graphs**: for any proper, lower semicontinuous functional
   `φ : E → EReal` (without convexity or interior continuity) paired with `F` by a jointly
   continuous map `B`, `{p : E × F | p.2 ∈ subdifferential B φ p.1}` is closed in `E × F`, yielding
   filter-limit membership `mem_subdifferential_of_tendsto` and its Hilbert specialization
   `mem_subdifferential_innerₗ_of_tendsto`.
2. **Indicator proximal and distance-squared projection calculus**: identification of
   `proximalMap (erealIndicator S) τ` with `Metric.nearestPointProj S` for nonempty closed convex
   subsets `S` of a Hilbert space `H`, firm nonexpansiveness and `1`-Lipschitzness of
   `nearestPointProj S`, explicit formula `(2 * τ)⁻¹ * infDist z S ^ 2` for
   `moreauEnvelope (erealIndicator S) τ`, global convexity and Fréchet gradient
   `μ • (z - nearestPointProj S z)` of `(μ / 2) * infDist z S ^ 2`, and the penalized optimality
   equivalence `proximalMap φ μ⁻¹ (nearestPointProj S y) = y ↔
   μ • (nearestPointProj S y - y) ∈ ∂φ(y) ↔ IsMinOn (φ + (μ / 2) * dist_S^2) univ y`.
3. **Recession additivity, positive-recession coercivity, and parametric infimal projections**:
   lower semicontinuity of guarded `EReal` sums, additivity `(f₁ + f₂)∞ = (f₁)∞ + (f₂)∞` at a
   common effective-domain point, compactness of sublevels, norm coercivity, and global minimizer
   existence under `∀ d ≠ 0, 0 < recessionFun ψ d` in finite dimensions, and convexity, slice
   attainment, properness, and lower semicontinuity of `u ↦ ⨅ x, Φ (u, x)` under
   `∀ d ≠ 0, 0 < recessionFun Φ (0, d)`.
4. **Boundary and sharpness witnesses**: subdifferential limit witness on `|·|`, non-compactness
   and non-attainment of `x ↦ exp (-x)`, and failure of lower semicontinuity of infimal projection
   for `{(u, x) | u > 0 ∧ 1 ≤ u * x}`.

## Main declarations

* `VariationalAnalysis.isClosed_realEpigraph`,
  `VariationalAnalysis.isClosed_graph_subdifferential`,
  `VariationalAnalysis.mem_subdifferential_of_tendsto`,
  `VariationalAnalysis.isClosed_graph_subdifferential_innerₗ`,
  `VariationalAnalysis.mem_subdifferential_innerₗ_of_tendsto`.
* `VariationalAnalysis.proximalMap_erealIndicator`,
  `VariationalAnalysis.moreauEnvelope_erealIndicator`,
  `Metric.norm_nearestPointProj_sub_sq_le_inner`, `Metric.lipschitzWith_nearestPointProj`,
  `VariationalAnalysis.hasGradientAt_half_infDist_sq`,
  `VariationalAnalysis.convexOn_half_infDist_sq`,
  `VariationalAnalysis.hasGradientAt_half_mul_infDist_sq`,
  `VariationalAnalysis.convexOn_half_mul_infDist_sq`,
  `VariationalAnalysis.proximalMap_nearestPointProj_eq_self_iff_mem_subdifferential`,
  `VariationalAnalysis.proximalMap_nearestPointProj_eq_self_iff_isMinOn`.
* `VariationalAnalysis.lowerSemicontinuous_add_ereal`,
  `VariationalAnalysis.recessionFun_add_eq`,
  `VariationalAnalysis.isCompact_sublevel_of_recessionFun_pos`,
  `VariationalAnalysis.exists_isMinOn_of_recessionFun_pos`,
  `VariationalAnalysis.convex_epigraph_iInf`,
  `VariationalAnalysis.exists_isMinOn_and_lowerSemicontinuous_iInf_of_recessionFun_pos`.
* `VariationalAnalysis.exists_subdifferential_boundary_limit_abs`,
  `VariationalAnalysis.exists_noncompact_sublevel_without_pos_recession`,
  `VariationalAnalysis.exists_not_lowerSemicontinuous_iInf_without_pos_recession`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology TauCeti
open scoped NNReal RealInnerProductSpace

namespace VariationalAnalysis

/-! ### Closedness of the subdifferential graph -/

section SubdifferentialGraph

/-- Closedness of the real epigraph `{p : E × ℝ | φ p.1 ≤ p.2}` for any lower semicontinuous
extended-real functional `φ : E → EReal`. -/
theorem isClosed_realEpigraph {E : Type*} [TopologicalSpace E] {φ : E → EReal}
    (hlsc : LowerSemicontinuous φ) : IsClosed {p : E × ℝ | φ p.1 ≤ p.2} := by
  rw [← isOpen_compl_iff]
  rw [isOpen_iff_mem_nhds]
  rintro ⟨x₀, r₀⟩ hr₀
  simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hr₀
  obtain ⟨s, hrs, hsφ⟩ := EReal.lt_iff_exists_real_btwn.1 hr₀
  rw [EReal.coe_lt_coe_iff] at hrs
  refine mem_nhds_iff.2 ⟨{x : E | (s : EReal) < φ x} ×ˢ Iio s, ?_, ?_, ⟨hsφ, hrs⟩⟩
  · rintro ⟨x, r⟩ ⟨hx, hr⟩
    simp only [mem_compl_iff, mem_ofPred_eq, not_le]
    exact (EReal.coe_lt_coe_iff.2 hr).trans hx
  · exact (hlsc.isOpen_preimage (s : EReal)).prod isOpen_Iio

/-- **Closedness of the subdifferential graph** without convexity or interior continuity: if
`φ : E → EReal` is proper and lower semicontinuous on paired topological spaces `(E, F, B)` with
jointly continuous pairing `B : E × F → ℝ`, then `{(x, y) | y ∈ subdifferential B φ x}` is
closed in `E × F`. -/
theorem isClosed_graph_subdifferential {E F : Type*} [TopologicalSpace E] [AddCommGroup E]
    [ContinuousSub E] [Module ℝ E] [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F]
    (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (hB : Continuous (fun p : E × F ↦ B p.1 p.2))
    {φ : E → EReal} (hφ : IsProper φ) (hlsc : LowerSemicontinuous φ) :
    IsClosed {p : E × F | p.2 ∈ subdifferential B φ p.1} := by
  obtain ⟨x₀, hx₀⟩ := hφ.exists_ne_top
  have hset : {p : E × F | p.2 ∈ subdifferential B φ p.1} =
      ⋂ x' : E, {p : E × F | φ p.1 + (B (x' - p.1) p.2 : EReal) ≤ φ x'} := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, mem_subdifferential_iff, mem_iInter]
    refine ⟨fun h x' ↦ h.2.2 x', fun h ↦ ⟨hφ.ne_bot x, fun htop ↦ ?_, h⟩⟩
    have hx₀_le := h x₀
    rw [htop, EReal.top_add_coe] at hx₀_le
    exact hx₀ (top_le_iff.1 hx₀_le)
  rw [hset]
  refine isClosed_iInter fun x' ↦ ?_
  induction hx' : φ x' with
  | bot => exact absurd hx' (hφ.ne_bot x')
  | top => simp
  | coe r =>
    have hslice : {p : E × F | φ p.1 + (B (x' - p.1) p.2 : EReal) ≤ (r : EReal)} =
        (fun p : E × F ↦ (p.1, r - B (x' - p.1) p.2)) ⁻¹' {q : E × ℝ | φ q.1 ≤ q.2} := by
      ext ⟨x, y⟩
      simp only [mem_ofPred_eq, mem_preimage, EReal.coe_sub]
      constructor
      · intro h
        have h1 := EReal.sub_le_sub h (le_refl ((B (x' - x) y : ℝ) : EReal))
        rwa [EReal.add_sub_cancel_right] at h1
      · intro h
        have h1 := add_le_add h (le_refl ((B (x' - x) y : ℝ) : EReal))
        rwa [EReal.sub_add_cancel] at h1
    rw [hslice]
    refine (isClosed_realEpigraph hlsc).preimage (Continuous.prodMk continuous_fst ?_)
    exact continuous_const.sub
      (hB.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd))

/-- Filter-limit closure of `TauCeti.subdifferential` for proper lower semicontinuous functionals
under a jointly continuous bilinear pairing. -/
theorem mem_subdifferential_of_tendsto {E F ι : Type*} [TopologicalSpace E] [AddCommGroup E]
    [ContinuousSub E] [Module ℝ E] [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F]
    (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (hB : Continuous (fun p : E × F ↦ B p.1 p.2))
    {φ : E → EReal} (hφ : IsProper φ) (hlsc : LowerSemicontinuous φ)
    {l : Filter ι} [l.NeBot] {x : ι → E} {y : ι → F} {xLim : E} {yLim : F}
    (hx : Tendsto x l (𝓝 xLim)) (hy : Tendsto y l (𝓝 yLim))
    (hmem : ∀ᶠ i in l, y i ∈ subdifferential B φ (x i)) :
    yLim ∈ subdifferential B φ xLim :=
  (isClosed_graph_subdifferential B hB hφ hlsc).mem_of_tendsto (hx.prodMk_nhds hy) hmem

/-- Hilbert-space closedness of the graph of `subdifferential (innerₗ H) φ` for any proper lower
semicontinuous functional `φ : H → EReal` (without convexity or continuity). -/
theorem isClosed_graph_subdifferential_innerₗ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → EReal} (hφ : IsProper φ) (hlsc : LowerSemicontinuous φ) :
    IsClosed {p : H × H | p.2 ∈ subdifferential (innerₗ H) φ p.1} :=
  isClosed_graph_subdifferential (innerₗ H) (continuous_fst.inner continuous_snd) hφ hlsc

/-- Hilbert-space filter-limit closure of `subdifferential (innerₗ H) φ`. -/
theorem mem_subdifferential_innerₗ_of_tendsto {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → EReal} (hφ : IsProper φ) (hlsc : LowerSemicontinuous φ)
    {l : Filter ι} [l.NeBot] {x y : ι → H} {xLim yLim : H}
    (hx : Tendsto x l (𝓝 xLim)) (hy : Tendsto y l (𝓝 yLim))
    (hmem : ∀ᶠ i in l, y i ∈ subdifferential (innerₗ H) φ (x i)) :
    yLim ∈ subdifferential (innerₗ H) φ xLim :=
  (isClosed_graph_subdifferential_innerₗ hφ hlsc).mem_of_tendsto (hx.prodMk_nhds hy) hmem

end SubdifferentialGraph

/-! ### Indicator proximal calculus and distance-squared projections -/

section IndicatorMoreau

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For a nonempty closed convex subset `S` of a real Hilbert space `H` and `0 < τ`, the proximal
operator `proximalMap (erealIndicator S) τ` equals `Metric.nearestPointProj S`. -/
theorem proximalMap_erealIndicator {S : Set H} (hSne : S.Nonempty) (hScl : IsClosed S)
    (hScv : Convex ℝ S) {τ : ℝ≥0} (hτ : 0 < τ) (z : H) :
    proximalMap (erealIndicator S) τ z = Metric.nearestPointProj S z := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hφ : IsProper (erealIndicator S) := isProper_erealIndicator_iff.2 hSne
  have hconv : Convex ℝ {p : H × ℝ | erealIndicator S p.1 ≤ p.2} :=
    convex_epigraph_erealIndicator_iff.2 hScv
  have hlsc : LowerSemicontinuous (erealIndicator S) :=
    lowerSemicontinuous_erealIndicator_iff.2 hScl
  have hunp : z ∈ Metric.unpSet S := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hSne hScl hScv]; exact mem_univ z
  set p := Metric.nearestPointProj S z
  have hp_mem : p ∈ S := Metric.nearestPointProj_mem_of_mem_unpSet hunp
  have hproj_mem := Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hunp
  rw [Metric.mem_metricProjSet_iff_norm] at hproj_mem
  refine Eq.symm ((eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc hτ).2 ?_)
  rw [mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  intro w
  rw [coe_edist_sq_div_eq_coe_dist_sq_div hτ, coe_edist_sq_div_eq_coe_dist_sq_div hτ,
    dist_eq_norm, dist_eq_norm]
  by_cases hw : w ∈ S
  · rw [erealIndicator_of_mem hp_mem, erealIndicator_of_mem hw, zero_add, zero_add,
      EReal.coe_le_coe_iff]
    gcongr; exact hproj_mem.2 w hw
  · rw [erealIndicator_of_notMem hw, EReal.top_add_coe]; exact le_top

/-- Exact formula for `moreauEnvelope (erealIndicator S) τ`: `Metric.infDist z S ^ 2 / (2 * τ)`. -/
theorem moreauEnvelope_erealIndicator {S : Set H} (hSne : S.Nonempty) (hScl : IsClosed S)
    (hScv : Convex ℝ S) {τ : ℝ≥0} (hτ : 0 < τ) (z : H) :
    moreauEnvelope (erealIndicator S) τ z = Metric.infDist z S ^ 2 / (2 * τ) := by
  have hφ : IsProper (erealIndicator S) := isProper_erealIndicator_iff.2 hSne
  have hconv : Convex ℝ {p : H × ℝ | erealIndicator S p.1 ≤ p.2} :=
    convex_epigraph_erealIndicator_iff.2 hScv
  have hlsc : LowerSemicontinuous (erealIndicator S) :=
    lowerSemicontinuous_erealIndicator_iff.2 hScl
  have hunp : z ∈ Metric.unpSet S := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hSne hScl hScv]; exact mem_univ z
  rw [moreauEnvelope_eq_toReal_add_div hφ hconv hlsc hτ z,
    proximalMap_erealIndicator hSne hScl hScv hτ z,
    erealIndicator_of_mem (Metric.nearestPointProj_mem_of_mem_unpSet hunp),
    EReal.toReal_zero, zero_add, ← dist_eq_norm, Metric.dist_nearestPointProj_of_mem_unpSet hunp]

/-- Global convexity of `z ↦ Metric.infDist z S ^ 2 / 2` for nonempty closed convex `S ⊆ H`. -/
theorem convexOn_half_infDist_sq {S : Set H} (hSne : S.Nonempty) (hScl : IsClosed S)
    (hScv : Convex ℝ S) :
    ConvexOn ℝ univ (fun z : H ↦ Metric.infDist z S ^ 2 / 2) := by
  have heq : (fun z : H ↦ Metric.infDist z S ^ 2 / 2) = moreauEnvelope (erealIndicator S) 1 := by
    ext z
    simpa using (moreauEnvelope_erealIndicator hSne hScl hScv zero_lt_one z).symm
  rw [heq]
  exact convexOn_moreauEnvelope (isProper_erealIndicator_iff.2 hSne)
    (convex_epigraph_erealIndicator_iff.2 hScv)
    (lowerSemicontinuous_erealIndicator_iff.2 hScl) zero_lt_one

/-- Fréchet differentiability of `z ↦ Metric.infDist z S ^ 2 / 2` with gradient
`z - Metric.nearestPointProj S z` for nonempty closed convex `S ⊆ H`. -/
theorem hasGradientAt_half_infDist_sq {S : Set H} (hSne : S.Nonempty) (hScl : IsClosed S)
    (hScv : Convex ℝ S) (z : H) :
    HasGradientAt (fun w : H ↦ Metric.infDist w S ^ 2 / 2) (z - Metric.nearestPointProj S z) z := by
  have heq : (fun w : H ↦ Metric.infDist w S ^ 2 / 2) = moreauEnvelope (erealIndicator S) 1 := by
    ext w
    simpa using (moreauEnvelope_erealIndicator hSne hScl hScv zero_lt_one w).symm
  rw [heq]
  simpa [proximalMap_erealIndicator hSne hScl hScv zero_lt_one z] using
    hasGradientAt_moreauEnvelope (isProper_erealIndicator_iff.2 hSne)
      (convex_epigraph_erealIndicator_iff.2 hScv)
      (lowerSemicontinuous_erealIndicator_iff.2 hScl) zero_lt_one z

/-- Global convexity of `z ↦ (μ / 2) * Metric.infDist z S ^ 2` for `0 ≤ μ`. -/
theorem convexOn_half_mul_infDist_sq {S : Set H} (hSne : S.Nonempty) (hScl : IsClosed S)
    (hScv : Convex ℝ S) {μ : ℝ} (hμ : 0 ≤ μ) :
    ConvexOn ℝ univ (fun z : H ↦ (μ / 2) * Metric.infDist z S ^ 2) := by
  have heq : (fun z : H ↦ (μ / 2) * Metric.infDist z S ^ 2) =
      fun z ↦ μ * (Metric.infDist z S ^ 2 / 2) := by ext z; ring
  rw [heq]
  exact (convexOn_half_infDist_sq hSne hScl hScv).smul hμ

/-- Fréchet differentiability of `z ↦ (μ / 2) * Metric.infDist z S ^ 2` with gradient
`μ • (z - Metric.nearestPointProj S z)`. -/
theorem hasGradientAt_half_mul_infDist_sq {S : Set H} (hSne : S.Nonempty) (hScl : IsClosed S)
    (hScv : Convex ℝ S) (μ : ℝ) (z : H) :
    HasGradientAt (fun w : H ↦ (μ / 2) * Metric.infDist w S ^ 2)
      (μ • (z - Metric.nearestPointProj S z)) z := by
  have heq : (fun w : H ↦ (μ / 2) * Metric.infDist w S ^ 2) =
      fun w ↦ μ * (Metric.infDist w S ^ 2 / 2) := by ext w; ring
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  convert (hasGradientAt_half_infDist_sq hSne hScl hScv z).hasFDerivAt.const_mul μ using 1
  ext w
  simp [InnerProductSpace.toDual_apply_apply]

/-- Fixed-point subdifferential characterization for `proximalMap φ μ⁻¹ (nearestPointProj S y) = y`
on a complete real Hilbert space `H`. -/
theorem proximalMap_nearestPointProj_eq_self_iff_mem_subdifferential {φ : H → EReal}
    (hφ : IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (S : Set H) {μ : ℝ≥0} (hμ : 0 < μ) (y : H) :
    proximalMap φ μ⁻¹ (Metric.nearestPointProj S y) = y ↔
      (μ : ℝ) • (Metric.nearestPointProj S y - y) ∈ subdifferential (innerₗ H) φ y := by
  have hμ_inv : 0 < μ⁻¹ := inv_pos.2 hμ
  rw [eq_comm, eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc hμ_inv,
    mem_moreauYosidaResolvent_iff_mem_subdifferential hφ hconv hμ_inv]
  simp only [NNReal.coe_inv, inv_inv]

/-- Equivalence between the backward–backward fixed point
`proximalMap φ μ⁻¹ (nearestPointProj S y) = y`, the inclusion
`μ • (nearestPointProj S y - y) ∈ subdifferential (innerₗ H) φ y`, and global optimality of `y` for
the penalized convex objective `φ z + (μ / 2) * infDist z S ^ 2`. -/
theorem proximalMap_nearestPointProj_eq_self_iff_isMinOn {φ : H → EReal} (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {S : Set H} (hSne : S.Nonempty) (hScl : IsClosed S) (hScv : Convex ℝ S)
    {μ : ℝ≥0} (hμ : 0 < μ) (y : H) :
    proximalMap φ μ⁻¹ (Metric.nearestPointProj S y) = y ↔
      IsMinOn (fun z : H ↦ φ z + ((((μ : ℝ) / 2) * Metric.infDist z S ^ 2 : ℝ) : EReal))
        univ y := by
  let q : H → ℝ := fun z ↦ ((μ : ℝ) / 2) * Metric.infDist z S ^ 2
  let qE : H → EReal := fun z ↦ (q z : EReal)
  have hq_conv : ConvexOn ℝ univ q := convexOn_half_mul_infDist_sq hSne hScl hScv hμ.le
  have hqE_conv : Convex ℝ {p : H × ℝ | qE p.1 ≤ p.2} := by
    have heq : {p : H × ℝ | qE p.1 ≤ p.2} = {p : H × ℝ | p.1 ∈ univ ∧ q p.1 ≤ p.2} := by
      ext p; simp [qE, EReal.coe_le_coe_iff]
    rw [heq]; exact convexOn_iff_convex_epigraph.1 hq_conv
  have hq_cont : Continuous q :=
    continuous_const.mul ((Metric.continuous_infDist_pt S).pow 2)
  obtain ⟨x₀, hx₀⟩ := hφ.exists_ne_top
  have hqual : ∃ x₁ : H, φ x₁ ≠ ⊤ ∧ qE x₁ ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 x₁, qE w ≤ M :=
    ⟨x₀, hx₀, EReal.coe_ne_top _, q x₀ + 1,
      (hq_cont.continuousAt.eventually (Iio_mem_nhds (lt_add_one (q x₀)))).mono
        fun _ hw ↦ EReal.coe_le_coe_iff.2 hw.le⟩
  have hsum_prop : IsProper (φ + qE) :=
    isProper_iff.2 ⟨fun z ↦ EReal.add_ne_bot_iff.2 ⟨hφ.ne_bot z, EReal.coe_ne_bot _⟩,
      x₀, EReal.add_ne_top hx₀ (EReal.coe_ne_top _)⟩
  have hsub_q :
      subdifferential (innerₗ H) qE y = {(μ : ℝ) • (y - Metric.nearestPointProj S y)} := by
    ext v
    rw [mem_singleton_iff]
    have hfderiv : HasFDerivAt q (innerSL ℝ ((μ : ℝ) • (y - Metric.nearestPointProj S y))) y := by
      convert (hasGradientAt_half_mul_infDist_sq hSne hScl hScv (μ : ℝ) y).hasFDerivAt using 1
      ext w
      simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
    exact mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt
      (g := fun _ ↦ (μ : ℝ) • (y - Metric.nearestPointProj S y)) hq_conv hfderiv
  change _ ↔ IsMinOn (φ + qE) univ y
  rw [proximalMap_nearestPointProj_eq_self_iff_mem_subdifferential hφ hconv hlsc S hμ y,
    ← zero_mem_subdifferential_iff_isMinOn (innerₗ H) hsum_prop y]
  change _ ↔ (0 : H) ∈ subdifferential (innerₗ H) (φ + qE) y
  rw [subdifferential_innerₗ_add_eq hconv hqE_conv hφ.ne_bot (fun _ ↦ EReal.coe_ne_bot _) hqual y,
    hsub_q, Set.mem_add]
  constructor
  · intro hmem
    refine ⟨(μ : ℝ) • (Metric.nearestPointProj S y - y), hmem,
      (μ : ℝ) • (y - Metric.nearestPointProj S y), rfl, ?_⟩
    rw [← smul_add]; simp
  · rintro ⟨u, hu, v, rfl, huv⟩
    have hu_eq : u = (μ : ℝ) • (Metric.nearestPointProj S y - y) := by
      have hneg : u = -((μ : ℝ) • (y - Metric.nearestPointProj S y)) :=
        eq_neg_of_add_eq_zero_left huv
      rwa [← smul_neg, neg_sub] at hneg
    rwa [hu_eq] at hu

end IndicatorMoreau

end VariationalAnalysis

namespace Metric

section HilbertProjectionProperties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Firm nonexpansiveness of `Metric.nearestPointProj S`** on any nonempty closed convex subset
`S` of a real Hilbert space `H`. -/
theorem norm_nearestPointProj_sub_sq_le_inner {S : Set H} (hSne : S.Nonempty) (hScl : IsClosed S)
    (hScv : Convex ℝ S) (x y : H) :
    ‖nearestPointProj S x - nearestPointProj S y‖ ^ 2 ≤
      ⟪nearestPointProj S x - nearestPointProj S y, x - y⟫ := by
  have h1 := VariationalAnalysis.proximalMap_erealIndicator hSne hScl hScv zero_lt_one x
  have h2 := VariationalAnalysis.proximalMap_erealIndicator hSne hScl hScv zero_lt_one y
  rw [← h1, ← h2]
  exact TauCeti.norm_proximalMap_sub_sq_le_inner (TauCeti.isProper_erealIndicator_iff.2 hSne)
    (TauCeti.convex_epigraph_erealIndicator_iff.2 hScv)
    (TauCeti.lowerSemicontinuous_erealIndicator_iff.2 hScl) zero_lt_one x y

/-- **`1`-Lipschitz continuity (nonexpansiveness) of `Metric.nearestPointProj S`** on any nonempty
closed convex subset `S` of a real Hilbert space `H`. -/
theorem lipschitzWith_nearestPointProj {S : Set H} (hSne : S.Nonempty) (hScl : IsClosed S)
    (hScv : Convex ℝ S) : LipschitzWith 1 (nearestPointProj S) := by
  have heq : nearestPointProj S = TauCeti.proximalMap (TauCeti.erealIndicator S) 1 := by
    ext z; exact (VariationalAnalysis.proximalMap_erealIndicator hSne hScl hScv zero_lt_one z).symm
  rw [heq]
  exact TauCeti.lipschitzWith_proximalMap (TauCeti.isProper_erealIndicator_iff.2 hSne)
    (TauCeti.convex_epigraph_erealIndicator_iff.2 hScv)
    (TauCeti.lowerSemicontinuous_erealIndicator_iff.2 hScl) zero_lt_one

end HilbertProjectionProperties

end Metric

namespace VariationalAnalysis

/-! ### Additive recession, positive-recession coercivity, and parametric infimal projections -/

section PositiveRecessionAndInfimalProjection

private lemma exists_add_lt_of_lt_add_ereal {a b : EReal} {r : ℝ} (hbot₁ : a ≠ ⊥) (hbot₂ : b ≠ ⊥)
    (h : (r : EReal) < a + b) :
    ∃ s₁ s₂ : ℝ, s₁ + s₂ = r ∧ (s₁ : EReal) < a ∧ (s₂ : EReal) < b := by
  induction a with
  | bot => exact (hbot₁ rfl).elim
  | top =>
    obtain ⟨s₂, hs₂⟩ : ∃ s₂ : ℝ, (s₂ : EReal) < b := by
      induction b with
      | bot => exact (hbot₂ rfl).elim
      | coe y => exact ⟨y - 1, EReal.coe_lt_coe_iff.2 (sub_one_lt y)⟩
      | top => exact ⟨0, EReal.coe_lt_top 0⟩
    exact ⟨r - s₂, s₂, sub_add_cancel r s₂, EReal.coe_lt_top _, hs₂⟩
  | coe x₁ =>
    induction b with
    | bot => exact (hbot₂ rfl).elim
    | top =>
      refine ⟨x₁ - 1, r - (x₁ - 1), add_sub_cancel _ _, EReal.coe_lt_coe_iff.2 (sub_one_lt x₁),
        EReal.coe_lt_top _⟩
    | coe x₂ =>
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at h
      set δ : ℝ := (x₁ + x₂ - r) / 2
      have hδ : 0 < δ := by positivity
      exact ⟨x₁ - δ, x₂ - δ, by simp only [δ]; ring,
        EReal.coe_lt_coe_iff.2 (sub_lt_self x₁ hδ), EReal.coe_lt_coe_iff.2 (sub_lt_self x₂ hδ)⟩

/-- Lower semicontinuity of `f₁ + f₂` for extended-real functionals avoiding `⊥`. -/
theorem lowerSemicontinuous_add_ereal {E : Type*} [TopologicalSpace E] {f₁ f₂ : E → EReal}
    (hl₁ : LowerSemicontinuous f₁) (hl₂ : LowerSemicontinuous f₂)
    (hb₁ : ∀ x, f₁ x ≠ ⊥) (hb₂ : ∀ x, f₂ x ≠ ⊥) :
    LowerSemicontinuous (f₁ + f₂) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro a
  rw [isOpen_iff_mem_nhds]
  intro x₀ hx₀
  induction a with
  | bot =>
    refine Filter.univ_mem' fun x ↦ ?_
    change (⊥ : EReal) < f₁ x + f₂ x
    rw [bot_lt_iff_ne_bot, EReal.add_ne_bot_iff]
    exact ⟨hb₁ x, hb₂ x⟩
  | top =>
    change (⊤ : EReal) < (f₁ + f₂) x₀ at hx₀
    exact absurd hx₀ not_top_lt
  | coe r =>
    obtain ⟨s₁, s₂, hsum, hs₁, hs₂⟩ := exists_add_lt_of_lt_add_ereal (hb₁ x₀) (hb₂ x₀) hx₀
    refine Filter.mem_of_superset
      (Filter.inter_mem ((hl₁.isOpen_preimage (s₁ : EReal)).mem_nhds hs₁)
        ((hl₂.isOpen_preimage (s₂ : EReal)).mem_nhds hs₂)) fun x ⟨hx₁, hx₂⟩ ↦ ?_
    change (r : EReal) < f₁ x + f₂ x
    rw [← hsum, EReal.coe_add]
    exact EReal.add_lt_add hx₁ hx₂

/-- **Recession function of a sum:** on a real locally convex topological vector space `E`, if
`f₁, f₂ : E → EReal` are proper, convex, and lower semicontinuous and share an effective-domain
point `x₀`, then `recessionFun (f₁ + f₂) d = recessionFun f₁ d + recessionFun f₂ d`. -/
theorem recessionFun_add_eq {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {f₁ f₂ : E → EReal} (hf₁ : IsProper f₁) (hc₁ : Convex ℝ {p : E × ℝ | f₁ p.1 ≤ p.2})
    (hl₁ : LowerSemicontinuous f₁) (hf₂ : IsProper f₂)
    (hc₂ : Convex ℝ {p : E × ℝ | f₂ p.1 ≤ p.2}) (hl₂ : LowerSemicontinuous f₂)
    {x₀ : E} (hx₁ : f₁ x₀ ≠ ⊤) (hx₂ : f₂ x₀ ≠ ⊤) (d : E) :
    recessionFun (f₁ + f₂) d = recessionFun f₁ d + recessionFun f₂ d := by
  have hsum_prop : IsProper (f₁ + f₂) :=
    isProper_iff.2 ⟨fun z ↦ EReal.add_ne_bot_iff.2 ⟨hf₁.ne_bot z, hf₂.ne_bot z⟩,
      x₀, EReal.add_ne_top hx₁ hx₂⟩
  have hsum_conv : Convex ℝ {p : E × ℝ | (f₁ + f₂) p.1 ≤ p.2} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [mem_ofPred_eq, Pi.add_apply] at hp₁ hp₂ ⊢
    have hfin₁₁ : f₁ p₁.1 ≠ ⊤ := fun htop ↦ by
      simp [htop, EReal.top_add_of_ne_bot (hf₂.ne_bot p₁.1)] at hp₁
    have hfin₂₁ : f₂ p₁.1 ≠ ⊤ := fun htop ↦ by
      simp [htop, EReal.add_top_of_ne_bot (hf₁.ne_bot p₁.1)] at hp₁
    have hfin₁₂ : f₁ p₂.1 ≠ ⊤ := fun htop ↦ by
      simp [htop, EReal.top_add_of_ne_bot (hf₂.ne_bot p₂.1)] at hp₂
    have hfin₂₂ : f₂ p₂.1 ≠ ⊤ := fun htop ↦ by
      simp [htop, EReal.add_top_of_ne_bot (hf₁.ne_bot p₂.1)] at hp₂
    have hr₁ : f₁ p₁.1 ≤ ((f₁ p₁.1).toReal : EReal) :=
      (EReal.coe_toReal hfin₁₁ (hf₁.ne_bot p₁.1)).symm.le
    have hs₁ : f₂ p₁.1 ≤ ((f₂ p₁.1).toReal : EReal) :=
      (EReal.coe_toReal hfin₂₁ (hf₂.ne_bot p₁.1)).symm.le
    have hr₂ : f₁ p₂.1 ≤ ((f₁ p₂.1).toReal : EReal) :=
      (EReal.coe_toReal hfin₁₂ (hf₁.ne_bot p₂.1)).symm.le
    have hs₂ : f₂ p₂.1 ≤ ((f₂ p₂.1).toReal : EReal) :=
      (EReal.coe_toReal hfin₂₂ (hf₂.ne_bot p₂.1)).symm.le
    have hrs₁ : (f₁ p₁.1).toReal + (f₂ p₁.1).toReal ≤ p₁.2 := by
      rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_toReal hfin₁₁ (hf₁.ne_bot p₁.1),
        EReal.coe_toReal hfin₂₁ (hf₂.ne_bot p₁.1)]
      exact hp₁
    have hrs₂ : (f₁ p₂.1).toReal + (f₂ p₂.1).toReal ≤ p₂.2 := by
      rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_toReal hfin₁₂ (hf₁.ne_bot p₂.1),
        EReal.coe_toReal hfin₂₂ (hf₂.ne_bot p₂.1)]
      exact hp₂
    have hc₁' := hc₁ (x := (p₁.1, (f₁ p₁.1).toReal)) (y := (p₂.1, (f₁ p₂.1).toReal))
      hr₁ hr₂ ha hb hab
    have hc₂' := hc₂ (x := (p₁.1, (f₂ p₁.1).toReal)) (y := (p₂.1, (f₂ p₂.1).toReal))
      hs₁ hs₂ ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hc₁' hc₂' ⊢
    refine (add_le_add hc₁' hc₂').trans ?_
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    nlinarith [mul_le_mul_of_nonneg_left hrs₁ ha, mul_le_mul_of_nonneg_left hrs₂ hb]
  have hsum_lsc : LowerSemicontinuous (f₁ + f₂) :=
    lowerSemicontinuous_add_ereal hl₁ hl₂ hf₁.ne_bot hf₂.ne_bot
  have hxsum : (f₁ + f₂) x₀ ≠ ⊤ := EReal.add_ne_top hx₁ hx₂
  have hlim₁ := tendsto_recessionQuotient_atTop_recessionFun hf₁ hc₁ hl₁ hx₁ d
  have hlim₂ := tendsto_recessionQuotient_atTop_recessionFun hf₂ hc₂ hl₂ hx₂ d
  have hlimS := tendsto_recessionQuotient_atTop_recessionFun hsum_prop hsum_conv hsum_lsc hxsum d
  have hsum_lim :
      Tendsto
        (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (f₁ (x₀ + t • d) - (f₁ x₀).toReal) +
          ((t⁻¹ : ℝ) : EReal) * (f₂ (x₀ + t • d) - (f₂ x₀).toReal))
        atTop (𝓝 (recessionFun f₁ d + recessionFun f₂ d)) := by
    have hcont := EReal.continuousAt_add (p := (recessionFun f₁ d, recessionFun f₂ d))
      (.inr (hf₂.recessionFun_ne_bot d)) (.inl (hf₁.recessionFun_ne_bot d))
    exact hcont.tendsto.comp (hlim₁.prodMk_nhds hlim₂)
  refine tendsto_nhds_unique hlimS (hsum_lim.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with t ht
  have htoReal : ((f₁ + f₂) x₀).toReal = (f₁ x₀).toReal + (f₂ x₀).toReal :=
    EReal.toReal_add hx₁ (hf₁.ne_bot x₀) hx₂ (hf₂.ne_bot x₀)
  rw [htoReal]
  simp only [Pi.add_apply]
  have hbot₁ := hf₁.ne_bot (x₀ + t • d)
  have hbot₂ := hf₂.ne_bot (x₀ + t • d)
  rcases eq_or_ne (f₁ (x₀ + t • d)) ⊤ with h1 | h1
  · rw [h1, EReal.top_add_of_ne_bot hbot₂, EReal.top_sub_coe, EReal.top_sub_coe,
      EReal.coe_mul_top_of_pos (inv_pos.2 ht)]
    have hne_bot :
        ((t⁻¹ : ℝ) : EReal) * (f₂ (x₀ + t • d) - ((f₂ x₀).toReal : EReal)) ≠ ⊥ := by
      induction hf2 : f₂ (x₀ + t • d) with
      | bot => exact (hbot₂ hf2).elim
      | top => rw [EReal.top_sub_coe, EReal.coe_mul_top_of_pos (inv_pos.2 ht)]; exact top_ne_bot
      | coe r => rw [← EReal.coe_sub, ← EReal.coe_mul]; exact EReal.coe_ne_bot _
    exact EReal.top_add_of_ne_bot hne_bot
  · rcases eq_or_ne (f₂ (x₀ + t • d)) ⊤ with h2 | h2
    · rw [h2, EReal.add_top_of_ne_bot hbot₁, EReal.top_sub_coe, EReal.top_sub_coe,
        EReal.coe_mul_top_of_pos (inv_pos.2 ht)]
      rw [← EReal.coe_toReal h1 hbot₁, ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_add_top]
    · rw [← EReal.coe_toReal h1 hbot₁, ← EReal.coe_toReal h2 hbot₂, ← EReal.coe_add,
        ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_mul,
        ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      ring

/-- **Compactness of sublevels under positive recession:** in a finite-dimensional real normed
space `E`, if `ψ : E → EReal` is proper, lower semicontinuous, and has convex real epigraph with
`0 < recessionFun ψ d` for all `d ≠ 0`, then every real sublevel `{x | ψ x ≤ r}` is compact. -/
theorem isCompact_sublevel_of_recessionFun_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ψ : E → EReal} (hψ : IsProper ψ)
    (hc : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2}) (hl : LowerSemicontinuous ψ)
    (hrec : ∀ d : E, d ≠ 0 → 0 < recessionFun ψ d) (r : ℝ) :
    IsCompact {x : E | ψ x ≤ (r : EReal)} := by
  let S : Set E := {x : E | ψ x ≤ (r : EReal)}
  have hS_closed : IsClosed S := hl.isClosed_preimage (r : EReal)
  rcases S.eq_empty_or_nonempty with hS_emp | ⟨x₀, hx₀S⟩
  · dsimp only [S] at hS_emp; rw [hS_emp]; exact isCompact_empty
  have hS_bdd : Bornology.IsBounded S := by
    by_contra hunbdd
    rw [Metric.isBounded_iff_subset_closedBall (0 : E), not_exists] at hunbdd
    have hseq : ∀ n : ℕ, ∃ x ∈ S, ((n : ℝ) + 1) < dist x 0 := fun n ↦ by
      have hnot := hunbdd ((n : ℝ) + 1)
      rw [Set.not_subset] at hnot
      obtain ⟨x, hxS, hxball⟩ := hnot
      exact ⟨x, hxS, not_le.1 (mt Metric.mem_closedBall.2 hxball)⟩
    choose x hxS hxn using hseq
    have hx_ne : ∀ n, x n ≠ 0 := fun n h0 ↦ by
      have hgt := hxn n
      rw [h0, dist_zero_right, norm_zero] at hgt
      linarith
    let u : ℕ → E := fun n ↦ ‖x n‖⁻¹ • x n
    have hu_sphere : ∀ n, u n ∈ Metric.sphere (0 : E) 1 := fun n ↦ by
      rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm (hx_ne n)
    obtain ⟨d, hd_sphere, φ, hφ_mono, hd_lim⟩ :=
      (isCompact_sphere (0 : E) 1).tendsto_subseq hu_sphere
    have hd_ne : d ≠ 0 := fun hd0 ↦ by
      have hnorm := mem_sphere_zero_iff_norm.1 hd_sphere
      rw [hd0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    have hd_norm : Tendsto (fun n ↦ ‖x (φ n)‖) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M
      obtain ⟨N, hN⟩ := exists_nat_gt M
      refine ⟨N, fun n hn ↦ ?_⟩
      have h1 := hxn (φ n)
      rw [dist_zero_right] at h1
      have hφ_ge : (N : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hn.trans (hφ_mono.id_le n)
      linarith
    have hS_conv : Convex ℝ S := fun a ha b hb α β hα hβ hαβ ↦ by
      have hcomb := hc (x := (a, r)) (y := (b, r)) ha hb hα hβ hαβ
      simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
        smul_eq_mul] at hcomb ⊢
      rwa [show α * r + β * r = r by rw [← add_mul, hαβ, one_mul]] at hcomb
    have hinv0 : Tendsto (fun n ↦ ‖x (φ n)‖⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hd_norm
    have hray : ∀ t : ℝ, 0 < t → x₀ + t • d ∈ S := fun t ht_pos ↦ by
      have hev_lt : ∀ᶠ n in atTop, t < ‖x (φ n)‖ :=
        (tendsto_atTop.1 hd_norm (t + 1)).mono fun _ hn ↦ by linarith
      have hseq_mem : ∀ᶠ n in atTop,
          (1 - t * ‖x (φ n)‖⁻¹) • x₀ + (t * ‖x (φ n)‖⁻¹) • x (φ n) ∈ S :=
        hev_lt.mono fun n hn ↦ by
          have hnorm_pos : 0 < ‖x (φ n)‖ := lt_trans ht_pos hn
          exact hS_conv hx₀S (hxS (φ n))
            (by rw [sub_nonneg, mul_inv_le_iff₀ hnorm_pos, one_mul]; exact hn.le)
            (mul_nonneg ht_pos.le (inv_pos.2 hnorm_pos).le) (sub_add_cancel _ _)
      have hlim_pt :
          Tendsto (fun n ↦ (1 - t * ‖x (φ n)‖⁻¹) • x₀ + (t * ‖x (φ n)‖⁻¹) • x (φ n))
            atTop (𝓝 (x₀ + t • d)) := by
        have h1 : Tendsto (fun n ↦ (1 - t * ‖x (φ n)‖⁻¹) • x₀) atTop (𝓝 x₀) := by
          have hsc : Tendsto (fun n ↦ (1 : ℝ) - t * ‖x (φ n)‖⁻¹) atTop (𝓝 1) := by
            simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv0)
          simpa using hsc.smul_const x₀
        have h2 : Tendsto (fun n ↦ (t * ‖x (φ n)‖⁻¹) • x (φ n)) atTop (𝓝 (t • d)) := by
          have heq : (fun n ↦ (t * ‖x (φ n)‖⁻¹) • x (φ n)) = fun n ↦ t • u (φ n) := by
            ext n; simp only [u, mul_smul]
          rw [heq]
          exact tendsto_const_nhds.smul hd_lim
        exact h1.add h2
      exact hS_closed.mem_of_tendsto hlim_pt hseq_mem
    have hx₀_top : ψ x₀ ≠ ⊤ := fun htop ↦
      EReal.coe_ne_top r (top_le_iff.1 (htop ▸ hx₀S))
    have hq_lim := tendsto_recessionQuotient_atTop_recessionFun hψ hc hl hx₀_top d
    have hq_le : ∀ᶠ t : ℝ in atTop,
        ((t⁻¹ : ℝ) : EReal) * (ψ (x₀ + t • d) - ((ψ x₀).toReal : EReal)) ≤
          ((t⁻¹ * (r - (ψ x₀).toReal) : ℝ) : EReal) :=
      (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
        have h1 : ψ (x₀ + t • d) - ((ψ x₀).toReal : EReal) ≤
            ((r - (ψ x₀).toReal : ℝ) : EReal) := by
          rw [EReal.coe_sub]
          exact EReal.sub_le_sub (hray t ht) le_rfl
        rw [EReal.coe_mul]
        exact mul_le_mul_of_nonneg_left h1 (EReal.coe_nonneg.2 (inv_pos.2 ht).le)
    have hrhs_lim :
        Tendsto (fun t : ℝ ↦ ((t⁻¹ * (r - (ψ x₀).toReal) : ℝ) : EReal)) atTop (𝓝 0) := by
      rw [← EReal.coe_zero]
      exact EReal.tendsto_coe.2 <| by
        simpa using tendsto_inv_atTop_zero.mul_const (r - (ψ x₀).toReal)
    have hrec_le : recessionFun ψ d ≤ 0 := le_of_tendsto_of_tendsto hq_lim hrhs_lim hq_le
    exact not_le_of_gt (hrec d hd_ne) hrec_le
  exact Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd

/-- **Existence of global minimizer under positive recession** in a finite-dimensional real
normed space `E`: any proper, lower semicontinuous, convex-epigraph `ψ : E → EReal` with
`∀ d ≠ 0, 0 < recessionFun ψ d` attains a global minimum on `E`. -/
theorem exists_isMinOn_of_recessionFun_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ψ : E → EReal} (hψ : IsProper ψ)
    (hc : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2}) (hl : LowerSemicontinuous ψ)
    (hrec : ∀ d : E, d ≠ 0 → 0 < recessionFun ψ d) :
    ∃ xBar : E, IsMinOn ψ univ xBar := by
  obtain ⟨x₀, hx₀⟩ := hψ.exists_ne_top
  set r : ℝ := (ψ x₀).toReal
  set S : Set E := {x : E | ψ x ≤ (r : EReal)}
  have hS_comp : IsCompact S := isCompact_sublevel_of_recessionFun_pos hψ hc hl hrec r
  have hx₀S : x₀ ∈ S := by
    change ψ x₀ ≤ ((ψ x₀).toReal : EReal)
    exact (EReal.coe_toReal hx₀ (hψ.ne_bot x₀)).symm.le
  obtain ⟨xBar, hxBarS, hminS⟩ :=
    (hl.lowerSemicontinuousOn S).exists_isMinOn ⟨x₀, hx₀S⟩ hS_comp
  refine ⟨xBar, isMinOn_univ_iff.2 fun y ↦ ?_⟩
  by_cases hyS : y ∈ S
  · exact hminS hyS
  · change ¬ ψ y ≤ (r : EReal) at hyS
    exact hxBarS.trans (not_le.1 hyS).le

/-- Epigraph convexity of the parametric infimal projection `u ↦ ⨅ x, Φ (u, x)` on arbitrary real
vector spaces `U` and `X`, requiring neither finiteness nor topology. -/
theorem convex_epigraph_iInf {U X : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup X] [Module ℝ X] {Φ : U × X → EReal}
    (hc : Convex ℝ {q : (U × X) × ℝ | Φ q.1 ≤ q.2}) :
    Convex ℝ {p : U × ℝ | (⨅ x : X, Φ (p.1, x)) ≤ p.2} := by
  intro ⟨u₁, r₁⟩ hr₁ ⟨u₂, r₂⟩ hr₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hr₁ hr₂ ⊢
  rcases eq_or_lt_of_le ha with rfl | _
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hr₂
  rcases eq_or_lt_of_le hb with rfl | _
  · have ha1 : a = 1 := by linarith
    subst ha1; simpa using hr₁
  refine le_of_forall_gt_imp_ge_of_dense fun c hc_lt ↦ ?_
  induction c with
  | bot => exact absurd hc_lt not_lt_bot
  | top => exact le_top
  | coe r =>
    rw [EReal.coe_lt_coe_iff] at hc_lt
    set δ : ℝ := r - (a * r₁ + b * r₂)
    have hδ : 0 < δ := sub_pos.2 hc_lt
    obtain ⟨x₁, hx₁⟩ :=
      iInf_lt_iff.1 (hr₁.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right r₁ hδ)))
    obtain ⟨x₂, hx₂⟩ :=
      iInf_lt_iff.1 (hr₂.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right r₂ hδ)))
    have hcomb := hc (x := ((u₁, x₁), r₁ + δ)) (y := ((u₂, x₂), r₂ + δ)) hx₁.le hx₂.le ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hcomb
    have hval : a * (r₁ + δ) + b * (r₂ + δ) = r := by
      calc a * (r₁ + δ) + b * (r₂ + δ)
          = (a * r₁ + b * r₂) + (a + b) * δ := by ring
        _ = (a * r₁ + b * r₂) + 1 * (r - (a * r₁ + b * r₂)) := by rw [hab, one_mul]
        _ = r := by ring
    exact (iInf_le (fun x ↦ Φ (a • u₁ + b • u₂, x)) (a • x₁ + b • x₂)).trans
      (hcomb.trans_eq (by rw [hval]))

/-- **Parametric infimal projection theorem under positive vertical recession:** on
finite-dimensional real normed spaces `U` and `X`, if `Φ : U × X → EReal` is proper, lower
semicontinuous, has convex real epigraph, and satisfies `0 < recessionFun Φ (0, d)` for every
`d : X` with `d ≠ 0`, then:
1. every nonempty slice `x ↦ Φ (u, x)` attains its global minimum;
2. the marginal function `V u = ⨅ x, Φ (u, x)` is proper, has convex real epigraph, and is lower
   semicontinuous on `U`. -/
theorem exists_isMinOn_and_lowerSemicontinuous_iInf_of_recessionFun_pos {U X : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {Φ : U × X → EReal} (hΦ : IsProper Φ) (hc : Convex ℝ {q : (U × X) × ℝ | Φ q.1 ≤ q.2})
    (hl : LowerSemicontinuous Φ) (hrec : ∀ d : X, d ≠ 0 → 0 < recessionFun Φ (0, d)) :
    (∀ u : U, (∃ x₀ : X, Φ (u, x₀) ≠ ⊤) →
      ∃ xBar : X, IsMinOn (fun x ↦ Φ (u, x)) univ xBar) ∧
      IsProper (fun u ↦ ⨅ x : X, Φ (u, x)) ∧
      Convex ℝ {p : U × ℝ | (⨅ x : X, Φ (p.1, x)) ≤ p.2} ∧
      LowerSemicontinuous (fun u ↦ ⨅ x : X, Φ (u, x)) := by
  have hslice_attain : ∀ u : U, (∃ x₀ : X, Φ (u, x₀) ≠ ⊤) →
      ∃ xBar : X, IsMinOn (fun x ↦ Φ (u, x)) univ xBar := by
    intro u ⟨x₀, hx₀⟩
    let ψ : X → EReal := fun x ↦ Φ (u, x)
    have hψ_prop : IsProper ψ := isProper_iff.2 ⟨fun x ↦ hΦ.ne_bot (u, x), x₀, hx₀⟩
    have hψ_conv : Convex ℝ {p : X × ℝ | ψ p.1 ≤ p.2} := by
      intro p₁ hp₁ p₂ hp₂ a b ha hb hab
      have hcomb := hc (x := ((u, p₁.1), p₁.2)) (y := ((u, p₂.1), p₂.2)) hp₁ hp₂ ha hb hab
      change Φ (a • u + b • u, a • p₁.1 + b • p₂.1) ≤ ((a * p₁.2 + b * p₂.2 : ℝ) : EReal) at hcomb
      rw [← add_smul, hab, one_smul] at hcomb
      exact hcomb
    have hψ_lsc : LowerSemicontinuous ψ := hl.comp (continuous_const.prodMk continuous_id)
    have hψ_rec : ∀ d : X, d ≠ 0 → 0 < recessionFun ψ d := fun d hd ↦ by
      have heq : recessionFun ψ d = recessionFun Φ (0, d) := by
        rw [recessionFun_eq_sSup_Ioi hψ_prop hψ_conv hψ_lsc hx₀ d,
          recessionFun_eq_sSup_Ioi hΦ hc hl (x₀ := (u, x₀)) hx₀ (0, d)]
        simp [ψ, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
      rw [heq]; exact hrec d hd
    exact exists_isMinOn_of_recessionFun_pos hψ_prop hψ_conv hψ_lsc hψ_rec
  have hV_ne_bot : ∀ u : U, (⨅ x : X, Φ (u, x)) ≠ ⊥ := fun u ↦ by
    by_cases hdom : ∃ x₀ : X, Φ (u, x₀) ≠ ⊤
    · obtain ⟨xBar, hxBar⟩ := hslice_attain u hdom
      have heq : (⨅ x : X, Φ (u, x)) = Φ (u, xBar) :=
        le_antisymm (iInf_le _ xBar) (le_iInf fun x ↦ isMinOn_univ_iff.1 hxBar x)
      rw [heq]; exact hΦ.ne_bot (u, xBar)
    · push Not at hdom
      have htop : (fun x : X ↦ Φ (u, x)) = fun _ ↦ ⊤ := funext hdom
      simp [htop]
  have hV_prop : IsProper (fun u ↦ ⨅ x : X, Φ (u, x)) := by
    obtain ⟨⟨u₀, x₀⟩, hux₀⟩ := hΦ.exists_ne_top
    exact isProper_iff.2
      ⟨hV_ne_bot, u₀, ne_top_of_le_ne_top hux₀ (iInf_le (fun x ↦ Φ (u₀, x)) x₀)⟩
  have hV_conv : Convex ℝ {p : U × ℝ | (⨅ x : X, Φ (p.1, x)) ≤ p.2} := convex_epigraph_iInf hc
  let A : (U × X) × ℝ →ₗ[ℝ] U × ℝ :=
    { toFun := fun q ↦ (q.1.1, q.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hA_img : {p : U × ℝ | (⨅ x : X, Φ (p.1, x)) ≤ p.2} =
      A '' {q : (U × X) × ℝ | Φ q.1 ≤ q.2} := by
    ext ⟨u, r⟩
    simp only [mem_ofPred_eq, mem_image, Prod.exists, A, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · intro hle
      have hdom : ∃ x₀ : X, Φ (u, x₀) ≠ ⊤ := by
        by_contra hnot; push Not at hnot
        have htop : (fun x : X ↦ Φ (u, x)) = fun _ ↦ ⊤ := funext hnot
        rw [htop, iInf_const, top_le_iff] at hle
        exact EReal.coe_ne_top r hle
      obtain ⟨xBar, hxBar⟩ := hslice_attain u hdom
      have heq : (⨅ x : X, Φ (u, x)) = Φ (u, xBar) :=
        le_antisymm (iInf_le _ xBar) (le_iInf fun x ↦ isMinOn_univ_iff.1 hxBar x)
      refine ⟨u, xBar, r, ?_, rfl⟩
      simpa [← heq] using hle
    · rintro ⟨u', x, r', hx, hEq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      exact (iInf_le (fun x' ↦ Φ (u', x')) x).trans hx
  have hA_rec : ∀ η ∈ Set.recessionCone ℝ {q : (U × X) × ℝ | Φ q.1 ≤ q.2},
      A η = 0 → η = 0 := by
    rintro ⟨⟨u, d⟩, s⟩ hη hA
    obtain ⟨hu, hs⟩ := Prod.mk.inj hA
    change u = 0 at hu; change s = 0 at hs
    subst hu; subst hs
    have hd_rec : recessionFun Φ (0, d) ≤ 0 := (mem_recessionCone_epigraph_iff hΦ).1 hη
    by_cases hd0 : d = 0
    · simp [hd0]
    · exact absurd hd_rec (not_le_of_gt (hrec d hd0))
  have hEpi_closed : IsClosed {p : U × ℝ | (⨅ x : X, Φ (p.1, x)) ≤ p.2} := by
    rw [hA_img]
    exact Convex.isClosed_linear_image_of_recessionCone_ker hc (isClosed_realEpigraph hl) A
      fun _ ↦ hA_rec
  have hV_lsc : LowerSemicontinuous (fun u ↦ ⨅ x : X, Φ (u, x)) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro a
    induction a with
    | bot =>
      have hemp : {u : U | (⨅ x : X, Φ (u, x)) ≤ ⊥} = ∅ := by
        ext u; simp [hV_ne_bot u]
      change IsClosed {u : U | (⨅ x : X, Φ (u, x)) ≤ ⊥}
      rw [hemp]; exact isClosed_empty
    | top =>
      have huniv : {u : U | (⨅ x : X, Φ (u, x)) ≤ ⊤} = univ := by ext u; simp
      change IsClosed {u : U | (⨅ x : X, Φ (u, x)) ≤ ⊤}
      rw [huniv]; exact isClosed_univ
    | coe r =>
      have hpre : {u : U | (⨅ x : X, Φ (u, x)) ≤ (r : EReal)} =
          (fun u : U ↦ (u, r)) ⁻¹' {p : U × ℝ | (⨅ x : X, Φ (p.1, x)) ≤ p.2} := rfl
      change IsClosed {u : U | (⨅ x : X, Φ (u, x)) ≤ (r : EReal)}
      rw [hpre]
      exact hEpi_closed.preimage (continuous_id.prodMk continuous_const)
  exact ⟨hslice_attain, hV_prop, hV_conv, hV_lsc⟩

end PositiveRecessionAndInfimalProjection

/-! ### Boundary and sharpness witnesses -/

section Witnesses

/-- Boundary closed-graph witness for `subdifferential`: for `φ x = (|x| : EReal)` on `ℝ`,
`x n = ((n : ℝ) + 1)⁻¹ → 0` and constant subgradient `y n = 1 ∈ subdifferential (innerₗ ℝ) φ (x n)`
passes in the limit to `1 ∈ subdifferential (innerₗ ℝ) φ 0`. -/
theorem exists_subdifferential_boundary_limit_abs :
    ∃ (φ : ℝ → EReal) (x y : ℕ → ℝ),
      IsProper φ ∧ LowerSemicontinuous φ ∧ Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 1) ∧
        (∀ n, y n ∈ subdifferential (innerₗ ℝ) φ (x n)) ∧
        (1 : ℝ) ∈ subdifferential (innerₗ ℝ) φ 0 := by
  let φ : ℝ → EReal := fun z : ℝ ↦ ((|z| : ℝ) : EReal)
  have hφ : IsProper φ := by
    change IsProper (fun z : ℝ ↦ ((|z| : ℝ) : EReal))
    exact isProper_coe (fun z : ℝ ↦ |z|)
  have hlsc : LowerSemicontinuous φ := by
    change LowerSemicontinuous (Real.toEReal ∘ abs)
    exact (continuous_coe_real_ereal.comp continuous_abs).lowerSemicontinuous
  let x : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let y : ℕ → ℝ := fun _ ↦ 1
  have hx : Tendsto x atTop (𝓝 0) := by
    simp only [x, ← one_div]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hy : Tendsto y atTop (𝓝 1) := tendsto_const_nhds
  have hmem : ∀ n, y n ∈ subdifferential (innerₗ ℝ) φ (x n) := fun n ↦ by
    rw [mem_subdifferential_coe_iff]
    intro x'
    have hx_pos : 0 < x n := by positivity
    rw [abs_of_pos hx_pos, innerₗ_apply_apply]
    simp only [y, RCLike.inner_apply, conj_trivial, one_mul, add_sub_cancel]
    exact le_abs_self x'
  exact ⟨φ, x, y, hφ, hlsc, hx, hy, hmem,
    mem_subdifferential_innerₗ_of_tendsto hφ hlsc hx hy (Eventually.of_forall hmem)⟩

/-- Negative sharpness witness without positive recession on `ℝ`: `ψ x = (Real.exp (-x) : EReal)`
is proper, convex, and lower semicontinuous, yet its `1`-sublevel is non-compact and `ψ` has no
global minimizer. -/
theorem exists_noncompact_sublevel_without_pos_recession :
    ∃ ψ : ℝ → EReal,
      IsProper ψ ∧ Convex ℝ {p : ℝ × ℝ | ψ p.1 ≤ p.2} ∧ LowerSemicontinuous ψ ∧
        ¬ IsCompact {x : ℝ | ψ x ≤ (1 : EReal)} ∧ ∀ x : ℝ, ¬ IsMinOn ψ univ x := by
  let ψ : ℝ → EReal := fun x ↦ (Real.exp (-x) : EReal)
  have hψ : IsProper ψ := isProper_coe (fun x : ℝ ↦ Real.exp (-x))
  have hc : Convex ℝ {p : ℝ × ℝ | ψ p.1 ≤ p.2} := by
    have hconv : ConvexOn ℝ univ (fun x : ℝ ↦ Real.exp (-x)) :=
      convexOn_exp.comp_affineMap (-AffineMap.id ℝ ℝ)
    have heq : {p : ℝ × ℝ | ψ p.1 ≤ p.2} =
        {p : ℝ × ℝ | p.1 ∈ univ ∧ Real.exp (-p.1) ≤ p.2} := by
      ext p; simp [ψ, EReal.coe_le_coe_iff]
    rw [heq]; exact convexOn_iff_convex_epigraph.1 hconv
  have hl : LowerSemicontinuous ψ :=
    (continuous_coe_real_ereal.comp (Real.continuous_exp.comp continuous_neg)).lowerSemicontinuous
  have hnoncomp : ¬ IsCompact {x : ℝ | ψ x ≤ (1 : EReal)} := fun hcomp ↦ by
    obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall 0
    have hmem : max R 0 + 1 ∈ {x : ℝ | ψ x ≤ (1 : EReal)} := by
      change (Real.exp (-(max R 0 + 1)) : EReal) ≤ ((1 : ℝ) : EReal)
      rw [EReal.coe_le_coe_iff, Real.exp_le_one_iff]
      linarith [le_max_right R 0]
    have hball := Metric.mem_closedBall.1 (hR hmem)
    have hnonneg : 0 ≤ max R 0 + 1 := by linarith [le_max_right R 0]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hball
    linarith [le_max_left R 0]
  have hnmin : ∀ x : ℝ, ¬ IsMinOn ψ univ x := fun x hx ↦ by
    have hle : ψ x ≤ ψ (x + 1) := isMinOn_univ_iff.1 hx (x + 1)
    change (Real.exp (-x) : EReal) ≤ (Real.exp (-(x + 1)) : EReal) at hle
    rw [EReal.coe_le_coe_iff, Real.exp_le_exp] at hle
    linarith
  exact ⟨ψ, hψ, hc, hl, hnoncomp, hnmin⟩

/-- Negative sharpness witness for parametric infimal projections without vertical positive
recession: for the closed convex hyperbolic region
`C = {(u, x) : ℝ × ℝ | 0 ≤ u ∧ 0 ≤ x ∧ 1 ≤ u * x}`,
`Φ = erealIndicator C` is proper, lower semicontinuous, and convex-epigraph, yet `u ↦ ⨅ x, Φ (u, x)`
fails to be lower semicontinuous at `u = 0`. -/
theorem exists_not_lowerSemicontinuous_iInf_without_pos_recession :
    ∃ Φ : ℝ × ℝ → EReal,
      IsProper Φ ∧ Convex ℝ {q : (ℝ × ℝ) × ℝ | Φ q.1 ≤ q.2} ∧ LowerSemicontinuous Φ ∧
        ¬ LowerSemicontinuous (fun u : ℝ ↦ ⨅ x : ℝ, Φ (u, x)) := by
  let C : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ 1 ≤ q.1 * q.2}
  let Φ : ℝ × ℝ → EReal := erealIndicator C
  have hCne : C.Nonempty := ⟨(1, 1), by norm_num [C]⟩
  have hCcl : IsClosed C :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_const (continuous_fst.mul continuous_snd)))
  have hCcv : Convex ℝ C := fun ⟨u₁, x₁⟩ h₁ ⟨u₂, x₂⟩ h₂ a b ha hb hab ↦ by
    simp only [C, mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at h₁ h₂ ⊢
    have hu₁ : 0 < u₁ := lt_of_le_of_ne h₁.1 fun h ↦ by
      rw [← h, zero_mul] at h₁; linarith
    have hu₂ : 0 < u₂ := lt_of_le_of_ne h₂.1 fun h ↦ by
      rw [← h, zero_mul] at h₂; linarith
    have hmul_pos : 0 < u₁ * u₂ := mul_pos hu₁ hu₂
    have hcross_pos : 0 ≤ u₁ * u₂ * (u₁ * x₂ + u₂ * x₁ - 2) := by
      have hid : u₁ * u₂ * (u₁ * x₂ + u₂ * x₁ - 2) =
          u₁ ^ 2 * (u₂ * x₂ - 1) + u₂ ^ 2 * (u₁ * x₁ - 1) + (u₁ - u₂) ^ 2 := by ring
      rw [hid]
      nlinarith [sq_nonneg u₁, sq_nonneg u₂, sq_nonneg (u₁ - u₂), h₁.2.2, h₂.2.2]
    have hcross : 2 ≤ u₁ * x₂ + u₂ * x₁ := by
      nlinarith [nonneg_of_mul_nonneg_right hcross_pos hmul_pos]
    refine ⟨by nlinarith, by nlinarith, ?_⟩
    have hexp : (a * u₁ + b * u₂) * (a * x₁ + b * x₂) =
        a ^ 2 * (u₁ * x₁) + b ^ 2 * (u₂ * x₂) + a * b * (u₁ * x₂ + u₂ * x₁) := by ring
    rw [hexp]
    have hsq1 : a ^ 2 + b ^ 2 + 2 * a * b = 1 := by
      calc a ^ 2 + b ^ 2 + 2 * a * b = (a + b) ^ 2 := by ring
        _ = 1 ^ 2 := by rw [hab]
        _ = 1 := one_pow 2
    nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg ha hb, h₁.2.2, h₂.2.2]
  have hnot_lsc : ¬ LowerSemicontinuous (fun u : ℝ ↦ ⨅ x : ℝ, Φ (u, x)) := fun hlsc ↦ by
    have h0_top : (⨅ x : ℝ, Φ (0, x)) = ⊤ := by
      have htop : (fun x : ℝ ↦ Φ (0, x)) = fun _ ↦ ⊤ := funext fun x ↦ by
        apply erealIndicator_of_notMem
        intro hmem; simp only [C, mem_ofPred_eq, zero_mul] at hmem; linarith
      simp [htop]
    have hopen : IsOpen {u : ℝ | (1 : EReal) < ⨅ x : ℝ, Φ (u, x)} :=
      hlsc.isOpen_preimage (1 : EReal)
    have h0_mem : (0 : ℝ) ∈ {u : ℝ | (1 : EReal) < ⨅ x : ℝ, Φ (u, x)} := by
      change (1 : EReal) < ⨅ x : ℝ, Φ (0, x)
      rw [h0_top]; exact EReal.coe_lt_top 1
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa only [one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)))
    have hnhds : ∀ᶠ n : ℕ in atTop,
        (((n : ℝ) + 1)⁻¹) ∈ {u : ℝ | (1 : EReal) < ⨅ x : ℝ, Φ (u, x)} :=
      h0.eventually (hopen.mem_nhds h0_mem)
    obtain ⟨n, hn⟩ := hnhds.exists
    set u : ℝ := ((n : ℝ) + 1)⁻¹
    have hu_pos : 0 < u := by positivity
    have hu_mem : (u, u⁻¹) ∈ C := by
      refine ⟨hu_pos.le, (inv_pos.2 hu_pos).le, ?_⟩
      rw [mul_inv_cancel₀ hu_pos.ne']
    have hle0 : (⨅ x : ℝ, Φ (u, x)) ≤ 0 :=
      (iInf_le (fun x : ℝ ↦ Φ (u, x)) u⁻¹).trans_eq (erealIndicator_of_mem hu_mem)
    have hcontra := hn.trans_le hle0
    change ((1 : ℝ) : EReal) < ((0 : ℝ) : EReal) at hcontra
    rw [EReal.coe_lt_coe_iff] at hcontra
    linarith
  exact ⟨Φ, isProper_erealIndicator_iff.2 hCne, convex_epigraph_erealIndicator_iff.2 hCcv,
    lowerSemicontinuous_erealIndicator_iff.2 hCcl, hnot_lsc⟩

end Witnesses

end VariationalAnalysis

end
