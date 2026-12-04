/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralSteklovRegularity.ConvexExhaustion
public import PaperLib.Analysis.PolyhedralSteklovRegularity.HalfSpaceShift
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
import PaperLib.Analysis.PolyhedralSteklovRegularity.ChartTraceLimit
import PaperLib.Analysis.PolyhedralSteklovRegularity.ChartReflection
import PaperLib.Analysis.PolyhedralSteklovRegularity.TraceCompactness
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Trace and collar `L²` convergence along smooth convex exhaustions

Given a bounded convex open domain `Ω` with `B(0, r) ⊆ Ω ⊆ B(0, R)` and an inner smooth convex
exhaustion `ex : SmoothConvexExhaustion Ω r R`, suppose a sequence `u k ∈ W^{1,2}(ex.domain k)` is
uniformly bounded in `H¹` and converges in `L²(K)` to `U ∈ W^{1,2}(Ω)` on every compact subset
`K ⊆ Ω`.

We prove three global convergence theorems across the moving smooth boundaries `∂(ex.domain k)`:
1. **Linear boundary trace convergence**
   (`SmoothConvexExhaustion.tendsto_integral_frontierTrace_mul`):
   `\int_{\partial \Omega_k} \mathrm{Tr}_k(u_k) \Phi \, d\sigma_k \to
   \int_{\partial \Omega} \mathrm{Tr}(U) \Phi \, d\sigma` for every continuous `\Phi`.
2. **Quadratic boundary trace convergence**
   (`SmoothConvexExhaustion.tendsto_integral_frontierTrace_sq`):
   `\int_{\partial \Omega_k} (\mathrm{Tr}_k(u_k))^2 \, d\sigma_k \to
   \int_{\partial \Omega} (\mathrm{Tr}(U))^2 \, d\sigma`.
3. **Global collar `L²` convergence**
   (`SmoothConvexExhaustion.tendsto_norm_value_sub_restrictL`):
   `\|u_k - U|_{\Omega_k}\|_{L^2(\Omega_k)} \to 0`.
-/

public section

noncomputable section

open MeasureTheory Module Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal ContDiff Distributions InnerProductSpace Manifold Gradient

namespace TauCeti

/-! ### Simultaneous boundary partition of unity and global convergence theorems -/

section GlobalTraceLimits

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Finite simultaneous-chart boundary partition of unity with smooth envelopes. -/
private theorem exists_simultaneousChart_cover_and_envelopes
    {Ω : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} (ex : SmoothConvexExhaustion Ω r R)
    (hΩ_conv : Convex ℝ (Ω : Set (WithLp 2 (ℝ × E))))
    (hball : Metric.ball (0 : WithLp 2 (ℝ × E)) r ⊆ (Ω : Set (WithLp 2 (ℝ × E))))
    (hsub : (Ω : Set (WithLp 2 (ℝ × E))) ⊆ Metric.ball (0 : WithLp 2 (ℝ × E)) R) :
    ∃ (ι : Type) (_ : Fintype ι) (pts : ι → WithLp 2 (ℝ × E))
      (C : ∀ i : ι, SimultaneousChart Ω ex (pts i))
      (ρ₀ : WithLp 2 (ℝ × E) → ℝ)
      (χ η : ι → WithLp 2 (ℝ × E) → ℝ) (M : ι → ℝ),
      (ContDiff ℝ ∞ ρ₀ ∧ range ρ₀ ⊆ Icc 0 1 ∧ HasCompactSupport ρ₀ ∧
        tsupport ρ₀ ⊆ (Ω : Set (WithLp 2 (ℝ × E)))) ∧
      (∀ i : ι, ContDiff ℝ ∞ (χ i) ∧ range (χ i) ⊆ Icc 0 1 ∧ HasCompactSupport (χ i) ∧
        tsupport (χ i) ⊆ (C i).iso ⁻¹' normalCylinder ((C i).height / 2) (C i).radius) ∧
      (∀ i : ι, ContDiff ℝ ∞ (η i) ∧ range (η i) ⊆ Icc 0 1 ∧ HasCompactSupport (η i) ∧
        tsupport (χ i) ⊆ interior (η i ⁻¹' {1}) ∧
        tsupport (η i) ⊆ (C i).iso ⁻¹' normalCylinder ((C i).height / 2) (C i).radius ∧
        0 ≤ M i ∧ (∀ x, |η i x| ≤ M i) ∧ (∀ x, ‖∇ (η i) x‖ ≤ M i)) ∧
      (∀ x ∈ closure (Ω : Set (WithLp 2 (ℝ × E))), ρ₀ x + ∑ i : ι, χ i x = 1) := by
  let X := WithLp 2 (ℝ × E)
  have hΩ_bd : Bornology.IsBounded (Ω : Set X) :=
    Metric.isBounded_ball.subset hsub
  have hr : 0 < r := by linarith [(ex.isSmoothConvex 0).hr]
  have hR : r ≤ R := by
    by_contra hlt
    push Not at hlt
    let t : ℝ := max (r / 2) ((r + R) / 2)
    have ht_pos : 0 < t := lt_of_lt_of_le (half_pos hr) (le_max_left _ _)
    have ht_lt_r : t < r := max_lt (half_lt_self hr) (by linarith)
    have ht_gt_R : R < t := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    let v : X := WithLp.toLp 2 (t, (0 : E))
    have hv_sq : ‖v‖ ^ 2 = t ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [v, sq_abs]
    have hv_norm : ‖v‖ = t := by nlinarith [norm_nonneg v]
    have hv_ball : v ∈ Metric.ball (0 : X) r := by
      simpa [Metric.mem_ball, dist_zero_right, hv_norm] using ht_lt_r
    have hv_R : ‖v‖ < R := by
      simpa [Metric.mem_ball, dist_zero_right] using hsub (hball hv_ball)
    linarith
  have hfr_cpt : IsCompact (frontier (Ω : Set X)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hΩ_bd.closure.subset frontier_subset_closure)
  let C0 : ∀ x : frontier (Ω : Set X), SimultaneousChart Ω ex x.1 := fun x ↦
    Classical.choice (ex.exists_simultaneousChart hΩ_conv hr hR hball hsub x.2)
  let W0 : frontier (Ω : Set X) → Set X :=
    fun x ↦ (C0 x).iso ⁻¹' normalCylinder ((C0 x).height / 2) (C0 x).radius
  have hW0_open : ∀ x, IsOpen (W0 x) := fun x ↦
    (isOpen_normalCylinder _ _).preimage (C0 x).iso.continuous
  have hW0_cov : frontier (Ω : Set X) ⊆ ⋃ x : frontier (Ω : Set X), W0 x := fun x hx ↦ by
    refine mem_iUnion.2 ⟨⟨x, hx⟩, ?_⟩
    change (C0 ⟨x, hx⟩).iso x ∈ normalCylinder ((C0 ⟨x, hx⟩).height / 2) (C0 ⟨x, hx⟩).radius
    rw [(C0 ⟨x, hx⟩).isoCenter, mem_normalCylinder, WithLp.zero_fst]
    exact ⟨by linarith [(C0 ⟨x, hx⟩).heightPos], by linarith [(C0 ⟨x, hx⟩).heightPos],
      by simp [(C0 ⟨x, hx⟩).radiusPos]⟩
  obtain ⟨t, ht⟩ := hfr_cpt.elim_finite_subcover W0 hW0_open hW0_cov
  let U : Option t → Set X := fun i ↦ i.elim (Ω : Set X) (fun j ↦ W0 j.1)
  have hU_open : ∀ i, IsOpen (U i) := by
    rintro (_ | j)
    · exact Ω.isOpen
    · exact hW0_open j.1
  have hU_bd : ∀ i, Bornology.IsBounded (U i) := by
    rintro (_ | j)
    · exact hΩ_bd
    · exact (C0 j.1).iso.antilipschitzWith.isBounded_preimage (isBounded_normalCylinder _ _)
  have hU_cov : closure (Ω : Set X) ⊆ ⋃ i, U i := fun x hx ↦ by
    by_cases hxΩ : x ∈ (Ω : Set X)
    · exact mem_iUnion.2 ⟨none, hxΩ⟩
    · have hxfr : x ∈ frontier (Ω : Set X) := ⟨hx, by rwa [Ω.isOpen.interior_eq]⟩
      obtain ⟨j, hjt, hxj⟩ := mem_iUnion₂.1 (ht hxfr)
      exact mem_iUnion.2 ⟨some ⟨j, hjt⟩, hxj⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, X) isClosed_closure U hU_open
    hU_cov
  have hρ_cd : ∀ i, ContDiff ℝ ∞ (ρ i) := fun i ↦ (ρ i).contMDiff.contDiff
  have hρ_rng : ∀ i, range (ρ i) ⊆ Icc 0 1 := by
    rintro i _ ⟨x, rfl⟩; exact ⟨ρ.nonneg i x, ρ.le_one i x⟩
  have hρ_cpt : ∀ i, HasCompactSupport (ρ i) := fun i ↦
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _) ((hU_bd i).subset (hρ i))
  have henv : ∀ j : t, ∃ (η : X → ℝ) (M : ℝ),
      ContDiff ℝ ∞ η ∧ range η ⊆ Icc 0 1 ∧ HasCompactSupport η ∧
      tsupport (ρ (some j)) ⊆ interior (η ⁻¹' {1}) ∧
      tsupport η ⊆ W0 j.1 ∧ 0 ≤ M ∧ (∀ x, |η x| ≤ M) ∧ (∀ x, ‖∇ η x‖ ≤ M) := fun j ↦ by
    obtain ⟨η, M, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      (hρ_cpt (some j)).exists_contDiff_cutoff_with_bounds (hW0_open j.1) (hρ (some j))
    exact ⟨η, M, h1, h2, h4, h3, h5, h6, h7, h8⟩
  choose η M hη_props using henv
  refine ⟨Fin t.card, inferInstance, fun k ↦ (t.equivFin.symm k).1.1,
    fun k ↦ C0 (t.equivFin.symm k).1, ρ none, fun k ↦ ρ (some (t.equivFin.symm k)),
    fun k ↦ η (t.equivFin.symm k), fun k ↦ M (t.equivFin.symm k),
    ⟨hρ_cd none, hρ_rng none, hρ_cpt none, hρ none⟩,
    fun k ↦ ⟨hρ_cd _, hρ_rng _, hρ_cpt _, hρ (some (t.equivFin.symm k))⟩,
    fun k ↦ hη_props (t.equivFin.symm k), fun x hx ↦ ?_⟩
  have hsum := ρ.sum_eq_one hx
  rw [finsum_eq_sum_of_fintype, Fintype.sum_option] at hsum
  rw [← hsum]
  congr 1
  exact Equiv.sum_comp t.equivFin.symm (fun j : t ↦ ρ (some j) x)

/-- On any chart cylinder of `SimultaneousChart`, the preimage of the cylinder under the graph
embedding is the entire tangential ball `Metric.ball 0 C.radius`. -/
private theorem preimage_normalCylinder_eq_ball_chart
    {Ω : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} {ex : SmoothConvexExhaustion Ω r R}
    {x₀ : WithLp 2 (ℝ × E)} (C : SimultaneousChart Ω ex x₀) :
    normalGraphEmbedding C.graph ⁻¹' normalCylinder C.height C.radius =
      Metric.ball (0 : E) C.radius := by
  ext y
  rw [mem_preimage, mem_normalCylinder, normalGraphEmbedding_fst, normalGraphEmbedding_snd,
    Metric.mem_ball, dist_zero_right]
  constructor
  · exact fun h ↦ h.2.2
  · intro hy
    have hlt := abs_lt.1 (C.absGraphLt y (by simpa [Metric.mem_ball, dist_zero_right] using hy))
    exact ⟨by linarith [C.heightPos], by linarith [C.heightPos], hy⟩

/-- Same ball identification for the `k`-th shifted approximating chart (`k ≥ startIdx`). -/
private theorem preimage_normalCylinder_eq_ball_shifted
    {Ω : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} {ex : SmoothConvexExhaustion Ω r R}
    {x₀ : WithLp 2 (ℝ × E)} (C : SimultaneousChart Ω ex x₀) {k : ℕ} (hk : C.startIdx ≤ k) :
    normalGraphEmbedding (C.shiftedGraph k) ⁻¹' normalCylinder (3 * C.height / 4) C.radius =
      Metric.ball (0 : E) C.radius := by
  ext y
  rw [mem_preimage, mem_normalCylinder, normalGraphEmbedding_fst, normalGraphEmbedding_snd,
    Metric.mem_ball, dist_zero_right]
  constructor
  · exact fun h ↦ h.2.2
  · intro hy
    have hyb : y ∈ Metric.ball (0 : E) C.radius := by
      simpa [Metric.mem_ball, dist_zero_right] using hy
    have h1 := C.absApproxGraphLt k hk y hyb
    have h0 := C.absApproxGraphLt k hk 0 (Metric.mem_ball_self C.radiusPos)
    rw [C.shiftedGraphEq k y]
    have htri : |C.approxGraph k y - C.approxGraph k 0| ≤
        |C.approxGraph k y| + |C.approxGraph k 0| := abs_sub _ _
    have habs : |C.approxGraph k y - C.approxGraph k 0| < 3 * C.height / 4 := by
      linarith [C.heightPos]
    exact ⟨(abs_lt.1 habs).1, (abs_lt.1 habs).2, hy⟩

/-- Rewrite the boundary integral `∫_{∂Ω} χ * Φ * Tr(u) dσ` as an integral over `Metric.ball 0 b`
in chart coordinates using an envelope `η` equal to `1` on `tsupport χ`. -/
private theorem integral_frontier_chart_linear_eq
    {Ω : Opens (WithLp 2 (ℝ × E))} {L L' : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hc : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L' e φ a b)
    (hpre : normalGraphEmbedding φ ⁻¹' normalCylinder a b = Metric.ball (0 : E) b)
    {χ η Φ : WithLp 2 (ℝ × E) → ℝ} (hχ_cont : Continuous χ) (hΦ_cont : Continuous Φ)
    (hη : ContDiff ℝ ∞ η) {M : ℝ} (hM : 0 ≤ M) (hηM : ∀ x, |η x| ≤ M) (hgM : ∀ x, ‖∇ η x‖ ≤ M)
    (hη_supp : tsupport η ⊆ e ⁻¹' normalCylinder a b)
    (hχη : tsupport χ ⊆ interior (η ⁻¹' {1}))
    (u : W1p volume Ω 2) :
    ∫ x in frontier (Ω : Set (WithLp 2 (ℝ × E))),
        χ x * Φ x * W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u x ∂μHE[finrank ℝ E] =
      ∫ y in Metric.ball (0 : E) b,
        chartBoundaryJacobian e φ y *
          χ (e.symm (normalGraphEmbedding φ y)) * Φ (e.symm (normalGraphEmbedding φ y)) *
          W1p.lipschitzChartTrace ENNReal.ofNat_ne_top hc η hη hM
            (fun x _ ↦ hηM x) (fun x _ ↦ hgM x) hη_supp u y := by
  let X := WithLp 2 (ℝ × E)
  let σm := (μHE[finrank ℝ E] : Measure X).restrict (frontier (Ω : Set X))
  let S := frontier (Ω : Set X) ∩ e ⁻¹' normalCylinder a b
  let T := W1p.lipschitzChartTrace ENNReal.ofNat_ne_top hc η hη hM
    (fun x _ ↦ hηM x) (fun x _ ↦ hgM x) hη_supp u
  let Tmk : E → ℝ := (Lp.aestronglyMeasurable T).mk T
  have hTmk_meas : Measurable Tmk := (Lp.aestronglyMeasurable T).measurable_mk
  have hTmk_ae : (T : E → ℝ) =ᵐ[volume] Tmk := (Lp.aestronglyMeasurable T).ae_eq_mk
  have hχη_eq : ∀ x : X, χ x * η x = χ x := fun x ↦ by
    by_cases hx : x ∈ tsupport χ
    · have h1 : η x = 1 := interior_subset (hχη hx)
      rw [h1, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hχ_supp : tsupport χ ⊆ e ⁻¹' normalCylinder a b :=
    fun x hx ↦ hη_supp (subset_tsupport η (by
      have h1 : η x = 1 := interior_subset (hχη hx)
      simp [Function.mem_support, h1]))
  have hprod_ae : (fun x ↦ χ x * Φ x * W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u x)
      =ᵐ[σm] S.indicator (fun x ↦ χ x * Φ x * Tmk (e x).snd) := by
    have h1 := W1p.frontierTrace_contDiffSMul_ae (p := 2) ENNReal.ofNat_ne_top hΩ hb hη hM
      (fun x _ ↦ hηM x) (fun x _ ↦ hgM x) u
    have h2 : W1p.lipschitzChartFrontierTrace ENNReal.ofNat_ne_top hc η hη hM
          (fun x _ ↦ hηM x) (fun x _ ↦ hgM x) hη_supp u =
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
          (W1p.contDiffSMul η hη hM (fun x _ ↦ hηM x) (fun x _ ↦ hgM x) u) := by
      have := congrArg (fun L ↦ L u)
        (W1p.lipschitzChartFrontierTrace_eq_frontierTrace_comp (p := 2) ENNReal.ofNat_ne_top hΩ hb
          hc hη hM (fun x _ ↦ hηM x) (fun x _ ↦ hgM x) hη_supp)
      simpa only [ContinuousLinearMap.comp_apply, W1p.contDiffSMulL_apply] using this
    have h3 := W1p.lipschitzChartFrontierTrace_ae_eq ENNReal.ofNat_ne_top hc hη hM
      (fun x _ ↦ hηM x) (fun x _ ↦ hgM x) hη_supp u
    have hT_patch : (fun x ↦ T (e x).snd) =ᵐ[(μHE[finrank ℝ E] : Measure X).restrict S]
        fun x ↦ Tmk (e x).snd := by
      have hmap := hc.map_snd_euclideanHausdorffMeasure_frontier_inter_le
      exact ae_of_ae_map e.measurable_snd_apply.aemeasurable
        (hTmk_ae.filter_mono (Measure.absolutelyContinuous_of_le_smul hmap).ae_le)
    have hT_σm : S.indicator (fun x ↦ T (e x).snd) =ᵐ[σm] S.indicator (fun x ↦ Tmk (e x).snd) := by
      have hS_meas : MeasurableSet S :=
        isClosed_frontier.measurableSet.inter
          ((isOpen_normalCylinder a b).preimage e.continuous).measurableSet
      rw [EventuallyEq, ae_restrict_iff' isClosed_frontier.measurableSet]
      have h' := (ae_restrict_iff' hS_meas).1 hT_patch
      filter_upwards [h'] with x hx _
      by_cases hxS : x ∈ S
      · rw [indicator_of_mem hxS, indicator_of_mem hxS]; exact hx hxS
      · rw [indicator_of_notMem hxS, indicator_of_notMem hxS]
    filter_upwards [h1, h3, hT_σm] with x h1x h3x hTx
    have hη_tr : η x * W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u x =
        S.indicator (fun y ↦ Tmk (e y).snd) x := by
      have h2x : (W1p.lipschitzChartFrontierTrace ENNReal.ofNat_ne_top hc η hη hM
          (fun x _ ↦ hηM x) (fun x _ ↦ hgM x) hη_supp u : X → ℝ) x =
          (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
            (W1p.contDiffSMul η hη hM (fun x _ ↦ hηM x) (fun x _ ↦ hgM x) u) : X → ℝ) x := by
        rw [h2]
      exact h1x.symm.trans (h2x.symm.trans (h3x.trans hTx))
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS]
      have h1' : η x * W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u x =
          Tmk (e x).snd := by
        simpa [indicator_of_mem hxS] using hη_tr
      calc χ x * Φ x * W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u x
          = (χ x * η x) * Φ x * W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u x := by
            rw [hχη_eq]
        _ = χ x * Φ x * (η x * W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u x) := by
            ring
        _ = χ x * Φ x * Tmk (e x).snd := by rw [h1']
    · rw [indicator_of_notMem hxS]
      have h1' : η x * W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u x = 0 := by
        simpa [indicator_of_notMem hxS] using hη_tr
      calc χ x * Φ x * W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u x
          = (χ x * η x) * Φ x * W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u x := by
            rw [hχη_eq x]
        _ = χ x * Φ x * (η x * W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u x) := by
            ring
        _ = 0 := by rw [h1', mul_zero]
  have hS_meas : MeasurableSet S :=
    isClosed_frontier.measurableSet.inter
      ((isOpen_normalCylinder a b).preimage e.continuous).measurableSet
  have hg_int : Integrable (fun x ↦ χ x * Φ x * Tmk (e x).snd)
      ((μHE[finrank ℝ E] : Measure X).restrict S) := by
    have hfull : Integrable (fun x ↦ χ x * Φ x * W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top
        hΩ hb u x) σm := by
      have hcpt : IsCompact (frontier (Ω : Set X)) :=
        Metric.isCompact_of_isClosed_isBounded isClosed_frontier
          (hb.closure.subset frontier_subset_closure)
      obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn (hχ_cont.mul hΦ_cont).continuousOn
      refine integrable_mul_of_memLp_two_of_ae_le
        (by simpa [σm] using frontier_euclideanHausdorffMeasure_lt_top hΩ hb) (le_max_right C 0)
        (hχ_cont.mul hΦ_cont).aestronglyMeasurable ?_
        (Lp.memLp (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u))
      filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
      exact (Real.norm_eq_abs _ ▸ hC x hx).trans (le_max_left C 0)
    have hind_int : Integrable (S.indicator fun x ↦ χ x * Φ x * Tmk (e x).snd) σm :=
      hfull.congr hprod_ae
    rw [integrable_indicator_iff hS_meas, IntegrableOn, Measure.restrict_restrict hS_meas,
      inter_eq_self_of_subset_left inter_subset_left] at hind_int
    exact hind_int
  have hg_meas : Measurable (fun x ↦ χ x * Φ x * Tmk (e x).snd) :=
    (hχ_cont.measurable.mul hΦ_cont.measurable).mul (hTmk_meas.comp e.measurable_snd_apply)
  rw [integral_congr_ae hprod_ae, integral_indicator hS_meas, Measure.restrict_restrict hS_meas,
    inter_eq_self_of_subset_left inter_subset_left,
    integral_frontier_inter_eq hc hg_meas hg_int, hpre]
  refine integral_congr_ae ?_
  filter_upwards [hTmk_ae.filter_mono (ae_mono Measure.restrict_le_self)] with y hy
  have hsnd : (e (e.symm (normalGraphEmbedding φ y))).snd = y := by
    rw [e.apply_symm_apply, normalGraphEmbedding_snd]
  rw [hsnd, ← hy]; ring

/-- Rewrite the quadratic boundary integral `∫_{∂Ω} χ * (Tr u)² dσ` as an integral over
`Metric.ball 0 b` in chart coordinates using an envelope `η` equal to `1` on `tsupport χ`. -/
private theorem integral_frontier_chart_sq_eq
    {Ω : Opens (WithLp 2 (ℝ × E))} {L L' : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hc : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L' e φ a b)
    (hpre : normalGraphEmbedding φ ⁻¹' normalCylinder a b = Metric.ball (0 : E) b)
    {χ η : WithLp 2 (ℝ × E) → ℝ} (hχ_cont : Continuous χ)
    (hη : ContDiff ℝ ∞ η) {M : ℝ} (hM : 0 ≤ M) (hηM : ∀ x, |η x| ≤ M) (hgM : ∀ x, ‖∇ η x‖ ≤ M)
    (hη_supp : tsupport η ⊆ e ⁻¹' normalCylinder a b)
    (hχη : tsupport χ ⊆ interior (η ⁻¹' {1}))
    (u : W1p volume Ω 2) :
    ∫ x in frontier (Ω : Set (WithLp 2 (ℝ × E))),
        χ x * (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u x) ^ 2 ∂μHE[finrank ℝ E] =
      ∫ y in Metric.ball (0 : E) b,
        chartBoundaryJacobian e φ y * χ (e.symm (normalGraphEmbedding φ y)) *
          (W1p.lipschitzChartTrace ENNReal.ofNat_ne_top hc η hη hM
            (fun x _ ↦ hηM x) (fun x _ ↦ hgM x) hη_supp u y) ^ 2 := by
  let X := WithLp 2 (ℝ × E)
  let σm := (μHE[finrank ℝ E] : Measure X).restrict (frontier (Ω : Set X))
  let S := frontier (Ω : Set X) ∩ e ⁻¹' normalCylinder a b
  let trU := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u
  let T := W1p.lipschitzChartTrace ENNReal.ofNat_ne_top hc η hη hM
    (fun x _ ↦ hηM x) (fun x _ ↦ hgM x) hη_supp u
  let Tmk : E → ℝ := (Lp.aestronglyMeasurable T).mk T
  have hTmk_meas : Measurable Tmk := (Lp.aestronglyMeasurable T).measurable_mk
  have hTmk_ae : (T : E → ℝ) =ᵐ[volume] Tmk := (Lp.aestronglyMeasurable T).ae_eq_mk
  have hS_meas : MeasurableSet S :=
    isClosed_frontier.measurableSet.inter
      ((isOpen_normalCylinder a b).preimage e.continuous).measurableSet
  have hχη_eq : ∀ x : X, χ x * η x ^ 2 = χ x := fun x ↦ by
    by_cases hx : x ∈ tsupport χ
    · have h1 : η x = 1 := interior_subset (hχη hx)
      rw [h1, one_pow, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hprod_ae : (fun x ↦ χ x * (trU x) ^ 2) =ᵐ[σm]
      S.indicator (fun x ↦ χ x * (Tmk (e x).snd) ^ 2) := by
    have h1 := W1p.frontierTrace_contDiffSMul_ae (p := 2) ENNReal.ofNat_ne_top hΩ hb hη hM
      (fun x _ ↦ hηM x) (fun x _ ↦ hgM x) u
    have h2 : W1p.lipschitzChartFrontierTrace ENNReal.ofNat_ne_top hc η hη hM
          (fun x _ ↦ hηM x) (fun x _ ↦ hgM x) hη_supp u =
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
          (W1p.contDiffSMul η hη hM (fun x _ ↦ hηM x) (fun x _ ↦ hgM x) u) := by
      have := congrArg (fun L ↦ L u)
        (W1p.lipschitzChartFrontierTrace_eq_frontierTrace_comp (p := 2) ENNReal.ofNat_ne_top hΩ hb
          hc hη hM (fun x _ ↦ hηM x) (fun x _ ↦ hgM x) hη_supp)
      simpa only [ContinuousLinearMap.comp_apply, W1p.contDiffSMulL_apply] using this
    have h3 := W1p.lipschitzChartFrontierTrace_ae_eq ENNReal.ofNat_ne_top hc hη hM
      (fun x _ ↦ hηM x) (fun x _ ↦ hgM x) hη_supp u
    have hT_patch : (fun x ↦ T (e x).snd) =ᵐ[(μHE[finrank ℝ E] : Measure X).restrict S]
        fun x ↦ Tmk (e x).snd := by
      have hmap := hc.map_snd_euclideanHausdorffMeasure_frontier_inter_le
      exact ae_of_ae_map e.measurable_snd_apply.aemeasurable
        (hTmk_ae.filter_mono (Measure.absolutelyContinuous_of_le_smul hmap).ae_le)
    have hT_σm : S.indicator (fun x ↦ T (e x).snd) =ᵐ[σm] S.indicator (fun x ↦ Tmk (e x).snd) := by
      rw [EventuallyEq, ae_restrict_iff' isClosed_frontier.measurableSet]
      have h' := (ae_restrict_iff' hS_meas).1 hT_patch
      filter_upwards [h'] with x hx _
      by_cases hxS : x ∈ S
      · rw [indicator_of_mem hxS, indicator_of_mem hxS]; exact hx hxS
      · rw [indicator_of_notMem hxS, indicator_of_notMem hxS]
    filter_upwards [h1, h3, hT_σm] with x h1x h3x hTx
    have hη_tr : η x * trU x = S.indicator (fun y ↦ Tmk (e y).snd) x := by
      have h2x : (W1p.lipschitzChartFrontierTrace ENNReal.ofNat_ne_top hc η hη hM
          (fun x _ ↦ hηM x) (fun x _ ↦ hgM x) hη_supp u : X → ℝ) x =
          (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
            (W1p.contDiffSMul η hη hM (fun x _ ↦ hηM x) (fun x _ ↦ hgM x) u) : X → ℝ) x := by
        rw [h2]
      exact h1x.symm.trans (h2x.symm.trans (h3x.trans hTx))
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS] at hη_tr ⊢
      calc χ x * (trU x) ^ 2
          = (χ x * η x ^ 2) * (trU x) ^ 2 := by rw [hχη_eq x]
        _ = χ x * (η x * trU x) ^ 2 := by ring
        _ = χ x * (Tmk (e x).snd) ^ 2 := by rw [hη_tr]
    · rw [indicator_of_notMem hxS] at hη_tr ⊢
      calc χ x * (trU x) ^ 2
          = (χ x * η x ^ 2) * (trU x) ^ 2 := by rw [hχη_eq x]
        _ = χ x * (η x * trU x) ^ 2 := by ring
        _ = 0 := by rw [hη_tr, zero_pow two_ne_zero, mul_zero]
  have hg_int : Integrable (fun x ↦ χ x * (Tmk (e x).snd) ^ 2)
      ((μHE[finrank ℝ E] : Measure X).restrict S) := by
    have hcpt : IsCompact (frontier (Ω : Set X)) :=
      Metric.isCompact_of_isClosed_isBounded isClosed_frontier
        (hb.closure.subset frontier_subset_closure)
    obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hχ_cont.continuousOn
    have hfull : Integrable (fun x ↦ χ x * (trU x) ^ 2) σm := by
      refine ((Lp.memLp trU).integrable_sq.const_mul (max C 0)).mono'
        (hχ_cont.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable trU).pow 2)) ?_
      filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (trU x))]
      exact mul_le_mul_of_nonneg_right
        ((Real.norm_eq_abs (χ x) ▸ hC x hx).trans (le_max_left C 0)) (sq_nonneg (trU x))
    have hind_int : Integrable (S.indicator fun x ↦ χ x * (Tmk (e x).snd) ^ 2) σm :=
      hfull.congr hprod_ae
    rw [integrable_indicator_iff hS_meas, IntegrableOn, Measure.restrict_restrict hS_meas,
      inter_eq_self_of_subset_left inter_subset_left] at hind_int
    exact hind_int
  have hg_meas : Measurable (fun x ↦ χ x * (Tmk (e x).snd) ^ 2) :=
    hχ_cont.measurable.mul ((hTmk_meas.comp e.measurable_snd_apply).pow_const 2)
  change ∫ x in frontier (Ω : Set X), χ x * (trU x) ^ 2 ∂μHE[finrank ℝ E] = _
  rw [integral_congr_ae hprod_ae, integral_indicator hS_meas, Measure.restrict_restrict hS_meas,
    inter_eq_self_of_subset_left inter_subset_left,
    integral_frontier_inter_eq hc hg_meas hg_int, hpre]
  refine integral_congr_ae ?_
  filter_upwards [hTmk_ae.filter_mono (ae_mono Measure.restrict_le_self)] with y hy
  have hsnd : (e (e.symm (normalGraphEmbedding φ y))).snd = y := by
    rw [e.apply_symm_apply, normalGraphEmbedding_snd]
  rw [hsnd, ← hy]; ring

/-- Single-chart linear boundary trace convergence along a simultaneous chart. -/
private theorem tendsto_integral_frontier_chart_mul
    {Ω : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} {ex : SmoothConvexExhaustion Ω r R}
    (hsub : (Ω : Set (WithLp 2 (ℝ × E))) ⊆ Metric.ball (0 : WithLp 2 (ℝ × E)) R)
    {L : ℝ≥0} (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    {Lk : ℕ → ℝ≥0} (hΩk : ∀ k, (ex.domain k : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith (Lk k))
    {x₀ : WithLp 2 (ℝ × E)} (C : SimultaneousChart Ω ex x₀)
    {χ η Φ : WithLp 2 (ℝ × E) → ℝ} (hχ_cont : Continuous χ) (hχ_rng : range χ ⊆ Icc 0 1)
    (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η)
    (hχη : tsupport χ ⊆ interior (η ⁻¹' {1}))
    (hη_supp : tsupport η ⊆ C.iso ⁻¹' normalCylinder (C.height / 2) C.radius)
    {M : ℝ} (hM : 0 ≤ M) (hηM : ∀ x, |η x| ≤ M) (hgM : ∀ x, ‖∇ η x‖ ≤ M)
    (hΦ : Continuous Φ) {MΦ : ℝ}
    (hMΦ : ∀ x ∈ Metric.closedBall (0 : WithLp 2 (ℝ × E)) R, ‖Φ x‖ ≤ MΦ)
    {u : ∀ k, W1p volume (ex.domain k) 2} {U : W1p volume Ω 2} {B : ℝ}
    (hB_nn : 0 ≤ B) (hu_bd : ∀ k, ‖u k‖ ≤ B)
    (hu_cpt : ∀ K : Set (WithLp 2 (ℝ × E)), IsCompact K →
      K ⊆ (Ω : Set (WithLp 2 (ℝ × E))) →
      Tendsto (fun k ↦ ∫ x in K, (W1p.value (u k) x - W1p.value U x) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x in frontier (ex.domain k : Set (WithLp 2 (ℝ × E))),
        χ x * Φ x * W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top (hΩk k)
          ((ex.isSmoothConvex k).isBounded) (u k) x ∂μHE[finrank ℝ E])
      atTop
      (𝓝 (∫ x in frontier (Ω : Set (WithLp 2 (ℝ × E))),
        χ x * Φ x * W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ
          (Metric.isBounded_ball.subset hsub) U x ∂μHE[finrank ℝ E])) := by
  let X := WithLp 2 (ℝ × E)
  have hΩ_bd : Bornology.IsBounded (Ω : Set X) := Metric.isBounded_ball.subset hsub
  have hsupp := tsupport_subset_chart_and_shifted C hη_supp
  have hloc := (local_simultaneousChart_collar_and_trace_tendsto C
    hη hη_cpt hM hηM hgM hη_supp hB_nn hu_bd hu_cpt).2
  let Bi := Metric.ball (0 : E) C.radius
  let gk : ℕ → E → ℝ := fun k y ↦
    if hk : C.startIdx ≤ k then
      chartBoundaryJacobian (C.shiftedIso k) (C.shiftedGraph k) y *
        χ ((C.shiftedIso k).symm (normalGraphEmbedding (C.shiftedGraph k) y)) *
        Φ ((C.shiftedIso k).symm (normalGraphEmbedding (C.shiftedGraph k) y))
    else 0
  let g₀ : E → ℝ := fun y ↦
    chartBoundaryJacobian C.iso C.graph y *
      χ (C.iso.symm (normalGraphEmbedding C.graph y)) *
      Φ (C.iso.symm (normalGraphEmbedding C.graph y))
  let Cg : ℝ := √(1 + (C.lipConst : ℝ) ^ 2) * (max MΦ 0)
  have hCg : 0 ≤ Cg := by positivity
  have hgk_meas : ∀ k, AEStronglyMeasurable (gk k) (volume.restrict Bi) := fun k ↦ by
    by_cases hk : C.startIdx ≤ k
    · have hcont_emb : Continuous (fun y ↦
          (C.shiftedIso k).symm (normalGraphEmbedding (C.shiftedGraph k) y)) :=
        (C.shiftedIso k).symm.continuous.comp
          (C.shiftedChart k hk).lipschitzWith.normalGraphEmbedding.continuous
      have hm : Measurable (gk k) := by
        simp only [gk, dite_eq_left hk]
        exact ((measurable_chartBoundaryJacobian _ _).mul
          (hχ_cont.measurable.comp hcont_emb.measurable)).mul
          (hΦ.measurable.comp hcont_emb.measurable)
      exact hm.aestronglyMeasurable
    · simp only [gk, dite_eq_right hk]; exact aestronglyMeasurable_const
  have hgk_bd : ∀ k, ∀ᵐ y ∂volume.restrict Bi, |gk k y| ≤ Cg := fun k ↦ by
    by_cases hk : C.startIdx ≤ k
    · filter_upwards
        [(chartBoundaryJacobian_le_ae (e := C.shiftedIso k)
          (C.shiftedChart k hk).lipschitzWith).filter_mono (ae_mono Measure.restrict_le_self),
          ae_restrict_mem Metric.isOpen_ball.measurableSet]
        with y hjac hyB
      let xk : X := (C.shiftedIso k).symm (normalGraphEmbedding (C.shiftedGraph k) y)
      simp only [gk, dite_eq_left hk, abs_mul]
      have hJ_nn : 0 ≤ chartBoundaryJacobian (C.shiftedIso k) (C.shiftedGraph k) y :=
        chartBoundaryJacobian_nonneg _ _ _
      rw [abs_of_nonneg hJ_nn]
      have hχ_mem := hχ_rng (mem_range_self xk)
      have hχ_le : |χ xk| ≤ 1 := by rw [abs_of_nonneg hχ_mem.1]; exact hχ_mem.2
      have hpt_in_cl : xk ∈ Metric.closedBall (0 : X) R := by
        have hy_pre : y ∈ normalGraphEmbedding (C.shiftedGraph k) ⁻¹'
            normalCylinder (3 * C.height / 4) C.radius := by
          rw [preimage_normalCylinder_eq_ball_shifted C hk]; exact hyB
        have hfr : xk ∈ frontier (ex.domain k : Set X) :=
          (((C.shiftedChart k hk).image_boundaryParametrization ▸
            mem_image_of_mem _ hy_pre) : xk ∈ frontier (ex.domain k : Set X) ∩ _).1
        exact Metric.ball_subset_closedBall
          (hsub (ex.closureSubset k (frontier_subset_closure hfr)))
      have hΦ_le : |Φ xk| ≤ max MΦ 0 :=
        (Real.norm_eq_abs _ ▸ hMΦ xk hpt_in_cl).trans (le_max_left _ _)
      calc chartBoundaryJacobian (C.shiftedIso k) (C.shiftedGraph k) y * |χ xk| * |Φ xk|
          ≤ √(1 + (C.lipConst : ℝ) ^ 2) * 1 * max MΦ 0 :=
            mul_le_mul (mul_le_mul hjac hχ_le (abs_nonneg _) (Real.sqrt_nonneg _))
              hΦ_le (abs_nonneg _) (by positivity)
        _ = Cg := by dsimp only [Cg]; ring
    · filter_upwards with y; simp only [gk, dite_eq_right hk, abs_zero]; exact hCg
  have hgk_lim : ∀ᵐ y ∂volume.restrict Bi, Tendsto (fun k ↦ gk k y) atTop (𝓝 (g₀ y)) := by
    filter_upwards [C.aeTendstoJacobian, ae_restrict_mem Metric.isOpen_ball.measurableSet]
      with y hJlim hyB
    have hgraph_lim : Tendsto (fun k ↦ C.approxGraph k y) atTop (𝓝 (C.graph y)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add C.tendstoGap) ?_ ?_
      · filter_upwards [eventually_ge_atTop C.startIdx] with k hk
        exact C.graphLeApprox k hk y hyB
      · filter_upwards [eventually_ge_atTop C.startIdx] with k hk
        exact C.approxLeGraphAdd k hk y hyB
    have hpt_lim : Tendsto (fun k ↦
          (C.shiftedIso k).symm (normalGraphEmbedding (C.shiftedGraph k) y))
        atTop (𝓝 (C.iso.symm (normalGraphEmbedding C.graph y))) := by
      have heq : (fun k ↦ (C.shiftedIso k).symm
          (normalGraphEmbedding (C.shiftedGraph k) y)) =
          fun k ↦ C.iso.symm (normalGraphEmbedding (C.approxGraph k) y) :=
        funext fun k ↦ C.shiftedBoundaryEq k y
      have hγ : ∀ φ : E → ℝ, normalGraphEmbedding φ y = WithLp.toLp 2 (φ y, y) := fun φ ↦
        (WithLp.ext_iff 2).2
          (Prod.ext (normalGraphEmbedding_fst φ y) (normalGraphEmbedding_snd φ y))
      rw [heq]
      simp_rw [hγ]
      have h1 : Tendsto (fun k ↦ WithLp.toLp 2 (C.approxGraph k y, y)) atTop
          (𝓝 (WithLp.toLp 2 (C.graph y, y))) :=
        ((WithLp.homeomorphProd 2 ℝ E).symm.continuous.tendsto _).comp
          (hgraph_lim.prodMk_nhds tendsto_const_nhds)
      exact (C.iso.symm.continuous.tendsto _).comp h1
    have hprod_lim : Tendsto (fun k ↦
          chartBoundaryJacobian (C.shiftedIso k) (C.shiftedGraph k) y *
            χ ((C.shiftedIso k).symm (normalGraphEmbedding (C.shiftedGraph k) y)) *
            Φ ((C.shiftedIso k).symm (normalGraphEmbedding (C.shiftedGraph k) y)))
        atTop (𝓝 (g₀ y)) :=
      (hJlim.mul ((hχ_cont.tendsto _).comp hpt_lim)).mul ((hΦ.tendsto _).comp hpt_lim)
    refine hprod_lim.congr' ?_
    filter_upwards [eventually_ge_atTop C.startIdx] with k hk
    dsimp only [gk]
    rw [dite_eq_left hk]
  have hball_lim := tendsto_integral_ball_mul_lp hCg hgk_meas hgk_bd hgk_lim hloc
  rw [integral_frontier_chart_linear_eq hΩ hΩ_bd C.chart
    (preimage_normalCylinder_eq_ball_chart C) hχ_cont hΦ hη hM hηM hgM hsupp.1 hχη U]
  refine hball_lim.congr' ?_
  filter_upwards [eventually_ge_atTop C.startIdx] with k hk
  rw [integral_frontier_chart_linear_eq (hΩk k) (ex.isSmoothConvex k).isBounded
    (C.shiftedChart k hk) (preimage_normalCylinder_eq_ball_shifted C hk)
    hχ_cont hΦ hη hM hηM hgM (hsupp.2 k hk) hχη (u k)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only [gk]
  rw [dite_eq_left hk, dite_eq_left hk]

/-- **Global linear boundary trace convergence** along a smooth convex exhaustion. -/
theorem SmoothConvexExhaustion.tendsto_integral_frontierTrace_mul
    {Ω : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} (ex : SmoothConvexExhaustion Ω r R)
    (hΩ_conv : Convex ℝ (Ω : Set (WithLp 2 (ℝ × E))))
    (hball : Metric.ball (0 : WithLp 2 (ℝ × E)) r ⊆ (Ω : Set (WithLp 2 (ℝ × E))))
    (hsub : (Ω : Set (WithLp 2 (ℝ × E))) ⊆ Metric.ball (0 : WithLp 2 (ℝ × E)) R)
    {L : ℝ≥0} (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    {Lk : ℕ → ℝ≥0} (hΩk : ∀ k, (ex.domain k : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith (Lk k))
    {u : ∀ k, W1p volume (ex.domain k) 2} {U : W1p volume Ω 2} {B : ℝ}
    (hB_nn : 0 ≤ B) (hu_bd : ∀ k, ‖u k‖ ≤ B)
    (hu_cpt : ∀ K : Set (WithLp 2 (ℝ × E)), IsCompact K →
      K ⊆ (Ω : Set (WithLp 2 (ℝ × E))) →
      Tendsto (fun k ↦ ∫ x in K, (W1p.value (u k) x - W1p.value U x) ^ 2) atTop (𝓝 0))
    {Φ : WithLp 2 (ℝ × E) → ℝ} (hΦ : Continuous Φ) :
    Tendsto (fun k ↦ ∫ x in frontier (ex.domain k : Set (WithLp 2 (ℝ × E))),
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top (hΩk k)
          ((ex.isSmoothConvex k).isBounded) (u k) x * Φ x ∂μHE[finrank ℝ E])
      atTop
      (𝓝 (∫ x in frontier (Ω : Set (WithLp 2 (ℝ × E))),
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ
          (Metric.isBounded_ball.subset hsub) U x * Φ x ∂μHE[finrank ℝ E])) := by
  let X := WithLp 2 (ℝ × E)
  have hΩ_bd : Bornology.IsBounded (Ω : Set X) := Metric.isBounded_ball.subset hsub
  obtain ⟨ι, _, pts, C, ρ₀, χ, η, M, hρ₀, hχ, hη, hsum_one⟩ :=
    exists_simultaneousChart_cover_and_envelopes ex hΩ_conv hball hsub
  obtain ⟨MΦ, hMΦ⟩ := (isCompact_closedBall (0 : X) R).exists_bound_of_continuousOn hΦ.continuousOn
  have hchart_lim : ∀ i : ι,
      Tendsto (fun k ↦ ∫ x in frontier (ex.domain k : Set X),
          χ i x * Φ x * W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top (hΩk k)
            ((ex.isSmoothConvex k).isBounded) (u k) x ∂μHE[finrank ℝ E])
        atTop
        (𝓝 (∫ x in frontier (Ω : Set X),
          χ i x * Φ x * W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hΩ_bd U x
            ∂μHE[finrank ℝ E])) := fun i ↦
    tendsto_integral_frontier_chart_mul hsub hΩ hΩk (C i)
      (hχ i).1.continuous (hχ i).2.1 (hη i).1 (hη i).2.2.1 (hη i).2.2.2.1
      (hη i).2.2.2.2.1 (hη i).2.2.2.2.2.1 (hη i).2.2.2.2.2.2.1 (hη i).2.2.2.2.2.2.2
      hΦ hMΦ hB_nn hu_bd hu_cpt
  have hsum_lim := tendsto_finsetSum Finset.univ fun i _ ↦ hchart_lim i
  let trU := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hΩ_bd U
  have hRHS_eq : ∑ i : ι, ∫ x in frontier (Ω : Set X),
      χ i x * Φ x * trU x ∂μHE[finrank ℝ E] =
      ∫ x in frontier (Ω : Set X), trU x * Φ x ∂μHE[finrank ℝ E] := by
    let σm := (μHE[finrank ℝ E] : Measure X).restrict (frontier (Ω : Set X))
    have hσm_fin : σm univ < ⊤ := by
      simpa [σm] using frontier_euclideanHausdorffMeasure_lt_top hΩ hΩ_bd
    have hint_i : ∀ i : ι, Integrable (fun x ↦ χ i x * Φ x * trU x) σm := fun i ↦ by
      refine integrable_mul_of_memLp_two_of_ae_le hσm_fin (le_max_right MΦ 0)
        ((hχ i).1.continuous.mul hΦ).aestronglyMeasurable ?_ (Lp.memLp trU)
      filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
      rw [abs_mul]
      have hχm := (hχ i).2.1 (mem_range_self x)
      have hΦm : |Φ x| ≤ max MΦ 0 :=
        (Real.norm_eq_abs _ ▸ hMΦ x (closure_minimal (hsub.trans Metric.ball_subset_closedBall)
          Metric.isClosed_closedBall (frontier_subset_closure hx))).trans (le_max_left _ _)
      calc |χ i x| * |Φ x| ≤ 1 * max MΦ 0 :=
            mul_le_mul (by rw [abs_of_nonneg hχm.1]; exact hχm.2) hΦm (abs_nonneg _) zero_le_one
        _ = max MΦ 0 := one_mul _
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
    have hρ0 : ρ₀ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
      hx.2 (by rw [Ω.isOpen.interior_eq]; exact hρ₀.2.2.2 hmem)
    have hsum1 : ∑ i : ι, χ i x = 1 := by
      have := hsum_one x (frontier_subset_closure hx); linarith
    have hfac : ∑ i : ι, χ i x * Φ x * trU x = (∑ i : ι, χ i x) * (trU x * Φ x) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfac, hsum1, one_mul]
  rw [hRHS_eq] at hsum_lim
  refine hsum_lim.congr' ?_
  filter_upwards [ex.eventually_subset_domain hρ₀.2.2.1 hρ₀.2.2.2] with k hk_sub
  let σk := (μHE[finrank ℝ E] : Measure X).restrict (frontier (ex.domain k : Set X))
  let trk := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top (hΩk k)
    (ex.isSmoothConvex k).isBounded (u k)
  have hσk_fin : σk univ < ⊤ := by
    simpa [σk] using
      frontier_euclideanHausdorffMeasure_lt_top (hΩk k) (ex.isSmoothConvex k).isBounded
  have hint_i : ∀ i : ι, Integrable (fun x ↦ χ i x * Φ x * trk x) σk := fun i ↦ by
    refine integrable_mul_of_memLp_two_of_ae_le hσk_fin (le_max_right MΦ 0)
      ((hχ i).1.continuous.mul hΦ).aestronglyMeasurable ?_ (Lp.memLp trk)
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
    rw [abs_mul]
    have hχm := (hχ i).2.1 (mem_range_self x)
    have hΦm : |Φ x| ≤ max MΦ 0 :=
      (Real.norm_eq_abs _ ▸ hMΦ x (Metric.ball_subset_closedBall
        (hsub (ex.closureSubset k (frontier_subset_closure hx))))).trans (le_max_left _ _)
    calc |χ i x| * |Φ x| ≤ 1 * max MΦ 0 :=
          mul_le_mul (by rw [abs_of_nonneg hχm.1]; exact hχm.2) hΦm (abs_nonneg _) zero_le_one
      _ = max MΦ 0 := one_mul _
  change ∑ i : ι, ∫ x in frontier (ex.domain k : Set X), χ i x * Φ x * trk x ∂μHE[finrank ℝ E] =
    ∫ x in frontier (ex.domain k : Set X), trk x * Φ x ∂μHE[finrank ℝ E]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
  have hρ0 : ρ₀ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
    hx.2 (by rw [(ex.domain k).isOpen.interior_eq]; exact hk_sub hmem)
  have hsum1 : ∑ i : ι, χ i x = 1 := by
    have := hsum_one x (subset_closure (ex.closureSubset k (frontier_subset_closure hx)))
    linarith
  have hfac : ∑ i : ι, χ i x * Φ x * trk x = (∑ i : ι, χ i x) * (trk x * Φ x) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfac, hsum1, one_mul]

/-- Single-chart quadratic boundary trace convergence along a simultaneous chart. -/
private theorem tendsto_integral_frontier_chart_sq
    {Ω : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} {ex : SmoothConvexExhaustion Ω r R}
    (hsub : (Ω : Set (WithLp 2 (ℝ × E))) ⊆ Metric.ball (0 : WithLp 2 (ℝ × E)) R)
    {L : ℝ≥0} (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    {Lk : ℕ → ℝ≥0} (hΩk : ∀ k, (ex.domain k : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith (Lk k))
    {x₀ : WithLp 2 (ℝ × E)} (C : SimultaneousChart Ω ex x₀)
    {χ η : WithLp 2 (ℝ × E) → ℝ} (hχ_cont : Continuous χ) (hχ_rng : range χ ⊆ Icc 0 1)
    (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η)
    (hχη : tsupport χ ⊆ interior (η ⁻¹' {1}))
    (hη_supp : tsupport η ⊆ C.iso ⁻¹' normalCylinder (C.height / 2) C.radius)
    {M : ℝ} (hM : 0 ≤ M) (hηM : ∀ x, |η x| ≤ M) (hgM : ∀ x, ‖∇ η x‖ ≤ M)
    {u : ∀ k, W1p volume (ex.domain k) 2} {U : W1p volume Ω 2} {B : ℝ}
    (hB_nn : 0 ≤ B) (hu_bd : ∀ k, ‖u k‖ ≤ B)
    (hu_cpt : ∀ K : Set (WithLp 2 (ℝ × E)), IsCompact K →
      K ⊆ (Ω : Set (WithLp 2 (ℝ × E))) →
      Tendsto (fun k ↦ ∫ x in K, (W1p.value (u k) x - W1p.value U x) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x in frontier (ex.domain k : Set (WithLp 2 (ℝ × E))),
        χ x * (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top (hΩk k)
          ((ex.isSmoothConvex k).isBounded) (u k) x) ^ 2 ∂μHE[finrank ℝ E])
      atTop
      (𝓝 (∫ x in frontier (Ω : Set (WithLp 2 (ℝ × E))),
        χ x * (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ
          (Metric.isBounded_ball.subset hsub) U x) ^ 2 ∂μHE[finrank ℝ E])) := by
  let X := WithLp 2 (ℝ × E)
  have hΩ_bd : Bornology.IsBounded (Ω : Set X) := Metric.isBounded_ball.subset hsub
  have hsupp := tsupport_subset_chart_and_shifted C hη_supp
  have hloc := (local_simultaneousChart_collar_and_trace_tendsto C
    hη hη_cpt hM hηM hgM hη_supp hB_nn hu_bd hu_cpt).2
  let Bi := Metric.ball (0 : E) C.radius
  let gk : ℕ → E → ℝ := fun k y ↦
    if hk : C.startIdx ≤ k then
      chartBoundaryJacobian (C.shiftedIso k) (C.shiftedGraph k) y *
        χ ((C.shiftedIso k).symm (normalGraphEmbedding (C.shiftedGraph k) y))
    else 0
  let g₀ : E → ℝ := fun y ↦
    chartBoundaryJacobian C.iso C.graph y *
      χ (C.iso.symm (normalGraphEmbedding C.graph y))
  let Cg : ℝ := √(1 + (C.lipConst : ℝ) ^ 2)
  have hCg : 0 ≤ Cg := Real.sqrt_nonneg _
  have hgk_meas : ∀ k, AEStronglyMeasurable (gk k) (volume.restrict Bi) := fun k ↦ by
    by_cases hk : C.startIdx ≤ k
    · have hcont_emb : Continuous (fun y ↦
          (C.shiftedIso k).symm (normalGraphEmbedding (C.shiftedGraph k) y)) :=
        (C.shiftedIso k).symm.continuous.comp
          (C.shiftedChart k hk).lipschitzWith.normalGraphEmbedding.continuous
      have hm : Measurable (gk k) := by
        simp only [gk, dite_eq_left hk]
        exact (measurable_chartBoundaryJacobian _ _).mul
          (hχ_cont.measurable.comp hcont_emb.measurable)
      exact hm.aestronglyMeasurable
    · simp only [gk, dite_eq_right hk]; exact aestronglyMeasurable_const
  have hgk_bd : ∀ k, ∀ᵐ y ∂volume.restrict Bi, |gk k y| ≤ Cg := fun k ↦ by
    by_cases hk : C.startIdx ≤ k
    · filter_upwards
        [(chartBoundaryJacobian_le_ae (e := C.shiftedIso k)
          (C.shiftedChart k hk).lipschitzWith).filter_mono
        (ae_mono Measure.restrict_le_self)] with y hjac
      let xk : X := (C.shiftedIso k).symm (normalGraphEmbedding (C.shiftedGraph k) y)
      simp only [gk, dite_eq_left hk, abs_mul]
      rw [abs_of_nonneg (chartBoundaryJacobian_nonneg _ _ _)]
      have hχm := hχ_rng (mem_range_self xk)
      calc chartBoundaryJacobian (C.shiftedIso k) (C.shiftedGraph k) y * |χ xk|
          ≤ Cg * 1 := mul_le_mul hjac (by rw [abs_of_nonneg hχm.1]; exact hχm.2)
            (abs_nonneg _) hCg
        _ = Cg := mul_one _
    · filter_upwards with y; simp only [gk, dite_eq_right hk, abs_zero]; exact hCg
  have hgk_lim : ∀ᵐ y ∂volume.restrict Bi, Tendsto (fun k ↦ gk k y) atTop (𝓝 (g₀ y)) := by
    filter_upwards [C.aeTendstoJacobian, ae_restrict_mem Metric.isOpen_ball.measurableSet]
      with y hJlim hyB
    have hgraph_lim : Tendsto (fun k ↦ C.approxGraph k y) atTop (𝓝 (C.graph y)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add C.tendstoGap) ?_ ?_
      · filter_upwards [eventually_ge_atTop C.startIdx] with k hk
        exact C.graphLeApprox k hk y hyB
      · filter_upwards [eventually_ge_atTop C.startIdx] with k hk
        exact C.approxLeGraphAdd k hk y hyB
    have hpt_lim : Tendsto (fun k ↦
          (C.shiftedIso k).symm (normalGraphEmbedding (C.shiftedGraph k) y))
        atTop (𝓝 (C.iso.symm (normalGraphEmbedding C.graph y))) := by
      have heq : (fun k ↦ (C.shiftedIso k).symm
          (normalGraphEmbedding (C.shiftedGraph k) y)) =
          fun k ↦ C.iso.symm (normalGraphEmbedding (C.approxGraph k) y) :=
        funext fun k ↦ C.shiftedBoundaryEq k y
      have hγ : ∀ φ : E → ℝ, normalGraphEmbedding φ y = WithLp.toLp 2 (φ y, y) := fun φ ↦
        (WithLp.ext_iff 2).2
          (Prod.ext (normalGraphEmbedding_fst φ y) (normalGraphEmbedding_snd φ y))
      rw [heq]
      simp_rw [hγ]
      have h1 : Tendsto (fun k ↦ WithLp.toLp 2 (C.approxGraph k y, y)) atTop
          (𝓝 (WithLp.toLp 2 (C.graph y, y))) :=
        ((WithLp.homeomorphProd 2 ℝ E).symm.continuous.tendsto _).comp
          (hgraph_lim.prodMk_nhds tendsto_const_nhds)
      exact (C.iso.symm.continuous.tendsto _).comp h1
    have hprod_lim : Tendsto (fun k ↦
          chartBoundaryJacobian (C.shiftedIso k) (C.shiftedGraph k) y *
            χ ((C.shiftedIso k).symm (normalGraphEmbedding (C.shiftedGraph k) y)))
        atTop (𝓝 (g₀ y)) :=
      hJlim.mul ((hχ_cont.tendsto _).comp hpt_lim)
    refine hprod_lim.congr' ?_
    filter_upwards [eventually_ge_atTop C.startIdx] with k hk
    dsimp only [gk]
    rw [dite_eq_left hk]
  have hball_lim := tendsto_integral_ball_mul_lp_sq hCg hgk_meas hgk_bd hgk_lim hloc
  rw [integral_frontier_chart_sq_eq hΩ hΩ_bd C.chart
    (preimage_normalCylinder_eq_ball_chart C) hχ_cont hη hM hηM hgM hsupp.1 hχη U]
  refine hball_lim.congr' ?_
  filter_upwards [eventually_ge_atTop C.startIdx] with k hk
  rw [integral_frontier_chart_sq_eq (hΩk k) (ex.isSmoothConvex k).isBounded
    (C.shiftedChart k hk) (preimage_normalCylinder_eq_ball_shifted C hk)
    hχ_cont hη hM hηM hgM (hsupp.2 k hk) hχη (u k)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only [gk]
  rw [dite_eq_left hk, dite_eq_left hk]

/-- **Global quadratic boundary trace convergence** along a smooth convex exhaustion. -/
theorem SmoothConvexExhaustion.tendsto_integral_frontierTrace_sq
    {Ω : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} (ex : SmoothConvexExhaustion Ω r R)
    (hΩ_conv : Convex ℝ (Ω : Set (WithLp 2 (ℝ × E))))
    (hball : Metric.ball (0 : WithLp 2 (ℝ × E)) r ⊆ (Ω : Set (WithLp 2 (ℝ × E))))
    (hsub : (Ω : Set (WithLp 2 (ℝ × E))) ⊆ Metric.ball (0 : WithLp 2 (ℝ × E)) R)
    {L : ℝ≥0} (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    {Lk : ℕ → ℝ≥0} (hΩk : ∀ k, (ex.domain k : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith (Lk k))
    {u : ∀ k, W1p volume (ex.domain k) 2} {U : W1p volume Ω 2} {B : ℝ}
    (hB_nn : 0 ≤ B) (hu_bd : ∀ k, ‖u k‖ ≤ B)
    (hu_cpt : ∀ K : Set (WithLp 2 (ℝ × E)), IsCompact K →
      K ⊆ (Ω : Set (WithLp 2 (ℝ × E))) →
      Tendsto (fun k ↦ ∫ x in K, (W1p.value (u k) x - W1p.value U x) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x in frontier (ex.domain k : Set (WithLp 2 (ℝ × E))),
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top (hΩk k)
          ((ex.isSmoothConvex k).isBounded) (u k) x) ^ 2 ∂μHE[finrank ℝ E])
      atTop
      (𝓝 (∫ x in frontier (Ω : Set (WithLp 2 (ℝ × E))),
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ
          (Metric.isBounded_ball.subset hsub) U x) ^ 2 ∂μHE[finrank ℝ E])) := by
  let X := WithLp 2 (ℝ × E)
  have hΩ_bd : Bornology.IsBounded (Ω : Set X) := Metric.isBounded_ball.subset hsub
  obtain ⟨ι, _, pts, C, ρ₀, χ, η, M, hρ₀, hχ, hη, hsum_one⟩ :=
    exists_simultaneousChart_cover_and_envelopes ex hΩ_conv hball hsub
  have hchart_lim : ∀ i : ι,
      Tendsto (fun k ↦ ∫ x in frontier (ex.domain k : Set X),
          χ i x * (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top (hΩk k)
            ((ex.isSmoothConvex k).isBounded) (u k) x) ^ 2 ∂μHE[finrank ℝ E])
        atTop
        (𝓝 (∫ x in frontier (Ω : Set X),
          χ i x * (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hΩ_bd U x) ^ 2
            ∂μHE[finrank ℝ E])) := fun i ↦
    tendsto_integral_frontier_chart_sq hsub hΩ hΩk (C i)
      (hχ i).1.continuous (hχ i).2.1 (hη i).1 (hη i).2.2.1 (hη i).2.2.2.1
      (hη i).2.2.2.2.1 (hη i).2.2.2.2.2.1 (hη i).2.2.2.2.2.2.1 (hη i).2.2.2.2.2.2.2
      hB_nn hu_bd hu_cpt
  have hsum_lim := tendsto_finsetSum Finset.univ fun i _ ↦ hchart_lim i
  let trU := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hΩ_bd U
  have hRHS_eq : ∑ i : ι, ∫ x in frontier (Ω : Set X),
      χ i x * (trU x) ^ 2 ∂μHE[finrank ℝ E] =
      ∫ x in frontier (Ω : Set X), (trU x) ^ 2 ∂μHE[finrank ℝ E] := by
    let σm := (μHE[finrank ℝ E] : Measure X).restrict (frontier (Ω : Set X))
    have hint_i : ∀ i : ι, Integrable (fun x ↦ χ i x * (trU x) ^ 2) σm := fun i ↦ by
      refine (Lp.memLp trU).integrable_sq.mono'
        ((hχ i).1.continuous.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable trU).pow 2)) ?_
      filter_upwards with x
      have hχm := (hχ i).2.1 (mem_range_self x)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hχm.1, abs_of_nonneg (sq_nonneg (trU x))]
      exact mul_le_of_le_one_left (sq_nonneg (trU x)) hχm.2
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
    have hρ0 : ρ₀ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
      hx.2 (by rw [Ω.isOpen.interior_eq]; exact hρ₀.2.2.2 hmem)
    have hsum1 : ∑ i : ι, χ i x = 1 := by
      have := hsum_one x (frontier_subset_closure hx); linarith
    rw [← Finset.sum_mul, hsum1, one_mul]
  rw [hRHS_eq] at hsum_lim
  refine hsum_lim.congr' ?_
  filter_upwards [ex.eventually_subset_domain hρ₀.2.2.1 hρ₀.2.2.2] with k hk_sub
  let σk := (μHE[finrank ℝ E] : Measure X).restrict (frontier (ex.domain k : Set X))
  let trk := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top (hΩk k)
    (ex.isSmoothConvex k).isBounded (u k)
  have hint_i : ∀ i : ι, Integrable (fun x ↦ χ i x * (trk x) ^ 2) σk := fun i ↦ by
    refine (Lp.memLp trk).integrable_sq.mono'
      ((hχ i).1.continuous.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable trk).pow 2)) ?_
    filter_upwards with x
    have hχm := (hχ i).2.1 (mem_range_self x)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hχm.1, abs_of_nonneg (sq_nonneg (trk x))]
    exact mul_le_of_le_one_left (sq_nonneg (trk x)) hχm.2
  change ∑ i : ι, ∫ x in frontier (ex.domain k : Set X), χ i x * (trk x) ^ 2 ∂μHE[finrank ℝ E] =
    ∫ x in frontier (ex.domain k : Set X), (trk x) ^ 2 ∂μHE[finrank ℝ E]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
  have hρ0 : ρ₀ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
    hx.2 (by rw [(ex.domain k).isOpen.interior_eq]; exact hk_sub hmem)
  have hsum1 : ∑ i : ι, χ i x = 1 := by
    have := hsum_one x (subset_closure (ex.closureSubset k (frontier_subset_closure hx)))
    linarith
  rw [← Finset.sum_mul, hsum1, one_mul]

/-- **Global collar `L²` convergence** `‖u_k - U|_{Ω_k}‖_{L²(Ω_k)} → 0` along a smooth convex
exhaustion. -/
theorem SmoothConvexExhaustion.tendsto_norm_value_sub_restrictL
    {Ω : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} (ex : SmoothConvexExhaustion Ω r R)
    (hΩ_conv : Convex ℝ (Ω : Set (WithLp 2 (ℝ × E))))
    (hball : Metric.ball (0 : WithLp 2 (ℝ × E)) r ⊆ (Ω : Set (WithLp 2 (ℝ × E))))
    (hsub : (Ω : Set (WithLp 2 (ℝ × E))) ⊆ Metric.ball (0 : WithLp 2 (ℝ × E)) R)
    {u : ∀ k, W1p volume (ex.domain k) 2} {U : W1p volume Ω 2} {B : ℝ}
    (hB_nn : 0 ≤ B) (hu_bd : ∀ k, ‖u k‖ ≤ B)
    (hu_cpt : ∀ K : Set (WithLp 2 (ℝ × E)), IsCompact K →
      K ⊆ (Ω : Set (WithLp 2 (ℝ × E))) →
      Tendsto (fun k ↦ ∫ x in K, (W1p.value (u k) x - W1p.value U x) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ‖W1p.value (u k) - W1p.value (W1p.restrictL (ex.subsetDomain k) U)‖)
      atTop (𝓝 0) := by
  let X := WithLp 2 (ℝ × E)
  obtain ⟨ι, _, pts, C, ρ₀, χ, η, M, hρ₀, hχ, hη, hsum_one⟩ :=
    exists_simultaneousChart_cover_and_envelopes ex hΩ_conv hball hsub
  let K₀ : Set X := tsupport ρ₀
  have hK₀_lim : Tendsto (fun k ↦ ∫ x in K₀, (W1p.value (u k) x - W1p.value U x) ^ 2)
      atTop (𝓝 0) := hu_cpt K₀ hρ₀.2.2.1 hρ₀.2.2.2
  have hcollar_lim : ∀ i : ι,
      Tendsto (fun k ↦ ∫ x in (ex.domain k : Set X),
          (η i x * (W1p.value (u k) x - W1p.value U x)) ^ 2) atTop (𝓝 0) := fun i ↦
    (local_simultaneousChart_collar_and_trace_tendsto (C i)
      (hη i).1 (hη i).2.2.1 (hη i).2.2.2.2.2.1 (hη i).2.2.2.2.2.2.1 (hη i).2.2.2.2.2.2.2
      (hη i).2.2.2.2.1 hB_nn hu_bd hu_cpt).1
  have hsq_lim : Tendsto (fun k ↦
      ‖W1p.value (u k) - W1p.value (W1p.restrictL (ex.subsetDomain k) U)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun k ↦
        (∫ x in K₀, (W1p.value (u k) x - W1p.value U x) ^ 2) +
        ∑ i : ι, ∫ x in (ex.domain k : Set X),
          (η i x * (W1p.value (u k) x - W1p.value U x)) ^ 2) ?_ ?_
    · filter_upwards [ex.eventually_subset_domain hρ₀.2.2.1 hρ₀.2.2.2] with k hk_sub
      rw [Real.norm_of_nonneg (sq_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
      have hLHS : ∫ x in (ex.domain k : Set X),
          ⟪(W1p.value (u k) - W1p.value (W1p.restrictL (ex.subsetDomain k) U)) x,
           (W1p.value (u k) - W1p.value (W1p.restrictL (ex.subsetDomain k) U)) x⟫_ℝ =
          ∫ x in (ex.domain k : Set X), (W1p.value (u k) x - W1p.value U x) ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (W1p.value (u k))
            (W1p.value (W1p.restrictL (ex.subsetDomain k) U)),
          W1p.value_restrictL_ae (ex.subsetDomain k) U] with x h1 h2
        rw [h1, Pi.sub_apply, h2, RCLike.inner_apply, conj_trivial, sq]
      rw [hLHS]
      have hdiff_int : Integrable (fun x ↦ (W1p.value (u k) x - W1p.value U x) ^ 2)
          (volume.restrict (ex.domain k : Set X)) := by
        have hmem : MemLp (fun x ↦ W1p.value (u k) x - W1p.value U x) 2
            (volume.restrict (ex.domain k : Set X)) :=
          (Lp.memLp (W1p.value (u k))).sub
            ((Lp.memLp (W1p.value U)).mono_measure
              (Measure.restrict_mono (ex.subsetDomain k) le_rfl))
        exact hmem.integrable_sq
      have hK_int : Integrable
          (K₀.indicator fun x ↦ (W1p.value (u k) x - W1p.value U x) ^ 2)
          (volume.restrict (ex.domain k : Set X)) :=
        hdiff_int.indicator hρ₀.2.2.1.measurableSet
      have hη_int : ∀ i : ι, Integrable
          (fun x ↦ (η i x * (W1p.value (u k) x - W1p.value U x)) ^ 2)
          (volume.restrict (ex.domain k : Set X)) := fun i ↦ by
        refine (hdiff_int.const_mul ((M i) ^ 2)).mono'
          (((hη i).1.continuous.aestronglyMeasurable.mul
            ((Lp.aestronglyMeasurable (W1p.value (u k))).sub
              ((Lp.aestronglyMeasurable (W1p.value U)).mono_measure
                (Measure.restrict_mono (ex.subsetDomain k) le_rfl)))).pow 2) ?_
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
        have hη2 : (η i x) ^ 2 ≤ (M i) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((hη i).2.2.2.2.2.2.1 x) 2
        exact mul_le_mul_of_nonneg_right hη2 (sq_nonneg _)
      have hK_eq : ∫ x in (ex.domain k : Set X),
          K₀.indicator (fun y ↦ (W1p.value (u k) y - W1p.value U y) ^ 2) x =
          ∫ x in K₀, (W1p.value (u k) x - W1p.value U x) ^ 2 := by
        rw [integral_indicator hρ₀.2.2.1.measurableSet,
          Measure.restrict_restrict hρ₀.2.2.1.measurableSet,
          inter_eq_self_of_subset_left hk_sub]
      rw [← hK_eq, ← integral_finsetSum Finset.univ fun i _ ↦ hη_int i,
        ← integral_add hK_int (integrable_finsetSum Finset.univ fun i _ ↦ hη_int i)]
      refine integral_mono_ae hdiff_int
        (hK_int.add (integrable_finsetSum Finset.univ fun i _ ↦ hη_int i)) ?_
      filter_upwards [ae_restrict_mem (ex.domain k).isOpen.measurableSet] with x hxk
      by_cases hxK : x ∈ K₀
      · rw [indicator_of_mem hxK]
        linarith [Finset.sum_nonneg (s := Finset.univ) fun (i : ι) _ ↦
          sq_nonneg (η i x * (W1p.value (u k) x - W1p.value U x))]
      · rw [indicator_of_notMem hxK, zero_add]
        have hρ0 : ρ₀ x = 0 := image_eq_zero_of_notMem_tsupport hxK
        have hsum1 : ∑ i : ι, χ i x = 1 := by
          have := hsum_one x (subset_closure (ex.subsetDomain k hxk)); linarith
        have hex : ∃ i : ι, χ i x ≠ 0 := by
          by_contra hall
          push Not at hall
          have h0 : ∑ i : ι, χ i x = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
          linarith
        obtain ⟨i₀, hi₀⟩ := hex
        have hη1 : η i₀ x = 1 := interior_subset ((hη i₀).2.2.2.1 (subset_tsupport (χ i₀) hi₀))
        have hterm : (W1p.value (u k) x - W1p.value U x) ^ 2 =
            (η i₀ x * (W1p.value (u k) x - W1p.value U x)) ^ 2 := by rw [hη1, one_mul]
        rw [hterm]
        exact Finset.single_le_sum (f := fun i ↦ (η i x * (W1p.value (u k) x - W1p.value U x)) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
    · have hsum0 : Tendsto (fun k ↦ ∑ i : ι, ∫ x in (ex.domain k : Set X),
          (η i x * (W1p.value (u k) x - W1p.value U x)) ^ 2) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun i _ ↦ hcollar_lim i
      simpa using hK₀_lim.add hsum0
  have hsqrt := hsq_lim.sqrt
  simp only [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

end GlobalTraceLimits

end TauCeti
