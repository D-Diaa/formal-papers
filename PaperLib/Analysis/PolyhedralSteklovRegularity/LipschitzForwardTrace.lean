/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralSteklovRegularity.HalfSpaceTrace
public import PaperLib.Analysis.PolyhedralSteklovRegularity.SobolevScale
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier

import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Sobolev.LipschitzDomain.PartitionOfUnity

/-!
# Forward `H¹ → H^{1/2}` trace bound on bounded Lipschitz domains

This module proves the forward direction of the Gagliardo trace theorem on a bounded Lipschitz
domain `Ω ⊆ ℝ × E`: the boundary trace operator `TauCeti.W1p.frontierTrace` maps `H¹(Ω)` boundedly
into `H^{1/2}(∂Ω)` with respect to the intrinsic boundary Slobodeckij norm
`PaperLib.boundaryHsScaleNorm Ω (1 / 2)`.

We also establish finiteness of `PaperLib.frontierSurfaceMeasure Ω`, subadditivity of
`PaperLib.boundarySlobodeckijEnergy` under finite sums, and the `H^{1/2}(∂Ω)` submodule
`TauCeti.boundaryHHalfSubmodule`, which are shared with the extension construction in
`PaperLib.Analysis.PolyhedralSteklovRegularity.LipschitzTrace`.

## Main declarations

* `TauCeti.frontierSurfaceMeasure_univ_lt_top`: a bounded Lipschitz domain has finite boundary
  surface measure.
* `TauCeti.exists_pos_dist_of_isCompact_subset_isOpen`: positive separation between a compact set
  and the complement of an open neighborhood.
* `TauCeti.boundarySlobodeckijEnergy_add_le`, `TauCeti.boundarySlobodeckijEnergy_finset_sum_le`:
  quadratic subadditivity of the boundary Slobodeckij energy.
* `TauCeti.boundaryHHalfSubmodule`: the linear subspace `H^{1/2}(∂Ω) ⊆ L²(∂Ω)`.
* `TauCeti.exists_forward_trace_bound`: global `H¹(Ω) → H^{1/2}(∂Ω)` forward trace inequality.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set TopologicalSpace Filter Topology
open scoped ENNReal NNReal ContDiff Gradient Distributions

open PaperLib

namespace TauCeti

/-! ### Compact-open separation and finiteness of surface measure -/

/-- A compact subset of an open set in a pseudometric space has a uniform positive distance to
the complement of the open set. -/
theorem exists_pos_dist_of_isCompact_subset_isOpen {X : Type*} [PseudoMetricSpace X]
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y ∉ U, δ ≤ dist x y := by
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hU hKU
  refine ⟨δ, hδ, fun x hx y hy ↦ ?_⟩
  by_contra hlt
  have hymem : y ∈ thickening δ K :=
    mem_thickening_iff.2 ⟨x, hx, by rwa [dist_comm, ← not_le]⟩
  exact hy (hthick hymem)

private theorem measurable_lintegral_prod_right_aux
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure β} [IsFiniteMeasure μ]
    {F : α × β → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun x ↦ ∫⁻ y, F (x, y) ∂μ) :=
  hF.lintegral_prod_right'

private theorem measurable_lintegral_prod_right_of_isFinite
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure β}
    (hfin : μ Set.univ < ⊤) {F : α × β → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun x ↦ ∫⁻ y, F (x, y) ∂μ) :=
  @measurable_lintegral_prod_right_aux α β _ _ μ ⟨hfin⟩ F hF

section BoundarySpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A bounded Lipschitz domain has finite boundary surface measure. -/
theorem frontierSurfaceMeasure_univ_lt_top {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : Ω.IsLipschitzDomainWith L) (hb : Bornology.IsBounded Ω) :
    frontierSurfaceMeasure Ω Set.univ < ⊤ := by
  obtain ⟨t, e, φ, a, b, hchart, hcover⟩ :=
    hΩ.exists_finset_isLipschitzChartWith_two_mul_lt_cover hb
  have hsub : frontier Ω ⊆ ⋃ x ∈ t, frontier Ω ∩ e x ⁻¹' normalCylinder (a x) (b x) := by
    intro y hy
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (hcover hy)
    refine mem_iUnion₂.2 ⟨x, hxt, hy, ?_⟩
    have hcx := (hchart x hxt).2.2.1
    have hmono : normalCylinder (E := E) (a x - 2 * L * b x) (b x) ⊆
        normalCylinder (E := E) (a x) (b x) := by
      intro z hz
      have hz' := mem_normalCylinder.1 hz
      have hnonneg : (0 : ℝ) ≤ 2 * (L : ℝ) * b x := by
        have hb0 : 0 < b x := ((isLipschitzChartWith_iff ..).1 hcx).2.1
        positivity
      exact mem_normalCylinder.2 ⟨by linarith [hz'.1], by linarith [hz'.2.1], hz'.2.2⟩
    exact hmono hyx
  rw [Measure.restrict_apply_univ]
  calc
    μHE[finrank ℝ E] (frontier Ω)
      ≤ μHE[finrank ℝ E] (⋃ x ∈ t, frontier Ω ∩ e x ⁻¹' normalCylinder (a x) (b x)) :=
        measure_mono hsub
    _ ≤ ∑ x ∈ t, μHE[finrank ℝ E] (frontier Ω ∩ e x ⁻¹' normalCylinder (a x) (b x)) :=
        measure_biUnion_finset_le t _
    _ < ⊤ := by
        refine ENNReal.sum_lt_top.2 fun x hxt ↦ ?_
        have hcx := (hchart x hxt).2.2.1
        have hle := hcx.euclideanHausdorffMeasure_frontier_inter_le
        have hball : normalGraphEmbedding (φ x) ⁻¹' normalCylinder (a x) (b x) ⊆
            ball (0 : E) (b x) := by
          intro y hy
          have hmem := (mem_normalCylinder.1 hy).2.2
          simpa only [mem_ball, dist_zero_right, normalGraphEmbedding_snd] using hmem
        refine lt_of_le_of_lt (hle.trans (mul_le_mul' le_rfl (measure_mono hball))) ?_
        exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) measure_ball_lt_top

/-! ### Subadditivity of boundary Slobodeckij energy and `H^{1/2}(∂Ω)` submodule -/

/-- Pointwise quadratic subadditivity of `PaperLib.boundarySlobodeckijEnergy` under finite sums,
assuming finite boundary surface measure. -/
theorem boundarySlobodeckijEnergy_finset_sum_le {ι : Type*}
    {Ω : Set (WithLp 2 (ℝ × E))} {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hfin : frontierSurfaceMeasure Ω Set.univ < ⊤)
    (s : Finset ι) (g : ι → WithLp 2 (ℝ × E) → ℝ)
    (hg : ∀ i ∈ s, AEMeasurable (g i) (frontierSurfaceMeasure Ω)) :
    boundarySlobodeckijEnergy Ω σ hσ0 hσ1 (fun x ↦ ∑ i ∈ s, g i x) ≤
      (s.card : ℝ≥0∞) * ∑ i ∈ s, boundarySlobodeckijEnergy Ω σ hσ0 hσ1 (g i) := by
  let μ := frontierSurfaceMeasure Ω
  let g' : s → WithLp 2 (ℝ × E) → ℝ := fun i ↦ (hg i.1 i.2).mk (g i.1)
  have hg'_meas : ∀ i : s, Measurable (g' i) := fun i ↦ (hg i.1 i.2).measurable_mk
  have hg'_ae : ∀ i : s, g i.1 =ᵐ[μ] g' i := fun i ↦ (hg i.1 i.2).ae_eq_mk
  have hsum_ae : (fun x ↦ ∑ i ∈ s, g i x) =ᵐ[μ] (fun x ↦ ∑ i : s, g' i x) := by
    have hall : ∀ᵐ x ∂μ, ∀ i : s, g i.1 x = g' i x := ae_all_iff.2 hg'_ae
    filter_upwards [hall] with x hx
    rw [← Finset.sum_coe_sort s (fun i ↦ g i x)]
    exact Finset.sum_congr rfl fun i _ ↦ hx i
  rw [boundarySlobodeckijEnergy_congr_ae hsum_ae]
  have hsum_rhs : ∑ i ∈ s, boundarySlobodeckijEnergy Ω σ hσ0 hσ1 (g i) =
      ∑ i : s, boundarySlobodeckijEnergy Ω σ hσ0 hσ1 (g' i) := by
    rw [← Finset.sum_coe_sort s (fun i ↦ boundarySlobodeckijEnergy Ω σ hσ0 hσ1 (g i))]
    exact Finset.sum_congr rfl fun i _ ↦ boundarySlobodeckijEnergy_congr_ae (hg'_ae i)
  rw [hsum_rhs]
  let α : ℝ := (finrank ℝ E : ℝ) + 2 * σ
  let K : s → WithLp 2 (ℝ × E) × WithLp 2 (ℝ × E) → ℝ≥0∞ := fun i p ↦
    ENNReal.ofReal ((g' i p.1 - g' i p.2) ^ 2 / ‖p.1 - p.2‖ ^ α)
  have hK_meas : ∀ i : s, Measurable (K i) := fun i ↦
    ((((hg'_meas i).comp measurable_fst).sub ((hg'_meas i).comp measurable_snd)).pow_const 2
      |>.div ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const α)
      |>.ennreal_ofReal)
  have hinner_meas : ∀ i : s, Measurable (fun x ↦ ∫⁻ y, K i (x, y) ∂μ) := fun i ↦
    measurable_lintegral_prod_right_of_isFinite hfin (hK_meas i)
  have hcard : (Finset.univ : Finset s).card = s.card := by simp
  have hpt : ∀ x y,
      ENNReal.ofReal (((∑ i : s, g' i x) - (∑ i : s, g' i y)) ^ 2 / ‖x - y‖ ^ α) ≤
        (s.card : ℝ≥0∞) * ∑ i : s, K i (x, y) := by
    intro x y
    have hsq : ((∑ i : s, g' i x) - (∑ i : s, g' i y)) ^ 2 ≤
        (s.card : ℝ) * ∑ i : s, (g' i x - g' i y) ^ 2 := by
      rw [← Finset.sum_sub_distrib, ← hcard]
      exact sq_sum_le_card_mul_sum_sq
    have hdiv : ((∑ i : s, g' i x) - (∑ i : s, g' i y)) ^ 2 / ‖x - y‖ ^ α ≤
        (s.card : ℝ) * ∑ i : s, ((g' i x - g' i y) ^ 2 / ‖x - y‖ ^ α) := by
      have hden : 0 ≤ ‖x - y‖ ^ α := Real.rpow_nonneg (norm_nonneg _) α
      calc
        ((∑ i : s, g' i x) - (∑ i : s, g' i y)) ^ 2 / ‖x - y‖ ^ α
          ≤ ((s.card : ℝ) * ∑ i : s, (g' i x - g' i y) ^ 2) / ‖x - y‖ ^ α :=
            div_le_div_of_nonneg_right hsq hden
        _ = (s.card : ℝ) * ((∑ i : s, (g' i x - g' i y) ^ 2) / ‖x - y‖ ^ α) :=
            mul_div_assoc _ _ _
        _ = (s.card : ℝ) * ∑ i : s, ((g' i x - g' i y) ^ 2 / ‖x - y‖ ^ α) := by
            rw [Finset.sum_div]
    calc
      ENNReal.ofReal (((∑ i : s, g' i x) - (∑ i : s, g' i y)) ^ 2 / ‖x - y‖ ^ α)
        ≤ ENNReal.ofReal ((s.card : ℝ) * ∑ i : s, ((g' i x - g' i y) ^ 2 / ‖x - y‖ ^ α)) :=
          ENNReal.ofReal_le_ofReal hdiv
      _ = ENNReal.ofReal (s.card : ℝ) *
            ENNReal.ofReal (∑ i : s, ((g' i x - g' i y) ^ 2 / ‖x - y‖ ^ α)) :=
          ENNReal.ofReal_mul (Nat.cast_nonneg s.card)
      _ = (s.card : ℝ≥0∞) * ∑ i : s, K i (x, y) := by
          rw [ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun i _ ↦
            div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) α)]
  rw [boundarySlobodeckijEnergy_def]
  calc
    ∫⁻ x, (∫⁻ y, ENNReal.ofReal
        (((∑ i : s, g' i x) - (∑ i : s, g' i y)) ^ 2 / ‖x - y‖ ^ α) ∂μ) ∂μ
      ≤ ∫⁻ x, (∫⁻ y, ((s.card : ℝ≥0∞) * ∑ i : s, K i (x, y)) ∂μ) ∂μ :=
        lintegral_mono fun x ↦ lintegral_mono fun y ↦ hpt x y
    _ = ∫⁻ x, ((s.card : ℝ≥0∞) * ∑ i : s, ∫⁻ y, K i (x, y) ∂μ) ∂μ := by
        refine lintegral_congr fun x ↦ ?_
        rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top s.card),
          lintegral_finsetSum (f := fun i y ↦ K i (x, y)) Finset.univ fun i _ ↦
            (hK_meas i).comp (measurable_const.prodMk measurable_id)]
    _ = (s.card : ℝ≥0∞) * ∑ i : s, ∫⁻ x, (∫⁻ y, K i (x, y) ∂μ) ∂μ := by
        rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top s.card),
          lintegral_finsetSum Finset.univ fun i _ ↦ hinner_meas i]
    _ = (s.card : ℝ≥0∞) * ∑ i : s, boundarySlobodeckijEnergy Ω σ hσ0 hσ1 (g' i) := by
        simp_rw [boundarySlobodeckijEnergy_def]; rfl

/-- Subadditivity of `PaperLib.boundarySlobodeckijEnergy` under binary addition, assuming finite
boundary surface measure. -/
theorem boundarySlobodeckijEnergy_add_le {Ω : Set (WithLp 2 (ℝ × E))} {σ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hfin : frontierSurfaceMeasure Ω Set.univ < ⊤)
    {g₁ g₂ : WithLp 2 (ℝ × E) → ℝ}
    (hg₁ : AEMeasurable g₁ (frontierSurfaceMeasure Ω))
    (hg₂ : AEMeasurable g₂ (frontierSurfaceMeasure Ω)) :
    boundarySlobodeckijEnergy Ω σ hσ0 hσ1 (g₁ + g₂) ≤
      2 * boundarySlobodeckijEnergy Ω σ hσ0 hσ1 g₁ +
        2 * boundarySlobodeckijEnergy Ω σ hσ0 hσ1 g₂ := by
  let g : Bool → WithLp 2 (ℝ × E) → ℝ := fun b ↦ cond b g₁ g₂
  have hsum : (g₁ + g₂ : WithLp 2 (ℝ × E) → ℝ) = fun x ↦ ∑ b ∈ Finset.univ, g b x := by
    ext x
    simp [g]
  rw [hsum]
  have hle := boundarySlobodeckijEnergy_finset_sum_le hσ0 hσ1 hfin (Finset.univ : Finset Bool) g
    (fun b _ ↦ by cases b <;> simpa [g] using ‹_›)
  simpa [g, mul_add, add_comm] using hle

/-- The linear subspace `H^{1/2}(∂Ω)` inside `L²(∂Ω)` consisting of functions with finite
boundary Slobodeckij energy, when `frontierSurfaceMeasure Ω` is finite. -/
def boundaryHHalfSubmodule {Ω : Set (WithLp 2 (ℝ × E))}
    (hfin : frontierSurfaceMeasure Ω Set.univ < ⊤) :
    Submodule ℝ (Lp ℝ 2 (frontierSurfaceMeasure Ω)) where
  carrier := {g | MemBoundaryHsScale Ω (1 / 2) (by norm_num) (by norm_num) g}
  zero_mem' := memBoundaryHsScale_zero Ω (1 / 2) (by norm_num) (by norm_num)
  add_mem' := fun {g₁ g₂} hg₁ hg₂ ↦ by
    rw [Set.mem_ofPred_eq, memBoundaryHsScale_iff,
      boundarySlobodeckijEnergy_congr_ae (Lp.coeFn_add g₁ g₂)]
    refine ne_top_of_le_ne_top ?_
      (boundarySlobodeckijEnergy_add_le (by norm_num) (by norm_num) hfin
        (Lp.aestronglyMeasurable g₁).aemeasurable (Lp.aestronglyMeasurable g₂).aemeasurable)
    exact ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top (memBoundaryHsScale_iff.1 hg₁),
       ENNReal.mul_ne_top ENNReal.ofNat_ne_top (memBoundaryHsScale_iff.1 hg₂)⟩
  smul_mem' := fun c _ hg ↦ hg.smul c

/-- Membership in `TauCeti.boundaryHHalfSubmodule` is equivalent to `PaperLib.MemBoundaryHsScale`
at exponent `1 / 2`. -/
@[simp] theorem mem_boundaryHHalfSubmodule_iff {Ω : Set (WithLp 2 (ℝ × E))}
    (hfin : frontierSurfaceMeasure Ω Set.univ < ⊤)
    (g : Lp ℝ 2 (frontierSurfaceMeasure Ω)) :
    g ∈ boundaryHHalfSubmodule hfin ↔
      MemBoundaryHsScale Ω (1 / 2) (by norm_num) (by norm_num) g := by rfl

/-! ### Single-chart and global forward trace bounds -/

section ForwardTrace

variable [Nontrivial E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem norm_snd_sub_le_of_affineIsometryEquiv
    (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (x y : WithLp 2 (ℝ × E)) :
    ‖(e x).snd - (e y).snd‖ ≤ ‖x - y‖ := by
  have h1 : ‖(e x).snd - (e y).snd‖ ≤ ‖e x - e y‖ := by
    have hsub : (e x).snd - (e y).snd = WithLp.sndL 2 ℝ ℝ E (e x - e y) := rfl
    rw [hsub]
    calc
      ‖WithLp.sndL 2 ℝ ℝ E (e x - e y)‖
        ≤ ‖WithLp.sndL 2 ℝ ℝ E‖ * ‖e x - e y‖ := (WithLp.sndL 2 ℝ ℝ E).le_opNorm _
      _ ≤ 1 * ‖e x - e y‖ :=
          mul_le_mul_of_nonneg_right (WithLp.norm_sndL_le_one 2 ℝ ℝ E) (norm_nonneg _)
      _ = ‖e x - e y‖ := one_mul _
  have h2 : ‖e x - e y‖ = ‖x - y‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, e.isometry.dist_eq]
  exact h1.trans_eq h2

omit [Nontrivial E] in
private theorem lintegral_frontier_patch_pushforward_le
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : Ω.IsLipschitzChartWith L e φ a b)
    (f : Lp ℝ 2 (volume : Measure E)) :
    ∫⁻ x in frontier Ω ∩ e ⁻¹' normalCylinder a b,
      (∫⁻ y in frontier Ω ∩ e ⁻¹' normalCylinder a b,
        ENNReal.ofReal ((f (e x).snd - f (e y).snd) ^ 2 / ‖x - y‖ ^ ((finrank ℝ E : ℝ) + 1))
        ∂frontierSurfaceMeasure Ω) ∂frontierSurfaceMeasure Ω ≤
      (((L + 1 : ℝ≥0) : ℝ≥0∞) ^ (2 * finrank ℝ E)) * flatSlobodeckijEnergy f := by
  let P : Set (WithLp 2 (ℝ × E)) := frontier Ω ∩ e ⁻¹' normalCylinder a b
  let d : ℕ := finrank ℝ E
  let α : ℝ := (d : ℝ) + 1
  let μ := frontierSurfaceMeasure Ω
  let ν : Measure (WithLp 2 (ℝ × E)) := (μHE[d] : Measure (WithLp 2 (ℝ × E))).restrict P
  have hμP : μ.restrict P = ν := Measure.restrict_restrict_of_subset inter_subset_left
  rw [hμP]
  let f₀ : E → ℝ := (Lp.aestronglyMeasurable f).mk f
  have hf₀_meas : Measurable f₀ := (Lp.aestronglyMeasurable f).measurable_mk
  have hf₀_ae : (f : E → ℝ) =ᵐ[volume] f₀ := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hf₀_patch : (fun x ↦ f (e x).snd) =ᵐ[ν] (fun x ↦ f₀ (e x).snd) :=
    h.ae_restrict_frontier_inter_iff.2 (ae_restrict_of_ae hf₀_ae)
  have hcongr :
      ∫⁻ x, (∫⁻ y, ENNReal.ofReal ((f (e x).snd - f (e y).snd) ^ 2 / ‖x - y‖ ^ α) ∂ν) ∂ν =
      ∫⁻ x, (∫⁻ y, ENNReal.ofReal ((f₀ (e x).snd - f₀ (e y).snd) ^ 2 / ‖x - y‖ ^ α) ∂ν) ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [hf₀_patch] with x hx
    refine lintegral_congr_ae ?_
    filter_upwards [hf₀_patch] with y hy
    rw [hx, hy]
  rw [hcongr, flatSlobodeckijEnergy_congr_ae hf₀_ae]
  let π : WithLp 2 (ℝ × E) → E := fun x ↦ (e x).snd
  have hπ_meas : Measurable π := e.measurable_snd_apply
  let F : E × E → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal ((f₀ p.1 - f₀ p.2) ^ 2 / ‖p.1 - p.2‖ ^ α)
  have hF_meas : Measurable F :=
    (((hf₀_meas.comp measurable_fst).sub (hf₀_meas.comp measurable_snd)).pow_const 2
      |>.div ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const α)
      |>.ennreal_ofReal)
  have hF_outer : Measurable (fun u : E ↦ ∫⁻ v : E, F (u, v) ∂volume) :=
    hF_meas.lintegral_prod_right'
  have hpt : ∀ x y : WithLp 2 (ℝ × E),
      ENNReal.ofReal ((f₀ (π x) - f₀ (π y)) ^ 2 / ‖x - y‖ ^ α) ≤ F (π x, π y) := by
    intro x y
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hxy : π x = π y
    · simp [hxy]
    · have hpos : 0 < ‖π x - π y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
      have hle : ‖π x - π y‖ ≤ ‖x - y‖ := norm_snd_sub_le_of_affineIsometryEquiv e x y
      have hα : 0 ≤ α := by positivity
      exact div_le_div_of_nonneg_left (sq_nonneg _)
        (Real.rpow_pos_of_pos hpos α) (Real.rpow_le_rpow hpos.le hle hα)
  have hmap : ν.map π ≤ ((L + 1 : ℝ≥0) : ℝ≥0∞) ^ d • (volume : Measure E) :=
    h.map_snd_euclideanHausdorffMeasure_frontier_inter_le
  let c : ℝ≥0∞ := ((L + 1 : ℝ≥0) : ℝ≥0∞) ^ d
  have hc_ne_top : c ≠ ⊤ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  calc
    ∫⁻ x, (∫⁻ y, ENNReal.ofReal ((f₀ (π x) - f₀ (π y)) ^ 2 / ‖x - y‖ ^ α) ∂ν) ∂ν
      ≤ ∫⁻ x, (∫⁻ y, F (π x, π y) ∂ν) ∂ν :=
        lintegral_mono fun x ↦ lintegral_mono fun y ↦ hpt x y
    _ = ∫⁻ x, (∫⁻ v, F (π x, v) ∂(ν.map π)) ∂ν := by
        refine lintegral_congr fun x ↦ ?_
        exact (lintegral_map (hF_meas.comp (measurable_const.prodMk measurable_id)) hπ_meas).symm
    _ ≤ ∫⁻ x, (∫⁻ v, F (π x, v) ∂(c • (volume : Measure E))) ∂ν :=
        lintegral_mono fun x ↦ lintegral_mono' hmap le_rfl
    _ = ∫⁻ x, (c * ∫⁻ v, F (π x, v) ∂volume) ∂ν := by
        refine lintegral_congr fun x ↦ ?_
        rw [lintegral_smul_measure, smul_eq_mul]
    _ = c * ∫⁻ x, (∫⁻ v, F (π x, v) ∂volume) ∂ν :=
        lintegral_const_mul' c _ hc_ne_top
    _ = c * ∫⁻ u, (∫⁻ v, F (u, v) ∂volume) ∂(ν.map π) := by
        rw [lintegral_map hF_outer hπ_meas]
    _ ≤ c * ∫⁻ u, (∫⁻ v, F (u, v) ∂volume) ∂(c • (volume : Measure E)) :=
        mul_le_mul' le_rfl (lintegral_mono' hmap le_rfl)
    _ = c * (c * flatSlobodeckijEnergy f₀) := by
        rw [lintegral_smul_measure, smul_eq_mul, flatSlobodeckijEnergy_def]
    _ = (((L + 1 : ℝ≥0) : ℝ≥0∞) ^ (2 * d)) * flatSlobodeckijEnergy f₀ := by
        rw [← mul_assoc, two_mul, pow_add]

private theorem exists_chart_forward_trace_energy_bound
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {ψ : WithLp 2 (ℝ × E) → ℝ} {M : ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W1p volume Ω 2,
      boundarySlobodeckijEnergy (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2) (by norm_num) (by norm_num)
        (W1p.lipschitzChartFrontierTrace (p := 2) ENNReal.ofNat_ne_top h ψ hψ hM hψM hgM hs u) ≤
        ENNReal.ofReal C * ENNReal.ofReal (‖u‖ ^ 2) := by
  let Ωs : Set (WithLp 2 (ℝ × E)) := (Ω : Set (WithLp 2 (ℝ × E)))
  let σ := frontierSurfaceMeasure Ωs
  let d : ℕ := finrank ℝ E
  let α : ℝ := (d : ℝ) + 1
  let U : Set (WithLp 2 (ℝ × E)) := e ⁻¹' normalCylinder a b
  let P : Set (WithLp 2 (ℝ × E)) := frontier Ωs ∩ U
  let K : Set (WithLp 2 (ℝ × E)) := tsupport ψ
  have hU_open : IsOpen U := (isOpen_normalCylinder a b).preimage e.continuous
  have hP_meas : MeasurableSet P := measurableSet_frontier_inter_preimage_normalCylinder Ωs e a b
  have hK_cpt : IsCompact K :=
    isCompact_of_isClosed_isBounded (isClosed_tsupport ψ)
      ((e.antilipschitzWith.isBounded_preimage (isBounded_normalCylinder a b)).subset hs)
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_dist_of_isCompact_subset_isOpen hK_cpt hU_open hs
  have hfin : σ Set.univ < ⊤ := frontierSurfaceMeasure_univ_lt_top hΩ hb
  let Tchart :=
    W1p.lipschitzChartFrontierTrace (p := 2) ENNReal.ofNat_ne_top h ψ hψ hM hψM hgM hs
  let C_loc : ℝ := ((L + 1 : ℝ) ^ (2 * d)) * halfSpaceTraceConst E * (2 * M * (1 + (L : ℝ))) ^ 2
  let C_off : ℝ := 2 * (δ ^ α)⁻¹ * (σ Set.univ).toReal * ‖Tchart‖ ^ 2
  have hC_loc_nonneg : 0 ≤ C_loc := by
    have htr := (halfSpaceTraceConst_pos (E := E)).le
    positivity
  have hC_off_nonneg : 0 ≤ C_off := by
    have hδp : 0 < δ ^ α := Real.rpow_pos_of_pos hδ α
    have hσ0 : 0 ≤ (σ Set.univ).toReal := ENNReal.toReal_nonneg
    positivity
  refine ⟨C_loc + C_off, add_nonneg hC_loc_nonneg hC_off_nonneg, fun u ↦ ?_⟩
  let g : Lp ℝ 2 σ := Tchart u
  let htr : Lp ℝ 2 (volume : Measure E) :=
    W1p.lipschitzChartTrace (p := 2) ENNReal.ofNat_ne_top h ψ hψ hM hψM hgM hs u
  have hg_ind : (g : WithLp 2 (ℝ × E) → ℝ) =ᵐ[σ] P.indicator (fun x ↦ htr (e x).snd) :=
    W1p.lipschitzChartFrontierTrace_ae_eq ENNReal.ofNat_ne_top h hψ hM hψM hgM hs u
  have hg_smul : (g : WithLp 2 (ℝ × E) → ℝ) =ᵐ[σ]
      fun x ↦ ψ x * W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u x := by
    have hcomp := W1p.lipschitzChartFrontierTrace_eq_frontierTrace_comp
      (p := 2) ENNReal.ofNat_ne_top hΩ hb h hψ hM hψM hgM hs
    have hgu : g = W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
        (W1p.contDiffSMul ψ hψ hM hψM hgM u) := by
      simpa only [g, Tchart, ContinuousLinearMap.comp_apply, W1p.contDiffSMulL_apply] using
        congrArg (fun F ↦ F u) hcomp
    rw [hgu]
    exact W1p.frontierTrace_contDiffSMul_ae ENNReal.ofNat_ne_top hΩ hb hψ hM hψM hgM u
  let htr₀ : E → ℝ := (Lp.aestronglyMeasurable htr).mk htr
  have hhtr₀_meas : Measurable htr₀ := (Lp.aestronglyMeasurable htr).measurable_mk
  have hhtr₀_ae : (htr : E → ℝ) =ᵐ[volume] htr₀ := (Lp.aestronglyMeasurable htr).ae_eq_mk
  have hhtr₀_patch : (fun x ↦ htr (e x).snd) =ᵐ[σ.restrict P] (fun x ↦ htr₀ (e x).snd) := by
    rw [show σ.restrict P = (μHE[d] : Measure (WithLp 2 (ℝ × E))).restrict P from
      Measure.restrict_restrict_of_subset inter_subset_left]
    exact h.ae_restrict_frontier_inter_iff.2 (ae_restrict_of_ae hhtr₀_ae)
  let g₂ : WithLp 2 (ℝ × E) → ℝ := (K ∩ P).indicator (fun x ↦ htr₀ (e x).snd)
  have hg₂_meas : Measurable g₂ :=
    (hhtr₀_meas.comp e.measurable_snd_apply).indicator
      ((isClosed_tsupport ψ).measurableSet.inter hP_meas)
  have hg_g₂ : (g : WithLp 2 (ℝ × E) → ℝ) =ᵐ[σ] g₂ := by
    have hpt_patch : ∀ᵐ x ∂σ, x ∈ P → htr (e x).snd = htr₀ (e x).snd :=
      (ae_restrict_iff' hP_meas).1 hhtr₀_patch
    filter_upwards [hg_ind, hg_smul, hpt_patch] with x hx1 hx2 hx3
    by_cases hxKP : x ∈ K ∩ P
    · simp only [g₂, indicator_of_mem hxKP, hx1, indicator_of_mem hxKP.2, hx3 hxKP.2]
    · simp only [g₂, indicator_of_notMem hxKP]
      by_cases hxK : x ∈ K
      · have hxP : x ∉ P := fun hP ↦ hxKP ⟨hxK, hP⟩
        rw [hx1, indicator_of_notMem hxP]
      · rw [hx2, image_eq_zero_of_notMem_tsupport hxK, zero_mul]
  have hnorm_g₂ : ∫⁻ x, ENNReal.ofReal ((g₂ x) ^ 2) ∂σ = ENNReal.ofReal (‖g‖ ^ 2) := by
    have hcongr : ∫⁻ x, ENNReal.ofReal ((g₂ x) ^ 2) ∂σ =
        ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂σ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hg_g₂] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    rw [hcongr]
    exact lintegral_ofReal_norm_sq_eq_ofReal_norm_sq g
  have hnorm_g_le : ‖g‖ ^ 2 ≤ ‖Tchart‖ ^ 2 * ‖u‖ ^ 2 := by
    have h1 : ‖g‖ ≤ ‖Tchart‖ * ‖u‖ := Tchart.le_opNorm u
    calc
      ‖g‖ ^ 2 ≤ (‖Tchart‖ * ‖u‖) ^ 2 := sq_le_sq' (by linarith [norm_nonneg g]) h1
      _ = ‖Tchart‖ ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ 2
  have hexp : (finrank ℝ E : ℝ) + 2 * ((1 : ℝ) / 2) = α := by dsimp only [α, d]; ring
  rw [boundarySlobodeckijEnergy_congr_ae hg_g₂, boundarySlobodeckijEnergy_def]
  simp_rw [hexp]
  let F : WithLp 2 (ℝ × E) × WithLp 2 (ℝ × E) → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal ((g₂ p.1 - g₂ p.2) ^ 2 / ‖p.1 - p.2‖ ^ α)
  have hF_meas : Measurable F :=
    (((hg₂_meas.comp measurable_fst).sub (hg₂_meas.comp measurable_snd)).pow_const 2
      |>.div ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const α)
      |>.ennreal_ofReal)
  have hfin_P : (σ.restrict P) Set.univ < ⊤ :=
    lt_of_le_of_lt (Measure.restrict_apply_le P Set.univ) hfin
  have hmeas_innerP : Measurable (fun x ↦ ∫⁻ y in P, F (x, y) ∂σ) :=
    measurable_lintegral_prod_right_of_isFinite hfin_P hF_meas
  have hsplit :
      ∫⁻ x, (∫⁻ y, F (x, y) ∂σ) ∂σ =
      (∫⁻ x in P, (∫⁻ y in P, F (x, y) ∂σ) ∂σ) +
      (∫⁻ x in P, (∫⁻ y in Pᶜ, F (x, y) ∂σ) ∂σ) +
      (∫⁻ x in Pᶜ, (∫⁻ y in P, F (x, y) ∂σ) ∂σ) +
      (∫⁻ x in Pᶜ, (∫⁻ y in Pᶜ, F (x, y) ∂σ) ∂σ) := by
    rw [← lintegral_add_compl _ hP_meas]
    have hsplit_inner : ∀ x, ∫⁻ y, F (x, y) ∂σ =
        (∫⁻ y in P, F (x, y) ∂σ) + (∫⁻ y in Pᶜ, F (x, y) ∂σ) :=
      fun x ↦ (lintegral_add_compl (fun y ↦ F (x, y)) hP_meas).symm
    simp_rw [hsplit_inner]
    rw [lintegral_add_left hmeas_innerP, lintegral_add_left hmeas_innerP, ← add_assoc]
  have hI_PP : ∫⁻ x in P, (∫⁻ y in P, F (x, y) ∂σ) ∂σ ≤
      ENNReal.ofReal C_loc * ENNReal.ofReal (‖u‖ ^ 2) := by
    have hg₂_P : g₂ =ᵐ[σ.restrict P] fun x ↦ htr (e x).snd := by
      filter_upwards [ae_restrict_of_ae (hg_g₂.symm.trans hg_ind),
        ae_restrict_mem hP_meas] with x hx hxP
      simpa [indicator_of_mem hxP] using hx
    have hcongr :
        ∫⁻ x in P, (∫⁻ y in P, F (x, y) ∂σ) ∂σ =
        ∫⁻ x in P, (∫⁻ y in P,
          ENNReal.ofReal ((htr (e x).snd - htr (e y).snd) ^ 2 / ‖x - y‖ ^ α) ∂σ) ∂σ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hg₂_P] with x hx
      refine lintegral_congr_ae ?_
      filter_upwards [hg₂_P] with y hy
      simp only [F, hx, hy]
    rw [hcongr]
    have hpush := lintegral_frontier_patch_pushforward_le h htr
    let v : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace 0) 2 :=
      W1p.normalEpigraphEquivL (φ := ⟨φ, h.lipschitzWith.continuous⟩) h.lipschitzWith
        (W1p.lipschitzChartLocalizeL h ψ hψ hM hψM hgM hs u)
    have htr_eq : htr = W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 v := by
      rw [show htr = W1p.lipschitzChartTrace (p := 2) ENNReal.ofNat_ne_top h ψ hψ hM hψM hgM hs u
        from rfl, W1p.lipschitzChartTrace_apply, W1p.normalEpigraphTrace_apply]
    have hgrad_le : ‖W1p.gradient v‖ ≤ 2 * M * (1 + (L : ℝ)) * ‖u‖ := by
      calc
        ‖W1p.gradient v‖ ≤ ‖v‖ := W1p.norm_gradient_le v
        _ ≤ (1 + (L : ℝ)) * ‖W1p.lipschitzChartLocalizeL h ψ hψ hM hψM hgM hs u‖ :=
            W1p.norm_normalEpigraphEquivL_le (φ := ⟨φ, h.lipschitzWith.continuous⟩)
              h.lipschitzWith _
        _ ≤ (1 + (L : ℝ)) * (2 * M * ‖u‖) :=
            mul_le_mul_of_nonneg_left
              (W1p.norm_lipschitzChartLocalizeL_le h hψ hM hψM hgM hs u) (by positivity)
        _ = 2 * M * (1 + (L : ℝ)) * ‖u‖ := by ring
    have hgrad_sq : ‖W1p.gradient v‖ ^ 2 ≤ (2 * M * (1 + (L : ℝ))) ^ 2 * ‖u‖ ^ 2 := by
      calc
        ‖W1p.gradient v‖ ^ 2 ≤ (2 * M * (1 + (L : ℝ)) * ‖u‖) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (W1p.gradient v)]) hgrad_le
        _ = (2 * M * (1 + (L : ℝ))) ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ 2
    have hflat : flatSlobodeckijEnergy htr ≤
        ENNReal.ofReal (halfSpaceTraceConst E * (2 * M * (1 + (L : ℝ))) ^ 2) *
          ENNReal.ofReal (‖u‖ ^ 2) := by
      rw [htr_eq]
      calc
        flatSlobodeckijEnergy (W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 v)
          ≤ ENNReal.ofReal (halfSpaceTraceConst E) * ENNReal.ofReal (‖W1p.gradient v‖ ^ 2) :=
            flatSlobodeckijEnergy_halfSpaceTrace_le v
        _ ≤ ENNReal.ofReal (halfSpaceTraceConst E) *
              ENNReal.ofReal ((2 * M * (1 + (L : ℝ))) ^ 2 * ‖u‖ ^ 2) :=
            mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hgrad_sq)
        _ = ENNReal.ofReal (halfSpaceTraceConst E * (2 * M * (1 + (L : ℝ))) ^ 2) *
              ENNReal.ofReal (‖u‖ ^ 2) := by
            rw [ENNReal.ofReal_mul (sq_nonneg _), ← mul_assoc,
              ← ENNReal.ofReal_mul (halfSpaceTraceConst_pos (E := E)).le]
    have hLcast : (((L + 1 : ℝ≥0) : ℝ≥0∞) ^ (2 * d)) = ENNReal.ofReal ((L + 1 : ℝ) ^ (2 * d)) := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (NNReal.coe_nonneg L) zero_le_one,
        ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_one, ENNReal.coe_add, ENNReal.coe_one]
    calc
      ∫⁻ x in P, (∫⁻ y in P,
          ENNReal.ofReal ((htr (e x).snd - htr (e y).snd) ^ 2 / ‖x - y‖ ^ α) ∂σ) ∂σ
        ≤ (((L + 1 : ℝ≥0) : ℝ≥0∞) ^ (2 * d)) * flatSlobodeckijEnergy htr := hpush
      _ ≤ ENNReal.ofReal ((L + 1 : ℝ) ^ (2 * d)) *
            (ENNReal.ofReal (halfSpaceTraceConst E * (2 * M * (1 + (L : ℝ))) ^ 2) *
              ENNReal.ofReal (‖u‖ ^ 2)) := by
          rw [hLcast]
          exact mul_le_mul' le_rfl hflat
      _ = ENNReal.ofReal C_loc * ENNReal.ofReal (‖u‖ ^ 2) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          simp only [C_loc, mul_assoc]
  have hI_PPc : ∫⁻ x in P, (∫⁻ y in Pᶜ, F (x, y) ∂σ) ∂σ ≤
      ENNReal.ofReal ((δ ^ α)⁻¹) * σ Set.univ * ENNReal.ofReal (‖g‖ ^ 2) := by
    have hinner : ∀ x, ∫⁻ y in Pᶜ, F (x, y) ∂σ ≤
        ENNReal.ofReal ((δ ^ α)⁻¹) * σ Set.univ * ENNReal.ofReal ((g₂ x) ^ 2) := by
      intro x
      have hae_y : ∀ᵐ y ∂σ.restrict Pᶜ,
          F (x, y) ≤ ENNReal.ofReal ((δ ^ α)⁻¹ * (g₂ x) ^ 2) := by
        filter_upwards [ae_restrict_mem hP_meas.compl,
          ae_restrict_of_ae (ae_restrict_mem isClosed_frontier.measurableSet)] with y hyPc hyF
        have hyU : y ∉ U := fun hU ↦ hyPc ⟨hyF, hU⟩
        have hgy : g₂ y = 0 := indicator_of_notMem (s := K ∩ P) (fun h ↦ hyPc h.2) _
        simp only [F, hgy, sub_zero]
        refine ENNReal.ofReal_le_ofReal ?_
        by_cases hxK : x ∈ K
        · have hdist : δ ≤ ‖x - y‖ := by
            rw [← dist_eq_norm]
            exact hsep x hxK y hyU
          have hpow : δ ^ α ≤ ‖x - y‖ ^ α :=
            Real.rpow_le_rpow hδ.le hdist (by positivity)
          have hδp : 0 < δ ^ α := Real.rpow_pos_of_pos hδ α
          calc
            (g₂ x) ^ 2 / ‖x - y‖ ^ α ≤ (g₂ x) ^ 2 / δ ^ α :=
              div_le_div_of_nonneg_left (sq_nonneg _) hδp hpow
            _ = (δ ^ α)⁻¹ * (g₂ x) ^ 2 := by rw [div_eq_inv_mul]
        · have hgx : g₂ x = 0 := indicator_of_notMem (s := K ∩ P) (fun h ↦ hxK h.1) _
          simp [hgx]
      calc
        ∫⁻ y in Pᶜ, F (x, y) ∂σ
          ≤ ∫⁻ _ in Pᶜ, ENNReal.ofReal ((δ ^ α)⁻¹ * (g₂ x) ^ 2) ∂σ := lintegral_mono_ae hae_y
        _ = ENNReal.ofReal ((δ ^ α)⁻¹ * (g₂ x) ^ 2) * σ Pᶜ := by
            rw [lintegral_const, Measure.restrict_apply_univ]
        _ ≤ ENNReal.ofReal ((δ ^ α)⁻¹ * (g₂ x) ^ 2) * σ Set.univ :=
            mul_le_mul' le_rfl (measure_mono (subset_univ Pᶜ))
        _ = ENNReal.ofReal ((δ ^ α)⁻¹) * σ Set.univ * ENNReal.ofReal ((g₂ x) ^ 2) := by
            rw [ENNReal.ofReal_mul (inv_nonneg.2 (Real.rpow_nonneg hδ.le α))]
            ring
    calc
      ∫⁻ x in P, (∫⁻ y in Pᶜ, F (x, y) ∂σ) ∂σ
        ≤ ∫⁻ x in P, (ENNReal.ofReal ((δ ^ α)⁻¹) * σ Set.univ * ENNReal.ofReal ((g₂ x) ^ 2)) ∂σ :=
          lintegral_mono hinner
      _ ≤ ∫⁻ x, (ENNReal.ofReal ((δ ^ α)⁻¹) * σ Set.univ * ENNReal.ofReal ((g₂ x) ^ 2)) ∂σ :=
          (lintegral_mono_set (subset_univ P)).trans_eq (setLIntegral_univ _)
      _ = ENNReal.ofReal ((δ ^ α)⁻¹) * σ Set.univ * ∫⁻ x, ENNReal.ofReal ((g₂ x) ^ 2) ∂σ :=
          lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne)
      _ = ENNReal.ofReal ((δ ^ α)⁻¹) * σ Set.univ * ENNReal.ofReal (‖g‖ ^ 2) := by
          rw [hnorm_g₂]
  have hI_PcP : ∫⁻ x in Pᶜ, (∫⁻ y in P, F (x, y) ∂σ) ∂σ ≤
      ENNReal.ofReal ((δ ^ α)⁻¹) * σ Set.univ * ENNReal.ofReal (‖g‖ ^ 2) := by
    have hae_x : ∀ᵐ x ∂σ.restrict Pᶜ,
        ∫⁻ y in P, F (x, y) ∂σ ≤ ENNReal.ofReal ((δ ^ α)⁻¹) * ENNReal.ofReal (‖g‖ ^ 2) := by
      filter_upwards [ae_restrict_mem hP_meas.compl,
        ae_restrict_of_ae (ae_restrict_mem isClosed_frontier.measurableSet)] with x hxPc hxF
      have hxU : x ∉ U := fun hU ↦ hxPc ⟨hxF, hU⟩
      have hgx : g₂ x = 0 := indicator_of_notMem (s := K ∩ P) (fun h ↦ hxPc h.2) _
      calc
        ∫⁻ y in P, F (x, y) ∂σ
          ≤ ∫⁻ y in P, ENNReal.ofReal ((δ ^ α)⁻¹ * (g₂ y) ^ 2) ∂σ := by
            refine lintegral_mono fun y ↦ ?_
            simp only [F, hgx, zero_sub, neg_sq]
            refine ENNReal.ofReal_le_ofReal ?_
            by_cases hyK : y ∈ K
            · have hdist : δ ≤ ‖x - y‖ := by
                rw [← dist_eq_norm, dist_comm]
                exact hsep y hyK x hxU
              have hpow : δ ^ α ≤ ‖x - y‖ ^ α :=
                Real.rpow_le_rpow hδ.le hdist (by positivity)
              have hδp : 0 < δ ^ α := Real.rpow_pos_of_pos hδ α
              calc
                (g₂ y) ^ 2 / ‖x - y‖ ^ α ≤ (g₂ y) ^ 2 / δ ^ α :=
                  div_le_div_of_nonneg_left (sq_nonneg _) hδp hpow
                _ = (δ ^ α)⁻¹ * (g₂ y) ^ 2 := by rw [div_eq_inv_mul]
            · have hgy : g₂ y = 0 := indicator_of_notMem (s := K ∩ P) (fun h ↦ hyK h.1) _
              simp [hgy]
        _ ≤ ∫⁻ y, ENNReal.ofReal ((δ ^ α)⁻¹ * (g₂ y) ^ 2) ∂σ :=
            (lintegral_mono_set (subset_univ P)).trans_eq (setLIntegral_univ _)
        _ = ENNReal.ofReal ((δ ^ α)⁻¹) * ∫⁻ y, ENNReal.ofReal ((g₂ y) ^ 2) ∂σ := by
            simp_rw [ENNReal.ofReal_mul (inv_nonneg.2 (Real.rpow_nonneg hδ.le α))]
            exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal ((δ ^ α)⁻¹) * ENNReal.ofReal (‖g‖ ^ 2) := by
            rw [hnorm_g₂]
    calc
      ∫⁻ x in Pᶜ, (∫⁻ y in P, F (x, y) ∂σ) ∂σ
        ≤ ∫⁻ _ in Pᶜ, (ENNReal.ofReal ((δ ^ α)⁻¹) * ENNReal.ofReal (‖g‖ ^ 2)) ∂σ :=
          lintegral_mono_ae hae_x
      _ = ENNReal.ofReal ((δ ^ α)⁻¹) * ENNReal.ofReal (‖g‖ ^ 2) * σ Pᶜ := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ENNReal.ofReal ((δ ^ α)⁻¹) * ENNReal.ofReal (‖g‖ ^ 2) * σ Set.univ :=
          mul_le_mul' le_rfl (measure_mono (subset_univ Pᶜ))
      _ = ENNReal.ofReal ((δ ^ α)⁻¹) * σ Set.univ * ENNReal.ofReal (‖g‖ ^ 2) := by ring
  have hI_PcPc : ∫⁻ x in Pᶜ, (∫⁻ y in Pᶜ, F (x, y) ∂σ) ∂σ = 0 := by
    have hfin_Pc : (σ.restrict Pᶜ) Set.univ < ⊤ :=
      lt_of_le_of_lt (Measure.restrict_apply_le Pᶜ Set.univ) hfin
    refine (lintegral_eq_zero_iff'
      (measurable_lintegral_prod_right_of_isFinite hfin_Pc hF_meas).aemeasurable).2 ?_
    filter_upwards [ae_restrict_mem hP_meas.compl] with x hxPc
    have hgx : g₂ x = 0 := indicator_of_notMem (s := K ∩ P) (fun h ↦ hxPc h.2) _
    refine (lintegral_eq_zero_iff'
      (hF_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable).2 ?_
    filter_upwards [ae_restrict_mem hP_meas.compl] with y hyPc
    have hgy : g₂ y = 0 := indicator_of_notMem (s := K ∩ P) (fun h ↦ hyPc h.2) _
    simp [F, hgx, hgy]
  have hI_off :
      (∫⁻ x in P, (∫⁻ y in Pᶜ, F (x, y) ∂σ) ∂σ) +
      (∫⁻ x in Pᶜ, (∫⁻ y in P, F (x, y) ∂σ) ∂σ) ≤
      ENNReal.ofReal C_off * ENNReal.ofReal (‖u‖ ^ 2) := by
    calc
      (∫⁻ x in P, (∫⁻ y in Pᶜ, F (x, y) ∂σ) ∂σ) +
        (∫⁻ x in Pᶜ, (∫⁻ y in P, F (x, y) ∂σ) ∂σ)
        ≤ ENNReal.ofReal ((δ ^ α)⁻¹) * σ Set.univ * ENNReal.ofReal (‖g‖ ^ 2) +
          ENNReal.ofReal ((δ ^ α)⁻¹) * σ Set.univ * ENNReal.ofReal (‖g‖ ^ 2) :=
          add_le_add hI_PPc hI_PcP
      _ = ENNReal.ofReal (2 * (δ ^ α)⁻¹ * (σ Set.univ).toReal) * ENNReal.ofReal (‖g‖ ^ 2) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hfin.ne]
          ring
      _ ≤ ENNReal.ofReal (2 * (δ ^ α)⁻¹ * (σ Set.univ).toReal) *
            ENNReal.ofReal (‖Tchart‖ ^ 2 * ‖u‖ ^ 2) :=
          mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hnorm_g_le)
      _ = ENNReal.ofReal C_off * ENNReal.ofReal (‖u‖ ^ 2) := by
          rw [ENNReal.ofReal_mul (sq_nonneg _), ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity)]
  rw [show ∫⁻ x, (∫⁻ y, ENNReal.ofReal ((g₂ x - g₂ y) ^ 2 / ‖x - y‖ ^ α) ∂σ) ∂σ =
      ∫⁻ x, (∫⁻ y, F (x, y) ∂σ) ∂σ from rfl, hsplit, hI_PcPc, add_zero, add_assoc]
  calc
    (∫⁻ x in P, (∫⁻ y in P, F (x, y) ∂σ) ∂σ) +
      ((∫⁻ x in P, (∫⁻ y in Pᶜ, F (x, y) ∂σ) ∂σ) +
       (∫⁻ x in Pᶜ, (∫⁻ y in P, F (x, y) ∂σ) ∂σ))
      ≤ ENNReal.ofReal C_loc * ENNReal.ofReal (‖u‖ ^ 2) +
        ENNReal.ofReal C_off * ENNReal.ofReal (‖u‖ ^ 2) := add_le_add hI_PP hI_off
    _ = ENNReal.ofReal (C_loc + C_off) * ENNReal.ofReal (‖u‖ ^ 2) := by
        rw [← add_mul, ENNReal.ofReal_add hC_loc_nonneg hC_off_nonneg]

private theorem exists_forward_trace_energy_bound
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ C_E : ℝ, 0 ≤ C_E ∧ ∀ u : W1p volume Ω 2,
      boundarySlobodeckijEnergy (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2) (by norm_num) (by norm_num)
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u) ≤
        ENNReal.ofReal C_E * ENNReal.ofReal (‖u‖ ^ 2) := by
  have hfin : frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E))) Set.univ < ⊤ :=
    frontierSurfaceMeasure_univ_lt_top hΩ hb
  obtain ⟨t, e, φ, a, b, ψ₀, ψ, M, hchart, ⟨-, -, hψ₀Ω⟩, hψ, hsum⟩ :=
    hΩ.exists_lipschitzChart_cutoffs hb
  choose hψ_cd hM hψM hgM hs using hψ
  have hsumF : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))), ∑ i : t, ψ i x = 1 := by
    intro x hx
    have hx₀ : ψ₀ x = 0 := image_eq_zero_of_notMem_tsupport fun hxs ↦
      (Ω.isOpen.frontier_eq ▸ hx).2 (hψ₀Ω hxs)
    rw [← hsum x (frontier_subset_closure hx), hx₀, zero_add]
  let T : t → W1p volume Ω 2 →L[ℝ] Lp ℝ 2 (frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E)))) :=
    fun i ↦ W1p.lipschitzChartFrontierTrace (p := 2) ENNReal.ofNat_ne_top (hchart i) (ψ i)
      (hψ_cd i) (hM i) (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i)
  have hT_eq : ∑ i : t, T i = W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb := by
    refine W1p.eq_frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb (∑ i : t, T i) fun χ ↦ ?_
    exact W1p.sum_lipschitzChartFrontierTrace_ae_eq_of_continuousOn (p := 2) ENNReal.ofNat_ne_top
      hchart hψ_cd hM (fun i x _ ↦ hψM i x) (fun i x _ ↦ hgM i x) hs hsumF
      χ.continuous.continuousOn (W1p.value_restrictL_ofTestFunctionₗ_ae le_top χ)
  choose C hC_nonneg hC_bound using fun i : t ↦
    exists_chart_forward_trace_energy_bound hΩ hb (hchart i) (hψ_cd i) (hM i)
      (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i)
  refine ⟨(Fintype.card t : ℝ) * ∑ i : t, C i,
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ ↦ hC_nonneg i), fun u ↦ ?_⟩
  have hsum_ae :
      (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u : WithLp 2 (ℝ × E) → ℝ) =ᵐ[
        frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E)))]
      fun x ↦ ∑ i : t, T i u x := by
    rw [← hT_eq, sum_apply]
    filter_upwards [Lp.coeFn_finsetSum (Finset.univ : Finset t) (fun i ↦ T i u)] with x hx
    simpa only [Finset.sum_apply] using hx
  rw [boundarySlobodeckijEnergy_congr_ae hsum_ae]
  calc
    boundarySlobodeckijEnergy (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2) (by norm_num) (by norm_num)
        (fun x ↦ ∑ i : t, T i u x)
      ≤ ((Finset.univ : Finset t).card : ℝ≥0∞) *
          ∑ i : t, boundarySlobodeckijEnergy (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2)
            (by norm_num) (by norm_num) (T i u) :=
        boundarySlobodeckijEnergy_finset_sum_le (by norm_num) (by norm_num) hfin Finset.univ
          (fun i ↦ (T i u : _ → ℝ)) (fun i _ ↦ (Lp.aestronglyMeasurable (T i u)).aemeasurable)
    _ ≤ (Fintype.card t : ℝ≥0∞) *
          ∑ i : t, ENNReal.ofReal (C i) * ENNReal.ofReal (‖u‖ ^ 2) := by
        rw [Finset.card_univ]
        exact mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ ↦ hC_bound i u)
    _ = ENNReal.ofReal ((Fintype.card t : ℝ) * ∑ i : t, C i) * ENNReal.ofReal (‖u‖ ^ 2) := by
        rw [← Finset.sum_mul, ← mul_assoc,
          ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hC_nonneg i),
          ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

/-- **Global forward `H¹(Ω) → H^{1/2}(∂Ω)` trace bound on a bounded Lipschitz domain.** -/
theorem exists_forward_trace_bound
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ Ctr : ℝ, 0 < Ctr ∧ ∀ u : W1p volume Ω 2,
      MemBoundaryHsScale (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2) (by norm_num) (by norm_num)
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u) ∧
      boundaryHsScaleNorm (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2) (by norm_num) (by norm_num)
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u) ≤ Ctr * ‖u‖ := by
  obtain ⟨C_E, hC_E_nonneg, hE⟩ := exists_forward_trace_energy_bound hΩ hb
  let Top := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
  let Ctr : ℝ := Real.sqrt (‖Top‖ ^ 2 + C_E + 1)
  have hCtr_pos : 0 < Ctr := Real.sqrt_pos.2 (by positivity)
  refine ⟨Ctr, hCtr_pos, fun u ↦ ?_⟩
  have henergy_le := hE u
  have hmem : MemBoundaryHsScale (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2) (by norm_num) (by norm_num)
      (Top u) :=
    memBoundaryHsScale_iff.2 (ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) henergy_le)
  refine ⟨hmem, ?_⟩
  have htoReal :
      (boundarySlobodeckijEnergy (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2)
        (by norm_num) (by norm_num) (Top u)).toReal ≤ C_E * ‖u‖ ^ 2 := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) henergy_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_E_nonneg,
      ENNReal.toReal_ofReal (sq_nonneg _)] at h1
  have hL2_sq : ‖Top u‖ ^ 2 ≤ ‖Top‖ ^ 2 * ‖u‖ ^ 2 := by
    have h1 : ‖Top u‖ ≤ ‖Top‖ * ‖u‖ := Top.le_opNorm u
    calc
      ‖Top u‖ ^ 2 ≤ (‖Top‖ * ‖u‖) ^ 2 := sq_le_sq' (by linarith [norm_nonneg (Top u)]) h1
      _ = ‖Top‖ ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ 2
  rw [boundaryHsScaleNorm_def]
  calc
    Real.sqrt (‖Top u‖ ^ 2 +
        (boundarySlobodeckijEnergy (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2)
          (by norm_num) (by norm_num) (Top u)).toReal)
      ≤ Real.sqrt ((‖Top‖ ^ 2 + C_E + 1) * ‖u‖ ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        nlinarith [sq_nonneg ‖u‖]
    _ = Ctr * ‖u‖ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg u)]

end ForwardTrace

end BoundarySpace

end TauCeti
