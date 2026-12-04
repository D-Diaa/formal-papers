/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteVolume.TPFA.Mesh
public import PaperLib.NumericalAnalysis.FiniteVolume.TPFA.MeshCalculus

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# TPFA Diamond-Cell Discrete Gradient and Droniou--Eymard Rank-1 Reconstruction

Develops the diamond-cell finite-volume discrete gradient, face-diamond piecewise-constant
interpolation, and rank-1 adjusted test-function gradient reconstruction on admissible TPFA
polyhedral meshes (`PaperLib.NumericalAnalysis.TPFA.AdmissibleMesh`):

1. **Diamond geometry and domain integral splitting**:
   compactness, measurability, diameter bound `2 * M.meshSize`, null cell frontiers, and
   `setIntegral_domain_eq_sum_cell` / `setIntegral_domain_eq_sum_diamond`.
2. **Piecewise-constant cell, face-diamond, and diamond-gradient reconstructions**:
   `AdmissibleMesh.cellRecon`, `AdmissibleMesh.faceInterpSub`, `AdmissibleMesh.faceInterp`,
   `AdmissibleMesh.diamondGradVec`, `AdmissibleMesh.diamondGradOn`, `AdmissibleMesh.diamondGrad`
   with orientation independence, vanishing on Neumann diamonds, measurability/$L^p$ membership,
   exact face-interpolation integrals, and the exact $L^2$-norm identities
   $\int_\Omega \|G_{\mathcal{E}, S}(u)\|^2\,\mathrm{d}x
     = d \sum_{\sigma \in S} a_\sigma (u_{K_\sigma,\sigma} - u_{K_\sigma})^2$.
3. **Droniou--Eymard rank-1 adjusted test-function gradient reconstruction**:
   `AdmissibleMesh.cellSample`, `AdmissibleMesh.dirSample`, `AdmissibleMesh.rankOneGradVec`,
   `AdmissibleMesh.rankOneGradOn`, `AdmissibleMesh.rankOneGrad` with affine exactness, exact
   facewise/integral pairing identities against `diamondGradOn` and `faceInterp`, and uniform
   convergence to $\nabla \varphi$ as $\mathrm{size}_{\mathcal{T}} \to 0$.

Space-time weak $L^2 \to H^1$ / $V$ limit identification and concrete 2D Cartesian grid witnesses
live in the companion module `PaperLib.NumericalAnalysis.FiniteVolume.TPFA.DiamondWeakLimit`.

## Main declarations

* `PaperLib.NumericalAnalysis.TPFA.AdmissibleMesh.setIntegral_domain_eq_sum_cell`,
  `AdmissibleMesh.setIntegral_domain_eq_sum_diamond`
* `PaperLib.NumericalAnalysis.TPFA.AdmissibleMesh.cellRecon`,
  `AdmissibleMesh.faceInterpSub`, `AdmissibleMesh.faceInterp`,
  `AdmissibleMesh.diamondGradVec`, `AdmissibleMesh.diamondGradOn`, `AdmissibleMesh.diamondGrad`
* `PaperLib.NumericalAnalysis.TPFA.AdmissibleMesh.setIntegral_faceInterpSub_eq_sum`,
  `AdmissibleMesh.setIntegral_sq_faceInterpSub_eq_sum`,
  `AdmissibleMesh.setIntegral_abs_faceInterpSub_eq_sum`,
  `AdmissibleMesh.setIntegral_norm_sq_diamondGradOn`,
  `AdmissibleMesh.setIntegral_norm_sq_diamondGrad`,
  `AdmissibleMesh.setIntegral_norm_sq_diamondGrad_split`
* `PaperLib.NumericalAnalysis.TPFA.AdmissibleMesh.cellSample`, `AdmissibleMesh.dirSample`,
  `AdmissibleMesh.rankOneGradVec`, `AdmissibleMesh.rankOneGradOn`, `AdmissibleMesh.rankOneGrad`,
  `AdmissibleMesh.sum_volume_real_diamond_inner_diamondGradVec_rankOneGradVec`,
  `AdmissibleMesh.setIntegral_weighted_inner_diamondGradOn_rankOneGradOn`,
  `AdmissibleMesh.setIntegral_inner_diamondGradOn_rankOneGradOn`,
  `AdmissibleMesh.setIntegral_faceInterp_inner_diamondGrad_const`,
  `AdmissibleMesh.rankOneGradVec_affine`,
  `AdmissibleMesh.norm_rankOneGradVec_sub_gradient_le`,
  `AdmissibleMesh.tendsto_rankOneGrad_uniform`
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

namespace PaperLib.NumericalAnalysis.TPFA

/-! ### Private Measure and $L^2$ Helpers -/

section PrivateHelpers

private lemma integrable_inner_of_memLp {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : α → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun x ↦ ⟪f x, g x⟫) μ :=
  (hf.norm.integrable_mul hg.norm).mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (f x) (g x))

private lemma integrable_norm_sq_of_memLp {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : α → E} (hf : MemLp f 2 μ) : Integrable (fun x ↦ ‖f x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf

end PrivateHelpers

/-! ### 1. Diamond Geometry and Domain Integral Splitting -/

namespace AdmissibleMesh

section DiamondGeometry

variable {d : ℕ} {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}

/-- Every half-diamond `M.halfDiamond K σ` is compact. -/
theorem isCompact_halfDiamond (M : AdmissibleMesh d Ω ΓD ΓN) (K : M.Cell) (σ : M.Face) :
    IsCompact (M.halfDiamond K σ) := by
  rw [M.halfDiamond_def]; exact isCompact_cone (M.center K) (M.isCompact_face σ)

/-- Every diamond `M.diamond σ` is compact. -/
theorem isCompact_diamond (M : AdmissibleMesh d Ω ΓD ΓN) (σ : M.Face) :
    IsCompact (M.diamond σ) := by
  rw [M.diamond_def]
  exact (M.incidentCells σ).isCompact_biUnion fun K _ ↦ M.isCompact_halfDiamond K σ

/-- Every diamond `M.diamond σ` is Borel measurable. -/
theorem measurableSet_diamond (M : AdmissibleMesh d Ω ΓD ΓN) (σ : M.Face) :
    MeasurableSet (M.diamond σ) :=
  (M.isCompact_diamond σ).measurableSet

/-- Every diamond `M.diamond σ` has strictly positive finite Lebesgue measure. -/
theorem volume_real_diamond_pos (M : AdmissibleMesh d Ω ΓD ΓN) (σ : M.Face) :
    0 < volume.real (M.diamond σ) := by
  rw [M.volume_real_diamond σ]
  exact div_pos (mul_pos (M.faceMeasure_pos σ) (M.distFace_pos σ)) (Nat.cast_pos.2 M.dim_pos)

/-- Every diamond `M.diamond σ` is contained in `closure Ω`. -/
theorem diamond_subset_closure (M : AdmissibleMesh d Ω ΓD ΓN) (σ : M.Face) :
    M.diamond σ ⊆ closure Ω := by
  rw [M.diamond_def, ← M.iUnion_closure_cell]
  exact iUnion₂_subset fun K hK ↦
    (M.halfDiamond_subset_closure_cell (M.mem_incidentCells_iff.1 hK)).trans
      (subset_iUnion (fun C : M.Cell ↦ closure (M.cell C)) K)

/-- The closed diamonds cover `closure Ω`. -/
theorem iUnion_diamond_eq_closure (M : AdmissibleMesh d Ω ΓD ΓN) :
    (⋃ σ : M.Face, M.diamond σ) = closure Ω := by
  refine subset_antisymm (iUnion_subset M.diamond_subset_closure) fun x hx ↦ ?_
  rw [← M.iUnion_closure_cell] at hx
  obtain ⟨K, hxK⟩ := mem_iUnion.1 hx
  rw [← M.iUnion_halfDiamond_eq_closure_cell K] at hxK
  obtain ⟨σ, hσK, hxσ⟩ := mem_iUnion₂.1 hxK
  exact mem_iUnion.2 ⟨σ, M.diamond_def σ ▸ mem_biUnion (M.mem_incidentCells_iff.2 hσK) hxσ⟩

/-- Every face `M.face σ` is contained in its diamond `M.diamond σ`. -/
theorem face_subset_diamond (M : AdmissibleMesh d Ω ΓD ΓN) (σ : M.Face) :
    M.face σ ⊆ M.diamond σ := fun y hy ↦
  M.diamond_def σ ▸ mem_biUnion (M.faceCell_mem_incidentCells σ)
    ⟨1, ⟨zero_le_one, le_rfl⟩, y, hy, by simp⟩

/-- Any two points in `M.diamond σ` are at distance at most `2 * M.meshSize`. -/
theorem dist_le_two_mul_meshSize_of_mem_diamond (M : AdmissibleMesh d Ω ΓD ΓN) {σ : M.Face}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ M.diamond σ) (hy : y ∈ M.diamond σ) :
    dist x y ≤ 2 * M.meshSize := by
  have hhalf {K : M.Cell} (hK : σ ∈ M.cellFaces K) {a b : EuclideanSpace ℝ (Fin d)}
      (ha : a ∈ M.halfDiamond K σ) (hb : b ∈ M.halfDiamond K σ) : dist a b ≤ M.meshSize :=
    (Metric.dist_le_diam_of_mem (M.cell_isBounded K).closure
      (M.halfDiamond_subset_closure_cell hK ha)
      (M.halfDiamond_subset_closure_cell hK hb)).trans
        ((Metric.diam_closure (s := M.cell K)).le.trans (M.diam_cell_le_meshSize K))
  rw [M.diamond_def] at hx hy
  obtain ⟨K, hK, hxK⟩ := mem_iUnion₂.1 hx
  obtain ⟨L, hL, hyL⟩ := mem_iUnion₂.1 hy
  obtain ⟨z, hz⟩ := M.face_nonempty σ
  have hzK : z ∈ M.halfDiamond K σ := ⟨1, ⟨zero_le_one, le_rfl⟩, z, hz, by simp⟩
  have hzL : z ∈ M.halfDiamond L σ := ⟨1, ⟨zero_le_one, le_rfl⟩, z, hz, by simp⟩
  calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
    _ ≤ M.meshSize + M.meshSize := add_le_add
        (hhalf (M.mem_incidentCells_iff.1 hK) hxK hzK)
        (hhalf (M.mem_incidentCells_iff.1 hL) hzL hyL)
    _ = 2 * M.meshSize := by ring

/-- The closure `closure Ω` of the meshed domain is compact. -/
theorem isCompact_closure_domain (M : AdmissibleMesh d Ω ΓD ΓN) :
    IsCompact (closure Ω) := by
  rw [← M.iUnion_closure_cell]; exact isCompact_iUnion M.isCompact_closure_cell

/-- `Ω` has finite Lebesgue measure `volume Ω < ⊤`. -/
theorem volume_domain_lt_top (M : AdmissibleMesh d Ω ΓD ΓN) : volume Ω < ⊤ :=
  (measure_mono subset_closure).trans_lt M.isCompact_closure_domain.measure_lt_top

/-- The frontier of every cell `M.cell K` is Lebesgue-null. -/
theorem volume_frontier_cell_eq_zero (M : AdmissibleMesh d Ω ΓD ΓN) (K : M.Cell) :
    volume (frontier (M.cell K)) = 0 := by
  rw [M.frontier_cell_eq K]
  refine (measure_biUnion_null_iff (M.cellFaces K).countable_toSet).2 fun σ _ ↦ ?_
  have hm : MeasurableSet
      {x : EuclideanSpace ℝ (Fin d) | ⟪x, M.faceNormal σ⟫ = M.faceOffset σ} :=
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
  refine measure_mono_null (M.face_subset_hyperplane σ) ?_
  rw [TauCeti.volume_eq_lintegral_volume_hyperplaneSection (M.faceNormal σ)
    (M.faceNormal_norm σ) hm.nullMeasurableSet]
  have hae : ∀ᵐ t : ℝ ∂volume, t ≠ M.faceOffset σ := by
    rw [ae_iff]; simp only [not_ne_iff, ofPred_eq_eq_singleton, Real.volume_singleton]
  refine (lintegral_congr_ae <| hae.mono fun t ht ↦ ?_).trans lintegral_zero
  have h0 : {y : (ℝ ∙ M.faceNormal σ)ᗮ |
      (y : EuclideanSpace ℝ (Fin d)) + t • M.faceNormal σ ∈
        {x | ⟪x, M.faceNormal σ⟫ = M.faceOffset σ}} = ∅ := by
    ext y
    simp [inner_add_left, real_inner_smul_left, M.faceNormal_norm σ,
      Submodule.mem_orthogonal_singleton_iff_inner_left.1 y.2, ht]
  change volume _ = 0; rw [h0, measure_empty]

/-- The set `closure Ω \ ⋃ K, M.cell K` is Lebesgue-null. -/
theorem volume_closure_sdiff_iUnion_cell_eq_zero (M : AdmissibleMesh d Ω ΓD ΓN) :
    volume (closure Ω \ ⋃ K : M.Cell, M.cell K) = 0 := by
  have hsub : closure Ω \ ⋃ K : M.Cell, M.cell K ⊆ ⋃ K : M.Cell, frontier (M.cell K) := by
    intro x hx; rw [← M.iUnion_closure_cell] at hx
    obtain ⟨K, hxK⟩ := mem_iUnion.1 hx.1
    exact mem_iUnion.2 ⟨K, hxK, fun hi ↦ hx.2 (mem_iUnion.2 ⟨K, interior_subset hi⟩)⟩
  exact measure_mono_null hsub (measure_iUnion_null M.volume_frontier_cell_eq_zero)

/-- `Ω` agrees up to a Lebesgue-null set with the union of all mesh cells. -/
theorem domain_ae_eq_iUnion_cell (M : AdmissibleMesh d Ω ΓD ΓN) :
    (Ω : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume] ⋃ K : M.Cell, M.cell K :=
  ae_eq_set.2 ⟨measure_mono_null (sdiff_subset_sdiff_left subset_closure)
      M.volume_closure_sdiff_iUnion_cell_eq_zero,
    by rw [sdiff_eq_empty.2 (iUnion_subset M.cell_subset), measure_empty]⟩

/-- `Ω` agrees up to a Lebesgue-null set with the union of all diamonds. -/
theorem domain_ae_eq_iUnion_diamond (M : AdmissibleMesh d Ω ΓD ΓN) :
    (Ω : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume] ⋃ σ : M.Face, M.diamond σ := by
  have hnull : volume (closure Ω \ Ω) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_right (iUnion_subset M.cell_subset))
      M.volume_closure_sdiff_iUnion_cell_eq_zero
  rw [M.iUnion_diamond_eq_closure]
  exact ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 subset_closure, measure_empty], hnull⟩

/-- Lebesgue integral over `Ω` splits as a sum over all cells `M.cell K`. -/
theorem setIntegral_domain_eq_sum_cell (M : AdmissibleMesh d Ω ΓD ΓN)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : IntegrableOn f Ω volume) :
    ∫ x in Ω, f x = ∑ K : M.Cell, ∫ x in M.cell K, f x := by
  have hae := M.domain_ae_eq_iUnion_cell
  rw [setIntegral_congr_set hae,
    integral_iUnion M.measurableSet_cell M.cell_pairwise_disjoint (hf.congr_set_ae hae.symm),
    tsum_fintype]

/-- Lebesgue integral over `Ω` splits as a sum over all diamonds `M.diamond σ`. -/
theorem setIntegral_domain_eq_sum_diamond (M : AdmissibleMesh d Ω ΓD ΓN)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : IntegrableOn f Ω volume) :
    ∫ x in Ω, f x = ∑ σ : M.Face, ∫ x in M.diamond σ, f x := by
  have hae := M.domain_ae_eq_iUnion_diamond
  rw [setIntegral_congr_set hae,
    integral_iUnion_ae (fun σ ↦ (M.measurableSet_diamond σ).nullMeasurableSet)
      (fun _ _ hne ↦ M.volume_inter_diamond_eq_zero hne) (hf.congr_set_ae hae.symm),
    tsum_fintype]

private lemma sum_diamond_indicator_ae_eq (M : AdmissibleMesh d Ω ΓD ΓN)
    {E : Type*} [AddCommMonoid E] (S : Finset M.Face) (f : M.Face → E) (σ : M.Face) :
    ∀ᵐ x ∂volume.restrict (M.diamond σ),
      (∑ τ ∈ S, (M.diamond τ).indicator (fun _ ↦ f τ) x) =
        @ite E (σ ∈ S) (Classical.propDecidable _) (f σ) 0 := by
  classical
  have hall : ∀ᵐ x ∂volume.restrict (M.diamond σ), ∀ τ ∈ S, τ ≠ σ → x ∉ M.diamond τ :=
    (ae_ball_iff S.countable_toSet).2 fun τ _ ↦
      if hne : τ = σ then Eventually.of_forall fun _ h ↦ absurd hne h
      else by
        have h0 : ∀ᵐ x ∂volume.restrict (M.diamond σ), x ∉ M.diamond τ := by
          rw [ae_restrict_iff' (M.measurableSet_diamond σ), ae_iff]
          refine measure_mono_null (fun x hx ↦ ?_) (M.volume_inter_diamond_eq_zero (Ne.symm hne))
          push Not at hx; exact hx
        exact h0.mono fun _ hx _ ↦ hx
  filter_upwards [hall, ae_restrict_mem (M.measurableSet_diamond σ)] with x hx hmem
  by_cases hσS : σ ∈ S
  · rw [ite_eq_left hσS, Finset.sum_eq_single σ]
    · simp [hmem]
    · intro τ hτ hne; exact indicator_of_notMem (hx τ hτ hne) _
    · intro h; exact absurd hσS h
  · rw [ite_eq_right hσS]
    exact Finset.sum_eq_zero fun τ hτ ↦ indicator_of_notMem (hx τ hτ fun h ↦ hσS (h ▸ hτ)) _

private lemma measurable_sum_diamond_indicator (M : AdmissibleMesh d Ω ΓD ΓN)
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (S : Finset M.Face) (f : M.Face → E) :
    Measurable fun x ↦ ∑ σ ∈ S, (M.diamond σ).indicator (fun _ ↦ f σ) x :=
  Finset.measurable_sum _ fun σ _ ↦ measurable_const.indicator (M.measurableSet_diamond σ)

private lemma norm_sum_diamond_indicator_le (M : AdmissibleMesh d Ω ΓD ΓN)
    {E : Type*} [NormedAddCommGroup E] (S : Finset M.Face) (f : M.Face → E)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖∑ σ ∈ S, (M.diamond σ).indicator (fun _ ↦ f σ) x‖ ≤ ∑ σ ∈ S, ‖f σ‖ :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ by
    by_cases hx : x ∈ M.diamond σ <;> simp [hx])

private lemma memLp_sum_diamond_indicator (M : AdmissibleMesh d Ω ΓD ΓN)
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (S : Finset M.Face) (f : M.Face → E)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : volume U < ⊤) :
    MemLp (fun x ↦ ∑ σ ∈ S, (M.diamond σ).indicator (fun _ ↦ f σ) x) 2 (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.ne
  exact MemLp.of_bound (M.measurable_sum_diamond_indicator S f).aestronglyMeasurable
    (∑ σ ∈ S, ‖f σ‖) (Eventually.of_forall (M.norm_sum_diamond_indicator_le S f))

end DiamondGeometry

/-! ### 2. Cell Reconstruction and Diamond-Cell Discrete Gradient -/

section DiscreteReconstructions

variable {d : ℕ} {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))} (M : AdmissibleMesh d Ω ΓD ΓN)

/-- Piecewise-constant cell reconstruction $u_{\mathcal{T}}(x) = \sum_{K} u_K \mathbf{1}_K(x)$. -/
@[expose]
def cellRecon (uCell : M.Cell → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ K : M.Cell, (M.cell K).indicator (fun _ ↦ uCell K) x

theorem cellRecon_def (uCell : M.Cell → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    M.cellRecon uCell x = ∑ K : M.Cell, (M.cell K).indicator (fun _ ↦ uCell K) x := rfl

theorem cellRecon_of_mem_cell (uCell : M.Cell → ℝ) {K : M.Cell}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ M.cell K) :
    M.cellRecon uCell x = uCell K := by
  rw [cellRecon_def, Finset.sum_eq_single K]
  · simp [hx]
  · intro L _ hLK
    exact indicator_of_notMem (fun hxL ↦ (M.cell_pairwise_disjoint hLK).le_bot ⟨hxL, hx⟩) _
  · intro h; exact absurd (Finset.mem_univ K) h

@[simp, grind =]
theorem cellRecon_zero (x : EuclideanSpace ℝ (Fin d)) : M.cellRecon 0 x = 0 := by
  simp [cellRecon_def]

theorem cellRecon_sub (uCell vCell : M.Cell → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    M.cellRecon (fun K ↦ uCell K - vCell K) x = M.cellRecon uCell x - M.cellRecon vCell x := by
  simp only [cellRecon_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  by_cases hx : x ∈ M.cell K <;> simp [hx]

/-- `cellRecon` is Borel measurable. -/
theorem measurable_cellRecon (uCell : M.Cell → ℝ) : Measurable (M.cellRecon uCell) :=
  Finset.measurable_sum _ fun K _ ↦ measurable_const.indicator (M.measurableSet_cell K)

/-- `cellRecon` is uniformly bounded by `∑ K, |uCell K|`. -/
theorem norm_cellRecon_le (uCell : M.Cell → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖M.cellRecon uCell x‖ ≤ ∑ K : M.Cell, |uCell K| :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun K _ ↦ by
    by_cases hx : x ∈ M.cell K <;> simp [hx])

/-- `cellRecon` belongs to `L²(S)` for any finite-measure set `S`. -/
theorem memLp_cellRecon (uCell : M.Cell → ℝ) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : volume S < ⊤) : MemLp (M.cellRecon uCell) 2 (volume.restrict S) := by
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hS.ne
  exact MemLp.of_bound (M.measurable_cellRecon uCell).aestronglyMeasurable
    (∑ K : M.Cell, |uCell K|) (Eventually.of_forall (M.norm_cellRecon_le uCell))

/-- Exact `L²` norm squared of `cellRecon` over `Ω`. -/
theorem setIntegral_cellRecon_sq (uCell : M.Cell → ℝ) :
    ∫ x in Ω, (M.cellRecon uCell x) ^ 2 = ∑ K : M.Cell, M.cellMeasure K * (uCell K) ^ 2 := by
  rw [M.setIntegral_domain_eq_sum_cell
    (M.memLp_cellRecon uCell M.volume_domain_lt_top).integrable_sq]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [setIntegral_congr_fun (M.measurableSet_cell K) fun x hx ↦ by
    rw [M.cellRecon_of_mem_cell uCell hx], setIntegral_const, smul_eq_mul, M.cellMeasure_def]

/-- Piecewise-constant face-diamond interpolation supported on a face subset `S`:
$w_{\mathcal{E}, S}(x) = \sum_{\sigma \in S} w_\sigma \mathbf{1}_{\Delta_\sigma}(x)$. -/
@[expose]
def faceInterpSub (S : Finset M.Face) (w : M.Face → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ σ ∈ S, (M.diamond σ).indicator (fun _ ↦ w σ) x

theorem faceInterpSub_def (S : Finset M.Face) (w : M.Face → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    M.faceInterpSub S w x = ∑ σ ∈ S, (M.diamond σ).indicator (fun _ ↦ w σ) x := rfl

/-- Full piecewise-constant face-diamond interpolation
$w_{\mathcal{E}}(x) = \sum_{\sigma \in \mathcal{E}} w_\sigma \mathbf{1}_{\Delta_\sigma}(x)$. -/
@[expose]
def faceInterp (w : M.Face → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  M.faceInterpSub Finset.univ w x

theorem faceInterp_def (w : M.Face → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    M.faceInterp w x = M.faceInterpSub Finset.univ w x := rfl

@[simp, grind =]
theorem faceInterpSub_empty (w : M.Face → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    M.faceInterpSub ∅ w x = 0 := by simp [faceInterpSub_def]

@[simp, grind =]
theorem faceInterpSub_zero (S : Finset M.Face) (x : EuclideanSpace ℝ (Fin d)) :
    M.faceInterpSub S 0 x = 0 := by simp [faceInterpSub_def]

/-- Almost everywhere on `M.diamond σ`, `M.faceInterpSub S w` equals `w σ` if `σ ∈ S` and `0`
otherwise. -/
theorem faceInterpSub_ae_eq (S : Finset M.Face) (w : M.Face → ℝ) (σ : M.Face) :
    ∀ᵐ x ∂volume.restrict (M.diamond σ),
      M.faceInterpSub S w x = @ite ℝ (σ ∈ S) (Classical.propDecidable _) (w σ) 0 :=
  M.sum_diamond_indicator_ae_eq S w σ

/-- Almost everywhere on `M.diamond σ`, `M.faceInterp w` equals `w σ`. -/
theorem faceInterp_ae_eq (w : M.Face → ℝ) (σ : M.Face) :
    ∀ᵐ x ∂volume.restrict (M.diamond σ), M.faceInterp w x = w σ :=
  (M.faceInterpSub_ae_eq Finset.univ w σ).mono fun _ hx ↦ by
    rw [faceInterp_def, hx, ite_eq_left (Finset.mem_univ σ)]

/-- `faceInterpSub` is Borel measurable. -/
theorem measurable_faceInterpSub (S : Finset M.Face) (w : M.Face → ℝ) :
    Measurable (M.faceInterpSub S w) :=
  M.measurable_sum_diamond_indicator S w

/-- `faceInterp` is Borel measurable. -/
theorem measurable_faceInterp (w : M.Face → ℝ) : Measurable (M.faceInterp w) :=
  M.measurable_faceInterpSub Finset.univ w

/-- `faceInterpSub` is uniformly bounded by `∑ σ ∈ S, |w σ|`. -/
theorem norm_faceInterpSub_le (S : Finset M.Face) (w : M.Face → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖M.faceInterpSub S w x‖ ≤ ∑ σ ∈ S, |w σ| :=
  M.norm_sum_diamond_indicator_le S w x

/-- `faceInterpSub` belongs to `L^p(U)` for every exponent `p` and finite-measure set `U`. -/
theorem memLp_faceInterpSub (S : Finset M.Face) (w : M.Face → ℝ) {p : ℝ≥0∞}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : volume U < ⊤) :
    MemLp (M.faceInterpSub S w) p (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.ne
  exact MemLp.of_bound (M.measurable_faceInterpSub S w).aestronglyMeasurable
    (∑ σ ∈ S, |w σ|) (Eventually.of_forall (M.norm_faceInterpSub_le S w))

/-- `faceInterp` belongs to `L^p(U)` for every exponent `p` and finite-measure set `U`. -/
theorem memLp_faceInterp (w : M.Face → ℝ) {p : ℝ≥0∞}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : volume U < ⊤) :
    MemLp (M.faceInterp w) p (volume.restrict U) :=
  M.memLp_faceInterpSub Finset.univ w hU

/-- Exact integral of `faceInterpSub` over `Ω`. -/
theorem setIntegral_faceInterpSub_eq_sum (S : Finset M.Face) (w : M.Face → ℝ) :
    ∫ x in Ω, M.faceInterpSub S w x = ∑ σ ∈ S, volume.real (M.diamond σ) * w σ := by
  classical
  rw [M.setIntegral_domain_eq_sum_diamond
    (memLp_one_iff_integrable.1 (M.memLp_faceInterpSub S w (p := 1) M.volume_domain_lt_top))]
  have hterm : ∀ σ : M.Face, ∫ x in M.diamond σ, M.faceInterpSub S w x =
      if σ ∈ S then volume.real (M.diamond σ) * w σ else 0 := fun σ ↦ by
    rw [integral_congr_ae (M.faceInterpSub_ae_eq S w σ)]
    split_ifs <;> simp [smul_eq_mul]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]

/-- Exact integral of `faceInterp` over `Ω`. -/
theorem setIntegral_faceInterp_eq_sum (w : M.Face → ℝ) :
    ∫ x in Ω, M.faceInterp w x = ∑ σ : M.Face, volume.real (M.diamond σ) * w σ :=
  M.setIntegral_faceInterpSub_eq_sum Finset.univ w

/-- Exact `L²` norm squared of `faceInterpSub` over `Ω`. -/
theorem setIntegral_sq_faceInterpSub_eq_sum (S : Finset M.Face) (w : M.Face → ℝ) :
    ∫ x in Ω, (M.faceInterpSub S w x) ^ 2 = ∑ σ ∈ S, volume.real (M.diamond σ) * (w σ) ^ 2 := by
  classical
  rw [M.setIntegral_domain_eq_sum_diamond
    (M.memLp_faceInterpSub S w (p := 2) M.volume_domain_lt_top).integrable_sq]
  have hterm : ∀ σ : M.Face, ∫ x in M.diamond σ, (M.faceInterpSub S w x) ^ 2 =
      if σ ∈ S then volume.real (M.diamond σ) * (w σ) ^ 2 else 0 := fun σ ↦ by
    rw [integral_congr_ae ((M.faceInterpSub_ae_eq S w σ).mono fun _ hx ↦ by rw [hx])]
    split_ifs <;> simp [smul_eq_mul]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]

/-- Exact `L²` norm squared of `faceInterp` over `Ω`. -/
theorem setIntegral_sq_faceInterp_eq_sum (w : M.Face → ℝ) :
    ∫ x in Ω, (M.faceInterp w x) ^ 2 = ∑ σ : M.Face, volume.real (M.diamond σ) * (w σ) ^ 2 :=
  M.setIntegral_sq_faceInterpSub_eq_sum Finset.univ w

/-- Exact `L¹` norm of `faceInterpSub` over `Ω`. -/
theorem setIntegral_abs_faceInterpSub_eq_sum (S : Finset M.Face) (w : M.Face → ℝ) :
    ∫ x in Ω, |M.faceInterpSub S w x| = ∑ σ ∈ S, volume.real (M.diamond σ) * |w σ| := by
  classical
  rw [M.setIntegral_domain_eq_sum_diamond
    (memLp_one_iff_integrable.1 (M.memLp_faceInterpSub S w (p := 1) M.volume_domain_lt_top)).abs]
  have hterm : ∀ σ : M.Face, ∫ x in M.diamond σ, |M.faceInterpSub S w x| =
      if σ ∈ S then volume.real (M.diamond σ) * |w σ| else 0 := fun σ ↦ by
    rw [integral_congr_ae ((M.faceInterpSub_ae_eq S w σ).mono fun _ hx ↦ by rw [hx])]
    split_ifs <;> simp [smul_eq_mul]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]

/-- Exact `L¹` norm of `faceInterp` over `Ω`. -/
theorem setIntegral_abs_faceInterp_eq_sum (w : M.Face → ℝ) :
    ∫ x in Ω, |M.faceInterp w x| = ∑ σ : M.Face, volume.real (M.diamond σ) * |w σ| :=
  M.setIntegral_abs_faceInterpSub_eq_sum Finset.univ w

/-- Diamond-cell gradient vector on face `σ`:
$G_\sigma(u) = \frac{d (u_{K_\sigma, \sigma} - u_{K_\sigma})}{d_\sigma} n_{K_\sigma, \sigma}$. -/
@[expose]
def diamondGradVec (uCell : M.Cell → ℝ) (uDir : M.Face → ℝ) (σ : M.Face) :
    EuclideanSpace ℝ (Fin d) :=
  ((d : ℝ) * (M.mirror uCell uDir (M.faceCell σ) σ - uCell (M.faceCell σ)) / M.distFace σ) •
    M.outNormal (M.faceCell σ) σ

theorem diamondGradVec_def (uCell : M.Cell → ℝ) (uDir : M.Face → ℝ) (σ : M.Face) :
    M.diamondGradVec uCell uDir σ =
      ((d : ℝ) * (M.mirror uCell uDir (M.faceCell σ) σ - uCell (M.faceCell σ)) / M.distFace σ) •
        M.outNormal (M.faceCell σ) σ := rfl

theorem diamondGradVec_sub (uCell vCell : M.Cell → ℝ) (uDir vDir : M.Face → ℝ) (σ : M.Face) :
    M.diamondGradVec (fun K ↦ uCell K - vCell K) (fun τ ↦ uDir τ - vDir τ) σ =
      M.diamondGradVec uCell uDir σ - M.diamondGradVec vCell vDir σ := by
  have hmir : M.mirror (fun K ↦ uCell K - vCell K) (fun τ ↦ uDir τ - vDir τ) (M.faceCell σ) σ =
      M.mirror uCell uDir (M.faceCell σ) σ - M.mirror vCell vDir (M.faceCell σ) σ := by
    rcases M.mem_int_or_dir_or_neu σ with hσ | hσ | hσ
    · obtain ⟨L, hKL, hL⟩ := M.otherCell_of_mem_intFaces hσ (M.mem_cellFaces_faceCell σ)
      rw [M.mirror_int _ _ hσ hKL (M.mem_cellFaces_faceCell σ) hL,
        M.mirror_int _ _ hσ hKL (M.mem_cellFaces_faceCell σ) hL,
        M.mirror_int _ _ hσ hKL (M.mem_cellFaces_faceCell σ) hL]
    · rw [M.mirror_dir _ _ _ hσ, M.mirror_dir _ _ _ hσ, M.mirror_dir _ _ _ hσ]
    · rw [M.mirror_neu _ _ hσ (M.mem_cellFaces_faceCell σ),
        M.mirror_neu _ _ hσ (M.mem_cellFaces_faceCell σ),
        M.mirror_neu _ _ hσ (M.mem_cellFaces_faceCell σ)]
  rw [diamondGradVec_def, diamondGradVec_def, diamondGradVec_def, hmir, ← sub_smul]
  congr 1; ring

/-- Orientation independence of `diamondGradVec` on every cell `K` incident to face `σ`:
$G_\sigma(u) = \frac{d (u_{K\sigma} - u_K)}{d_\sigma} n_{K\sigma}$. -/
theorem diamondGradVec_eq_of_mem_cellFaces (uCell : M.Cell → ℝ) (uDir : M.Face → ℝ)
    {K : M.Cell} {σ : M.Face} (hK : σ ∈ M.cellFaces K) :
    M.diamondGradVec uCell uDir σ =
      ((d : ℝ) * (M.mirror uCell uDir K σ - uCell K) / M.distFace σ) • M.outNormal K σ := by
  rw [diamondGradVec_def]
  set K₀ := M.faceCell σ; have hK₀ := M.mem_cellFaces_faceCell σ
  by_cases hEq : K = K₀
  · rw [hEq]
  · rcases M.mem_int_or_dir_or_neu σ with hσ | hσ
    · rw [M.mirror_int uCell uDir hσ (Ne.symm hEq) hK₀ hK,
        M.mirror_int uCell uDir hσ hEq hK hK₀, M.outNormal_int_neg (Ne.symm hEq) hK₀ hK,
        smul_neg, ← neg_smul]
      congr 1; ring
    · have hmem : K₀ ∈ M.incidentCells σ := M.faceCell_mem_incidentCells σ
      rw [M.incidentCells_ext (M.not_mem_intFaces_of_dir_or_neu hσ) hK,
        Finset.mem_singleton] at hmem
      exact absurd hmem.symm hEq

/-- On an internal face `σ` separating `K ≠ L`,
`M.diamondGradVec uCell uDir σ` equals `((d : ℝ) * (uCell L - uCell K) / d_σ) • n_{Kσ}`. -/
theorem diamondGradVec_int (uCell : M.Cell → ℝ) (uDir : M.Face → ℝ)
    {σ : M.Face} (hσ : σ ∈ M.intFaces) {K L : M.Cell} (hKL : K ≠ L)
    (hK : σ ∈ M.cellFaces K) (hL : σ ∈ M.cellFaces L) :
    M.diamondGradVec uCell uDir σ =
      ((d : ℝ) * (uCell L - uCell K) / M.distFace σ) • M.outNormal K σ := by
  rw [M.diamondGradVec_eq_of_mem_cellFaces uCell uDir hK, M.mirror_int uCell uDir hσ hKL hK hL]

/-- On a Dirichlet boundary face `σ ∈ M.dirFaces` of cell `K`,
`M.diamondGradVec uCell uDir σ` equals `((d : ℝ) * (uDir σ - uCell K) / d_σ) • n_{Kσ}`. -/
theorem diamondGradVec_dir (uCell : M.Cell → ℝ) (uDir : M.Face → ℝ)
    {σ : M.Face} (hσ : σ ∈ M.dirFaces) {K : M.Cell} (hK : σ ∈ M.cellFaces K) :
    M.diamondGradVec uCell uDir σ =
      ((d : ℝ) * (uDir σ - uCell K) / M.distFace σ) • M.outNormal K σ := by
  rw [M.diamondGradVec_eq_of_mem_cellFaces uCell uDir hK, M.mirror_dir uCell uDir K hσ]

/-- On a Neumann boundary face `σ ∈ M.neuFaces`, `M.diamondGradVec uCell uDir σ = 0`. -/
@[simp, grind =]
theorem diamondGradVec_neu (uCell : M.Cell → ℝ) (uDir : M.Face → ℝ)
    {σ : M.Face} (hσ : σ ∈ M.neuFaces) : M.diamondGradVec uCell uDir σ = 0 := by
  rw [diamondGradVec_def, M.mirror_neu uCell uDir hσ (M.mem_cellFaces_faceCell σ), sub_self,
    mul_zero, zero_div, zero_smul]

@[simp]
theorem diamondGradVec_const (c : ℝ) (σ : M.Face) :
    M.diamondGradVec (fun _ ↦ c) (fun _ ↦ c) σ = 0 := by
  rw [diamondGradVec_def]
  rcases M.mem_int_or_dir_or_neu σ with hσ | hσ | hσ
  · obtain ⟨L, hKL, hL⟩ := M.otherCell_of_mem_intFaces hσ (M.mem_cellFaces_faceCell σ)
    rw [M.mirror_int _ _ hσ hKL (M.mem_cellFaces_faceCell σ) hL]; simp
  · rw [M.mirror_dir _ _ _ hσ]; simp
  · rw [M.mirror_neu _ _ hσ (M.mem_cellFaces_faceCell σ)]; simp

/-- Exact weighted norm-squared identity on a single diamond:
$\mathrm{vol}(\Delta_\sigma) \|G_\sigma(u)\|^2
  = d \, a_\sigma (u_{K_\sigma,\sigma} - u_{K_\sigma})^2$. -/
theorem volume_real_diamond_mul_norm_sq_diamondGradVec (uCell : M.Cell → ℝ) (uDir : M.Face → ℝ)
    (σ : M.Face) :
    volume.real (M.diamond σ) * ‖M.diamondGradVec uCell uDir σ‖ ^ 2 =
      (d : ℝ) * M.transmissivity σ *
        (M.mirror uCell uDir (M.faceCell σ) σ - uCell (M.faceCell σ)) ^ 2 := by
  rw [diamondGradVec_def, norm_smul, M.outNormal_norm (M.faceCell σ) σ (M.mem_cellFaces_faceCell σ),
    mul_one, Real.norm_eq_abs, sq_abs, M.volume_real_diamond_eq_transmissivity σ]
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M.dim_pos.ne'
  have hdist : M.distFace σ ≠ 0 := (M.distFace_pos σ).ne'
  field_simp

/-- Piecewise-constant diamond-cell discrete gradient supported on a face subset `S`:
$G_{\mathcal{E}, S}(u)(x) = \sum_{\sigma \in S} \mathbf{1}_{\Delta_\sigma}(x)\, G_\sigma(u)$. -/
@[expose]
def diamondGradOn (S : Finset M.Face) (uCell : M.Cell → ℝ) (uDir : M.Face → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ σ ∈ S, (M.diamond σ).indicator (fun _ ↦ M.diamondGradVec uCell uDir σ) x

theorem diamondGradOn_def (S : Finset M.Face) (uCell : M.Cell → ℝ) (uDir : M.Face → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    M.diamondGradOn S uCell uDir x =
      ∑ σ ∈ S, (M.diamond σ).indicator (fun _ ↦ M.diamondGradVec uCell uDir σ) x := rfl

/-- Full piecewise-constant diamond-cell discrete gradient
$G_{\mathcal{E}}(u) = G_{\mathcal{E}, \mathcal{E}}(u)$. -/
@[expose]
def diamondGrad (uCell : M.Cell → ℝ) (uDir : M.Face → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  M.diamondGradOn Finset.univ uCell uDir x

theorem diamondGrad_def (uCell : M.Cell → ℝ) (uDir : M.Face → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    M.diamondGrad uCell uDir x = M.diamondGradOn Finset.univ uCell uDir x := rfl

@[simp, grind =]
theorem diamondGradOn_empty (uCell : M.Cell → ℝ) (uDir : M.Face → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : M.diamondGradOn ∅ uCell uDir x = 0 := by
  simp [diamondGradOn_def]

@[simp]
theorem diamondGradOn_const (S : Finset M.Face) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    M.diamondGradOn S (fun _ ↦ c) (fun _ ↦ c) x = 0 := by
  simp [diamondGradOn_def]

@[simp, grind =]
theorem diamondGradOn_zero (S : Finset M.Face) (x : EuclideanSpace ℝ (Fin d)) :
    M.diamondGradOn S 0 0 x = 0 := M.diamondGradOn_const S 0 x

theorem diamondGradOn_sub (S : Finset M.Face) (uCell vCell : M.Cell → ℝ)
    (uDir vDir : M.Face → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    M.diamondGradOn S (fun K ↦ uCell K - vCell K) (fun σ ↦ uDir σ - vDir σ) x =
      M.diamondGradOn S uCell uDir x - M.diamondGradOn S vCell vDir x := by
  simp only [diamondGradOn_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases hx : x ∈ M.diamond σ <;> simp [hx, M.diamondGradVec_sub]

theorem diamondGrad_sub (uCell vCell : M.Cell → ℝ) (uDir vDir : M.Face → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    M.diamondGrad (fun K ↦ uCell K - vCell K) (fun σ ↦ uDir σ - vDir σ) x =
      M.diamondGrad uCell uDir x - M.diamondGrad vCell vDir x :=
  M.diamondGradOn_sub Finset.univ uCell vCell uDir vDir x

/-- Almost everywhere on `M.diamond σ`, `M.diamondGradOn S uCell uDir` equals
`M.diamondGradVec uCell uDir σ` if `σ ∈ S` and `0` otherwise. -/
theorem diamondGradOn_ae_eq_diamondGradVec (S : Finset M.Face) (uCell : M.Cell → ℝ)
    (uDir : M.Face → ℝ) (σ : M.Face) :
    ∀ᵐ x ∂volume.restrict (M.diamond σ),
      M.diamondGradOn S uCell uDir x =
        @ite _ (σ ∈ S) (Classical.propDecidable _) (M.diamondGradVec uCell uDir σ) 0 :=
  M.sum_diamond_indicator_ae_eq S (M.diamondGradVec uCell uDir) σ

/-- `diamondGradOn` is Borel measurable. -/
theorem measurable_diamondGradOn (S : Finset M.Face) (uCell : M.Cell → ℝ) (uDir : M.Face → ℝ) :
    Measurable (M.diamondGradOn S uCell uDir) :=
  M.measurable_sum_diamond_indicator S (M.diamondGradVec uCell uDir)

/-- `diamondGradOn` belongs to `L²(U)` for every finite-measure set `U`. -/
theorem memLp_diamondGradOn (S : Finset M.Face) (uCell : M.Cell → ℝ) (uDir : M.Face → ℝ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : volume U < ⊤) :
    MemLp (M.diamondGradOn S uCell uDir) 2 (volume.restrict U) :=
  M.memLp_sum_diamond_indicator S (M.diamondGradVec uCell uDir) hU

/-- **Exact $L^2$ norm identity for `diamondGradOn`**:
$\int_\Omega \|G_{\mathcal{E}, S}(u)(x)\|^2\,\mathrm{d}x
  = d \sum_{\sigma \in S} a_\sigma (u_{K_\sigma,\sigma} - u_{K_\sigma})^2$. -/
theorem setIntegral_norm_sq_diamondGradOn (S : Finset M.Face) (uCell : M.Cell → ℝ)
    (uDir : M.Face → ℝ) :
    ∫ x in Ω, ‖M.diamondGradOn S uCell uDir x‖ ^ 2 =
      (d : ℝ) * ∑ σ ∈ S, M.transmissivity σ *
        (M.mirror uCell uDir (M.faceCell σ) σ - uCell (M.faceCell σ)) ^ 2 := by
  classical
  rw [M.setIntegral_domain_eq_sum_diamond
    (integrable_norm_sq_of_memLp (M.memLp_diamondGradOn S uCell uDir M.volume_domain_lt_top))]
  have hterm : ∀ σ : M.Face,
      ∫ x in M.diamond σ, ‖M.diamondGradOn S uCell uDir x‖ ^ 2 =
        if σ ∈ S then volume.real (M.diamond σ) * ‖M.diamondGradVec uCell uDir σ‖ ^ 2 else 0 := by
    intro σ
    rw [integral_congr_ae ((M.diamondGradOn_ae_eq_diamondGradVec S uCell uDir σ).mono
      fun x hx ↦ by rw [hx])]
    split_ifs <;> simp [smul_eq_mul]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter,
    M.volume_real_diamond_mul_norm_sq_diamondGradVec, Finset.mul_sum, mul_assoc]

/-- **Exact $L^2$ norm identity for `diamondGrad`**:
$\int_\Omega \|G_{\mathcal{E}}(u)(x)\|^2\,\mathrm{d}x
  = d \sum_{\sigma \in \mathcal{E}} a_\sigma (u_{K_\sigma,\sigma} - u_{K_\sigma})^2$. -/
theorem setIntegral_norm_sq_diamondGrad (uCell : M.Cell → ℝ) (uDir : M.Face → ℝ) :
    ∫ x in Ω, ‖M.diamondGrad uCell uDir x‖ ^ 2 =
      (d : ℝ) * ∑ σ : M.Face, M.transmissivity σ *
        (M.mirror uCell uDir (M.faceCell σ) σ - uCell (M.faceCell σ)) ^ 2 :=
  M.setIntegral_norm_sq_diamondGradOn Finset.univ uCell uDir

/-- **Split $L^2$ norm identity for `diamondGrad`**: Neumann faces drop out, leaving internal
and Dirichlet face jumps. -/
theorem setIntegral_norm_sq_diamondGrad_split (uCell : M.Cell → ℝ) (uDir : M.Face → ℝ) :
    ∫ x in Ω, ‖M.diamondGrad uCell uDir x‖ ^ 2 =
      (d : ℝ) * ((∑ σ ∈ M.intFaces, M.transmissivity σ *
          (uCell (M.faceCell σ) - M.mirror uCell uDir (M.faceCell σ) σ) ^ 2) +
        ∑ σ ∈ M.dirFaces, M.transmissivity σ * (uCell (M.faceCell σ) - uDir σ) ^ 2) := by
  classical
  rw [M.setIntegral_norm_sq_diamondGrad uCell uDir]
  congr 1
  have huniv : (Finset.univ : Finset M.Face) = M.intFaces ∪ M.dirFaces ∪ M.neuFaces := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_union, true_iff]
    rcases M.mem_int_or_dir_or_neu σ with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hdisj_ud : Disjoint (M.intFaces ∪ M.dirFaces) M.neuFaces :=
    Finset.disjoint_union_left.2 ⟨M.disjoint_int_neu, M.disjoint_dir_neu⟩
  rw [huniv, Finset.sum_union hdisj_ud, Finset.sum_union M.disjoint_int_dir]
  have hneu : ∑ σ ∈ M.neuFaces, M.transmissivity σ *
      (M.mirror uCell uDir (M.faceCell σ) σ - uCell (M.faceCell σ)) ^ 2 = 0 :=
    Finset.sum_eq_zero fun σ hσ ↦ by
      rw [M.mirror_neu uCell uDir hσ (M.mem_cellFaces_faceCell σ)]; simp
  rw [hneu, add_zero]
  congr 1
  · exact Finset.sum_congr rfl fun σ _ ↦ by ring
  · exact Finset.sum_congr rfl fun σ hσ ↦ by
      rw [M.mirror_dir uCell uDir (M.faceCell σ) hσ]; ring

end DiscreteReconstructions

/-! ### 3. Droniou--Eymard Rank-1 Adjusted Test-Function Gradient Reconstruction -/

section RankOneTestGradient

variable {d : ℕ} {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))} (M : AdmissibleMesh d Ω ΓD ΓN)

/-- Discrete cell sample `φ(x_K)` of a scalar function `φ`. -/
@[expose]
def cellSample (φ : EuclideanSpace ℝ (Fin d) → ℝ) (K : M.Cell) : ℝ := φ (M.center K)

/-- Discrete Dirichlet-face sample `φ(x_σ)` of a scalar function `φ`, using the canonical
orthogonal projection `M.boundaryProj (M.faceCell σ) σ`. -/
@[expose]
def dirSample (φ : EuclideanSpace ℝ (Fin d) → ℝ) (σ : M.Face) : ℝ :=
  φ (M.boundaryProj (M.faceCell σ) σ)

theorem cellSample_def (φ : EuclideanSpace ℝ (Fin d) → ℝ) (K : M.Cell) :
    M.cellSample φ K = φ (M.center K) := rfl

theorem dirSample_def (φ : EuclideanSpace ℝ (Fin d) → ℝ) (σ : M.Face) :
    M.dirSample φ σ = φ (M.boundaryProj (M.faceCell σ) σ) := rfl

/-- For any cell `K` and face `σ`,
`M.mirror (M.cellSample φ) (M.dirSample φ) K σ = φ (M.mirrorCenter K σ)`. -/
theorem mirror_sample_eq_mirrorCenter (φ : EuclideanSpace ℝ (Fin d) → ℝ) (K : M.Cell)
    (σ : M.Face) :
    M.mirror (M.cellSample φ) (M.dirSample φ) K σ = φ (M.mirrorCenter K σ) := by
  rw [M.mirrorCenter_def]
  rcases M.mem_int_or_dir_or_neu σ with hσ | hσ | hσ
  · by_cases hK : σ ∈ M.cellFaces K
    · obtain ⟨L, hKL, hL⟩ := M.otherCell_of_mem_intFaces hσ hK
      rw [M.mirror_int _ _ hσ hKL hK hL, M.mirror_int _ _ hσ hKL hK hL]; rfl
    · have hnotD : σ ∉ M.dirFaces := Finset.disjoint_left.1 M.disjoint_int_dir hσ
      rw [M.mirror_def, M.mirror_def, ite_eq_right hnotD, ite_eq_right hnotD]; split_ifs <;> rfl
  · rw [M.mirror_dir _ _ K hσ, M.mirror_dir _ _ K hσ]; rfl
  · by_cases hK : σ ∈ M.cellFaces K
    · rw [M.mirror_neu _ _ hσ hK, M.mirror_neu _ _ hσ hK]; rfl
    · have hnotD : σ ∉ M.dirFaces := (Finset.disjoint_left.1 M.disjoint_dir_neu).mt (by simp [hσ])
      rw [M.mirror_def, M.mirror_def, ite_eq_right hnotD, ite_eq_right hnotD]; split_ifs <;> rfl

/-- Droniou--Eymard rank-1 adjusted gradient vector on face `σ`:
$$\overline{H}_\sigma(\varphi) = \nabla\varphi(x_{K_\sigma})
  + \left(\frac{\varphi_{K_\sigma,\sigma} - \varphi_{K_\sigma}}{d_\sigma}
    - \langle \nabla\varphi(x_{K_\sigma}), n_{K_\sigma,\sigma}\rangle\right) n_{K_\sigma,\sigma}$$
on internal and Dirichlet faces, and $\nabla\varphi(x_{K_\sigma})$ on Neumann faces. -/
@[expose]
def rankOneGradVec (φ : EuclideanSpace ℝ (Fin d) → ℝ) (σ : M.Face) :
    EuclideanSpace ℝ (Fin d) :=
  let K := M.faceCell σ
  let g₀ := ∇ φ (M.center K)
  let n := M.outNormal K σ
  @ite (EuclideanSpace ℝ (Fin d)) (σ ∈ M.neuFaces) (Classical.propDecidable _) g₀
    (g₀ + ((M.mirror (M.cellSample φ) (M.dirSample φ) K σ - M.cellSample φ K) / M.distFace σ -
      ⟪g₀, n⟫) • n)

theorem rankOneGradVec_def (φ : EuclideanSpace ℝ (Fin d) → ℝ) (σ : M.Face) :
    M.rankOneGradVec φ σ =
      @ite (EuclideanSpace ℝ (Fin d)) (σ ∈ M.neuFaces) (Classical.propDecidable _)
        (∇ φ (M.center (M.faceCell σ)))
        (∇ φ (M.center (M.faceCell σ)) +
          ((M.mirror (M.cellSample φ) (M.dirSample φ) (M.faceCell σ) σ -
              M.cellSample φ (M.faceCell σ)) / M.distFace σ -
            ⟪∇ φ (M.center (M.faceCell σ)), M.outNormal (M.faceCell σ) σ⟫) •
          M.outNormal (M.faceCell σ) σ) := rfl

/-- Exact normal-component identity on every non-Neumann face `σ ∉ M.neuFaces`:
$\langle \overline{H}_\sigma(\varphi), n_{K_\sigma,\sigma} \rangle
  = \frac{\varphi_{K_\sigma,\sigma} - \varphi_{K_\sigma}}{d_\sigma}$. -/
theorem inner_rankOneGradVec_outNormal (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {σ : M.Face} (hnotN : σ ∉ M.neuFaces) :
    ⟪M.rankOneGradVec φ σ, M.outNormal (M.faceCell σ) σ⟫ =
      (M.mirror (M.cellSample φ) (M.dirSample φ) (M.faceCell σ) σ -
        M.cellSample φ (M.faceCell σ)) / M.distFace σ := by
  rw [rankOneGradVec_def, ite_eq_right hnotN, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, M.outNormal_norm _ _ (M.mem_cellFaces_faceCell σ)]
  ring

/-- Affine exactness: on every face `σ`, `M.rankOneGradVec (fun x ↦ ⟪v, x⟫ + c) σ = v`. -/
theorem rankOneGradVec_affine (v : EuclideanSpace ℝ (Fin d)) (c : ℝ) (σ : M.Face) :
    M.rankOneGradVec (fun x ↦ ⟪v, x⟫ + c) σ = v := by
  have hgrad : ∀ x, ∇ (fun y ↦ ⟪v, y⟫ + c) x = v := fun x ↦ by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪v, y⟫)
        (InnerProductSpace.toDual ℝ _ v) x := (InnerProductSpace.toDual ℝ _ v).hasFDerivAt
    have hfd : HasFDerivAt (fun y ↦ ⟪v, y⟫ + c) (InnerProductSpace.toDual ℝ _ v) x := by
      convert h1.add (hasFDerivAt_const c x) using 1
      ext y; simp
    exact (hasGradientAt_iff_hasFDerivAt.2 hfd).gradient
  by_cases hN : σ ∈ M.neuFaces
  · rw [rankOneGradVec_def, ite_eq_left hN, hgrad]
  · rw [rankOneGradVec_def, ite_eq_right hN, hgrad, M.mirror_sample_eq_mirrorCenter, cellSample_def]
    have hsub : ⟪v, M.mirrorCenter (M.faceCell σ) σ⟫ + c - (⟪v, M.center (M.faceCell σ)⟫ + c) =
        M.distFace σ * ⟪v, M.outNormal (M.faceCell σ) σ⟫ := by
      rw [show ⟪v, M.mirrorCenter (M.faceCell σ) σ⟫ + c - (⟪v, M.center (M.faceCell σ)⟫ + c) =
            ⟪v, M.mirrorCenter (M.faceCell σ) σ - M.center (M.faceCell σ)⟫ by
          rw [inner_sub_right]; ring,
        M.mirrorCenter_sub_center (M.mem_cellFaces_faceCell σ) hN, real_inner_smul_right]
    rw [hsub, mul_div_cancel_left₀ _ (M.distFace_pos σ).ne', sub_self, zero_smul, add_zero]

/-- Exact facewise pairing identity between `diamondGradVec` and `rankOneGradVec`:
$\mathrm{vol}(\Delta_\sigma) \langle G_\sigma(u), \overline{H}_\sigma(\varphi) \rangle
  = a_\sigma (u_{K_\sigma,\sigma} - u_{K_\sigma})
    (\varphi_{K_\sigma,\sigma} - \varphi_{K_\sigma})$. -/
theorem volume_real_diamond_mul_inner_diamondGradVec_rankOneGradVec
    (uCell : M.Cell → ℝ) (uDir : M.Face → ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) (σ : M.Face) :
    volume.real (M.diamond σ) * ⟪M.diamondGradVec uCell uDir σ, M.rankOneGradVec φ σ⟫ =
      M.transmissivity σ *
        (M.mirror uCell uDir (M.faceCell σ) σ - uCell (M.faceCell σ)) *
        (M.mirror (M.cellSample φ) (M.dirSample φ) (M.faceCell σ) σ -
          M.cellSample φ (M.faceCell σ)) := by
  by_cases hN : σ ∈ M.neuFaces
  · rw [M.diamondGradVec_neu uCell uDir hN, inner_zero_left, mul_zero,
      M.mirror_neu uCell uDir hN (M.mem_cellFaces_faceCell σ), sub_self, mul_zero, zero_mul]
  · rw [diamondGradVec_def, real_inner_smul_left, real_inner_comm (M.rankOneGradVec φ σ),
      M.inner_rankOneGradVec_outNormal φ hN, M.volume_real_diamond_eq_transmissivity σ]
    have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M.dim_pos.ne'
    have hdist : M.distFace σ ≠ 0 := (M.distFace_pos σ).ne'
    field_simp

/-- Summed algebraic pairing identity over any face subset `S : Finset M.Face`. -/
theorem sum_volume_real_diamond_inner_diamondGradVec_rankOneGradVec
    (S : Finset M.Face) (uCell : M.Cell → ℝ) (uDir : M.Face → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∑ σ ∈ S, volume.real (M.diamond σ) *
        ⟪M.diamondGradVec uCell uDir σ, M.rankOneGradVec φ σ⟫ =
      ∑ σ ∈ S, M.transmissivity σ *
        (M.mirror uCell uDir (M.faceCell σ) σ - uCell (M.faceCell σ)) *
        (M.mirror (M.cellSample φ) (M.dirSample φ) (M.faceCell σ) σ -
          M.cellSample φ (M.faceCell σ)) :=
  Finset.sum_congr rfl fun σ _ ↦
    M.volume_real_diamond_mul_inner_diamondGradVec_rankOneGradVec uCell uDir φ σ

/-- Piecewise-constant Droniou--Eymard rank-1 adjusted gradient supported on `S : Finset M.Face`. -/
@[expose]
def rankOneGradOn (S : Finset M.Face) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ σ ∈ S, (M.diamond σ).indicator (fun _ ↦ M.rankOneGradVec φ σ) x

theorem rankOneGradOn_def (S : Finset M.Face) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    M.rankOneGradOn S φ x =
      ∑ σ ∈ S, (M.diamond σ).indicator (fun _ ↦ M.rankOneGradVec φ σ) x := rfl

/-- Full piecewise-constant Droniou--Eymard rank-1 adjusted gradient
$\overline{H}_{\mathcal{E}}(\varphi)$. -/
@[expose]
def rankOneGrad (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  M.rankOneGradOn Finset.univ φ x

theorem rankOneGrad_def (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    M.rankOneGrad φ x = M.rankOneGradOn Finset.univ φ x := rfl

/-- Almost everywhere on `M.diamond σ`, `M.rankOneGradOn S φ` equals `M.rankOneGradVec φ σ`
if `σ ∈ S` and `0` otherwise. -/
theorem rankOneGradOn_ae_eq_rankOneGradVec (S : Finset M.Face)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (σ : M.Face) :
    ∀ᵐ x ∂volume.restrict (M.diamond σ),
      M.rankOneGradOn S φ x =
        @ite _ (σ ∈ S) (Classical.propDecidable _) (M.rankOneGradVec φ σ) 0 :=
  M.sum_diamond_indicator_ae_eq S (M.rankOneGradVec φ) σ

/-- `rankOneGradOn` is Borel measurable. -/
theorem measurable_rankOneGradOn (S : Finset M.Face) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measurable (M.rankOneGradOn S φ) :=
  M.measurable_sum_diamond_indicator S (M.rankOneGradVec φ)

/-- `rankOneGradOn` belongs to `L²(U)` for every finite-measure set `U`. -/
theorem memLp_rankOneGradOn (S : Finset M.Face) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : volume U < ⊤) :
    MemLp (M.rankOneGradOn S φ) 2 (volume.restrict U) :=
  M.memLp_sum_diamond_indicator S (M.rankOneGradVec φ) hU

/-- Exact weighted $L^2(\Omega)$ inner-product identity for `diamondGradOn` paired with
`rankOneGradOn`:
$$\int_\Omega w_{\mathcal{E}, S}(x)
    \langle G_{\mathcal{E}, S}(u)(x), \overline{H}_{\mathcal{E}, S}(\varphi)(x) \rangle\,\mathrm{d}x
  = \sum_{\sigma \in S} w_\sigma a_\sigma (u_{K_\sigma,\sigma} - u_{K_\sigma})
      (\varphi_{K_\sigma,\sigma} - \varphi_{K_\sigma}).$$ -/
theorem setIntegral_weighted_inner_diamondGradOn_rankOneGradOn (S : Finset M.Face)
    (w : M.Face → ℝ) (uCell : M.Cell → ℝ) (uDir : M.Face → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x in Ω, M.faceInterpSub S w x *
        ⟪M.diamondGradOn S uCell uDir x, M.rankOneGradOn S φ x⟫ =
      ∑ σ ∈ S, w σ * M.transmissivity σ *
        (M.mirror uCell uDir (M.faceCell σ) σ - uCell (M.faceCell σ)) *
        (M.mirror (M.cellSample φ) (M.dirSample φ) (M.faceCell σ) σ -
          M.cellSample φ (M.faceCell σ)) := by
  classical
  have hint_in : Integrable
      (fun x ↦ ⟪M.diamondGradOn S uCell uDir x, M.rankOneGradOn S φ x⟫) (volume.restrict Ω) :=
    integrable_inner_of_memLp (M.memLp_diamondGradOn S uCell uDir M.volume_domain_lt_top)
      (M.memLp_rankOneGradOn S φ M.volume_domain_lt_top)
  rw [M.setIntegral_domain_eq_sum_diamond (hint_in.bdd_mul
    (M.measurable_faceInterpSub S w).aestronglyMeasurable
    (Eventually.of_forall (M.norm_faceInterpSub_le S w)))]
  have hterm : ∀ σ : M.Face,
      ∫ x in M.diamond σ, M.faceInterpSub S w x *
          ⟪M.diamondGradOn S uCell uDir x, M.rankOneGradOn S φ x⟫ =
        if σ ∈ S then w σ * (volume.real (M.diamond σ) *
          ⟪M.diamondGradVec uCell uDir σ, M.rankOneGradVec φ σ⟫) else 0 := fun σ ↦ by
    have hcongr : ∀ᵐ x ∂volume.restrict (M.diamond σ),
        M.faceInterpSub S w x *
            ⟪M.diamondGradOn S uCell uDir x, M.rankOneGradOn S φ x⟫ =
          if σ ∈ S then w σ * ⟪M.diamondGradVec uCell uDir σ, M.rankOneGradVec φ σ⟫ else 0 := by
      filter_upwards [M.faceInterpSub_ae_eq S w σ,
        M.diamondGradOn_ae_eq_diamondGradVec S uCell uDir σ,
        M.rankOneGradOn_ae_eq_rankOneGradVec S φ σ] with x h1 h2 h3
      rw [h1, h2, h3]; split_ifs <;> simp
    rw [integral_congr_ae hcongr]; split_ifs <;> simp [smul_eq_mul, mul_left_comm]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter,
    M.volume_real_diamond_mul_inner_diamondGradVec_rankOneGradVec]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact unweighted $L^2(\Omega)$ inner-product identity:
$$\int_\Omega \langle G_{\mathcal{E}, S}(u)(x),
    \overline{H}_{\mathcal{E}, S}(\varphi)(x) \rangle\,\mathrm{d}x
  = \sum_{\sigma \in S} a_\sigma (u_{K_\sigma,\sigma} - u_{K_\sigma})
      (\varphi_{K_\sigma,\sigma} - \varphi_{K_\sigma}).$$ -/
theorem setIntegral_inner_diamondGradOn_rankOneGradOn (S : Finset M.Face)
    (uCell : M.Cell → ℝ) (uDir : M.Face → ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x in Ω, ⟪M.diamondGradOn S uCell uDir x, M.rankOneGradOn S φ x⟫ =
      ∑ σ ∈ S, M.transmissivity σ *
        (M.mirror uCell uDir (M.faceCell σ) σ - uCell (M.faceCell σ)) *
        (M.mirror (M.cellSample φ) (M.dirSample φ) (M.faceCell σ) σ -
          M.cellSample φ (M.faceCell σ)) := by
  classical
  have h := M.setIntegral_weighted_inner_diamondGradOn_rankOneGradOn S (fun _ ↦ 1) uCell uDir φ
  have hint1 : Integrable
      (fun x ↦ ⟪M.diamondGradOn S uCell uDir x, M.rankOneGradOn S φ x⟫) (volume.restrict Ω) :=
    integrable_inner_of_memLp (M.memLp_diamondGradOn S uCell uDir M.volume_domain_lt_top)
      (M.memLp_rankOneGradOn S φ M.volume_domain_lt_top)
  have hint2 : IntegrableOn (fun x ↦ M.faceInterpSub S (fun _ ↦ 1) x *
      ⟪M.diamondGradOn S uCell uDir x, M.rankOneGradOn S φ x⟫) Ω volume :=
    hint1.bdd_mul (M.measurable_faceInterpSub S (fun _ ↦ 1)).aestronglyMeasurable
      (Eventually.of_forall (M.norm_faceInterpSub_le S (fun _ ↦ 1)))
  have hcongr : ∫ x in Ω, ⟪M.diamondGradOn S uCell uDir x, M.rankOneGradOn S φ x⟫ =
      ∫ x in Ω, M.faceInterpSub S (fun _ ↦ 1) x *
        ⟪M.diamondGradOn S uCell uDir x, M.rankOneGradOn S φ x⟫ := by
    rw [M.setIntegral_domain_eq_sum_diamond hint1, M.setIntegral_domain_eq_sum_diamond hint2]
    refine Finset.sum_congr rfl fun σ _ ↦ integral_congr_ae ?_
    filter_upwards [M.faceInterpSub_ae_eq S (fun _ ↦ (1 : ℝ)) σ,
      M.diamondGradOn_ae_eq_diamondGradVec S uCell uDir σ,
      M.rankOneGradOn_ae_eq_rankOneGradVec S φ σ] with x h1 h2 h3
    rw [h1, h2, h3]; split_ifs <;> simp
  rw [hcongr, h]; simp

/-- Exact convective pairing identity against a constant vector `g`:
$$\int_\Omega w_{\mathcal{E}}(x)
    \langle G_{\mathcal{E}}(\varphi_{\mathcal{T}})(x), g \rangle\,\mathrm{d}x
  = \sum_{\sigma \in \mathcal{E}} a_\sigma w_\sigma
      (\varphi(x_{K_\sigma,\sigma}) - \varphi(x_{K_\sigma}))\,
      (d_\sigma \langle n_{K_\sigma,\sigma}, g \rangle).$$ -/
theorem setIntegral_faceInterp_inner_diamondGrad_const (w : M.Face → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    ∫ x in Ω, M.faceInterp w x *
        ⟪M.diamondGrad (M.cellSample φ) (M.dirSample φ) x, g⟫ =
      ∑ σ : M.Face, M.transmissivity σ * w σ *
        (φ (M.mirrorCenter (M.faceCell σ) σ) - φ (M.center (M.faceCell σ))) *
        (M.distFace σ * ⟪M.outNormal (M.faceCell σ) σ, g⟫) := by
  have hint_in : Integrable
      (fun x ↦ ⟪M.diamondGrad (M.cellSample φ) (M.dirSample φ) x, g⟫) (volume.restrict Ω) := by
    have : IsFiniteMeasure (volume.restrict Ω) :=
      isFiniteMeasure_restrict.2 M.volume_domain_lt_top.ne
    exact integrable_inner_of_memLp
      (M.memLp_diamondGradOn Finset.univ (M.cellSample φ) (M.dirSample φ) M.volume_domain_lt_top)
      (memLp_const g)
  rw [M.setIntegral_domain_eq_sum_diamond
    (hint_in.bdd_mul (M.measurable_faceInterp w).aestronglyMeasurable
      (Eventually.of_forall (M.norm_faceInterpSub_le Finset.univ w)))]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hcongr : ∀ᵐ x ∂volume.restrict (M.diamond σ),
      M.faceInterp w x * ⟪M.diamondGrad (M.cellSample φ) (M.dirSample φ) x, g⟫ =
        w σ * ⟪M.diamondGradVec (M.cellSample φ) (M.dirSample φ) σ, g⟫ := by
    filter_upwards [M.faceInterp_ae_eq w σ,
      M.diamondGradOn_ae_eq_diamondGradVec Finset.univ (M.cellSample φ) (M.dirSample φ) σ]
      with x h1 h2
    rw [h1, diamondGrad_def, h2, ite_eq_left (Finset.mem_univ σ)]
  rw [integral_congr_ae hcongr, setIntegral_const, smul_eq_mul, diamondGradVec_def,
    real_inner_smul_left, M.mirror_sample_eq_mirrorCenter, cellSample_def,
    M.volume_real_diamond_eq_transmissivity σ]
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M.dim_pos.ne'
  have hdist : M.distFace σ ≠ 0 := (M.distFace_pos σ).ne'
  field_simp

/-- Quantitative oscillation bound for `rankOneGradVec`: if `φ ∈ C¹(ℝ^d)` and
`‖∇φ(y) - ∇φ(z)‖ ≤ ε` whenever `y ∈ closure Ω` and `dist y z ≤ 2 * M.meshSize`, then
`‖M.rankOneGradVec φ σ - ∇φ(x)‖ ≤ 2 * ε` for every face `σ` and every `x ∈ M.diamond σ`. -/
theorem norm_rankOneGradVec_sub_gradient_le {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 1 φ) {ε : ℝ} (hε : 0 ≤ ε)
    (hmod : ∀ y ∈ closure Ω, ∀ z : EuclideanSpace ℝ (Fin d), dist y z ≤ 2 * M.meshSize →
      ‖∇ φ y - ∇ φ z‖ ≤ ε)
    (σ : M.Face) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ M.diamond σ) :
    ‖M.rankOneGradVec φ σ - ∇ φ x‖ ≤ 2 * ε := by
  have hK := M.mem_cellFaces_faceCell σ
  have hxK_mem : M.center (M.faceCell σ) ∈ M.diamond σ :=
    M.diamond_def σ ▸ mem_biUnion (M.faceCell_mem_incidentCells σ)
      ⟨0, ⟨le_rfl, zero_le_one⟩, (M.face_nonempty σ).some, (M.face_nonempty σ).some_mem, by simp⟩
  have hxK_cl : M.center (M.faceCell σ) ∈ closure Ω := M.diamond_subset_closure σ hxK_mem
  have hosc_x : ‖∇ φ (M.center (M.faceCell σ)) - ∇ φ x‖ ≤ ε :=
    hmod _ hxK_cl x (M.dist_le_two_mul_meshSize_of_mem_diamond hxK_mem hx)
  by_cases hN : σ ∈ M.neuFaces
  · rw [rankOneGradVec_def, ite_eq_left hN]; exact hosc_x.trans (by linarith)
  · rw [rankOneGradVec_def, ite_eq_right hN]
    let K := M.faceCell σ; let xK := M.center K
    let yK := M.mirrorCenter K σ; let n := M.outNormal K σ
    have hseg_eq : yK - xK = M.distFace σ • n := M.mirrorCenter_sub_center hK hN
    let g : ℝ → ℝ := fun t ↦ φ (xK + t • (yK - xK))
    have hg_deriv : ∀ t : ℝ, HasDerivAt g ⟪∇ φ (xK + t • (yK - xK)), yK - xK⟫ t := fun t ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ xK + s • (yK - xK)) (yK - xK) t := by
        simpa using (hasDerivAt_id t |>.smul_const (yK - xK)).const_add xK
      have hcomp := (hφ.differentiable one_ne_zero (xK + t • (yK - xK))).hasFDerivAt.comp_hasDerivAt
        t hline
      rwa [← inner_gradient_left] at hcomp
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope g
      (fun t ↦ ⟪∇ φ (xK + t • (yK - xK)), yK - xK⟫) zero_lt_one
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hg_deriv t)
    have hslope : (M.mirror (M.cellSample φ) (M.dirSample φ) K σ - M.cellSample φ K) /
        M.distFace σ = ⟪∇ φ (xK + ξ • (yK - xK)), n⟫ := by
      have hg0 : g 0 = M.cellSample φ K := by simp [g, cellSample_def, xK]
      have hg1 : g 1 = M.mirror (M.cellSample φ) (M.dirSample φ) K σ := by
        simp [g, M.mirror_sample_eq_mirrorCenter φ K σ, yK]
      rw [hg1, hg0, sub_zero, div_one] at hξ_eq
      have hξ' : M.distFace σ * ⟪∇ φ (xK + ξ • (yK - xK)), n⟫ =
          M.mirror (M.cellSample φ) (M.dirSample φ) K σ - M.cellSample φ K := by
        simpa only [← real_inner_smul_right, ← hseg_eq] using hξ_eq
      rw [← hξ', mul_div_cancel_left₀ _ (M.distFace_pos σ).ne']
    have hdist_ξ : dist xK (xK + ξ • (yK - xK)) ≤ 2 * M.meshSize := by
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left, hseg_eq, smul_smul, norm_smul,
        M.outNormal_norm K σ hK, mul_one,
        Real.norm_of_nonneg (mul_nonneg hξ_mem.1.le (M.distFace_pos σ).le)]
      exact (mul_le_of_le_one_left (M.distFace_pos σ).le hξ_mem.2.le).trans
        (M.distFace_le_two_mul_meshSize σ)
    have hcoeff : |⟪∇ φ (xK + ξ • (yK - xK)), n⟫ - ⟪∇ φ xK, n⟫| ≤ ε := by
      rw [abs_sub_comm, ← inner_sub_left]
      have hle := abs_real_inner_le_norm (∇ φ xK - ∇ φ (xK + ξ • (yK - xK))) n
      rw [M.outNormal_norm K σ hK, mul_one] at hle
      exact hle.trans (hmod _ hxK_cl _ hdist_ξ)
    change ‖∇ φ xK + ((M.mirror (M.cellSample φ) (M.dirSample φ) K σ - M.cellSample φ K) /
        M.distFace σ - ⟪∇ φ xK, n⟫) • n - ∇ φ x‖ ≤ 2 * ε
    rw [hslope, add_sub_right_comm]
    calc ‖∇ φ xK - ∇ φ x + (⟪∇ φ (xK + ξ • (yK - xK)), n⟫ - ⟪∇ φ xK, n⟫) • n‖
        ≤ ‖∇ φ xK - ∇ φ x‖ + ‖(⟪∇ φ (xK + ξ • (yK - xK)), n⟫ - ⟪∇ φ xK, n⟫) • n‖ :=
          norm_add_le _ _
      _ = ‖∇ φ xK - ∇ φ x‖ + |⟪∇ φ (xK + ξ • (yK - xK)), n⟫ - ⟪∇ φ xK, n⟫| := by
          rw [norm_smul, M.outNormal_norm K σ hK, mul_one, Real.norm_eq_abs]
      _ ≤ ε + ε := add_le_add hosc_x hcoeff
      _ = 2 * ε := by ring

/-- Almost-everywhere `L^∞(Ω)` oscillation bound for `rankOneGrad`. -/
theorem ae_norm_rankOneGrad_sub_gradient_le {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 1 φ) {ε : ℝ} (hε : 0 ≤ ε)
    (hmod : ∀ y ∈ closure Ω, ∀ z : EuclideanSpace ℝ (Fin d), dist y z ≤ 2 * M.meshSize →
      ‖∇ φ y - ∇ φ z‖ ≤ ε) :
    ∀ᵐ x ∂volume.restrict Ω, ‖M.rankOneGrad φ x - ∇ φ x‖ ≤ 2 * ε := by
  rw [Measure.restrict_congr_set M.domain_ae_eq_iUnion_diamond, ae_restrict_iUnion_iff]
  intro σ
  filter_upwards [M.rankOneGradOn_ae_eq_rankOneGradVec Finset.univ φ σ,
    ae_restrict_mem (M.measurableSet_diamond σ)] with x hx hmem
  rw [rankOneGrad_def, hx, ite_eq_left (Finset.mem_univ σ)]
  exact M.norm_rankOneGradVec_sub_gradient_le hφ hε hmod σ hmem

/-- `O(meshSize)` error bound when `∇ φ` is `L`-Lipschitz. -/
theorem ae_norm_rankOneGrad_sub_gradient_le_of_lipschitz {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 1 φ) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ y z : EuclideanSpace ℝ (Fin d), ‖∇ φ y - ∇ φ z‖ ≤ L * dist y z) :
    ∀ᵐ x ∂volume.restrict Ω, ‖M.rankOneGrad φ x - ∇ φ x‖ ≤ 4 * L * M.meshSize :=
  (M.ae_norm_rankOneGrad_sub_gradient_le hφ
    (mul_nonneg hL (mul_nonneg zero_le_two M.meshSize_pos.le))
    fun y _ z hyz ↦ (hLip y z).trans (mul_le_mul_of_nonneg_left hyz hL)).mono
    fun _ hx ↦ hx.trans_eq (by ring)

/-- **Uniform convergence of the Droniou--Eymard rank-1 gradient reconstruction**:
for any `φ ∈ C¹(ℝ^d)` and any sequence of admissible meshes `Mseq m` on `(Ω, ΓD, ΓN)` with
`(Mseq m).meshSize → 0`, for every `ε > 0` eventually every face `σ` and every point
`x ∈ (Mseq m).diamond σ` satisfy `‖(Mseq m).rankOneGradVec φ σ - ∇φ(x)‖ ≤ ε`, and
`∀ᵐ x ∂volume.restrict Ω, ‖(Mseq m).rankOneGrad φ x - ∇φ(x)‖ ≤ ε`. -/
theorem tendsto_rankOneGrad_uniform {Mseq : ℕ → AdmissibleMesh d Ω ΓD ΓN}
    (hsize : Tendsto (fun m ↦ (Mseq m).meshSize) atTop (𝓝 0))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ∀ ε > 0, ∀ᶠ m in atTop,
      (∀ (σ : (Mseq m).Face), ∀ x ∈ (Mseq m).diamond σ,
        ‖(Mseq m).rankOneGradVec φ σ - ∇ φ x‖ ≤ ε) ∧
      (∀ᵐ x ∂volume.restrict Ω, ‖(Mseq m).rankOneGrad φ x - ∇ φ x‖ ≤ ε) := by
  intro ε hε
  obtain ⟨R, hR⟩ := (Mseq 0).isCompact_closure_domain.isBounded.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin d))
  have hgrad_cont : Continuous (fun x ↦ ∇ φ x) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hφ.continuous_fderiv one_ne_zero)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1)).uniformContinuousOn_of_continuous
      hgrad_cont.continuousOn) (ε / 2) (half_pos hε)
  have hev : ∀ᶠ m in atTop, 2 * (Mseq m).meshSize < min 1 δ :=
    (by simpa using hsize.const_mul 2 : Tendsto (fun m ↦ 2 * (Mseq m).meshSize) atTop (𝓝 0))
      |>.eventually (Iio_mem_nhds (lt_min one_pos hδ_pos))
  refine hev.mono fun m hm ↦ ?_
  have hmod : ∀ y ∈ closure Ω, ∀ z : EuclideanSpace ℝ (Fin d),
      dist y z ≤ 2 * (Mseq m).meshSize → ‖∇ φ y - ∇ φ z‖ ≤ ε / 2 := fun y hy z hyz ↦ by
    have hy_ball : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1) :=
      closedBall_subset_closedBall (by linarith) (hR hy)
    have hz_ball : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1) := by
      rw [mem_closedBall_zero_iff]
      have hyR : ‖y‖ ≤ R := mem_closedBall_zero_iff.1 (hR hy)
      calc ‖z‖ = ‖y + (z - y)‖ := by abel_nf
        _ ≤ ‖y‖ + ‖z - y‖ := norm_add_le _ _
        _ = ‖y‖ + dist y z := by rw [dist_comm, dist_eq_norm]
        _ ≤ R + 1 := by linarith [lt_min_iff.1 hm]
    simpa [dist_eq_norm] using (hδ y hy_ball z hz_ball (hyz.trans_lt (lt_min_iff.1 hm).2)).le
  refine ⟨fun σ x hx ↦ ?_, ?_⟩
  · simpa [mul_div_cancel₀ ε two_ne_zero] using
      (Mseq m).norm_rankOneGradVec_sub_gradient_le hφ (half_pos hε).le hmod σ hx
  · simpa [mul_div_cancel₀ ε two_ne_zero] using
      (Mseq m).ae_norm_rankOneGrad_sub_gradient_le hφ (half_pos hε).le hmod

end RankOneTestGradient

end AdmissibleMesh

end PaperLib.NumericalAnalysis.TPFA
