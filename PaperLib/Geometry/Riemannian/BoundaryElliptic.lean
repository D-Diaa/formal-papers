/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BarrierLaplacian
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.PDE.Regularity.Interior
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic
import TauCeti.Geometry.Manifold.Boundary.Basic
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Topology.Connected.Basic

/-!
# Elliptic Operators, Hopf Minimum Principle, and Boundary Barriers

Coordinate elliptic operator theory for `laplaceBeltrami (𝓡∂ (n + 1))` on smooth Riemannian
`(n + 1)`-manifolds with boundary modeled on `EuclideanHalfSpace (n + 1)`, working directly in
`extChartAt (𝓡∂ (n + 1)) α` so the boundary inequality `0 ≤ z 0` is preserved verbatim.

## Main declarations

* Interior topology: `isOpen_halfSpace_interior`, `dense_interior_of_halfSpace`,
  `isPreconnected_interior_of_connectedSpace`.
* Chart operators: `halfSpaceInteriorTarget`, `isOpen_halfSpaceInteriorTarget`,
  `halfSpaceChartMetricInv`, `halfSpaceChartDensity`, `halfSpaceChartDivMatrix`,
  `halfSpaceChartDrift`, `exists_halfSpace_elliptic_bounds_on_compact`,
  `halfSpace_chartDensity_mul_laplaceBeltrami_eq_divMatrixGradient`,
  `halfSpace_laplaceBeltrami_eq_nondivergence`.
* Hopf strong minimum principle: `eqOn_zero_interior_of_nonneg_of_laplaceBeltrami_le`,
  `eq_zero_of_continuous_of_nonneg_of_laplaceBeltrami_le`.
* Uniform boundary barrier: `exists_boundary_barrier_nhds_le`.
-/

noncomputable section
public section

open Bundle FiberBundle Filter Matrix Metric Riemannian.Tensor Set Topology
open TauCeti.Manifold TauCeti.PDE
open scoped ContDiff Gradient Manifold Matrix RealInnerProductSpace Topology

namespace TauCeti.Manifold

/-! ### 1. Topology of the interior of a manifold with boundary -/

section HalfSpaceChartTarget

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- The open interior slice of the extended half-space chart target at `α`. -/
def halfSpaceInteriorTarget (α : M) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  (extChartAt (𝓡∂ (n + 1)) α).target ∩ {z | 0 < z 0}

@[simp]
theorem mem_halfSpaceInteriorTarget {α : M} {z : EuclideanSpace ℝ (Fin (n + 1))} :
    z ∈ halfSpaceInteriorTarget (n := n) α ↔ z ∈ (extChartAt (𝓡∂ (n + 1)) α).target ∧ 0 < z 0 := by
  rfl

private lemma isOpen_symm_preimage_chart_target (α : M) :
    IsOpen ((𝓡∂ (n + 1)).symm ⁻¹' (chartAt (EuclideanHalfSpace (n + 1)) α).target) :=
  (chartAt (EuclideanHalfSpace (n + 1)) α).open_target.preimage (𝓡∂ (n + 1)).continuous_invFun

private lemma halfSpaceInteriorTarget_eq_interior_target (α : M) :
    halfSpaceInteriorTarget (n := n) α = interior (extChartAt (𝓡∂ (n + 1)) α).target := by
  rw [extChartAt_target, interior_inter, (isOpen_symm_preimage_chart_target α).interior_eq,
    interior_range_modelWithCornersEuclideanHalfSpace (n + 1)]
  ext z
  simp only [halfSpaceInteriorTarget, extChartAt_target, mem_inter_iff, mem_ofPred_eq,
    range_modelWithCornersEuclideanHalfSpace]
  exact ⟨fun ⟨⟨hzO, _⟩, hz⟩ ↦ ⟨hzO, hz⟩, fun ⟨hzO, hz⟩ ↦ ⟨⟨hzO, hz.le⟩, hz⟩⟩

/-- The interior slice of a half-space extended chart target is open. -/
theorem isOpen_halfSpaceInteriorTarget (α : M) :
    IsOpen (halfSpaceInteriorTarget (n := n) α) := by
  rw [halfSpaceInteriorTarget_eq_interior_target]
  exact isOpen_interior

private lemma exists_ball_inter_range_subset_target (p : M) :
    ∃ r : ℝ, 0 < r ∧
      ball (extChartAt (𝓡∂ (n + 1)) p p) r ∩ range (𝓡∂ (n + 1)) ⊆
        (extChartAt (𝓡∂ (n + 1)) p).target := by
  have hpO := (extChartAt_target (I := 𝓡∂ (n + 1)) p ▸ mem_extChartAt_target p).1
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_symm_preimage_chart_target (n := n) p) _ hpO
  exact ⟨r, hr, fun _ hz ↦ by rw [extChartAt_target]; exact ⟨hball hz.1, hz.2⟩⟩

private lemma fderivWithin_range_eq_fderivWithin_target (α : M)
    {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∈ (extChartAt (𝓡∂ (n + 1)) α).target) :
    fderivWithin ℝ g (range (𝓡∂ (n + 1))) z =
      fderivWithin ℝ g (extChartAt (𝓡∂ (n + 1)) α).target z := by
  have hzO := (extChartAt_target (I := 𝓡∂ (n + 1)) α ▸ hz).1
  rw [extChartAt_target, Set.inter_comm,
    fderivWithin_inter ((isOpen_symm_preimage_chart_target (n := n) α).mem_nhds hzO)]

end HalfSpaceChartTarget

section InteriorTopology

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]

private lemma symm_mem_baseSet {α : M} {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∈ (extChartAt (𝓡∂ (n + 1)) α).target) :
    (extChartAt (𝓡∂ (n + 1)) α).symm z ∈
      (trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
        (TangentSpace (𝓡∂ (n + 1))) α).baseSet := by
  have hsrc := (extChartAt (𝓡∂ (n + 1)) α).map_target hz
  rw [extChartAt_source] at hsrc
  simpa only [TangentBundle.trivializationAt_baseSet] using hsrc

private lemma mem_interior_iff_extChartAt_mem_halfSpaceInteriorTarget {α y : M}
    (hy : y ∈ (extChartAt (𝓡∂ (n + 1)) α).source) :
    y ∈ (𝓡∂ (n + 1)).interior M ↔ extChartAt (𝓡∂ (n + 1)) α y ∈ halfSpaceInteriorTarget α := by
  rw [halfSpaceInteriorTarget_eq_interior_target]
  have hy' : y ∈ (chartAt (EuclideanHalfSpace (n + 1)) α).source := by rwa [extChartAt_source] at hy
  exact (𝓡∂ (n + 1)).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ α) hy'

private lemma mem_interior_symm_iff_pos {α : M} {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∈ (extChartAt (𝓡∂ (n + 1)) α).target) :
    (extChartAt (𝓡∂ (n + 1)) α).symm z ∈ (𝓡∂ (n + 1)).interior M ↔ 0 < z 0 := by
  rw [mem_interior_iff_extChartAt_mem_halfSpaceInteriorTarget
      ((extChartAt (𝓡∂ (n + 1)) α).map_target hz),
    (extChartAt (𝓡∂ (n + 1)) α).right_inv hz]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hz, h⟩⟩

private lemma mem_boundary_symm_iff_zero {α : M} {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∈ (extChartAt (𝓡∂ (n + 1)) α).target) :
    (extChartAt (𝓡∂ (n + 1)) α).symm z ∈ (𝓡∂ (n + 1)).boundary M ↔ z 0 = 0 := by
  have hnn : 0 ≤ z 0 := by
    have hmem := extChartAt_target_subset_range (I := 𝓡∂ (n + 1)) α hz
    rwa [range_modelWithCornersEuclideanHalfSpace (n + 1)] at hmem
  have hnot : (extChartAt (𝓡∂ (n + 1)) α).symm z ∈ (𝓡∂ (n + 1)).boundary M ↔
      (extChartAt (𝓡∂ (n + 1)) α).symm z ∉ (𝓡∂ (n + 1)).interior M :=
    (𝓡∂ (n + 1)).isBoundaryPoint_iff_not_isInteriorPoint ((extChartAt (𝓡∂ (n + 1)) α).symm z)
  rw [hnot, mem_interior_symm_iff_pos hz]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma contDiffAt_comp_extChartAt_symm {α : M} {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∈ halfSpaceInteriorTarget α) {k : ℕ∞} {f : M → ℝ}
    (hf : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) k f ((extChartAt (𝓡∂ (n + 1)) α).symm z)) :
    ContDiffAt ℝ k (f ∘ (extChartAt (𝓡∂ (n + 1)) α).symm) z :=
  contMDiffAt_iff_contDiffAt.mp <| hf.comp z <|
    ((contMDiffOn_extChartAt_symm (I := 𝓡∂ (n + 1)) α).of_le
      (WithTop.coe_le_coe.mpr le_top)).contMDiffAt
      (Filter.mem_of_superset ((isOpen_halfSpaceInteriorTarget α).mem_nhds hz) fun _ hw ↦ hw.1)

/-- The interior of a smooth manifold with boundary modeled on `𝓡∂ (n + 1)` is open. -/
theorem isOpen_halfSpace_interior : IsOpen ((𝓡∂ (n + 1)).interior M) :=
  (𝓡∂ (n + 1)).isOpen_interior (n := ∞) (by simp)

/-- The interior of a smooth manifold with boundary modeled on `𝓡∂ (n + 1)` is dense in `M`. -/
theorem dense_interior_of_halfSpace : Dense ((𝓡∂ (n + 1)).interior M) := by
  rw [dense_iff_inter_open]
  intro U hU ⟨p, hpU⟩
  obtain ⟨r, hr, hsub⟩ := exists_ball_inter_range_subset_target (n := n) p
  set φ := extChartAt (𝓡∂ (n + 1)) p; set z₀ := φ p
  have hz₀_nn : 0 ≤ z₀ 0 := by
    have hmem := extChartAt_target_subset_range (I := 𝓡∂ (n + 1)) p (mem_extChartAt_target p)
    rwa [range_modelWithCornersEuclideanHalfSpace (n + 1)] at hmem
  have hpre : φ.symm ⁻¹' U ∈ 𝓝[φ.target] z₀ := by
    refine (continuousOn_extChartAt_symm p z₀ (mem_extChartAt_target p)).preimage_mem_nhdsWithin ?_
    rw [φ.left_inv (mem_extChartAt_source p)]; exact hU.mem_nhds hpU
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhdsWithin_iff.mp hpre
  set t : ℝ := min (r / 2) (δ / 2); have ht_pos : 0 < t := lt_min (half_pos hr) (half_pos hδ)
  set z : EuclideanSpace ℝ (Fin (n + 1)) := z₀ + t • EuclideanSpace.single 0 1
  have hdist : dist z z₀ = t := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le,
      PiLp.norm_single, norm_one, mul_one]
  have hz_pos : 0 < z 0 := by
    have h0 : z 0 = z₀ 0 + t := by simp [z]
    linarith
  have hz_t : z ∈ φ.target := hsub
    ⟨by rw [mem_ball, hdist]; exact (min_le_left _ _).trans_lt (half_lt_self hr),
     by rw [range_modelWithCornersEuclideanHalfSpace (n + 1)]; exact hz_pos.le⟩
  exact ⟨φ.symm z, hδsub ⟨by
      rw [mem_ball, hdist]; exact (min_le_right _ _).trans_lt (half_lt_self hδ),
    hz_t⟩, (mem_interior_symm_iff_pos hz_t).mpr hz_pos⟩

/-- The interior of a connected smooth manifold with boundary modeled on `𝓡∂ (n + 1)` is
preconnected. -/
theorem isPreconnected_interior_of_connectedSpace [ConnectedSpace M] :
    IsPreconnected ((𝓡∂ (n + 1)).interior M) := by
  intro U V hU hV hsub hIU hIV
  by_contra hdisj; rw [Set.not_nonempty_iff_eq_empty] at hdisj
  set intM : Set M := (𝓡∂ (n + 1)).interior M
  have hint_open : IsOpen intM := isOpen_halfSpace_interior (n := n)
  set U' : Set M := {p : M | ∃ W ∈ 𝓝 p, W ∩ intM ⊆ U}
  set V' : Set M := {p : M | ∃ W ∈ 𝓝 p, W ∩ intM ⊆ V}
  have hopen_ext : ∀ S : Set M, IsOpen {p : M | ∃ W ∈ 𝓝 p, W ∩ intM ⊆ S} := fun _ ↦
    isOpen_iff_mem_nhds.mpr fun _ ⟨W, hW, hWS⟩ ↦
      Filter.mem_of_superset (interior_mem_nhds.mpr hW) fun _ hq ↦
        ⟨W, mem_nhds_iff.mpr ⟨interior W, interior_subset, isOpen_interior, hq⟩, hWS⟩
  have hU'_ne : (univ ∩ U').Nonempty := by
    obtain ⟨p, hpI, hpU⟩ := hIU
    exact ⟨p, trivial, U ∩ intM, (hU.inter hint_open).mem_nhds ⟨hpU, hpI⟩, fun _ h ↦ h.1.1⟩
  have hV'_ne : (univ ∩ V').Nonempty := by
    obtain ⟨p, hpI, hpV⟩ := hIV
    exact ⟨p, trivial, V ∩ intM, (hV.inter hint_open).mem_nhds ⟨hpV, hpI⟩, fun _ h ↦ h.1.1⟩
  have hcover : univ ⊆ U' ∪ V' := by
    intro p _
    obtain ⟨r, hr, hball_sub⟩ := exists_ball_inter_range_subset_target (n := n) p
    set φ := extChartAt (𝓡∂ (n + 1)) p
    set B : Set (EuclideanSpace ℝ (Fin (n + 1))) := ball (φ p) r ∩ {z | 0 < z 0}
    have hB_sub_t : B ⊆ φ.target := fun z hz ↦ hball_sub ⟨hz.1, by
      rw [range_modelWithCornersEuclideanHalfSpace (n + 1)]
      exact le_of_lt (show 0 < z 0 from hz.2)⟩
    have hB_conv : Convex ℝ B := (convex_ball (φ p) r).inter fun x hx y hy a b ha hb hab ↦ by
      change 0 < (a • x + b • y) 0; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hx' : 0 < x 0 := hx; have hy' : 0 < y 0 := hy
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        rw [ha0, hb1]; linarith
      · have : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0); nlinarith
    set W : Set M := (chartAt (EuclideanHalfSpace (n + 1)) p).source ∩ φ ⁻¹' ball (φ p) r
    have hW_nhds : W ∈ 𝓝 p := (isOpen_extChartAt_preimage (I := 𝓡∂ (n + 1)) p isOpen_ball).mem_nhds
      ⟨mem_chart_source _ p, mem_ball_self hr⟩
    have hW_img : φ.symm '' B = W ∩ intM := by
      ext q; constructor
      · rintro ⟨z, hzB, rfl⟩
        have hzt := hB_sub_t hzB
        have hsrc : φ.symm z ∈ (chartAt (EuclideanHalfSpace (n + 1)) p).source := by
          have h := φ.map_target hzt; rwa [extChartAt_source] at h
        refine ⟨⟨hsrc, ?_⟩, (mem_interior_symm_iff_pos hzt).mpr hzB.2⟩
        change φ (φ.symm z) ∈ ball (φ p) r; rw [φ.right_inv hzt]; exact hzB.1
      · rintro ⟨⟨hq_src, hq_ball⟩, hq_int⟩
        have hq_esrc : q ∈ φ.source := by rwa [extChartAt_source]
        exact ⟨φ q, ⟨hq_ball,
          ((mem_interior_iff_extChartAt_mem_halfSpaceInteriorTarget hq_esrc).mp hq_int).2⟩,
          φ.left_inv hq_esrc⟩
    have hW_preconn := hW_img ▸
      hB_conv.isPreconnected.image φ.symm ((continuousOn_extChartAt_symm p).mono hB_sub_t)
    by_cases hWU : (W ∩ intM ∩ U).Nonempty
    · by_cases hWV : (W ∩ intM ∩ V).Nonempty
      · obtain ⟨q, ⟨-, hqI⟩, hqUV⟩ := hW_preconn U V hU hV (fun _ h ↦ hsub h.2) hWU hWV
        have : q ∈ intM ∩ (U ∩ V) := ⟨hqI, hqUV⟩; rw [hdisj] at this; exact this.elim
      · rw [Set.not_nonempty_iff_eq_empty] at hWV
        refine Or.inl ⟨W, hW_nhds, fun q hq ↦ (hsub hq.2).resolve_right fun hqV ↦ ?_⟩
        have : q ∈ W ∩ intM ∩ V := ⟨hq, hqV⟩; rw [hWV] at this; exact this
    · rw [Set.not_nonempty_iff_eq_empty] at hWU
      refine Or.inr ⟨W, hW_nhds, fun q hq ↦ (hsub hq.2).resolve_left fun hqU ↦ ?_⟩
      have : q ∈ W ∩ intM ∩ U := ⟨hq, hqU⟩; rw [hWU] at this; exact this
  obtain ⟨p, -, ⟨W₁, hW₁, hW₁U⟩, ⟨W₂, hW₂, hW₂V⟩⟩ :=
    isPreconnected_univ U' V' (hopen_ext U) (hopen_ext V) hcover hU'_ne hV'_ne
  obtain ⟨q, hqI, hqW⟩ :=
    (dense_interior_of_halfSpace (n := n)).inter_nhds_nonempty (Filter.inter_mem hW₁ hW₂)
  have hq : q ∈ intM ∩ (U ∩ V) := ⟨hqI, hW₁U ⟨hqW.1, hqI⟩, hW₂V ⟨hqW.2, hqI⟩⟩
  rw [hdisj] at hq; exact hq

private def stdToFinChangeMatrix (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) ℝ :=
  (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.toMatrix
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin (n + 1))))

private def finToStdChangeMatrix (n : ℕ) :
    Matrix (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) (Fin (n + 1)) ℝ :=
  (Module.finBasis ℝ (EuclideanSpace ℝ (Fin (n + 1)))).toMatrix
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis

private lemma stdToFin_mul_finToStd (n : ℕ) :
    stdToFinChangeMatrix n * finToStdChangeMatrix n = 1 :=
  Module.Basis.toMatrix_mul_toMatrix_flip
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin (n + 1))))

private lemma finBasis_eq_sum_stdToFin (n : ℕ)
    (k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) :
    Module.finBasis ℝ (EuclideanSpace ℝ (Fin (n + 1))) k =
      ∑ i, stdToFinChangeMatrix n i k • EuclideanSpace.single i 1 := by
  conv_lhs =>
    rw [← (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.sum_repr
      (Module.finBasis ℝ (EuclideanSpace ℝ (Fin (n + 1))) k)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [stdToFinChangeMatrix, Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply]

private lemma mvfderiv_chartLocalFrame_halfSpace (α : M)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ halfSpaceInteriorTarget α)
    {f : M → ℝ} (hf : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) f ((extChartAt (𝓡∂ (n + 1)) α).symm z))
    (k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) :
    mvfderiv (𝓡∂ (n + 1)) f ((extChartAt (𝓡∂ (n + 1)) α).symm z)
      (chartLocalFrame (I := 𝓡∂ (n + 1)) α k ((extChartAt (𝓡∂ (n + 1)) α).symm z)) =
      ∑ i, stdToFinChangeMatrix n i k *
        fderiv ℝ (f ∘ (extChartAt (𝓡∂ (n + 1)) α).symm) z (EuclideanSpace.single i 1) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hy_src : (extChartAt (𝓡∂ (n + 1)) α).symm z ∈
      (chartAt (EuclideanHalfSpace (n + 1)) α).source := by
    have h := (extChartAt (𝓡∂ (n + 1)) α).map_target hz.1; rwa [extChartAt_source] at h
  have hrange_nhds : range (𝓡∂ (n + 1)) ∈ 𝓝 z :=
    Filter.mem_of_superset ((isOpen_halfSpaceInteriorTarget α).mem_nhds hz) fun _ hw ↦
      extChartAt_target_subset_range α hw.1
  have hsymm :=
    (mdifferentiableWithinAt_extChartAt_symm (I := 𝓡∂ (n + 1)) hz.1).mdifferentiableAt hrange_nhds
  have hcomp := mvfderiv_comp_apply_of_eq (g := f) z hf hsymm rfl
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin (n + 1))) k)
  rw [mvfderiv_eq_fderiv] at hcomp
  have h1 : mvfderiv (𝓡∂ (n + 1)) f ((extChartAt (𝓡∂ (n + 1)) α).symm z)
      (chartLocalFrame (I := 𝓡∂ (n + 1)) α k ((extChartAt (𝓡∂ (n + 1)) α).symm z)) =
      fderiv ℝ (f ∘ (extChartAt (𝓡∂ (n + 1)) α).symm) z
        (Module.finBasis ℝ (EuclideanSpace ℝ (Fin (n + 1))) k) := by
    rw [chartLocalFrame_eq_symmL, TangentBundle.symmL_trivializationAt hy_src,
      (extChartAt (𝓡∂ (n + 1)) α).right_inv hz.1, mfderivWithin_of_mem_nhds hrange_nhds]
    exact hcomp.symm
  rw [h1, finBasis_eq_sum_stdToFin n k, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]

end InteriorTopology

/-! ### 2. Coordinate elliptic operators in half-space charts -/

section HalfSpaceOperatorsPointwise

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- The inverse metric matrix in the standard basis `EuclideanSpace.basisFun (Fin (n + 1)) ℝ`
of the extended half-space chart at `α`. -/
def halfSpaceChartMetricInv (α : M) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  stdToFinChangeMatrix n *
    chartInvGramMatrix (I := 𝓡∂ (n + 1)) α ((extChartAt (𝓡∂ (n + 1)) α).symm z) *
    (stdToFinChangeMatrix n)ᵀ

/-- The Riemannian chart volume density read in the extended half-space chart at `α`. -/
def halfSpaceChartDensity (α : M) (z : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  chartVolumeDensity (I := 𝓡∂ (n + 1)) α ((extChartAt (𝓡∂ (n + 1)) α).symm z)

@[simp]
theorem halfSpaceChartDensity_def (α : M) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    halfSpaceChartDensity α z =
      chartVolumeDensity (I := 𝓡∂ (n + 1)) α ((extChartAt (𝓡∂ (n + 1)) α).symm z) := by
  rfl

/-- The divergence-form elliptic coefficient matrix `ρ(z) g⁻¹(z)` in the half-space chart at `α`. -/
def halfSpaceChartDivMatrix (α : M) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  halfSpaceChartDensity α z • halfSpaceChartMetricInv α z

@[simp]
theorem halfSpaceChartDivMatrix_def (α : M) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    halfSpaceChartDivMatrix α z = halfSpaceChartDensity α z • halfSpaceChartMetricInv α z := by
  rfl

/-- The non-divergence drift vector field in the half-space chart at `α`, defined via
`fderivWithin` along `range (𝓡∂ (n + 1))` so it extends smoothly up to the boundary `{z 0 = 0}`. -/
def halfSpaceChartDrift (α : M) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  ∑ j, ((halfSpaceChartDensity α z)⁻¹ *
    ∑ i, fderivWithin ℝ (fun w ↦ halfSpaceChartDivMatrix α w i j) (range (𝓡∂ (n + 1))) z
      (EuclideanSpace.single i 1)) • EuclideanSpace.single j 1

/-- The chart volume density is strictly positive on the entire half-space chart target. -/
theorem halfSpaceChartDensity_pos (α : M) {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∈ (extChartAt (𝓡∂ (n + 1)) α).target) : 0 < halfSpaceChartDensity α z :=
  chartVolumeDensity_pos (I := 𝓡∂ (n + 1)) α (symm_mem_baseSet hz)

/-- The standard-basis inverse metric matrix is positive-definite on the half-space chart target. -/
theorem posDef_halfSpaceChartMetricInv (α : M) {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∈ (extChartAt (𝓡∂ (n + 1)) α).target) : (halfSpaceChartMetricInv α z).PosDef := by
  set A := chartInvGramMatrix (I := 𝓡∂ (n + 1)) α ((extChartAt (𝓡∂ (n + 1)) α).symm z)
  have hA : A.PosDef := by
    dsimp only [A]; rw [chartInvGramMatrix_def]
    exact posDef_inv_of_posDef (posDef_chartGramMatrix (I := 𝓡∂ (n + 1)) α (symm_mem_baseSet hz))
  set S := stdToFinChangeMatrix n
  have hAT : Aᵀ = A := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hsymm : (S * A * Sᵀ)ᴴ = S * A * Sᵀ := by
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose, hAT, Matrix.mul_assoc]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun x hx ↦ ?_⟩
  set y := Sᵀ *ᵥ x
  have hy_ne : y ≠ 0 := fun h0 ↦ hx <| by
    have hT : (finToStdChangeMatrix n)ᵀ * Sᵀ = 1 := by
      rw [← Matrix.transpose_mul, stdToFin_mul_finToStd, Matrix.transpose_one]
    have hx' : (finToStdChangeMatrix n)ᵀ *ᵥ y = x := by
      dsimp only [y]; rw [Matrix.mulVec_mulVec, hT, one_mulVec]
    rw [← hx', h0, Matrix.mulVec_zero]
  have heq : star x ⬝ᵥ ((S * A * Sᵀ) *ᵥ x) = star y ⬝ᵥ (A *ᵥ y) := by
    simp only [star_trivial, y, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  dsimp only [halfSpaceChartMetricInv]; rw [heq]
  exact (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hy_ne

/-- The divergence-form coefficient matrix is positive-definite on the half-space chart target. -/
theorem posDef_halfSpaceChartDivMatrix (α : M) {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∈ (extChartAt (𝓡∂ (n + 1)) α).target) : (halfSpaceChartDivMatrix α z).PosDef :=
  posDef_smul_of_pos (posDef_halfSpaceChartMetricInv α hz) (halfSpaceChartDensity_pos α hz)

/-- The standard-basis inverse metric matrix is symmetric on the half-space chart target. -/
theorem isSymm_halfSpaceChartMetricInv (α : M) {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∈ (extChartAt (𝓡∂ (n + 1)) α).target) : (halfSpaceChartMetricInv α z).IsSymm := by
  have hH := (posDef_halfSpaceChartMetricInv α hz).isHermitian.eq
  ext i j; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH i) j

/-- The divergence-form coefficient matrix is symmetric on the half-space chart target. -/
theorem isSymm_halfSpaceChartDivMatrix (α : M) {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∈ (extChartAt (𝓡∂ (n + 1)) α).target) : (halfSpaceChartDivMatrix α z).IsSymm := by
  have hH := (posDef_halfSpaceChartDivMatrix α hz).isHermitian.eq
  ext i j; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH i) j

end HalfSpaceOperatorsPointwise

section HalfSpaceOperatorsSmooth

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- Every entry of `halfSpaceChartMetricInv` is `C^∞` on the entire half-space chart target. -/
theorem contDiffOn_halfSpaceChartMetricInv_entry (α : M) (i j : Fin (n + 1)) :
    ContDiffOn ℝ ∞ (fun z ↦ halfSpaceChartMetricInv α z i j)
      (extChartAt (𝓡∂ (n + 1)) α).target := by
  let _ : IsManifold (𝓡∂ (n + 1)) (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hexp : (fun z ↦ halfSpaceChartMetricInv α z i j) = fun z ↦ ∑ k, ∑ l,
      stdToFinChangeMatrix n i k *
        chartInvGramMatrix (I := 𝓡∂ (n + 1)) α ((extChartAt (𝓡∂ (n + 1)) α).symm z) k l *
        stdToFinChangeMatrix n j l := funext fun z ↦ by
    simp only [halfSpaceChartMetricInv, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hexp]; refine ContDiffOn.sum fun k _ ↦ ContDiffOn.sum fun l _ ↦ ?_
  have hinv := contMDiffOn_iff_contDiffOn.mp <|
    (contMDiffOn_chartInvGramMatrix_entry (I := 𝓡∂ (n + 1)) (n := ∞) α k l).comp
      (contMDiffOn_extChartAt_symm (I := 𝓡∂ (n + 1)) α) (fun _ hz ↦ symm_mem_baseSet hz)
  exact (contDiffOn_const.mul hinv).mul contDiffOn_const

/-- The chart volume density `halfSpaceChartDensity` is `C^∞` on the entire half-space chart
target. -/
theorem contDiffOn_halfSpaceChartDensity (α : M) :
    ContDiffOn ℝ ∞ (halfSpaceChartDensity α) (extChartAt (𝓡∂ (n + 1)) α).target := by
  let _ : IsManifold (𝓡∂ (n + 1)) (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  exact contMDiffOn_iff_contDiffOn.mp <|
    (contMDiffOn_chartVolumeDensity (I := 𝓡∂ (n + 1)) (n := ∞) α).comp
      (contMDiffOn_extChartAt_symm (I := 𝓡∂ (n + 1)) α) (fun _ hz ↦ symm_mem_baseSet hz)

/-- Every entry of `halfSpaceChartDivMatrix` is `C^∞` on the entire half-space chart target. -/
theorem contDiffOn_halfSpaceChartDivMatrix_entry (α : M) (i j : Fin (n + 1)) :
    ContDiffOn ℝ ∞ (fun z ↦ halfSpaceChartDivMatrix α z i j)
      (extChartAt (𝓡∂ (n + 1)) α).target :=
  (contDiffOn_halfSpaceChartDensity α).mul (contDiffOn_halfSpaceChartMetricInv_entry α i j)

private lemma contDiffOn_halfSpaceChartDrift (α : M) :
    ContDiffOn ℝ ∞ (halfSpaceChartDrift (n := n) α) (extChartAt (𝓡∂ (n + 1)) α).target := by
  have huniq := uniqueDiffOn_extChartAt_target (I := 𝓡∂ (n + 1)) α
  refine ContDiffOn.sum fun j _ ↦ ?_
  have hinv := (contDiffOn_halfSpaceChartDensity (n := n) α).inv fun _ hz ↦
    (halfSpaceChartDensity_pos α hz).ne'
  have hsum : ContDiffOn ℝ ∞ (fun z ↦ ∑ i, fderivWithin ℝ (fun w ↦ halfSpaceChartDivMatrix α w i j)
      (range (𝓡∂ (n + 1))) z (EuclideanSpace.single i 1)) (extChartAt (𝓡∂ (n + 1)) α).target := by
    refine ContDiffOn.sum fun i _ ↦ ?_
    have hfd := (contDiffOn_halfSpaceChartDivMatrix_entry α i j).fderivWithin huniq (m := ∞)
      (by simp)
    exact (hfd.clm_apply contDiffOn_const).congr fun _ hz ↦ by
      rw [fderivWithin_range_eq_fderivWithin_target α hz]
  exact (hinv.mul hsum).smul contDiffOn_const

/-- The half-space non-divergence drift vector field is continuous on the entire half-space
chart target, including boundary points. -/
theorem continuousOn_halfSpaceChartDrift (α : M) :
    ContinuousOn (halfSpaceChartDrift (n := n) α) (extChartAt (𝓡∂ (n + 1)) α).target :=
  (contDiffOn_halfSpaceChartDrift (n := n) α).continuousOn

/-- The half-space non-divergence drift vector field is `C^∞` on the interior slice of the
half-space chart target. -/
theorem contDiffOn_halfSpaceChartDrift_interior (α : M) :
    ContDiffOn ℝ ∞ (halfSpaceChartDrift (n := n) α) (halfSpaceInteriorTarget (n := n) α) :=
  (contDiffOn_halfSpaceChartDrift (n := n) α).mono fun _ hz ↦ hz.1

/-- On any compact subset `K` of a half-space chart target (possibly meeting the boundary), the
inverse metric and divergence matrix are uniformly elliptic and the trace and drift are uniformly
bounded. -/
theorem exists_halfSpace_elliptic_bounds_on_compact (α : M)
    {K : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hK : IsCompact K)
    (hKsub : K ⊆ (extChartAt (𝓡∂ (n + 1)) α).target) :
    ∃ lam Lam β : ℝ, 0 < lam ∧ 0 < Lam ∧ 0 < β ∧
      UniformlyEllipticOn K (halfSpaceChartMetricInv α) lam Lam ∧
      (∀ z ∈ K, (halfSpaceChartMetricInv α z).trace ≤ Lam) ∧
      (∀ z ∈ K, ‖halfSpaceChartDrift α z‖ ≤ β) ∧
      ∃ lamD LamD : ℝ, UniformlyEllipticOn K (halfSpaceChartDivMatrix α) lamD LamD := by
  obtain ⟨lam, Lam₀, hUE⟩ := exists_uniformlyEllipticOn_of_compact_posDef hK
    (fun i j ↦ ((contDiffOn_halfSpaceChartMetricInv_entry α i j).mono hKsub).continuousOn)
    (fun _ hz ↦ posDef_halfSpaceChartMetricInv α (hKsub hz))
  obtain ⟨lamD, LamD, hUED⟩ := exists_uniformlyEllipticOn_of_compact_posDef hK
    (fun i j ↦ ((contDiffOn_halfSpaceChartDivMatrix_entry α i j).mono hKsub).continuousOn)
    (fun _ hz ↦ posDef_halfSpaceChartDivMatrix α (hKsub hz))
  have htr_cont : ContinuousOn (fun z ↦ (halfSpaceChartMetricInv α z).trace) K :=
    continuousOn_finsetSum _ fun i _ ↦
      ((contDiffOn_halfSpaceChartMetricInv_entry α i i).mono hKsub).continuousOn
  have hb_cont : ContinuousOn (fun z ↦ ‖halfSpaceChartDrift α z‖) K :=
    ((continuousOn_halfSpaceChartDrift (n := n) α).mono hKsub).norm
  by_cases hKne : K.Nonempty
  · obtain ⟨z₁, -, hz₁⟩ := hK.exists_isMaxOn hKne htr_cont
    obtain ⟨z₂, -, hz₂⟩ := hK.exists_isMaxOn hKne hb_cont
    refine ⟨lam, max Lam₀ (halfSpaceChartMetricInv α z₁).trace,
      max 1 ‖halfSpaceChartDrift α z₂‖, hUE.pos,
      lt_of_lt_of_le (lt_of_lt_of_le hUE.pos hUE.le) (le_max_left _ _),
      lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      hUE.mono_constants hUE.pos le_rfl (le_max_left _ _),
      fun _ hz ↦ (hz₁ hz).trans (le_max_right _ _),
      fun _ hz ↦ (hz₂ hz).trans (le_max_right _ _), lamD, LamD, hUED⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne
    exact ⟨lam, max 1 Lam₀, 1, hUE.pos, lt_of_lt_of_le zero_lt_one (le_max_left _ _), zero_lt_one,
      hUE.mono_constants hUE.pos le_rfl (le_max_right _ _),
      fun _ h ↦ h.elim, fun _ h ↦ h.elim, lamD, LamD, hUED⟩

/-- **Divergence-form coordinate formula for `laplaceBeltrami` in a half-space chart.**
At any interior point `z ∈ halfSpaceInteriorTarget α` where `f` is `C²`, `ρ(z) * Δf(φ⁻¹(z))`
equals `divMatrixGradient (halfSpaceChartDivMatrix α) (f ∘ φ⁻¹) z`. -/
theorem halfSpace_chartDensity_mul_laplaceBeltrami_eq_divMatrixGradient (α : M)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ halfSpaceInteriorTarget α)
    {f : M → ℝ} (hf : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 2 f ((extChartAt (𝓡∂ (n + 1)) α).symm z)) :
    halfSpaceChartDensity α z *
        laplaceBeltrami (𝓡∂ (n + 1)) f ((extChartAt (𝓡∂ (n + 1)) α).symm z) =
      divMatrixGradient (halfSpaceChartDivMatrix α) (f ∘ (extChartAt (𝓡∂ (n + 1)) α).symm) z := by
  let _ : IsManifold (𝓡∂ (n + 1)) 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡∂ (n + 1)) (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  set φ := extChartAt (𝓡∂ (n + 1)) α
  set y := φ.symm z
  have hy_base := symm_mem_baseSet (n := n) hz.1
  have hgrad_mdiff : MDiffAt (T% (mgradient (𝓡∂ (n + 1)) f)) y :=
    (contMDiffAt_mgradient (I := 𝓡∂ (n + 1)) (f := f) (x := y) (n := 1)
      (by simpa only [one_add_one_eq_two] using hf)).mdifferentiableAt one_ne_zero
  dsimp only [halfSpaceChartDensity]
  rw [laplaceBeltrami_def, chartVolumeDensity_mul_divergence α hy_base hgrad_mdiff,
    divMatrixGradient_def]
  set ψ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → M → ℝ := fun k x ↦
    chartVolumeDensity (I := 𝓡∂ (n + 1)) α x *
      (trivializationAt (EuclideanSpace ℝ (Fin (n + 1))) (TangentSpace (𝓡∂ (n + 1))) α
        |>.localFrameCoeff (𝓡∂ (n + 1)) (Module.finBasis ℝ _) k x (mgradient (𝓡∂ (n + 1)) f x))
  have hψ_mdiff : ∀ k, MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) (ψ k) y := fun k ↦
    (((contMDiffOn_chartVolumeDensity (I := 𝓡∂ (n + 1)) (n := 1) α).contMDiffAt
      ((trivializationAt _ _ α).open_baseSet.mem_nhds hy_base)).mdifferentiableAt one_ne_zero).mul
      (mdifferentiableAt_localFrameCoeff (Module.finBasis ℝ _) hy_base hgrad_mdiff k)
  have hstep1 : ∑ k, mvfderiv (𝓡∂ (n + 1)) (ψ k) y (chartLocalFrame (I := 𝓡∂ (n + 1)) α k y) =
      ∑ i, ∑ k, stdToFinChangeMatrix n i k *
        fderiv ℝ (ψ k ∘ φ.symm) z (EuclideanSpace.single i 1) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ mvfderiv_chartLocalFrame_halfSpace α hz (hψ_mdiff k) k
  rw [hstep1]
  have htarget_nhds : φ.target ∈ 𝓝 z :=
    Filter.mem_of_superset ((isOpen_halfSpaceInteriorTarget α).mem_nhds hz) fun _ hw ↦ hw.1
  have hψ_diff : ∀ k, DifferentiableAt ℝ (ψ k ∘ φ.symm) z := fun k ↦
    mdifferentiableAt_iff_differentiableAt.mp <| (hψ_mdiff k).comp z <|
      (mdifferentiableWithinAt_extChartAt_symm (I := 𝓡∂ (n + 1)) hz.1).mdifferentiableAt
        (Filter.mem_of_superset htarget_nhds (extChartAt_target_subset_range α))
  have hf_ev : ∀ᶠ w in 𝓝 z, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 2 f (φ.symm w) :=
    ((continuousOn_extChartAt_symm α).continuousAt htarget_nhds).tendsto.eventually <|
      (TauCeti.isOpen_setOfPred_contMDiffAt (I := 𝓡∂ (n + 1)) (I' := 𝓘(ℝ)) (n := 2) (f := f)
        (by simp)).mem_nhds hf
  have hu_c2 : ContDiffAt ℝ 2 (f ∘ φ.symm) z := contDiffAt_comp_extChartAt_symm hz hf
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set g_i : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun w ↦
    matrixBilinearForm (halfSpaceChartDivMatrix α w)
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) (∇ (f ∘ φ.symm) w)
  have hg_exp : g_i = fun w ↦ ∑ j, halfSpaceChartDivMatrix α w i j *
      fderiv ℝ (f ∘ φ.symm) w (EuclideanSpace.single j 1) := funext fun w ↦ by
    dsimp only [g_i]; rw [matrixBilinearForm_apply, EuclideanSpace.basisFun_apply]
    simp only [dotProduct, Matrix.mulVec]; rw [Finset.sum_eq_single i]
    · change (EuclideanSpace.single i (1 : ℝ)) i * _ = _
      simp only [PiLp.single_apply, ite_true, one_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← EuclideanSpace.inner_basisFun_real, inner_gradient_left,
          EuclideanSpace.basisFun_apply]
    · intro k _ hki
      have h0 : (EuclideanSpace.single i (1 : ℝ)) k = 0 := by simp [hki]
      change (EuclideanSpace.single i (1 : ℝ)) k * _ = 0; rw [h0, zero_mul]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hsum_eq_ev : (fun w ↦ ∑ k, stdToFinChangeMatrix n i k * (ψ k ∘ φ.symm) w) =ᶠ[𝓝 z] g_i := by
    filter_upwards [(isOpen_halfSpaceInteriorTarget α).mem_nhds hz, hf_ev] with w hw hfw
    rw [hg_exp]
    have hw_src : φ.symm w ∈ (chartAt (EuclideanHalfSpace (n + 1)) α).source := by
      have h := φ.map_target hw.1; rwa [extChartAt_source] at h
    have h1 : ∀ k, (ψ k ∘ φ.symm) w = halfSpaceChartDensity α w *
        ∑ l, chartInvGramMatrix (I := 𝓡∂ (n + 1)) α (φ.symm w) k l *
          ∑ j, stdToFinChangeMatrix n j l *
            fderiv ℝ (f ∘ φ.symm) w (EuclideanSpace.single j 1) := fun k ↦ by
      simp only [Function.comp_apply, ψ, halfSpaceChartDensity]
      rw [localFrameCoeff_mgradient α hw_src k]
      exact congrArg _ <| Finset.sum_congr rfl fun l _ ↦ by
        rw [mvfderiv_chartLocalFrame_halfSpace α hw (hfw.mdifferentiableAt two_ne_zero) l]
    have hexpand : ∀ j, halfSpaceChartDivMatrix α w i j = halfSpaceChartDensity α w *
        ∑ k, ∑ l, stdToFinChangeMatrix n i k *
          chartInvGramMatrix (I := 𝓡∂ (n + 1)) α (φ.symm w) k l *
          stdToFinChangeMatrix n j l := fun j ↦ by
      simp only [halfSpaceChartDivMatrix, halfSpaceChartMetricInv, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    simp_rw [h1, hexpand, Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hg_diff : DifferentiableAt ℝ g_i z := by
    rw [hg_exp]
    have hdu := (hu_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact DifferentiableAt.fun_sum fun j _ ↦
      (((contDiffOn_halfSpaceChartDivMatrix_entry α i j).contDiffAt htarget_nhds).differentiableAt
        (by simp)).mul (hdu.clm_apply (differentiableAt_const _))
  have hfd_sum : ∑ k, stdToFinChangeMatrix n i k *
      fderiv ℝ (ψ k ∘ φ.symm) z (EuclideanSpace.single i 1) =
      fderiv ℝ (fun w ↦ ∑ k, stdToFinChangeMatrix n i k * (ψ k ∘ φ.symm) w) z
        (EuclideanSpace.single i 1) := by
    rw [fderiv_fun_sum (fun k _ ↦ (hψ_diff k).const_mul (stdToFinChangeMatrix n i k)), sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [fderiv_const_mul (hψ_diff k), smul_apply, smul_eq_mul]
  rw [hfd_sum, hsum_eq_ev.fderiv_eq, EuclideanSpace.basisFun_apply, hg_diff.lineDeriv_eq_fderiv]

/-- **Non-divergence coordinate formula for `laplaceBeltrami` in a half-space chart.**
At any interior point `z ∈ halfSpaceInteriorTarget α` where `f` is `C²`, `Δf(φ⁻¹(z))` equals
`∑ᵢⱼ gⁱʲ(z) ∂ᵢ∂ⱼ(f ∘ φ⁻¹)(z) + ∂_{b(z)}(f ∘ φ⁻¹)(z)`. -/
theorem halfSpace_laplaceBeltrami_eq_nondivergence (α : M)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ halfSpaceInteriorTarget α)
    {f : M → ℝ} (hf : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 2 f ((extChartAt (𝓡∂ (n + 1)) α).symm z)) :
    laplaceBeltrami (𝓡∂ (n + 1)) f ((extChartAt (𝓡∂ (n + 1)) α).symm z) =
      ∑ i, ∑ j, halfSpaceChartMetricInv α z i j *
          fderiv ℝ (fderiv ℝ (f ∘ (extChartAt (𝓡∂ (n + 1)) α).symm)) z
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ (f ∘ (extChartAt (𝓡∂ (n + 1)) α).symm) z (halfSpaceChartDrift α z) := by
  have hdiv := halfSpace_chartDensity_mul_laplaceBeltrami_eq_divMatrixGradient α hz hf
  have htarget_nhds : (extChartAt (𝓡∂ (n + 1)) α).target ∈ 𝓝 z :=
    Filter.mem_of_superset ((isOpen_halfSpaceInteriorTarget α).mem_nhds hz) fun _ hw ↦ hw.1
  have ha_diff : ∀ i j, DifferentiableAt ℝ (fun w ↦ halfSpaceChartDivMatrix α w i j) z :=
    fun i j ↦ ((contDiffOn_halfSpaceChartDivMatrix_entry α i j).contDiffAt
      htarget_nhds).differentiableAt (by simp)
  rw [divMatrixGradient_eq_nondivergence ha_diff (contDiffAt_comp_extChartAt_symm hz hf)] at hdiv
  have hrange_nhds := Filter.mem_of_superset htarget_nhds (extChartAt_target_subset_range α)
  have hdrift : fderiv ℝ (f ∘ (extChartAt (𝓡∂ (n + 1)) α).symm) z (halfSpaceChartDrift α z) =
      (halfSpaceChartDensity α z)⁻¹ *
        ∑ j, (∑ i, fderiv ℝ (fun w ↦ halfSpaceChartDivMatrix α w i j) z
          (EuclideanSpace.single i 1)) *
            fderiv ℝ (f ∘ (extChartAt (𝓡∂ (n + 1)) α).symm) z (EuclideanSpace.single j 1) := by
    dsimp only [halfSpaceChartDrift]; rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_assoc]; congr 2
    exact Finset.sum_congr rfl fun i _ ↦ by rw [fderivWithin_of_mem_nhds hrange_nhds]
  have hρ_pos := halfSpaceChartDensity_pos α hz.1
  refine mul_left_cancel₀ hρ_pos.ne' ?_
  rw [hdiv, hdrift, mul_add, ← mul_assoc, mul_inv_cancel₀ hρ_pos.ne', one_mul, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [halfSpaceChartDivMatrix, Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-! ### 3. Global Hopf strong minimum principle on manifolds with boundary -/

/-- **Global Hopf strong minimum principle on the interior.**
Let `u` be `C²` and nonnegative on the interior of a connected smooth Riemannian manifold with
boundary, satisfying `Δu ≤ c u` with continuous `c ≥ 0`. If `u` vanishes at an interior point,
then `u` vanishes identically on the interior. -/
theorem eqOn_zero_interior_of_nonneg_of_laplaceBeltrami_le [ConnectedSpace M]
    {u c : M → ℝ}
    (hu : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) 2 u ((𝓡∂ (n + 1)).interior M))
    (hc_cont : ContinuousOn c ((𝓡∂ (n + 1)).interior M))
    (hc_nn : ∀ x ∈ (𝓡∂ (n + 1)).interior M, 0 ≤ c x)
    (hu_nn : ∀ x ∈ (𝓡∂ (n + 1)).interior M, 0 ≤ u x)
    (hsub : ∀ x ∈ (𝓡∂ (n + 1)).interior M, laplaceBeltrami (𝓡∂ (n + 1)) u x ≤ c x * u x)
    (hzero : ∃ x₀ ∈ (𝓡∂ (n + 1)).interior M, u x₀ = 0) :
    ∀ x ∈ (𝓡∂ (n + 1)).interior M, u x = 0 := by
  obtain ⟨x₀, hx₀, hu₀⟩ := hzero
  set intM : Set M := (𝓡∂ (n + 1)).interior M
  have hopen : IsOpen intM := isOpen_halfSpace_interior (n := n)
  have hconst : EqOn u (Function.const M (u x₀)) intM := by
    refine (isPreconnected_interior_of_connectedSpace (n := n)).eqOn_const_of_eventually_eq hx₀
      (fun x hx ↦ (hu.contMDiffAt (hopen.mem_nhds hx)).continuousAt) fun x hx hux ↦ ?_
    have hux0 : u x = 0 := hux.trans hu₀
    set φ := extChartAt (𝓡∂ (n + 1)) x; set z₀ := φ x
    have hz₀_int : z₀ ∈ halfSpaceInteriorTarget x :=
      (mem_interior_iff_extChartAt_mem_halfSpaceInteriorTarget (mem_extChartAt_source x)).mp hx
    obtain ⟨r, hr, hball_sub⟩ := Metric.isOpen_iff.mp (isOpen_halfSpaceInteriorTarget x) z₀ hz₀_int
    set K : Set (EuclideanSpace ℝ (Fin (n + 1))) := closedBall z₀ (r / 2)
    have hK_sub_int : K ⊆ halfSpaceInteriorTarget x :=
      (closedBall_subset_ball (half_lt_self hr)).trans hball_sub
    have hK_sub_t : K ⊆ φ.target := hK_sub_int.trans fun _ hw ↦ hw.1
    obtain ⟨lam, Lam, β, hlam, -, -, hUE, htr, hb, -⟩ :=
      exists_halfSpace_elliptic_bounds_on_compact x (isCompact_closedBall z₀ (r / 2)) hK_sub_t
    set v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦ -(u (φ.symm z))
    set c' : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦ c (φ.symm z)
    have hsymm_z₀ : φ.symm z₀ = x := φ.left_inv (mem_extChartAt_source x)
    have hK_nhds : K ∈ 𝓝 z₀ := closedBall_mem_nhds z₀ (half_pos hr)
    have hv_c2 : ContDiffAt ℝ 2 v z₀ :=
      (contDiffAt_comp_extChartAt_symm hz₀_int
        (by rw [hsymm_z₀]; exact hu.contMDiffAt (hopen.mem_nhds hx))).neg
    have hc'_cont : ContinuousAt c' z₀ :=
      (by rw [hsymm_z₀]; exact hc_cont.continuousAt (hopen.mem_nhds hx) :
        ContinuousAt c (φ.symm z₀)).comp <|
        (continuousOn_extChartAt_symm x).continuousAt <|
          Filter.mem_of_superset ((isOpen_halfSpaceInteriorTarget x).mem_nhds hz₀_int)
            fun _ hw ↦ hw.1
    have hv_eq_ev : ∀ᶠ z in 𝓝 z₀, v z = v z₀ := by
      refine eventually_eq_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_of_isLocalMax
        (a := halfSpaceChartMetricInv x) (b := halfSpaceChartDrift x) (c := c')
        (lam := lam) (Λ := Lam) (β := β) (γ := c' z₀ + 1) hv_c2 hlam
        (Filter.eventually_of_mem hK_nhds fun _ hz ξ ↦ hUE.lower_bound hz ξ)
        (Filter.eventually_of_mem hK_nhds fun z hz ↦ htr z hz)
        (Filter.eventually_of_mem hK_nhds fun z hz ↦ hb z hz)
        (Filter.eventually_of_mem hK_nhds fun _ hz ↦
          hc_nn _ ((mem_interior_symm_iff_pos (hK_sub_t hz)).mpr (hK_sub_int hz).2))
        ((hc'_cont.eventually (Iio_mem_nhds (lt_add_one (c' z₀)))).mono fun _ h ↦ le_of_lt h)
        (Filter.eventually_of_mem hK_nhds fun z hz ↦ ?_)
        (by simp only [v, hsymm_z₀, hux0, neg_zero, le_rfl])
        (Filter.eventually_of_mem hK_nhds fun z hz ↦ ?_)
      · have hz_int := hK_sub_int hz
        have hy_int : φ.symm z ∈ intM := (mem_interior_symm_iff_pos hz_int.1).mpr hz_int.2
        have hineq := hsub (φ.symm z) hy_int
        rw [halfSpace_laplaceBeltrami_eq_nondivergence x hz_int
          (hu.contMDiffAt (hopen.mem_nhds hy_int))] at hineq
        rw [show v = -(u ∘ φ.symm) from rfl, sum_mul_fderiv_fderiv_add_fderiv_neg]
        dsimp only [Pi.neg_apply, Function.comp_apply, c']; linarith
      · have hz_int := hK_sub_int hz
        have hnn : 0 ≤ u (φ.symm z) := hu_nn _ ((mem_interior_symm_iff_pos hz_int.1).mpr hz_int.2)
        simp only [v, hsymm_z₀, hux0, neg_zero]; linarith
    have hφ_cont : ContinuousAt φ x :=
      (continuousOn_extChartAt (I := 𝓡∂ (n + 1)) x).continuousAt
        (extChartAt_source_mem_nhds (I := 𝓡∂ (n + 1)) x)
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡∂ (n + 1)) x,
      hφ_cont.tendsto.eventually hv_eq_ev] with y hy_src hy_eq
    simp only [v, hsymm_z₀, φ.left_inv hy_src, neg_inj] at hy_eq
    exact hy_eq.trans hux
  exact fun x hx ↦ (hconst hx).trans hu₀

/-- **Global Hopf strong minimum principle up to the boundary.**
Under the hypotheses of `eqOn_zero_interior_of_nonneg_of_laplaceBeltrami_le`, if `u` is
continuous on `M`, then `u` vanishes identically on all of `M`. -/
theorem eq_zero_of_continuous_of_nonneg_of_laplaceBeltrami_le [ConnectedSpace M]
    {u c : M → ℝ} (hu_cont : Continuous u)
    (hu : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) 2 u ((𝓡∂ (n + 1)).interior M))
    (hc_cont : ContinuousOn c ((𝓡∂ (n + 1)).interior M))
    (hc_nn : ∀ x ∈ (𝓡∂ (n + 1)).interior M, 0 ≤ c x)
    (hu_nn : ∀ x ∈ (𝓡∂ (n + 1)).interior M, 0 ≤ u x)
    (hsub : ∀ x ∈ (𝓡∂ (n + 1)).interior M, laplaceBeltrami (𝓡∂ (n + 1)) u x ≤ c x * u x)
    (hzero : ∃ x₀ ∈ (𝓡∂ (n + 1)).interior M, u x₀ = 0) :
    ∀ x : M, u x = 0 :=
  fun x ↦ congrFun (hu_cont.ext_on dense_interior_of_halfSpace continuous_const
    (eqOn_zero_interior_of_nonneg_of_laplaceBeltrami_le hu hc_cont hc_nn hu_nn hsub hzero)) x

/-! ### 4. Uniform boundary barrier lemma -/

private lemma sum_mul_fderiv_fderiv_add_fderiv_norm_sub_sq
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {z₀ z v : EuclideanSpace ℝ (Fin (n + 1))} :
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ fun y ↦ ‖y - z₀‖ ^ 2) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ (fun y ↦ ‖y - z₀‖ ^ 2) z v = 2 * A.trace + 2 * ⟪z - z₀, v⟫ := by
  have h1 : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      fderiv ℝ (fun y ↦ ‖y - z₀‖ ^ 2) x = fderiv ℝ (fun y ↦ ‖y‖ ^ 2) (x - z₀) :=
    fun _ ↦ fderiv_comp_sub (f := fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖y‖ ^ 2) z₀
  have h2 : fderiv ℝ (fderiv ℝ fun y ↦ ‖y - z₀‖ ^ 2) z =
      fderiv ℝ (fderiv ℝ fun y ↦ ‖y‖ ^ 2) (z - z₀) := by
    rw [show fderiv ℝ (fun y ↦ ‖y - z₀‖ ^ 2) = fun x ↦ fderiv ℝ (fun y ↦ ‖y‖ ^ 2) (x - z₀) from
      funext h1]
    exact fderiv_comp_sub (f := fderiv ℝ fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖y‖ ^ 2) z₀
  rw [h2, h1 z]; exact sum_mul_fderiv_fderiv_add_fderiv_norm_sq

private lemma boundary_barrier_operator_le {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {b z₀ z : EuclideanSpace ℝ (Fin (n + 1))} {lam Lam β R M₀ F : ℝ}
    (hlam : 0 < lam) (hLam : 0 < Lam) (hβ : 0 < β) (hR : 0 < R) (hM₀ : 0 < M₀) (hF : 0 ≤ F)
    (hz₀ : z₀ 0 = 0) (hnorm : ‖z - z₀‖ ≤ R)
    (hA : ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (htr : A.trace ≤ Lam) (hb : ‖b‖ ≤ β) :
    let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
    let μ : ℝ := β / lam + 1
    let K : ℝ := (F + (M₀ / R ^ 2) * (2 * Lam + 2 * R * β)) / (μ * lam * Real.exp (-μ * R))
    let w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
      fun y ↦ K * (1 - Real.exp (μ * ⟪-e₀, y⟫)) + (M₀ / R ^ 2) * ‖y - z₀‖ ^ 2
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ w) z (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ w z b ≤ -F := by
  intro e₀ μ K w
  have hne₀ : ‖-e₀‖ = 1 := by rw [norm_neg]; simp [e₀]
  have hμ : 0 < μ := by positivity
  set c₀ : ℝ := μ * lam * Real.exp (-μ * R); have hc₀ : 0 < c₀ := by positivity
  have hK : 0 < K := by positivity
  set h₁ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y ↦ 1 - Real.exp (μ * ⟪-e₀, y⟫)
  set h₂ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y ↦ ‖y - z₀‖ ^ 2
  have hh₁_cd : ContDiff ℝ 2 h₁ :=
    contDiff_const.sub ((contDiff_exp_inner μ (-e₀)).of_le (by norm_cast))
  have hh₂_cd : ContDiff ℝ 2 h₂ := (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hLz₀ : z 0 ≤ R := by
    have h1 : |z 0| ≤ ‖z - z₀‖ := by
      have hsub0 : (z - z₀) 0 = z 0 := by simp [hz₀]
      rw [← hsub0]; exact PiLp.norm_apply_le (z - z₀) 0
    exact (le_abs_self (z 0)).trans (h1.trans hnorm)
  have hLh₁ : ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ h₁) z (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ h₁ z b ≤ -c₀ := by
    have hexp_lb := mul_exp_le_sum_mul_fderiv_fderiv_add_fderiv_exp_inner hlam hA hne₀ hb z
    have hD1 : fderiv ℝ h₁ = fderiv ℝ (-(fun y ↦ Real.exp (μ * ⟪-e₀, y⟫))) := funext fun y ↦ by
      rw [show h₁ = fun y ↦ 1 + (-(fun y ↦ Real.exp (μ * ⟪-e₀, y⟫))) y from
        funext fun y ↦ by simp [h₁, sub_eq_add_neg], fderiv_const_add]
    rw [hD1, sum_mul_fderiv_fderiv_add_fderiv_neg]
    have hinner : ⟪-e₀, z⟫ = -(z 0) := by
      rw [inner_neg_left, EuclideanSpace.inner_single_left]; simp
    have hexp_ge : Real.exp (-μ * R) ≤ Real.exp (μ * ⟪-e₀, z⟫) := by
      rw [hinner]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hc₀_le : c₀ ≤ μ * lam * Real.exp (μ * ⟪-e₀, z⟫) := by dsimp only [c₀]; gcongr
    linarith
  have hLh₂ : ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ h₂) z (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ h₂ z b ≤ 2 * Lam + 2 * R * β := by
    rw [sum_mul_fderiv_fderiv_add_fderiv_norm_sub_sq]
    linarith [(real_inner_le_norm (z - z₀) b).trans (mul_le_mul hnorm hb (norm_nonneg _) hR.le)]
  have hKh₁_cd : ContDiffAt ℝ 2 (K • h₁) z := hh₁_cd.contDiffAt.const_smul K
  rw [show w = K • h₁ + (M₀ / R ^ 2) • h₂ from rfl,
    sum_mul_fderiv_fderiv_add_fderiv_add_smul hKh₁_cd hh₂_cd.contDiffAt]
  have hKh₁ : ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ (K • h₁)) z (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (K • h₁) z b =
      K * (∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ h₁) z (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ h₁ z b) := by
    rw [show K • h₁ = fun y ↦ K * h₁ y from rfl, sum_mul_fderiv_fderiv_const_mul,
      fderiv_const_mul (hh₁_cd.contDiffAt.differentiableAt two_ne_zero), smul_apply, smul_eq_mul,
      mul_add]
  have hcalc : K * (-c₀) + M₀ / R ^ 2 * (2 * Lam + 2 * R * β) = -F := by
    dsimp only [K, c₀]; field_simp [hc₀.ne']; ring
  have hM_nn : 0 ≤ M₀ / R ^ 2 := by positivity
  rw [hKh₁]
  nlinarith [mul_le_mul_of_nonneg_left hLh₁ hK.le, mul_le_mul_of_nonneg_left hLh₂ hM_nn]

/-- **Uniform boundary barrier lemma.**
Given a boundary point `p ∈ ∂M`, upper bound `M₀ > 0`, lower Laplacian bound `-F ≤ Δu`, and
tolerance `ε > 0`, there is an open neighborhood `U` of `p` (independent of `u`) on which every
continuous function `u` that is `C²` in the interior, satisfies `0 ≤ u ≤ M₀`, vanishes on `∂M`,
and satisfies `-F ≤ Δu` in the interior obeys `u ≤ ε`. -/
theorem exists_boundary_barrier_nhds_le
    {p : M} (hp : p ∈ (𝓡∂ (n + 1)).boundary M)
    {M₀ F ε : ℝ} (hM₀ : 0 < M₀) (hF : 0 ≤ F) (hε : 0 < ε) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∀ u : M → ℝ,
        Continuous u →
        ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) 2 u ((𝓡∂ (n + 1)).interior M) →
        (∀ x : M, 0 ≤ u x ∧ u x ≤ M₀) →
        (∀ z ∈ (𝓡∂ (n + 1)).boundary M, u z = 0) →
        (∀ x ∈ (𝓡∂ (n + 1)).interior M, -F ≤ laplaceBeltrami (𝓡∂ (n + 1)) u x) →
        ∀ x ∈ U, u x ≤ ε := by
  set φ := extChartAt (𝓡∂ (n + 1)) p; set z₀ := φ p
  have hz₀_zero : z₀ 0 = 0 :=
    (mem_boundary_symm_iff_zero (mem_extChartAt_target p)).mp
      (by rwa [φ.left_inv (mem_extChartAt_source p)])
  obtain ⟨r, hr, hball_sub⟩ := exists_ball_inter_range_subset_target (n := n) p
  set R : ℝ := r / 2; have hR : 0 < R := half_pos hr
  set S : Set (EuclideanSpace ℝ (Fin (n + 1))) := closedBall z₀ R ∩ range (𝓡∂ (n + 1))
  have hS_sub_t : S ⊆ φ.target := fun _ hz ↦
    hball_sub ⟨closedBall_subset_ball (half_lt_self hr) hz.1, hz.2⟩
  have hS_compact : IsCompact S :=
    (isCompact_closedBall z₀ R).inter_right (𝓡∂ (n + 1)).isClosed_range
  have hS_int : interior S = ball z₀ R ∩ {z | 0 < z 0} := by
    rw [interior_inter, interior_closedBall z₀ hR.ne',
      interior_range_modelWithCornersEuclideanHalfSpace (n + 1)]
  have hS_int_sub : interior S ⊆ halfSpaceInteriorTarget p := fun z hz ↦ by
    have hzS : z ∈ S := interior_subset hz; rw [hS_int] at hz; exact ⟨hS_sub_t hzS, hz.2⟩
  obtain ⟨lam, Lam, β, hlam, hLam, hβ, hUE, htr, hb, -⟩ :=
    exists_halfSpace_elliptic_bounds_on_compact p hS_compact hS_sub_t
  set e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
  set μ : ℝ := β / lam + 1; have hμ : 0 < μ := by positivity
  set K : ℝ := (F + (M₀ / R ^ 2) * (2 * Lam + 2 * R * β)) / (μ * lam * Real.exp (-μ * R))
  have hK : 0 < K := by positivity
  set w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun z ↦ K * (1 - Real.exp (μ * ⟪-e₀, z⟫)) + (M₀ / R ^ 2) * ‖z - z₀‖ ^ 2
  have hw_inner : ∀ z : EuclideanSpace ℝ (Fin (n + 1)), ⟪-e₀, z⟫ = -(z 0) := fun z ↦ by
    rw [inner_neg_left, EuclideanSpace.inner_single_left]; simp
  have hw_cd : ContDiff ℝ 2 w :=
    (contDiff_const.mul (contDiff_const.sub
      ((contDiff_exp_inner μ (-e₀)).of_le (by norm_cast)))).add
      (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))
  have hw_z₀ : w z₀ = 0 := by
    simp only [w, hw_inner, hz₀_zero, neg_zero, mul_zero, Real.exp_zero, sub_self, norm_zero, sq,
      add_zero]
  obtain ⟨δ₀, hδ₀, hδ₀_sub⟩ := Metric.mem_nhds_iff.mp <|
    hw_cd.continuous.continuousAt.preimage_mem_nhds (by rw [hw_z₀]; exact Iio_mem_nhds hε)
  set δ : ℝ := min δ₀ R; have hδ : 0 < δ := lt_min hδ₀ hR
  set U : Set M := (chartAt (EuclideanHalfSpace (n + 1)) p).source ∩ φ ⁻¹' ball z₀ δ
  refine ⟨U, isOpen_extChartAt_preimage (I := 𝓡∂ (n + 1)) p isOpen_ball,
    ⟨mem_chart_source _ p, mem_ball_self hδ⟩,
    fun u hu_cont hu_c2 hu_bnds hu_bdy hu_lap x hxU ↦ ?_⟩
  set f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦ u (φ.symm z) - w z
  have hf_le : ∀ ⦃z⦄, z ∈ S → f z ≤ 0 := by
    refine le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier
      (a := halfSpaceChartMetricInv p) (b := halfSpaceChartDrift p) (c := fun _ ↦ 0)
      (f := f) (lam := lam) (β := β) (m := 0) hS_compact hlam
      (fun _ hz ξ ↦ hUE.lower_bound (interior_subset hz) ξ)
      (fun z hz ↦ hb z (interior_subset hz)) (fun _ _ ↦ le_rfl) le_rfl
      ((hu_cont.comp_continuousOn ((continuousOn_extChartAt_symm p).mono hS_sub_t)).sub
        hw_cd.continuous.continuousOn) ?_ ?_ ?_
    · intro z hz
      have hz_int := hS_int_sub hz
      exact (contDiffAt_comp_extChartAt_symm hz_int <| hu_c2.contMDiffAt <|
        (isOpen_halfSpace_interior (n := n)).mem_nhds
          ((mem_interior_symm_iff_pos hz_int.1).mpr hz_int.2)).sub hw_cd.contDiffAt
    · intro z hz
      rw [zero_mul]
      have hzS : z ∈ S := interior_subset hz; have hz_int := hS_int_sub hz
      have hy_int := (mem_interior_symm_iff_pos hz_int.1).mpr hz_int.2
      have hu_z := hu_c2.contMDiffAt ((isOpen_halfSpace_interior (n := n)).mem_nhds hy_int)
      have hLu : -F ≤ ∑ i, ∑ j, halfSpaceChartMetricInv p z i j *
            fderiv ℝ (fderiv ℝ (u ∘ φ.symm)) z (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) +
            fderiv ℝ (u ∘ φ.symm) z (halfSpaceChartDrift p z) := by
        rw [← halfSpace_laplaceBeltrami_eq_nondivergence p hz_int hu_z]; exact hu_lap _ hy_int
      have hLw := boundary_barrier_operator_le hlam hLam hβ hR hM₀ hF hz₀_zero
        (by rw [← dist_eq_norm]; exact hzS.1) (hUE.lower_bound hzS) (htr z hzS) (hb z hzS)
      rw [show f = (u ∘ φ.symm) + (-1 : ℝ) • w from funext fun _ ↦ by simp [f, sub_eq_add_neg],
        sum_mul_fderiv_fderiv_add_fderiv_add_smul (contDiffAt_comp_extChartAt_symm hz_int hu_z)
          hw_cd.contDiffAt]
      linarith
    · intro z hz
      rw [hS_compact.isClosed.frontier_eq] at hz
      have hzS : z ∈ S := hz.1
      have hz_not_int : z ∉ ball z₀ R ∩ {z | 0 < z 0} := by rw [← hS_int]; exact hz.2
      have hz_nn : 0 ≤ z 0 := by
        have hmem := hzS.2; rwa [range_modelWithCornersEuclideanHalfSpace (n + 1)] at hmem
      by_cases hz0 : z 0 = 0
      · have hu0 : u (φ.symm z) = 0 :=
          hu_bdy _ ((mem_boundary_symm_iff_zero (hS_sub_t hzS)).mpr hz0)
        have hw_nn : 0 ≤ w z := by
          simp only [w, hw_inner, hz0, neg_zero, mul_zero, Real.exp_zero, sub_self, zero_add]
          positivity
        dsimp only [f]; linarith
      · have hdist_eq : dist z z₀ = R := by
          by_contra hne
          exact hz_not_int ⟨lt_of_le_of_ne hzS.1 hne, lt_of_le_of_ne hz_nn (Ne.symm hz0)⟩
        have hexp_le : Real.exp (μ * ⟪-e₀, z⟫) ≤ 1 := by
          rw [hw_inner]; exact Real.exp_le_one_iff.mpr (by nlinarith)
        have hterm : M₀ / R ^ 2 * ‖z - z₀‖ ^ 2 = M₀ := by
          rw [← dist_eq_norm, hdist_eq]; field_simp [hR.ne']
        have hw_ge : M₀ ≤ w z := by dsimp only [w]; rw [hterm]; nlinarith
        dsimp only [f]; linarith [(hu_bnds (φ.symm z)).2]
  have hx_src : x ∈ φ.source := by rw [extChartAt_source]; exact hxU.1
  have hzx_dist : dist (φ x) z₀ < δ := hxU.2
  have hzx_S : φ x ∈ S :=
    ⟨mem_closedBall.mpr (lt_of_lt_of_le hzx_dist (min_le_right _ _)).le,
      extChartAt_target_subset_range p (φ.map_source hx_src)⟩
  have hzx_w : w (φ x) < ε := hδ₀_sub (lt_of_lt_of_le hzx_dist (min_le_left _ _))
  have hle : u (φ.symm (φ x)) - w (φ x) ≤ 0 := hf_le hzx_S
  rw [φ.left_inv hx_src] at hle; linarith

end HalfSpaceOperatorsSmooth

end TauCeti.Manifold
