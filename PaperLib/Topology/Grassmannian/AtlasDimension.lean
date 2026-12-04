module

public import PaperLib.MeasureTheory.Geometric.PackingMeasure
public import PaperLib.Topology.Grassmannian.GapMetric
public import PaperLib.Topology.Grassmannian.Homogeneous
public import PaperLib.Topology.MetricSpace.AssouadProjection.Defs
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Smooth Atlas, Bi-Lipschitz Charts, and Metric Dimensions of Finite Grassmannians

This module develops two general bridges between Euclidean metric geometry and the Kato gap metric
on real finite Grassmannians `TauCeti.finiteGrassmannian.WithGap ℝ k d`:

1. **Metric dimension calculus (`namespace Metric`)**:
   Exact Hausdorff and packing dimensions of open balls, closed balls, and the ambient space in
   `EuclideanSpace ℝ (Fin m)`, together with general dimension-determination principles for sets
   covered by countably many Lipschitz images of Euclidean subsets containing a bi-Lipschitz
   Euclidean ball image, and for nonempty subspaces of second-countable metric spaces locally
   bi-Lipschitzly modeled on finite-dimensional linear subspaces of `EuclideanSpace ℝ (Fin d)`.
2. **Frobenius-vs-gap bi-Lipschitz estimates, smooth atlas, and dimensions
   (`namespace TauCeti.finiteGrassmannian`)**:
   The canonical Frobenius linear isometry `frobeniusLinearIsometryEquiv r q` identifying
   `Matrix (Fin r) (Fin q) ℝ` with `EuclideanSpace ℝ (Fin (r * q))`, the global `1`-Lipschitz
   bound `gapDist (graph X) (graph Y) ≤ ‖X - Y‖` and its permuted-chart counterpart, the sharp
   local bi-Lipschitz lower bound
   `‖X - Y‖ ≤ Real.sqrt r * (1 + R₁ ^ 2) * gapDist (graph X) (graph Y)` on Frobenius balls of
   radius `R₁`, the permuted coordinate graph atlas `withGapPermGraphChart` and
   `withGapCoordChart`, `C^∞` smoothness of transition maps via Cramer's determinant-adjugate
   formula, the resulting `ChartedSpace` and `IsManifold` instances on `WithGap ℝ r (r + q)`, and
   exact Hausdorff and packing dimension formulas
   `dimH (Set.univ : Set (WithGap ℝ k d)) = ↑(k * (d - k))` and
   `packingDim (Set.univ : Set (WithGap ℝ k d)) = ↑(k * (d - k))` for all `k ≤ d`.

## Main declarations

* `Metric.dimH_ball_euclideanSpace`, `Metric.dimH_closedBall_euclideanSpace`,
  `Metric.packingDim_univ_euclideanSpace`, `Metric.packingDim_ball_euclideanSpace`,
  `Metric.packingDim_closedBall_euclideanSpace`: exact Hausdorff and packing dimensions of balls
  and the ambient space in `EuclideanSpace ℝ (Fin m)`.
* `Metric.dimH_and_packingDim_eq_of_countable_biLipschitz_cover`,
  `Metric.dimH_and_packingDim_eq_of_locally_biLipschitz_subspace`: general Hausdorff and packing
  dimension invariance under countable Lipschitz covers and local subspace charts.
* `TauCeti.finiteGrassmannian.frobeniusLinearIsometryEquiv`,
  `TauCeti.finiteGrassmannian.gapDist_graph_le_frobenius`,
  `TauCeti.finiteGrassmannian.gapDist_permGraph_le_frobenius`,
  `TauCeti.finiteGrassmannian.frobenius_sub_le_of_gapDist_graph`,
  `TauCeti.finiteGrassmannian.frobenius_sub_le_of_gapDist_permGraph`: quantitative Frobenius-vs-gap
  bi-Lipschitz estimates on coordinate graph charts.
* `TauCeti.finiteGrassmannian.withGapPermGraphChart`,
  `TauCeti.finiteGrassmannian.withGapCoordChart`,
  `TauCeti.finiteGrassmannian.contDiffOn_withGapPermGraphChart_symm_trans`,
  `TauCeti.finiteGrassmannian.instChartedSpaceWithGap`,
  `TauCeti.finiteGrassmannian.instIsManifoldWithGap`,
  `TauCeti.finiteGrassmannian.mem_maximalAtlas_withGapPermGraphChart`: smooth manifold atlas on
  `WithGap ℝ r (r + q)` and coordinate charts on `WithGap ℝ k d`.
* `TauCeti.finiteGrassmannian.dimH_univ_withGap`,
  `TauCeti.finiteGrassmannian.packingDim_univ_withGap`: exact Hausdorff and packing dimensions
  `k * (d - k)` of real finite Grassmannians in the gap metric.
-/

public section

open Filter Function Module Set Topology TopologicalSpace
open scoped ENNReal InnerProductSpace Manifold Matrix Matrix.Norms.Frobenius NNReal

/-! ### 1. Metric dimension calculus and Euclidean ball dimensions -/

namespace Metric

/-- Every positive-radius open ball in `EuclideanSpace ℝ (Fin m)` has Hausdorff dimension `m`. -/
theorem dimH_ball_euclideanSpace {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r) :
    dimH (Metric.ball x r) = m :=
  (Real.dimH_of_mem_nhds (Metric.ball_mem_nhds x hr)).trans (by simp)

/-- Every positive-radius closed ball in `EuclideanSpace ℝ (Fin m)` has Hausdorff dimension `m`. -/
theorem dimH_closedBall_euclideanSpace {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) {r : ℝ}
    (hr : 0 < r) : dimH (Metric.closedBall x r) = m :=
  (Real.dimH_of_mem_nhds (Metric.closedBall_mem_nhds x hr)).trans (by simp)

/-- Every positive-radius closed ball in `EuclideanSpace ℝ (Fin m)` has packing dimension `m`. -/
theorem packingDim_closedBall_euclideanSpace {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) {r : ℝ}
    (hr : 0 < r) : packingDim (Metric.closedBall x r) = m :=
  le_antisymm
    ((Metric.packingDim_le_upperBoxDim _).trans
      ((Metric.isBounded_closedBall.upperBoxDim_le_assouadDim).trans_eq
        (Metric.assouadDim_closedBall_euclideanSpace x hr)))
    ((dimH_closedBall_euclideanSpace x hr).symm.trans_le (Metric.dimH_le_packingDim _))

/-- Every positive-radius open ball in `EuclideanSpace ℝ (Fin m)` has packing dimension `m`. -/
theorem packingDim_ball_euclideanSpace {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) {r : ℝ}
    (hr : 0 < r) : packingDim (Metric.ball x r) = m :=
  le_antisymm
    ((Metric.packingDim_mono Metric.ball_subset_closedBall).trans_eq
      (packingDim_closedBall_euclideanSpace x hr))
    ((packingDim_closedBall_euclideanSpace x (half_pos hr)).symm.trans_le
      (Metric.packingDim_mono (Metric.closedBall_subset_ball (half_lt_self hr))))

/-- The ambient Euclidean space `EuclideanSpace ℝ (Fin m)` has packing dimension `m`. -/
theorem packingDim_univ_euclideanSpace (m : ℕ) :
    packingDim (Set.univ : Set (EuclideanSpace ℝ (Fin m))) = m := by
  rw [← Metric.iUnion_ball_nat_succ (0 : EuclideanSpace ℝ (Fin m)), Metric.packingDim_iUnion]
  simp [packingDim_ball_euclideanSpace _ (Nat.cast_add_one_pos _)]

/-- If `S` in a metric space `Z` is covered by countably many Lipschitz images of subsets of
`EuclideanSpace ℝ (Fin m)` and contains a bi-Lipschitz image of a positive-radius Euclidean ball
in `EuclideanSpace ℝ (Fin m)`, then both `dimH S` and `packingDim S` equal `m`. -/
theorem dimH_and_packingDim_eq_of_countable_biLipschitz_cover
    {Z : Type*} [MetricSpace Z] {ι : Type*} [Countable ι] {m : ℕ} {S : Set Z}
    {B : ι → Set (EuclideanSpace ℝ (Fin m))} {K : ι → ℝ≥0}
    {f : ι → EuclideanSpace ℝ (Fin m) → Z}
    (hLip : ∀ i, LipschitzOnWith (K i) (f i) (B i))
    (hcov : S ⊆ ⋃ i, f i '' B i)
    {K₁ K₂ : ℝ≥0} {g : EuclideanSpace ℝ (Fin m) → Z} {x₀ : EuclideanSpace ℝ (Fin m)} {r : ℝ}
    (hr : 0 < r) (hg : BiLipschitzOnWith K₁ K₂ g (Metric.ball x₀ r))
    (hg_sub : g '' Metric.ball x₀ r ⊆ S) :
    dimH S = m ∧ packingDim S = m := by
  have hdimH_ge : (m : ℝ≥0∞) ≤ dimH S := by
    let g₀ : Metric.ball x₀ r → Z := (Metric.ball x₀ r).domRestrict g
    have hrange : g₀ '' Set.univ = g '' Metric.ball x₀ r := by
      ext y
      simp only [g₀, Set.mem_image, Set.mem_univ, true_and, Subtype.exists, Set.domRestrict_apply,
        exists_prop]
    have huniv : dimH (Set.univ : Set (Metric.ball x₀ r)) = dimH (Metric.ball x₀ r) := by
      have hsub := (isometry_subtype_coe :
        Isometry (Subtype.val : Metric.ball x₀ r → EuclideanSpace ℝ (Fin m))).dimH_image Set.univ
      simpa only [Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq] using hsub.symm
    have hanti : AntilipschitzWith K₁ g₀ := fun u v ↦ hg.antilipschitzOnWith u.2 v.2
    calc (m : ℝ≥0∞) = dimH (Metric.ball x₀ r) := (dimH_ball_euclideanSpace x₀ hr).symm
      _ = dimH (Set.univ : Set (Metric.ball x₀ r)) := huniv.symm
      _ ≤ dimH (g₀ '' Set.univ) := hanti.le_dimH_image Set.univ
      _ = dimH (g '' Metric.ball x₀ r) := by rw [hrange]
      _ ≤ dimH S := dimH_mono hg_sub
  have hpack_le : packingDim S ≤ m := by
    calc packingDim S ≤ packingDim (⋃ i, f i '' B i) := packingDim_mono hcov
      _ = ⨆ i, packingDim (f i '' B i) := packingDim_iUnion _
      _ ≤ m := iSup_le fun i ↦ ((hLip i).packingDim_image_le).trans
          ((packingDim_mono (Set.subset_univ _)).trans_eq (packingDim_univ_euclideanSpace m))
  have hdimH_eq : dimH S = m :=
    le_antisymm ((Metric.dimH_le_packingDim S).trans hpack_le) hdimH_ge
  have hpack_eq : packingDim S = m :=
    le_antisymm hpack_le (hdimH_eq.symm.trans_le (Metric.dimH_le_packingDim S))
  exact ⟨hdimH_eq, hpack_eq⟩

private lemma exists_chart_ball_isometry
    {Z : Type*} [MetricSpace Z] {d m : ℕ} {S : Set Z} {z : Z}
    (ψ : OpenPartialHomeomorph Z (EuclideanSpace ℝ (Fin d)))
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hz_src : z ∈ ψ.source) (hzS : z ∈ S) (hE : Module.finrank ℝ E = m)
    (himg : ψ '' (ψ.source ∩ S) = ψ.target ∩ (E : Set _))
    (hψ_symm : ∀ x₀ ∈ ψ.target, ∃ r > 0, Metric.ball x₀ r ⊆ ψ.target ∧
      ∃ K₁ K₂ : ℝ≥0, BiLipschitzOnWith K₁ K₂ ψ.symm (Metric.ball x₀ r)) :
    ∃ (U : Set Z) (y₀ : EuclideanSpace ℝ (Fin m)) (r : ℝ) (K₁ K₂ : ℝ≥0)
      (g : EuclideanSpace ℝ (Fin m) → Z),
      IsOpen U ∧ z ∈ U ∧ 0 < r ∧ BiLipschitzOnWith K₁ K₂ g (Metric.ball y₀ r) ∧
        g '' Metric.ball y₀ r ⊆ S ∧ U ∩ S = g '' Metric.ball y₀ r := by
  obtain ⟨r, hr, hball_sub, K₁, K₂, hbilip⟩ := hψ_symm (ψ z) (ψ.map_source hz_src)
  have hψz_mem : ψ z ∈ ψ.target ∩ (E : Set _) :=
    himg ▸ Set.mem_image_of_mem ψ ⟨hz_src, hzS⟩
  let e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] E :=
    ((stdOrthonormalBasis ℝ E).reindex (finCongr hE)).repr.symm
  let ιE : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) := Subtype.val ∘ e
  have hιE_isom : Isometry ιE := isometry_subtype_coe.comp e.isometry
  let y₀ : EuclideanSpace ℝ (Fin m) := e.symm ⟨ψ z, hψz_mem.2⟩
  have hιE_y₀ : ιE y₀ = ψ z := by simp [ιE, y₀]
  have hιE_ball : ιE '' Metric.ball y₀ r = Metric.ball (ψ z) r ∩ (E : Set _) := by
    ext w
    simp only [Set.mem_image, Metric.mem_ball, Set.mem_inter_iff, SetLike.mem_coe]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨?_, (e u).2⟩
      rw [← hιE_y₀, hιE_isom.dist_eq]; exact hu
    · rintro ⟨hw_ball, hwE⟩
      refine ⟨e.symm ⟨w, hwE⟩, ?_, by simp [ιE]⟩
      have hw_eq : ιE (e.symm ⟨w, hwE⟩) = w := by simp [ιE]
      rw [← hιE_isom.dist_eq, hιE_y₀, hw_eq]
      exact hw_ball
  let U : Set Z := ψ.source ∩ ψ ⁻¹' Metric.ball (ψ z) r
  have hU_open : IsOpen U :=
    ψ.continuousOn.isOpen_inter_preimage ψ.open_source Metric.isOpen_ball
  have hzU : z ∈ U := ⟨hz_src, Metric.mem_ball_self hr⟩
  let g : EuclideanSpace ℝ (Fin m) → Z := ψ.symm ∘ ιE
  have hg_bilip : BiLipschitzOnWith K₁ K₂ g (Metric.ball y₀ r) := by
    refine ⟨?_, ?_⟩
    · intro u hu v hv
      have hu' : ιE u ∈ Metric.ball (ψ z) r :=
        (hιE_ball ▸ Set.mem_image_of_mem ιE hu).1
      have hv' : ιE v ∈ Metric.ball (ψ z) r :=
        (hιE_ball ▸ Set.mem_image_of_mem ιE hv).1
      simpa [g, hιE_isom.edist_eq] using hbilip.antilipschitzOnWith hu' hv'
    · intro u hu v hv
      have hu' : ιE u ∈ Metric.ball (ψ z) r :=
        (hιE_ball ▸ Set.mem_image_of_mem ιE hu).1
      have hv' : ιE v ∈ Metric.ball (ψ z) r :=
        (hιE_ball ▸ Set.mem_image_of_mem ιE hv).1
      have hlip := hbilip.lipschitzOnWith hu' hv'
      rwa [hιE_isom.edist_eq] at hlip
  have hg_img : g '' Metric.ball y₀ r = U ∩ S := by
    have h1 : g '' Metric.ball y₀ r = ψ.symm '' (Metric.ball (ψ z) r ∩ (E : Set _)) := by
      rw [Set.image_comp, hιE_ball]
    rw [h1]
    ext w
    simp only [U, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, SetLike.mem_coe]
    constructor
    · rintro ⟨x, ⟨hx_ball, hxE⟩, rfl⟩
      have hx_mem : x ∈ ψ '' (ψ.source ∩ S) := himg.symm ▸ ⟨hball_sub hx_ball, hxE⟩
      obtain ⟨w', ⟨hw'_src, hw'S⟩, hww'⟩ := hx_mem
      subst hww'
      rw [ψ.left_inv hw'_src]
      exact ⟨⟨hw'_src, hx_ball⟩, hw'S⟩
    · rintro ⟨⟨hw_src, hw_ball⟩, hwS⟩
      have hψw : ψ w ∈ ψ.target ∩ (E : Set _) :=
        himg ▸ Set.mem_image_of_mem ψ ⟨hw_src, hwS⟩
      exact ⟨ψ w, ⟨hw_ball, hψw.2⟩, ψ.left_inv hw_src⟩
  exact ⟨U, y₀, r, K₁, K₂, g, hU_open, hzU, hr, hg_bilip,
    hg_img.trans_le Set.inter_subset_right, hg_img.symm⟩

/-- If a nonempty subset `S` of a second-countable metric space `Z` is locally modeled by open
partial homeomorphisms into `EuclideanSpace ℝ (Fin d)` mapping `S` onto an `m`-dimensional linear
subspace `E` with bi-Lipschitz inverses on Euclidean balls, then `dimH S = m` and
`packingDim S = m`. -/
theorem dimH_and_packingDim_eq_of_locally_biLipschitz_subspace
    {Z : Type*} [MetricSpace Z] [SecondCountableTopology Z] {d m : ℕ} {S : Set Z}
    (hS : S.Nonempty)
    (hloc : ∀ z ∈ S, ∃ (ψ : OpenPartialHomeomorph Z (EuclideanSpace ℝ (Fin d)))
      (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
      z ∈ ψ.source ∧ Module.finrank ℝ E = m ∧
      ψ '' (ψ.source ∩ S) = ψ.target ∩ (E : Set _) ∧
      (∃ K : ℝ≥0, LipschitzOnWith K ψ (ψ.source ∩ S)) ∧
      (∀ x₀ ∈ ψ.target, ∃ r > 0, Metric.ball x₀ r ⊆ ψ.target ∧
        ∃ K₁ K₂ : ℝ≥0, BiLipschitzOnWith K₁ K₂ ψ.symm (Metric.ball x₀ r))) :
    dimH S = m ∧ packingDim S = m := by
  classical
  have hex : ∀ z : S, ∃ (U : Set Z) (y₀ : EuclideanSpace ℝ (Fin m)) (r : ℝ) (K₁ K₂ : ℝ≥0)
      (g : EuclideanSpace ℝ (Fin m) → Z),
      IsOpen U ∧ z.1 ∈ U ∧ 0 < r ∧ BiLipschitzOnWith K₁ K₂ g (Metric.ball y₀ r) ∧
        g '' Metric.ball y₀ r ⊆ S ∧ U ∩ S = g '' Metric.ball y₀ r := by
    intro z
    obtain ⟨ψ, E, hz_src, hE, himg, _, hψ_symm⟩ := hloc z.1 z.2
    exact exists_chart_ball_isometry ψ E hz_src z.2 hE himg hψ_symm
  choose U y₀ r K₁ K₂ g hU_open hzU hr hbilip hg_sub hUS using hex
  obtain ⟨C, hC_cnt, hC_union⟩ := TopologicalSpace.isOpen_iUnion_countable U hU_open
  have : Countable C := hC_cnt.to_subtype
  obtain ⟨z₀, hz₀⟩ := hS
  have hcov : S ⊆ ⋃ c : C, g c.1 '' Metric.ball (y₀ c.1) (r c.1) := by
    intro x hxS
    have hx_all : x ∈ ⋃ z : S, U z := Set.mem_iUnion.mpr ⟨⟨x, hxS⟩, hzU ⟨x, hxS⟩⟩
    rw [← hC_union, Set.mem_iUnion₂] at hx_all
    obtain ⟨z, hzC, hxU⟩ := hx_all
    refine Set.mem_iUnion.mpr ⟨⟨z, hzC⟩, ?_⟩
    rw [← hUS z]
    exact ⟨hxU, hxS⟩
  exact dimH_and_packingDim_eq_of_countable_biLipschitz_cover
    (fun c : C ↦ (hbilip c.1).lipschitzOnWith) hcov
    (hr ⟨z₀, hz₀⟩) (hbilip ⟨z₀, hz₀⟩) (hg_sub ⟨z₀, hz₀⟩)

end Metric

/-! ### 2. Frobenius-vs-gap bi-Lipschitz bounds, smooth atlas, and dimensions -/

namespace TauCeti.finiteGrassmannian

section FrobeniusEquiv

/-- Underlying real linear equivalence of `frobeniusLinearIsometryEquiv`. -/
@[expose] noncomputable def frobeniusLinearEquiv (r q : ℕ) :
    Matrix (Fin r) (Fin q) ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (r * q)) where
  toFun X := WithLp.toLp 2 fun k ↦ X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun v i j := v.ofLp (finProdFinEquiv (i, j))
  left_inv X := by
    ext i j
    change X (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = X i j
    rw [Equiv.symm_apply_apply finProdFinEquiv (i, j)]
  right_inv v := by
    ext k
    change v.ofLp (finProdFinEquiv (finProdFinEquiv.symm k)) = v.ofLp k
    rw [Equiv.apply_symm_apply finProdFinEquiv k]
  map_add' X Y := by ext k; simp
  map_smul' c X := by ext k; simp

/-- Canonical real linear isometry equivalence identifying `Matrix (Fin r) (Fin q) ℝ` equipped
with the Frobenius norm with `EuclideanSpace ℝ (Fin (r * q))` via `finProdFinEquiv`. -/
@[expose] noncomputable def frobeniusLinearIsometryEquiv (r q : ℕ) :
    Matrix (Fin r) (Fin q) ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (r * q)) where
  toLinearEquiv := frobeniusLinearEquiv r q
  norm_map' X := by
    rw [EuclideanSpace.norm_eq, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    congr 1
    simp only [Real.norm_eq_abs, sq_abs]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : (X (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
        (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2) ^ 2 = X i j ^ 2 := by
      rw [Equiv.symm_apply_apply finProdFinEquiv (i, j)]
    exact h1.trans ((sq_abs (X i j)).symm.trans (Real.rpow_two |X i j|).symm)

/-- Definitional formula for `frobeniusLinearIsometryEquiv`. -/
theorem frobeniusLinearIsometryEquiv_def (r q : ℕ) (X : Matrix (Fin r) (Fin q) ℝ) :
    frobeniusLinearIsometryEquiv r q X =
      WithLp.toLp 2 fun k ↦ X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := rfl

/-- Coordinate evaluation of `frobeniusLinearIsometryEquiv r q X`. -/
@[simp] theorem frobeniusLinearIsometryEquiv_apply {r q : ℕ}
    (X : Matrix (Fin r) (Fin q) ℝ) (k : Fin (r * q)) :
    (frobeniusLinearIsometryEquiv r q X).ofLp k =
      X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := rfl

/-- Matrix entry evaluation of `(frobeniusLinearIsometryEquiv r q).symm v`. -/
@[simp] theorem frobeniusLinearIsometryEquiv_symm_apply {r q : ℕ}
    (v : EuclideanSpace ℝ (Fin (r * q))) (i : Fin r) (j : Fin q) :
    (frobeniusLinearIsometryEquiv r q).symm v i j = v.ofLp (finProdFinEquiv (i, j)) := rfl

end FrobeniusEquiv

section GapFrobeniusBounds

private lemma frobenius_norm_sq {r q : ℕ} (A : Matrix (Fin r) (Fin q) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin r, ∑ j : Fin q, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp [sq]

private lemma euclideanSpace_norm_sq {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) :
    ‖u‖ ^ 2 = ∑ k : Fin N, u.ofLp k ^ 2 := by
  rw [EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp [sq]

private lemma permGraph_eq_mapLinearIsometryEquiv {r q : ℕ}
    (σ : Equiv.Perm (Fin (r + q))) (X : Matrix (Fin r) (Fin q) ℝ) :
    permGraph σ X =
      mapLinearIsometryEquiv (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ) (graph X) := by
  apply toEuclidean_injective
  ext u
  rw [permGraph_def, mapLinearIsometryEquiv_apply, toEuclidean_mapLinearIsometry,
    Submodule.mem_map, mem_toEuclidean, mem_permEquiv_iff]
  constructor
  · intro hu
    refine ⟨WithLp.toLp 2 fun i ↦ u.ofLp (σ i), mem_toEuclidean.2 hu, ?_⟩
    ext i
    simp
  · rintro ⟨v, hv, rfl⟩
    simpa [LinearIsometryEquiv.piLpCongrLeft_apply] using mem_toEuclidean.1 hv

private lemma gapDist_permGraph_eq {r q : ℕ}
    (σ : Equiv.Perm (Fin (r + q))) (X Y : Matrix (Fin r) (Fin q) ℝ) :
    gapDist (permGraph σ X) (permGraph σ Y) = gapDist (graph X) (graph Y) := by
  rw [permGraph_eq_mapLinearIsometryEquiv, permGraph_eq_mapLinearIsometryEquiv,
    gapDist_mapLinearIsometryEquiv]

/-- Global `1`-Lipschitz upper bound for the standard coordinate graph map in the Kato gap metric:
`gapDist (graph X) (graph Y) ≤ ‖X - Y‖` in the Frobenius norm. -/
theorem gapDist_graph_le_frobenius {r q : ℕ} (X Y : Matrix (Fin r) (Fin q) ℝ) :
    gapDist (graph X) (graph Y) ≤ ‖X - Y‖ := by
  rw [gapDist_eq_directedProjectionGap,
    Submodule.directedProjectionGap_le_iff _ _ (norm_nonneg (X - Y))]
  intro u hu
  let x : Fin r → ℝ := fun i ↦ u.ofLp (Fin.castAdd q i)
  have hu_graph : (fun j ↦ u.ofLp (Fin.natAdd r j)) = x ᵥ* X :=
    (mem_graph_iff X u.ofLp).1 (mem_toEuclidean.1 hu)
  let w : EuclideanSpace ℝ (Fin (r + q)) := WithLp.toLp 2 (Fin.append x (x ᵥ* Y))
  have hw_mem : w ∈ (graph Y).toEuclidean := by
    rw [mem_toEuclidean, mem_graph_iff]
    ext j; simp [w, x]
  have hw_proj : (graph Y).toEuclideanᗮ.starProjection w = 0 := by
    rw [Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_eq_self_iff.2 hw_mem, sub_self]
  have hproj_eq : (graph Y).toEuclideanᗮ.starProjection u =
      (graph Y).toEuclideanᗮ.starProjection (u - w) := by
    rw [map_sub, hw_proj, sub_zero]
  have hdiff_norm_sq : ‖u - w‖ ^ 2 ≤ (‖X - Y‖ * ‖u‖) ^ 2 := by
    rw [euclideanSpace_norm_sq (u - w), Fin.sum_univ_add]
    have hleft : ∑ i : Fin r, (u - w).ofLp (Fin.castAdd q i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [w, x]
    rw [hleft, zero_add]
    have hright : ∀ j : Fin q,
        (u - w).ofLp (Fin.natAdd r j) ^ 2 ≤
          (∑ i : Fin r, x i ^ 2) * ∑ i : Fin r, (X - Y) i j ^ 2 := by
      intro j
      have hcoord : (u - w).ofLp (Fin.natAdd r j) = ∑ i : Fin r, x i * (X - Y) i j := by
        have hju := congrFun hu_graph j
        simp only [PiLp.sub_apply, w, Fin.append_right, hju, Matrix.vecMul,
          dotProduct, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [hcoord]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (fun i ↦ (X - Y) i j)
    have hx_le_u : ∑ i : Fin r, x i ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [euclideanSpace_norm_sq u, Fin.sum_univ_add]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    calc ∑ j : Fin q, (u - w).ofLp (Fin.natAdd r j) ^ 2
        ≤ ∑ j : Fin q, (∑ i : Fin r, x i ^ 2) * ∑ i : Fin r, (X - Y) i j ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hright j
      _ = (∑ i : Fin r, x i ^ 2) * ∑ j : Fin q, ∑ i : Fin r, (X - Y) i j ^ 2 := by
          rw [← Finset.mul_sum]
      _ = (∑ i : Fin r, x i ^ 2) * ‖X - Y‖ ^ 2 := by
          rw [frobenius_norm_sq, Finset.sum_comm]
      _ ≤ ‖u‖ ^ 2 * ‖X - Y‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hx_le_u (sq_nonneg _)
      _ = (‖X - Y‖ * ‖u‖) ^ 2 := by ring
  have hdiff_le : ‖u - w‖ ≤ ‖X - Y‖ * ‖u‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hdiff_norm_sq
  rw [hproj_eq]
  exact ((graph Y).toEuclideanᗮ.norm_starProjection_apply_le (u - w)).trans hdiff_le

/-- Global `1`-Lipschitz upper bound for every permuted coordinate graph map `permGraph σ`:
`gapDist (permGraph σ X) (permGraph σ Y) ≤ ‖X - Y‖` in the Frobenius norm. -/
theorem gapDist_permGraph_le_frobenius {r q : ℕ}
    (σ : Equiv.Perm (Fin (r + q))) (X Y : Matrix (Fin r) (Fin q) ℝ) :
    gapDist (permGraph σ X) (permGraph σ Y) ≤ ‖X - Y‖ := by
  rw [gapDist_permGraph_eq]
  exact gapDist_graph_le_frobenius X Y

private lemma row_sub_norm_sq_le {r q : ℕ} {R₁ : ℝ} {X Y : Matrix (Fin r) (Fin q) ℝ}
    (hX : ‖X‖ ≤ R₁) (hY : ‖Y‖ ≤ R₁) (i₀ : Fin r) :
    ∑ j : Fin q, (X - Y) i₀ j ^ 2 ≤ (gapDist (graph X) (graph Y) * (1 + R₁ ^ 2)) ^ 2 := by
  let c : Fin q → ℝ := fun j ↦ (X - Y) i₀ j
  set S : ℝ := ∑ j : Fin q, c j ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
  · rw [← hS0]; exact sq_nonneg _
  · let u : EuclideanSpace ℝ (Fin (r + q)) :=
      WithLp.toLp 2 (Fin.append (Pi.single i₀ (1 : ℝ)) (X i₀))
    have hu_mem : u ∈ (graph X).toEuclidean := by
      rw [mem_toEuclidean, mem_graph_iff]
      ext j
      simp [u, Matrix.vecMul, dotProduct, Pi.single_apply]
    have hu_norm_sq : ‖u‖ ^ 2 ≤ 1 + R₁ ^ 2 := by
      rw [euclideanSpace_norm_sq u, Fin.sum_univ_add]
      have hleft : ∑ i : Fin r, u.ofLp (Fin.castAdd q i) ^ 2 = 1 := by
        simp [u, Pi.single_apply]
      have hrow_le : ∑ j : Fin q, u.ofLp (Fin.natAdd r j) ^ 2 ≤ ‖X‖ ^ 2 := by
        rw [frobenius_norm_sq]
        have h1 : ∀ j : Fin q, u.ofLp (Fin.natAdd r j) ^ 2 = X i₀ j ^ 2 := fun j ↦ by simp [u]
        simp_rw [h1]
        exact Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i₀)
      have hX_sq : ‖X‖ ^ 2 ≤ R₁ ^ 2 := by nlinarith [norm_nonneg X]
      linarith
    let v : EuclideanSpace ℝ (Fin (r + q)) :=
      WithLp.toLp 2 (Fin.append (fun i ↦ -∑ j : Fin q, Y i j * c j) c)
    have hv_orth : v ∈ (graph Y).toEuclideanᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      have hw_graph := (mem_graph_iff Y w.ofLp).1 (mem_toEuclidean.1 hw)
      rw [PiLp.inner_apply, Fin.sum_univ_add]
      have h1 : ∑ i : Fin r, ⟪w.ofLp (Fin.castAdd q i), v.ofLp (Fin.castAdd q i)⟫_ℝ =
          -∑ j : Fin q, (∑ i : Fin r, w.ofLp (Fin.castAdd q i) * Y i j) * c j := by
        calc ∑ i : Fin r, ⟪w.ofLp (Fin.castAdd q i), v.ofLp (Fin.castAdd q i)⟫_ℝ
            = ∑ i : Fin r, -∑ j : Fin q, w.ofLp (Fin.castAdd q i) * Y i j * c j := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                simp only [v, Fin.append_left, RCLike.inner_apply, conj_trivial]
                rw [neg_mul, Finset.sum_mul]
                congr 1
                refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = -∑ j : Fin q, (∑ i : Fin r, w.ofLp (Fin.castAdd q i) * Y i j) * c j := by
                let g : Fin r → Fin q → ℝ := fun i j ↦ w.ofLp (Fin.castAdd q i) * Y i j * c j
                change (∑ i : Fin r, -∑ j : Fin q, g i j) =
                  -∑ j : Fin q, (∑ i : Fin r, w.ofLp (Fin.castAdd q i) * Y i j) * c j
                simp only [g, ← Finset.sum_neg_distrib, Finset.sum_mul]
                rw [Finset.sum_comm]
      have h2 : ∑ j : Fin q, ⟪w.ofLp (Fin.natAdd r j), v.ofLp (Fin.natAdd r j)⟫_ℝ =
          ∑ j : Fin q, (∑ i : Fin r, w.ofLp (Fin.castAdd q i) * Y i j) * c j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hwj := congrFun hw_graph j
        simp only [v, Fin.append_right, RCLike.inner_apply, conj_trivial, hwj,
          Matrix.vecMul, dotProduct]
        ring
      rw [h1, h2, neg_add_cancel]
    have hv_norm_sq : ‖v‖ ^ 2 ≤ (1 + R₁ ^ 2) * S := by
      rw [euclideanSpace_norm_sq v, Fin.sum_univ_add]
      have hleft : ∑ i : Fin r, v.ofLp (Fin.castAdd q i) ^ 2 ≤ ‖Y‖ ^ 2 * S := by
        rw [frobenius_norm_sq, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simpa [v, S] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ Y i j) c
      have hright : ∑ j : Fin q, v.ofLp (Fin.natAdd r j) ^ 2 = S := by simp [v, S]
      have hY_sq : ‖Y‖ ^ 2 ≤ R₁ ^ 2 := by nlinarith [norm_nonneg Y]
      nlinarith
    have hinner_eq : ⟪u, v⟫_ℝ = S := by
      rw [PiLp.inner_apply, Fin.sum_univ_add]
      have h1 : ∑ i : Fin r, ⟪u.ofLp (Fin.castAdd q i), v.ofLp (Fin.castAdd q i)⟫_ℝ =
          -∑ j : Fin q, Y i₀ j * c j := by
        simp [u, v, Pi.single_apply]
      have h2 : ∑ j : Fin q, ⟪u.ofLp (Fin.natAdd r j), v.ofLp (Fin.natAdd r j)⟫_ℝ =
          ∑ j : Fin q, X i₀ j * c j := by
        simp [u, v, mul_comm]
      rw [h1, h2]
      calc (-∑ j : Fin q, Y i₀ j * c j) + ∑ j : Fin q, X i₀ j * c j
          = ∑ j : Fin q, (X i₀ j - Y i₀ j) * c j := by
              rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = S := by simp [S, c, sq]
    have hinner_proj : ⟪u, v⟫_ℝ = ⟪(graph Y).toEuclideanᗮ.starProjection u, v⟫_ℝ := by
      have hdecomp := Submodule.starProjection_add_starProjection_orthogonal u
        (K := (graph Y).toEuclidean)
      have horth0 : ⟪(graph Y).toEuclidean.starProjection u, v⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal ((graph Y).toEuclidean.starProjection_apply_mem u)
          hv_orth
      calc ⟪u, v⟫_ℝ = ⟪(graph Y).toEuclidean.starProjection u +
            (graph Y).toEuclideanᗮ.starProjection u, v⟫_ℝ := by rw [hdecomp]
        _ = ⟪(graph Y).toEuclideanᗮ.starProjection u, v⟫_ℝ := by
            rw [inner_add_left, horth0, zero_add]
    have hproj_le : ‖(graph Y).toEuclideanᗮ.starProjection u‖ ≤
        gapDist (graph X) (graph Y) * ‖u‖ := by
      rw [gapDist_eq_directedProjectionGap]
      exact ((Submodule.directedProjectionGap_le_iff _ _
        (Submodule.directedProjectionGap_nonneg _ _)).1 le_rfl) u hu_mem
    have hS_le : S ≤ gapDist (graph X) (graph Y) * ‖u‖ * ‖v‖ := by
      calc S = ⟪(graph Y).toEuclideanᗮ.starProjection u, v⟫_ℝ := hinner_eq.symm.trans hinner_proj
        _ ≤ ‖(graph Y).toEuclideanᗮ.starProjection u‖ * ‖v‖ := real_inner_le_norm _ _
        _ ≤ gapDist (graph X) (graph Y) * ‖u‖ * ‖v‖ :=
            mul_le_mul_of_nonneg_right hproj_le (norm_nonneg v)
    have hS_sq : S ^ 2 ≤ ((gapDist (graph X) (graph Y) * (1 + R₁ ^ 2)) ^ 2) * S := by
      have h1 : S ^ 2 ≤ (gapDist (graph X) (graph Y) * ‖u‖ * ‖v‖) ^ 2 := by
        nlinarith [gapDist_nonneg (graph X) (graph Y), norm_nonneg u, norm_nonneg v]
      have h2 : (gapDist (graph X) (graph Y) * ‖u‖ * ‖v‖) ^ 2 =
          gapDist (graph X) (graph Y) ^ 2 * ‖u‖ ^ 2 * ‖v‖ ^ 2 := by ring
      have h3 : gapDist (graph X) (graph Y) ^ 2 * ‖u‖ ^ 2 * ‖v‖ ^ 2 ≤
          gapDist (graph X) (graph Y) ^ 2 * (1 + R₁ ^ 2) * ((1 + R₁ ^ 2) * S) := by
        refine mul_le_mul
          (mul_le_mul_of_nonneg_left hu_norm_sq (sq_nonneg _))
          hv_norm_sq (sq_nonneg _)
          (mul_nonneg (sq_nonneg _) (by positivity))
      exact (h1.trans_eq h2).trans (h3.trans_eq (by ring))
    exact (mul_le_mul_iff_left₀ hS_pos).mp ((sq S).symm.trans_le hS_sq)

/-- Quantitative local bi-Lipschitz lower bound on the standard coordinate graph chart: on the
Frobenius ball of radius `R₁ ≥ 0`,
`‖X - Y‖ ≤ Real.sqrt r * (1 + R₁ ^ 2) * gapDist (graph X) (graph Y)`. -/
theorem frobenius_sub_le_of_gapDist_graph {r q : ℕ} {R₁ : ℝ} (hR₁ : 0 ≤ R₁)
    {X Y : Matrix (Fin r) (Fin q) ℝ} (hX : ‖X‖ ≤ R₁) (hY : ‖Y‖ ≤ R₁) :
    ‖X - Y‖ ≤ Real.sqrt r * (1 + R₁ ^ 2) * gapDist (graph X) (graph Y) := by
  let _ := hR₁
  have hsq : ‖X - Y‖ ^ 2 ≤ (Real.sqrt r * (1 + R₁ ^ 2) * gapDist (graph X) (graph Y)) ^ 2 := by
    rw [frobenius_norm_sq]
    calc ∑ i : Fin r, ∑ j : Fin q, (X - Y) i j ^ 2
        ≤ ∑ _i : Fin r, (gapDist (graph X) (graph Y) * (1 + R₁ ^ 2)) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ row_sub_norm_sq_le hX hY i
      _ = (r : ℝ) * (gapDist (graph X) (graph Y) * (1 + R₁ ^ 2)) ^ 2 := by
          simp
      _ = (Real.sqrt r * (1 + R₁ ^ 2) * gapDist (graph X) (graph Y)) ^ 2 := by
          simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
          ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg r) (by positivity)) (gapDist_nonneg _ _))
    two_ne_zero).mp hsq

/-- Quantitative local bi-Lipschitz lower bound on every permuted coordinate graph chart
`permGraph σ`: on the Frobenius ball of radius `R₁ ≥ 0`,
`‖X - Y‖ ≤ Real.sqrt r * (1 + R₁ ^ 2) * gapDist (permGraph σ X) (permGraph σ Y)`. -/
theorem frobenius_sub_le_of_gapDist_permGraph {r q : ℕ}
    (σ : Equiv.Perm (Fin (r + q))) {R₁ : ℝ} (hR₁ : 0 ≤ R₁)
    {X Y : Matrix (Fin r) (Fin q) ℝ} (hX : ‖X‖ ≤ R₁) (hY : ‖Y‖ ≤ R₁) :
    ‖X - Y‖ ≤ Real.sqrt r * (1 + R₁ ^ 2) * gapDist (permGraph σ X) (permGraph σ Y) := by
  rw [gapDist_permGraph_eq]
  exact frobenius_sub_le_of_gapDist_graph hR₁ hX hY

end GapFrobeniusBounds

section ChartsAndManifold

/-- Euclidean-valued permuted coordinate graph chart on `WithGap ℝ r (r + q)` induced by
`permGraphChart σ` and `frobeniusLinearIsometryEquiv r q`. -/
@[expose] noncomputable def withGapPermGraphChart {r q : ℕ} (σ : Equiv.Perm (Fin (r + q))) :
    OpenPartialHomeomorph (WithGap ℝ r (r + q)) (EuclideanSpace ℝ (Fin (r * q))) where
  toFun x := frobeniusLinearIsometryEquiv r q (permGraphChart σ (ofWithGap x))
  invFun u := toWithGap (permGraph σ ((frobeniusLinearIsometryEquiv r q).symm u))
  source := {x | ofWithGap x ∈ Set.range (permGraph σ)}
  target := Set.univ
  map_source' _ _ := trivial
  map_target' u _ := ⟨(frobeniusLinearIsometryEquiv r q).symm u, (ofWithGap_toWithGap _).symm⟩
  left_inv' x hx := by
    obtain ⟨X, hX⟩ := hx
    rw [(frobeniusLinearIsometryEquiv r q).symm_apply_apply, ← hX, permGraphChart_permGraph,
      hX, toWithGap_ofWithGap]
  right_inv' u _ := by
    rw [ofWithGap_toWithGap, permGraphChart_permGraph,
      (frobeniusLinearIsometryEquiv r q).apply_symm_apply]
  open_source := by
    have hpre : {x : WithGap ℝ r (r + q) | ofWithGap x ∈ Set.range (permGraph σ)} =
        withGapHomeomorph ⁻¹' (permGraphChart σ).source := by
      ext x
      rw [Set.mem_preimage, withGapHomeomorph_apply, permGraphChart_source]
      rfl
    rw [hpre]
    exact withGapHomeomorph.isOpen_preimage.2 (permGraphChart σ).open_source
  open_target := isOpen_univ
  continuousOn_toFun := by
    have hcoe : (ofWithGap : WithGap ℝ r (r + q) → _) = withGapHomeomorph :=
      funext fun _ ↦ (withGapHomeomorph_apply _).symm
    rw [hcoe]
    refine (frobeniusLinearIsometryEquiv r q).continuous.comp_continuousOn
      ((permGraphChart σ).continuousOn.comp withGapHomeomorph.continuous.continuousOn ?_)
    intro x hx
    rw [permGraphChart_source]
    exact hx
  continuousOn_invFun := by
    refine (LipschitzWith.continuous (K := 1)
      (LipschitzWith.of_dist_le_mul fun u v ↦ ?_)).continuousOn
    rw [NNReal.coe_one, one_mul, dist_toWithGap]
    calc gapDist (permGraph σ ((frobeniusLinearIsometryEquiv r q).symm u))
          (permGraph σ ((frobeniusLinearIsometryEquiv r q).symm v))
        ≤ ‖(frobeniusLinearIsometryEquiv r q).symm u -
            (frobeniusLinearIsometryEquiv r q).symm v‖ := gapDist_permGraph_le_frobenius σ _ _
      _ = ‖u - v‖ := by
          rw [← map_sub, (frobeniusLinearIsometryEquiv r q).symm.norm_map]
      _ = dist u v := (dist_eq_norm u v).symm

/-- The source domain of `withGapPermGraphChart σ` consists of planes `x` with
`ofWithGap x ∈ Set.range (permGraph σ)`. -/
@[simp] theorem withGapPermGraphChart_source {r q : ℕ} (σ : Equiv.Perm (Fin (r + q))) :
    (withGapPermGraphChart σ).source = {x | ofWithGap x ∈ Set.range (permGraph σ)} := rfl

/-- The target of `withGapPermGraphChart σ` is all of `EuclideanSpace ℝ (Fin (r * q))`. -/
@[simp] theorem withGapPermGraphChart_target {r q : ℕ} (σ : Equiv.Perm (Fin (r + q))) :
    (withGapPermGraphChart σ).target = Set.univ := rfl

/-- Forward evaluation of `withGapPermGraphChart σ`. -/
theorem withGapPermGraphChart_apply {r q : ℕ} (σ : Equiv.Perm (Fin (r + q)))
    (x : WithGap ℝ r (r + q)) :
    withGapPermGraphChart σ x =
      frobeniusLinearIsometryEquiv r q (permGraphChart σ (ofWithGap x)) := rfl

/-- Inverse evaluation of `withGapPermGraphChart σ`. -/
@[simp] theorem withGapPermGraphChart_symm_apply {r q : ℕ} (σ : Equiv.Perm (Fin (r + q)))
    (u : EuclideanSpace ℝ (Fin (r * q))) :
    (withGapPermGraphChart σ).symm u =
      toWithGap (permGraph σ ((frobeniusLinearIsometryEquiv r q).symm u)) := rfl

/-- Left-inverse property of `withGapPermGraphChart σ` on permuted graph planes. -/
@[simp] theorem withGapPermGraphChart_toWithGap_permGraph {r q : ℕ}
    (σ : Equiv.Perm (Fin (r + q))) (X : Matrix (Fin r) (Fin q) ℝ) :
    withGapPermGraphChart σ (toWithGap (permGraph σ X)) = frobeniusLinearIsometryEquiv r q X := by
  simp [withGapPermGraphChart_apply]

/-- The chart domains `(withGapPermGraphChart σ).source` cover `WithGap ℝ r (r + q)`. -/
theorem iUnion_withGapPermGraphChart_source (r q : ℕ) :
    (⋃ σ : Equiv.Perm (Fin (r + q)), (withGapPermGraphChart σ).source) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, withGapPermGraphChart_source, Set.mem_ofPred_eq, Set.mem_range,
    Set.mem_univ, iff_true]
  exact exists_permGraph_eq (ofWithGap x)

/-- `(withGapPermGraphChart σ).symm` is globally `1`-Lipschitz. -/
theorem lipschitzWith_withGapPermGraphChart_symm {r q : ℕ} (σ : Equiv.Perm (Fin (r + q))) :
    LipschitzWith 1 (withGapPermGraphChart σ).symm := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_one, one_mul, withGapPermGraphChart_symm_apply,
    withGapPermGraphChart_symm_apply, dist_toWithGap]
  calc gapDist (permGraph σ ((frobeniusLinearIsometryEquiv r q).symm u))
        (permGraph σ ((frobeniusLinearIsometryEquiv r q).symm v))
      ≤ ‖(frobeniusLinearIsometryEquiv r q).symm u -
          (frobeniusLinearIsometryEquiv r q).symm v‖ := gapDist_permGraph_le_frobenius σ _ _
    _ = ‖u - v‖ := by
        rw [← map_sub, (frobeniusLinearIsometryEquiv r q).symm.norm_map]
    _ = dist u v := (dist_eq_norm u v).symm

/-- On any Euclidean ball `Metric.ball u₀ R`, `(withGapPermGraphChart σ).symm` is bi-Lipschitz. -/
theorem biLipschitzOnWith_withGapPermGraphChart_symm_ball {r q : ℕ}
    (σ : Equiv.Perm (Fin (r + q))) (u₀ : EuclideanSpace ℝ (Fin (r * q))) (R : ℝ) :
    ∃ K₁ : ℝ≥0, BiLipschitzOnWith K₁ 1
      (withGapPermGraphChart σ).symm (Metric.ball u₀ R) := by
  let R₁ : ℝ := ‖u₀‖ + max R 0
  have hR₁ : 0 ≤ R₁ := by positivity
  refine ⟨Real.toNNReal (Real.sqrt r * (1 + R₁ ^ 2)), ?_,
    (lipschitzWith_withGapPermGraphChart_symm σ).lipschitzOnWith⟩
  refine AntilipschitzOnWith.of_le_mul_dist fun u hu v hv ↦ ?_
  have hu_le : ‖(frobeniusLinearIsometryEquiv r q).symm u‖ ≤ R₁ := by
    rw [(frobeniusLinearIsometryEquiv r q).symm.norm_map]
    have h1 : ‖u - u₀‖ ≤ R := (Metric.mem_ball.mp hu).le
    have h2 : ‖u‖ ≤ ‖u₀‖ + ‖u - u₀‖ := norm_le_insert' u u₀
    linarith [le_max_left R 0]
  have hv_le : ‖(frobeniusLinearIsometryEquiv r q).symm v‖ ≤ R₁ := by
    rw [(frobeniusLinearIsometryEquiv r q).symm.norm_map]
    have h1 : ‖v - u₀‖ ≤ R := (Metric.mem_ball.mp hv).le
    have h2 : ‖v‖ ≤ ‖u₀‖ + ‖v - u₀‖ := norm_le_insert' v u₀
    linarith [le_max_left R 0]
  have hcoe : (Real.toNNReal (Real.sqrt r * (1 + R₁ ^ 2)) : ℝ) = Real.sqrt r * (1 + R₁ ^ 2) :=
    Real.coe_toNNReal _ (by positivity)
  rw [hcoe, dist_eq_norm, ← (frobeniusLinearIsometryEquiv r q).symm.norm_map, map_sub,
    withGapPermGraphChart_symm_apply, withGapPermGraphChart_symm_apply, dist_toWithGap]
  exact frobenius_sub_le_of_gapDist_permGraph σ hR₁ hu_le hv_le

private lemma contDiff_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, ContDiff ℝ ⊤ (f i)) :
    ContDiff ℝ ⊤ (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiff_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} (M : E → Matrix (Fin r) (Fin r) ℝ)
    (hM : ∀ i j, ContDiff ℝ ⊤ (fun x ↦ M x i j)) :
    ContDiff ℝ ⊤ (fun x ↦ (M x).det) := by
  have heq : (fun x ↦ (M x).det) =
      fun x ↦ ∑ σ : Equiv.Perm (Fin r),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin r, M x (σ i) i := by
    ext x
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact ContDiff.sum fun σ _ ↦
    contDiff_const.mul (contDiff_finset_prod Finset.univ fun i _ ↦ hM (σ i) i)

private lemma contDiff_matrix_adjugate_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} (M : E → Matrix (Fin r) (Fin r) ℝ)
    (hM : ∀ i j, ContDiff ℝ ⊤ (fun x ↦ M x i j)) (a b : Fin r) :
    ContDiff ℝ ⊤ (fun x ↦ (M x).adjugate a b) := by
  have heq : (fun x ↦ (M x).adjugate a b) =
      fun x ↦ ((M x).updateRow b (Pi.single a (1 : ℝ))).det := by
    ext x; exact Matrix.adjugate_apply (M x) a b
  rw [heq]
  refine contDiff_matrix_det _ fun i j ↦ ?_
  by_cases hib : i = b
  · subst hib
    have hrow : (fun x : E ↦ ((M x).updateRow i (Pi.single a (1 : ℝ))) i j) =
        fun (_ : E) ↦ ((Pi.single a (1 : ℝ) : Fin r → ℝ) j) := by
      ext x; simp [Matrix.updateRow_self]
    rw [hrow]
    exact contDiff_const
  · have hrow : (fun x : E ↦ ((M x).updateRow b (Pi.single a (1 : ℝ))) i j) =
        fun x ↦ M x i j := by
      ext x; simp [Matrix.updateRow_ne hib]
    rw [hrow]
    exact hM i j

private noncomputable def transitionTopBlock {r q : ℕ} (σ τ : Equiv.Perm (Fin (r + q)))
    (X : Matrix (Fin r) (Fin q) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦ (graphFrame X).1 i (σ.symm (τ (Fin.castAdd q j)))

private noncomputable def transitionBotBlock {r q : ℕ} (σ τ : Equiv.Perm (Fin (r + q)))
    (X : Matrix (Fin r) (Fin q) ℝ) : Matrix (Fin r) (Fin q) ℝ :=
  Matrix.of fun i k ↦ (graphFrame X).1 i (σ.symm (τ (Fin.natAdd r k)))

private lemma contDiff_graphFrame_entry {r q : ℕ} (i : Fin r) (m : Fin (r + q)) :
    ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin (r * q)) ↦
      (graphFrame ((frobeniusLinearIsometryEquiv r q).symm u)).1 i m) := by
  refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) m
  · have hconst : (fun u : EuclideanSpace ℝ (Fin (r * q)) ↦
        (graphFrame ((frobeniusLinearIsometryEquiv r q).symm u)).1 i (Fin.castAdd q j)) =
        fun (_ : EuclideanSpace ℝ (Fin (r * q))) ↦ ((Pi.single i (1 : ℝ) : Fin r → ℝ) j) := by
      ext u; simp
    rw [hconst]
    exact contDiff_const
  · have heq : (fun u : EuclideanSpace ℝ (Fin (r * q)) ↦
        (graphFrame ((frobeniusLinearIsometryEquiv r q).symm u)).1 i (Fin.natAdd r k)) =
        fun u ↦ (EuclideanSpace.proj (finProdFinEquiv (i, k)) :
          EuclideanSpace ℝ (Fin (r * q)) →L[ℝ] ℝ) u := by
      ext u
      simp [graphFrame_natAdd]
    rw [heq]
    exact (EuclideanSpace.proj (finProdFinEquiv (i, k)) :
      EuclideanSpace ℝ (Fin (r * q)) →L[ℝ] ℝ).contDiff

private lemma transition_formula {r q : ℕ} (σ τ : Equiv.Perm (Fin (r + q)))
    {u : EuclideanSpace ℝ (Fin (r * q))}
    (hu : u ∈ (withGapPermGraphChart σ).symm ⁻¹' (withGapPermGraphChart τ).source) :
    IsUnit (transitionTopBlock σ τ ((frobeniusLinearIsometryEquiv r q).symm u)) ∧
      withGapPermGraphChart τ ((withGapPermGraphChart σ).symm u) =
        frobeniusLinearIsometryEquiv r q
          ((transitionTopBlock σ τ ((frobeniusLinearIsometryEquiv r q).symm u))⁻¹ *
            transitionBotBlock σ τ ((frobeniusLinearIsometryEquiv r q).symm u)) := by
  let X : Matrix (Fin r) (Fin q) ℝ := (frobeniusLinearIsometryEquiv r q).symm u
  let f : finiteFullRankFrame ℝ r (r + q) :=
    finiteFullRankFrame.map (permLinearEquiv ℝ σ).toLinearMap
      (permLinearEquiv ℝ σ).injective (graphFrame X)
  have hf_span : frameSpan f = permGraph σ X := by
    rw [frameSpan_perm, frameSpan_graphFrame, permGraph_def]
  have hf_entry : ∀ (i : Fin r) (m : Fin (r + q)), f.1 i m = (graphFrame X).1 i (σ.symm m) :=
    fun i m ↦ by simp [f, finiteFullRankFrame.coe_map, permLinearEquiv_apply]
  have hB : (Matrix.of fun i j ↦ f.1 i (τ (Fin.castAdd q j))) = transitionTopBlock σ τ X := by
    ext i j; exact hf_entry i _
  have hC : (Matrix.of fun i k ↦ f.1 i (τ (Fin.natAdd r k))) = transitionBotBlock σ τ X := by
    ext i k; exact hf_entry i _
  have hmem : frameSpan f ∈ Set.range (permGraph (𝕜 := ℝ) τ) := by
    rw [hf_span]
    simpa [X] using hu
  have hunit : IsUnit (transitionTopBlock σ τ X) := by
    rw [← hB]
    exact (frameSpan_mem_range_permGraph_iff τ f).1 hmem
  refine ⟨hunit, ?_⟩
  rw [withGapPermGraphChart_symm_apply, withGapPermGraphChart_apply, ofWithGap_toWithGap,
    ← hf_span, permGraphChart_frameSpan τ f (hB.symm ▸ hunit), hB, hC]

/-- Every coordinate transition map `withGapPermGraphChart τ ∘ (withGapPermGraphChart σ).symm` is
`C^∞` on the open overlap `(withGapPermGraphChart σ).symm ⁻¹' (withGapPermGraphChart τ).source`. -/
theorem contDiffOn_withGapPermGraphChart_symm_trans {r q : ℕ}
    (σ τ : Equiv.Perm (Fin (r + q))) :
    ContDiffOn ℝ ⊤ (withGapPermGraphChart τ ∘ (withGapPermGraphChart σ).symm)
      ((withGapPermGraphChart σ).symm ⁻¹' (withGapPermGraphChart τ).source) := by
  let U : Set (EuclideanSpace ℝ (Fin (r * q))) :=
    (withGapPermGraphChart σ).symm ⁻¹' (withGapPermGraphChart τ).source
  let B : EuclideanSpace ℝ (Fin (r * q)) → Matrix (Fin r) (Fin r) ℝ :=
    fun u ↦ transitionTopBlock σ τ ((frobeniusLinearIsometryEquiv r q).symm u)
  let C : EuclideanSpace ℝ (Fin (r * q)) → Matrix (Fin r) (Fin q) ℝ :=
    fun u ↦ transitionBotBlock σ τ ((frobeniusLinearIsometryEquiv r q).symm u)
  let g : EuclideanSpace ℝ (Fin (r * q)) → EuclideanSpace ℝ (Fin (r * q)) :=
    fun u ↦ ((B u).det)⁻¹ • frobeniusLinearIsometryEquiv r q ((B u).adjugate * C u)
  have hB_smooth : ∀ i j, ContDiff ℝ ⊤ (fun u ↦ B u i j) := fun i j ↦
    contDiff_graphFrame_entry i (σ.symm (τ (Fin.castAdd q j)))
  have hC_smooth : ∀ i k, ContDiff ℝ ⊤ (fun u ↦ C u i k) := fun i k ↦
    contDiff_graphFrame_entry i (σ.symm (τ (Fin.natAdd r k)))
  have hdet_smooth : ContDiff ℝ ⊤ (fun u ↦ (B u).det) := contDiff_matrix_det B hB_smooth
  have hadj_smooth : ∀ i l, ContDiff ℝ ⊤ (fun u ↦ (B u).adjugate i l) :=
    contDiff_matrix_adjugate_entry B hB_smooth
  have heqOn : Set.EqOn (withGapPermGraphChart τ ∘ (withGapPermGraphChart σ).symm) g U := by
    intro u hu
    obtain ⟨hunit, hval⟩ := transition_formula σ τ hu
    simp only [Function.comp_apply, g]
    rw [hval, ← map_smul]
    congr 1
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mul]
  refine ContDiffOn.congr ?_ heqOn
  intro u₀ hu₀
  obtain ⟨hunit₀, _⟩ := transition_formula σ τ hu₀
  have hdet_ne : (B u₀).det ≠ 0 :=
    isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 hunit₀)
  have hinv_at : ContDiffAt ℝ ⊤ (fun u ↦ ((B u).det)⁻¹) u₀ :=
    hdet_smooth.contDiffAt.inv hdet_ne
  let ePi := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (r * q) ↦ ℝ)
  have hprod_pi : ContDiff ℝ ⊤
      (fun u : EuclideanSpace ℝ (Fin (r * q)) ↦
        ePi (frobeniusLinearIsometryEquiv r q ((B u).adjugate * C u))) := by
    refine contDiff_pi.2 fun k ↦ ?_
    have hk_eq : (fun u : EuclideanSpace ℝ (Fin (r * q)) ↦
          ePi (frobeniusLinearIsometryEquiv r q ((B u).adjugate * C u)) k) =
        fun u ↦ ∑ l : Fin r,
          (B u).adjugate (finProdFinEquiv.symm k).1 l *
            C u l (finProdFinEquiv.symm k).2 := by
      ext u
      change ((frobeniusLinearIsometryEquiv r q ((B u).adjugate * C u))).ofLp k =
        ∑ l : Fin r, (B u).adjugate (finProdFinEquiv.symm k).1 l *
          C u l (finProdFinEquiv.symm k).2
      rw [frobeniusLinearIsometryEquiv_apply, Matrix.mul_apply]
    rw [hk_eq]
    exact ContDiff.sum fun l _ ↦ (hadj_smooth _ l).mul (hC_smooth l _)
  have hprod_at : ContDiffAt ℝ ⊤
      (fun u ↦ frobeniusLinearIsometryEquiv r q ((B u).adjugate * C u)) u₀ := by
    have hcomp := (ePi.symm.contDiff.comp hprod_pi).contDiffAt (x := u₀)
    simpa [Function.comp_def] using hcomp
  exact (hinv_at.smul hprod_at).contDiffWithinAt

/-- Smooth Euclidean `ChartedSpace` structure on `WithGap ℝ r (r + q)` whose atlas consists of
all permuted coordinate graph charts `withGapPermGraphChart σ`. -/
noncomputable instance instChartedSpaceWithGap (r q : ℕ) :
    ChartedSpace (EuclideanSpace ℝ (Fin (r * q))) (WithGap ℝ r (r + q)) where
  atlas := Set.range withGapPermGraphChart
  chartAt x := withGapPermGraphChart (Classical.choose (exists_permGraph_eq (ofWithGap x)))
  mem_chart_source x := by
    rw [withGapPermGraphChart_source]
    exact Classical.choose_spec (exists_permGraph_eq (ofWithGap x))
  chart_mem_atlas x := ⟨Classical.choose (exists_permGraph_eq (ofWithGap x)), rfl⟩

/-- `WithGap ℝ r (r + q)` is a `C^∞` smooth manifold modeled on
`EuclideanSpace ℝ (Fin (r * q))`. -/
instance instIsManifoldWithGap (r q : ℕ) :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (r * q))) ⊤ (WithGap ℝ r (r + q)) := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (r * q))) ⊤ (WithGap ℝ r (r + q)) ?_
  rintro e e' ⟨σ, rfl⟩ ⟨τ, rfl⟩
  have hsrc : (𝓘(ℝ, EuclideanSpace ℝ (Fin (r * q))).symm ⁻¹'
      ((withGapPermGraphChart σ).symm ≫ₕ withGapPermGraphChart τ).source ∩
      Set.range 𝓘(ℝ, EuclideanSpace ℝ (Fin (r * q)))) =
      (withGapPermGraphChart σ).symm ⁻¹' (withGapPermGraphChart τ).source := by
    ext u
    simp
  have hfun : (𝓘(ℝ, EuclideanSpace ℝ (Fin (r * q))) ∘
      ((withGapPermGraphChart σ).symm ≫ₕ withGapPermGraphChart τ) ∘
      𝓘(ℝ, EuclideanSpace ℝ (Fin (r * q))).symm) =
      withGapPermGraphChart τ ∘ (withGapPermGraphChart σ).symm := rfl
  rw [hsrc, hfun]
  exact contDiffOn_withGapPermGraphChart_symm_trans σ τ

/-- Every permuted coordinate graph chart `withGapPermGraphChart σ` belongs to the maximal `C^∞`
atlas of `WithGap ℝ r (r + q)`. -/
theorem mem_maximalAtlas_withGapPermGraphChart {r q : ℕ} (σ : Equiv.Perm (Fin (r + q))) :
    withGapPermGraphChart σ ∈
      IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin (r * q))) ⊤ (WithGap ℝ r (r + q)) :=
  IsManifold.subset_maximalAtlas (⟨σ, rfl⟩ : withGapPermGraphChart σ ∈ atlas _ _)

/-- Canonical global `IsometryEquiv` identifying `WithGap ℝ k d` with `WithGap ℝ k (k + (d - k))`
for `k ≤ d`. -/
@[expose] noncomputable def withGapIsometryEquivOfLe {k d : ℕ} (hkd : k ≤ d) :
    WithGap ℝ k d ≃ᵢ WithGap ℝ k (k + (d - k)) where
  toEquiv := ofWithGap.trans
    ((mapLinearIsometryEquiv
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (finCongr (Nat.add_sub_of_le hkd)).symm)).toEquiv.trans toWithGap)
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    dsimp
    rw [dist_withGap, dist_withGap, ofWithGap_toWithGap, ofWithGap_toWithGap,
      mapLinearIsometryEquiv_apply, mapLinearIsometryEquiv_apply]
    exact gapDist_mapLinearIsometry _ (ofWithGap x) (ofWithGap y)

/-- Permuted coordinate graph chart on `WithGap ℝ k d` (`k ≤ d`) into
`EuclideanSpace ℝ (Fin (k * (d - k)))`. -/
@[expose] noncomputable def withGapCoordChart {k d : ℕ} (hkd : k ≤ d) (σ : Equiv.Perm (Fin d)) :
    OpenPartialHomeomorph (WithGap ℝ k d) (EuclideanSpace ℝ (Fin (k * (d - k)))) :=
  (withGapIsometryEquivOfLe hkd).toHomeomorph.transOpenPartialHomeomorph
    (withGapPermGraphChart (Equiv.permCongr (finCongr (Nat.add_sub_of_le hkd)).symm σ))

/-- Definitional formula for `withGapCoordChart hkd σ`. -/
theorem withGapCoordChart_def {k d : ℕ} (hkd : k ≤ d) (σ : Equiv.Perm (Fin d)) :
    withGapCoordChart hkd σ =
      (withGapIsometryEquivOfLe hkd).toHomeomorph.transOpenPartialHomeomorph
        (withGapPermGraphChart (Equiv.permCongr (finCongr (Nat.add_sub_of_le hkd)).symm σ)) :=
  rfl

/-- The target of `withGapCoordChart hkd σ` is all of `EuclideanSpace ℝ (Fin (k * (d - k)))`. -/
@[simp] theorem withGapCoordChart_target {k d : ℕ} (hkd : k ≤ d) (σ : Equiv.Perm (Fin d)) :
    (withGapCoordChart hkd σ).target = Set.univ := by
  simp [withGapCoordChart]

/-- The chart domains `(withGapCoordChart hkd σ).source` cover `WithGap ℝ k d`. -/
theorem iUnion_withGapCoordChart_source {k d : ℕ} (hkd : k ≤ d) :
    (⋃ σ : Equiv.Perm (Fin d), (withGapCoordChart hkd σ).source) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, withGapCoordChart, Homeomorph.transOpenPartialHomeomorph_source,
    Set.mem_preimage, IsometryEquiv.coe_toHomeomorph, Set.mem_univ, iff_true]
  let ePerm : Equiv.Perm (Fin d) ≃ Equiv.Perm (Fin (k + (d - k))) :=
    Equiv.permCongr (finCongr (Nat.add_sub_of_le hkd)).symm
  have huniv := iUnion_withGapPermGraphChart_source k (d - k)
  have hmem : withGapIsometryEquivOfLe hkd x ∈
      ⋃ τ : Equiv.Perm (Fin (k + (d - k))), (withGapPermGraphChart τ).source := by
    rw [huniv]; trivial
  obtain ⟨τ, hτ⟩ := Set.mem_iUnion.mp hmem
  refine ⟨ePerm.symm τ, ?_⟩
  simpa only [ePerm, Equiv.apply_symm_apply] using hτ

/-- On any Euclidean ball `Metric.ball u₀ R`, `(withGapCoordChart hkd σ).symm` is bi-Lipschitz. -/
theorem biLipschitzOnWith_withGapCoordChart_symm_ball {k d : ℕ} (hkd : k ≤ d)
    (σ : Equiv.Perm (Fin d)) (u₀ : EuclideanSpace ℝ (Fin (k * (d - k)))) (R : ℝ) :
    ∃ K₁ : ℝ≥0, BiLipschitzOnWith K₁ 1
      (withGapCoordChart hkd σ).symm (Metric.ball u₀ R) := by
  obtain ⟨K₁, hbilip⟩ := biLipschitzOnWith_withGapPermGraphChart_symm_ball
    (Equiv.permCongr (finCongr (Nat.add_sub_of_le hkd)).symm σ) u₀ R
  have hsymm_eq : ∀ u, (withGapCoordChart hkd σ).symm u =
      (withGapIsometryEquivOfLe hkd).symm
        ((withGapPermGraphChart
          (Equiv.permCongr (finCongr (Nat.add_sub_of_le hkd)).symm σ)).symm u) :=
    fun _ ↦ rfl
  refine ⟨K₁, ?_, ?_⟩
  · intro u hu v hv
    rw [hsymm_eq u, hsymm_eq v, (withGapIsometryEquivOfLe hkd).symm.edist_eq]
    exact hbilip.antilipschitzOnWith hu hv
  · intro u hu v hv
    rw [hsymm_eq u, hsymm_eq v, (withGapIsometryEquivOfLe hkd).symm.edist_eq]
    exact hbilip.lipschitzOnWith hu hv

end ChartsAndManifold

section Dimension

private lemma biLipschitzOnWith_symm_to_lipschitzOnWith {X Y : Type*}
    [MetricSpace X] [MetricSpace Y]
    (ψ : OpenPartialHomeomorph X Y) {B : Set Y} (hB : B ⊆ ψ.target) {K₁ K₂ : ℝ≥0}
    (hbilip : BiLipschitzOnWith K₁ K₂ ψ.symm B) :
    LipschitzOnWith K₁ ψ (ψ.symm '' B) := by
  intro x hx y hy
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  rw [ψ.right_inv (hB hu), ψ.right_inv (hB hv)]
  exact hbilip.antilipschitzOnWith hu hv

/-- The Hausdorff and packing dimensions of `WithGap ℝ k d` (`k ≤ d`) both equal `k * (d - k)`. -/
theorem dimH_and_packingDim_univ_withGap {k d : ℕ} (hkd : k ≤ d) :
    dimH (Set.univ : Set (WithGap ℝ k d)) = ↑(k * (d - k)) ∧
      Metric.packingDim (Set.univ : Set (WithGap ℝ k d)) = ↑(k * (d - k)) := by
  have hne_gr : Nonempty (finiteGrassmannian ℝ k d) := nonempty_iff_le.2 hkd
  have hne : (Set.univ : Set (WithGap ℝ k d)).Nonempty :=
    ⟨toWithGap (Classical.arbitrary _), trivial⟩
  have hsc : SecondCountableTopology (WithGap ℝ k d) :=
    withGapHomeomorph.secondCountableTopology
  refine Metric.dimH_and_packingDim_eq_of_locally_biLipschitz_subspace
    (d := k * (d - k)) (m := k * (d - k)) hne fun z _ ↦ ?_
  have hz_cov : z ∈ ⋃ σ : Equiv.Perm (Fin d), (withGapCoordChart hkd σ).source := by
    rw [iUnion_withGapCoordChart_source]; trivial
  obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp hz_cov
  let ψ₀ := withGapCoordChart hkd σ
  let B : Set (EuclideanSpace ℝ (Fin (k * (d - k)))) := Metric.ball (ψ₀ z) 1
  let ψ : OpenPartialHomeomorph (WithGap ℝ k d) (EuclideanSpace ℝ (Fin (k * (d - k)))) :=
    ψ₀.trans (OpenPartialHomeomorph.ofSet B Metric.isOpen_ball)
  obtain ⟨K₁, hbilip1⟩ := biLipschitzOnWith_withGapCoordChart_symm_ball hkd σ (ψ₀ z) 1
  have hB_sub : B ⊆ ψ₀.target := by simp [ψ₀]
  have hψ_src : ψ.source = ψ₀.symm '' B := by
    rw [ψ₀.symm_image_eq_source_inter_preimage hB_sub]
    ext x
    simp [ψ, B]
  have hψ_tgt : ψ.target = B := by
    ext u
    simp [ψ, ψ₀, B]
  have hz_in : z ∈ ψ.source := by
    rw [hψ_src]
    exact ⟨ψ₀ z, Metric.mem_ball_self zero_lt_one, ψ₀.left_inv hσ⟩
  have hψ_symm_eq : Set.EqOn ψ.symm ψ₀.symm B := fun u _ ↦ rfl
  have hbilip_B : BiLipschitzOnWith K₁ 1 ψ.symm B := by
    refine ⟨?_, ?_⟩
    · intro u hu v hv
      rw [hψ_symm_eq hu, hψ_symm_eq hv]
      exact hbilip1.antilipschitzOnWith hu hv
    · intro u hu v hv
      rw [hψ_symm_eq hu, hψ_symm_eq hv]
      exact hbilip1.lipschitzOnWith hu hv
  refine ⟨ψ, ⊤, hz_in, by simp, ?_, ?_, ?_⟩
  · rw [Set.inter_univ, ψ.image_source_eq_target]
    simp
  · refine ⟨K₁, ?_⟩
    rw [Set.inter_univ, hψ_src]
    have hψ_symm_img : ψ.symm '' B = ψ₀.symm '' B := Set.EqOn.image_eq hψ_symm_eq
    rw [← hψ_symm_img]
    exact biLipschitzOnWith_symm_to_lipschitzOnWith ψ (hψ_tgt ▸ Subset.rfl) hbilip_B
  · intro x₀ hx₀
    rw [hψ_tgt] at hx₀
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball x₀ hx₀
    refine ⟨r, hr, hψ_tgt ▸ hr_sub, K₁, 1, ?_⟩
    exact ⟨hbilip_B.antilipschitzOnWith.mono hr_sub, hbilip_B.lipschitzOnWith.mono hr_sub⟩

/-- The Hausdorff dimension of `WithGap ℝ k d` (`k ≤ d`) in the Kato gap metric equals
`k * (d - k)`. -/
theorem dimH_univ_withGap {k d : ℕ} (hkd : k ≤ d) :
    dimH (Set.univ : Set (WithGap ℝ k d)) = ↑(k * (d - k)) :=
  (dimH_and_packingDim_univ_withGap hkd).1

/-- The packing dimension of `WithGap ℝ k d` (`k ≤ d`) in the Kato gap metric equals
`k * (d - k)`. -/
theorem packingDim_univ_withGap {k d : ℕ} (hkd : k ≤ d) :
    Metric.packingDim (Set.univ : Set (WithGap ℝ k d)) = ↑(k * (d - k)) :=
  (dimH_and_packingDim_univ_withGap hkd).2

end Dimension

end TauCeti.finiteGrassmannian
