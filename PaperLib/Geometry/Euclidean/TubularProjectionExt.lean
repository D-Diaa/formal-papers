module

public import PaperLib.Geometry.Euclidean.MedialAxis
public import PaperLib.Geometry.Euclidean.TubularCollar.CmDomain
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Euclidean

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.TubularNeighborhood.LocalInverse
import TauCeti.Geometry.Manifold.TubularNeighborhood.SmoothMap

/-!
# Tubular Projection Regularity, Lewis--Malick Differential, and $L$-Smoothness

This module establishes uniqueness, $C^n$ regularity, explicit first-order differential geometry,
and uniform Lipschitz smoothness of the derivative of the nearest-point projection
`Metric.nearestPointProj (Set.range f)` for compact $C^{n+1}$ ($1 \le n$) embedded submanifolds
`f : M → V` into a finite-dimensional real inner product space `V`.

## Main declarations

- `Metric.sub_mem_normalSubspace_of_mem_metricProjSet_of_isInteriorPoint`,
  `Metric.sub_mem_normalSubspace_of_mem_metricProjSet`: first-order optimality placing `y - f x`
  in `TauCeti.normalSubspace I f x` whenever `f x ∈ Metric.metricProjSet (Set.range f) y`.
- `EuclideanGeometry.image_normalTube_eq_tubularNeighborhood`,
  `EuclideanGeometry.exists_pos_tubularNeighborhood_subset_unpSet`: surjectivity of the normal
  tube onto `EuclideanGeometry.tubularNeighborhood (Set.range f) r`, global tubular uniqueness
  `tubularNeighborhood (Set.range f) ε ⊆ Metric.unpSet (Set.range f)`, and the normal-fiber
  projection identity `Metric.nearestPointProj (Set.range f) (f x + v) = f x`.
- `EuclideanGeometry.exists_tubular_nearestPointProj_contMDiffOn`,
  `EuclideanGeometry.exists_tubular_nearestPointProj_contDiffOn`: existence of a $C^n$ manifold
  retraction `π : V → M` and $C^n$ smoothness of `Metric.nearestPointProj (Set.range f)` on a
  tubular neighborhood of radius `r > 0`.
- `Metric.fderiv_nearestPointProj_eq_starProjection`,
  `Metric.differentiableAt_nearestPointProj_tubular`, `Metric.fderiv_nearestPointProj_tubular`:
  Lewis--Malick differential identity equating `fderiv ℝ (Metric.nearestPointProj (Set.range f))
  (f x)` with orthogonal projection onto the tangent space `(mvfderiv I f x).range`.
- `EuclideanGeometry.exists_tubular_fderiv_nearestPointProj_lipschitz`,
  `EuclideanGeometry.exists_tubular_fderiv_nearestPointProj_sub_starProjection_le`: uniform
  $L$-smoothness of `Metric.nearestPointProj (Set.range f)` on a tubular neighborhood of a compact
  $C^3$ embedded submanifold.
- `Metric.metricProjSet_sphere_unit`, `Metric.mem_unpSet_sphere_unit`,
  `Metric.nearestPointProj_sphere_unit`, `Metric.zero_notMem_unpSet_sphere_unit`,
  `Metric.fderiv_nearestPointProj_sphere_unit`,
  `Metric.fderiv_nearestPointProj_sphere_unit_eq_orthogonal`,
  `Metric.zero_notMem_unpSet_sphere_fin_three`, `Metric.fderiv_nearestPointProj_sphere_fin_three`:
  explicit computations on unit spheres.
-/

public section

open Filter Set Function Topology
open scoped Manifold ContDiff RealInnerProductSpace

/-! ### First-order optimality for nearest-point projection onto a manifold -/

namespace Metric

section FirstOrderOptimality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- If `f x` minimizes distance to `y` on `Set.range f` and `f` is differentiable at an interior
point `x`, then the residual `y - f x` lies in `TauCeti.normalSubspace I f x`. -/
theorem sub_mem_normalSubspace_of_mem_metricProjSet_of_isInteriorPoint
    {f : M → V} {x : M} {y : V}
    (hx : f x ∈ metricProjSet (Set.range f) y)
    (hf : MDifferentiableAt I 𝓘(ℝ, V) f x)
    (hIx : I.IsInteriorPoint x) :
    y - f x ∈ TauCeti.normalSubspace I f x := by
  rw [TauCeti.mem_normalSubspace_iff]
  set e := extChartAt I x
  set u₀ : E := e x
  set g : E → V := f ∘ e.symm
  have hrange_nhds : range I ∈ 𝓝 u₀ := mem_interior_iff_mem_nhds.mp hIx
  set D : E →L[ℝ] V :=
    (tangentSpaceCastModel 𝓘(ℝ, V) (f x)).toContinuousLinearMap ∘L
      mfderiv I 𝓘(ℝ, V) f x ∘L (tangentSpaceCastModel I x).symm.toContinuousLinearMap
  have hmf : HasFDerivWithinAt g D (range I) u₀ := by
    have h := hf.hasMFDerivAt.2
    simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id_comp] using h
  have hg : HasFDerivAt g D u₀ := hmf.hasFDerivAt hrange_nhds
  have hgu₀ : g u₀ = f x := by
    simp only [g, u₀, Function.comp_apply, e.left_inv (mem_extChartAt_source x)]
  intro u
  have hline : HasDerivAt (fun t : ℝ ↦ u₀ + t • u) u 0 := by
    have h := (hasDerivAt_const (0 : ℝ) u₀).add ((hasDerivAt_id (0 : ℝ)).smul_const u)
    rwa [zero_add, one_smul] at h
  have hsub_u : HasFDerivAt (fun w : E ↦ y - g w) (-D) (u₀ + (0 : ℝ) • u) := by
    simpa only [zero_smul, add_zero] using hg.const_sub y
  have hray := (hsub_u.comp_hasDerivAt 0 hline).norm_sq
  simp only [Function.comp_apply, zero_smul, add_zero, hgu₀, neg_apply, inner_neg_right] at hray
  have hmin_ray : IsLocalMin (fun t : ℝ ↦ ‖y - g (u₀ + t • u)‖ ^ 2) 0 :=
    Filter.Eventually.of_forall fun t ↦ by
      dsimp only
      rw [zero_smul, add_zero, hgu₀]
      have hle := (mem_metricProjSet_iff_norm.mp hx).2 (g (u₀ + t • u)) ⟨e.symm _, rfl⟩
      nlinarith [norm_nonneg (y - f x), norm_nonneg (y - g (u₀ + t • u))]
  have h0 := hmin_ray.deriv_eq_zero
  rw [hray.deriv] at h0
  have hDu : D u = (mfderiv I 𝓘(ℝ, V) f x : E →L[ℝ] V) u := rfl
  rw [← hDu]
  linarith

/-- On a boundaryless manifold, if `f x` minimizes distance to `y` on `Set.range f` and `f` is
differentiable at `x`, then `y - f x ∈ TauCeti.normalSubspace I f x`. -/
theorem sub_mem_normalSubspace_of_mem_metricProjSet
    [BoundarylessManifold I M]
    {f : M → V} {x : M} {y : V}
    (hx : f x ∈ metricProjSet (Set.range f) y)
    (hf : MDifferentiableAt I 𝓘(ℝ, V) f x) :
    y - f x ∈ TauCeti.normalSubspace I f x :=
  sub_mem_normalSubspace_of_mem_metricProjSet_of_isInteriorPoint hx hf
    BoundarylessManifold.isInteriorPoint

end FirstOrderOptimality

end Metric

/-! ### Global tubular uniqueness and normal-bundle projection identity -/

namespace EuclideanGeometry

section TubularUniqueness

/-- For a differentiable map `f : M → V` from a nonempty boundaryless manifold with closed range
into a proper real inner product space, the image of `TauCeti.normalTube I f r` under normal
addition `(x, v) ↦ f x + v` equals `tubularNeighborhood (Set.range f) r`. -/
theorem image_normalTube_eq_tubularNeighborhood
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [Nonempty M] [BoundarylessManifold I M]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [ProperSpace V]
    {f : M → V} (hf : MDifferentiable I 𝓘(ℝ, V) f)
    (hclosed : IsClosed (Set.range f)) (r : ℝ) :
    (fun p : M × V ↦ f p.1 + p.2) '' TauCeti.normalTube I f r =
      tubularNeighborhood (Set.range f) r := by
  ext y
  constructor
  · rintro ⟨⟨x, v⟩, hp, rfl⟩
    rw [mem_tubularNeighborhood_iff]
    refine (Metric.infDist_le_dist_of_mem (mem_range_self x)).trans_lt ?_
    simpa [dist_eq_norm] using (TauCeti.mem_normalTube.mp hp).2
  · intro hy
    rw [mem_tubularNeighborhood_iff] at hy
    obtain ⟨p, hp⟩ := Metric.metricProjSet_nonempty (Set.range_nonempty f) hclosed y
    obtain ⟨x, rfl⟩ := (Metric.mem_metricProjSet_iff.mp hp).1
    have hnorm_lt : ‖y - f x‖ < r := by
      rw [← dist_eq_norm, (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hp).2]
      exact hy
    have hmem_norm : y - f x ∈ TauCeti.normalSubspace I f x :=
      Metric.sub_mem_normalSubspace_of_mem_metricProjSet hp (hf x)
    exact ⟨(x, y - f x), TauCeti.mem_normalTube.mpr ⟨hmem_norm, hnorm_lt⟩, add_sub_cancel _ _⟩

/-- For a compact $C^2$ embedded submanifold `f : M → V` of a finite-dimensional real inner
product space, there exists `ε > 0` such that every point of
`tubularNeighborhood (Set.range f) ε` has a unique nearest point in `Set.range f`, and normal
addition `f x + v` projects back to `f x` for all normal vectors `v` with `‖v‖ < ε`. -/
theorem exists_pos_tubularNeighborhood_subset_unpSet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [CompactSpace M] [Nonempty M] [I.Boundaryless] [IsManifold I 2 M]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) 2 f)
    (himm : ∀ x, Injective (mfderiv I 𝓘(ℝ, V) f x)) (hinj : Injective f) :
    ∃ ε > 0,
      tubularNeighborhood (Set.range f) ε ⊆ Metric.unpSet (Set.range f) ∧
      ∀ x : M, ∀ v ∈ TauCeti.normalSubspace I f x, ‖v‖ < ε →
        Metric.nearestPointProj (Set.range f) (f x + v) = f x := by
  obtain ⟨ε, hε, hemb⟩ := TauCeti.exists_isOpenEmbedding_normalTube hf himm hinj
  have hclosed : IsClosed (Set.range f) := (isCompact_range hf.continuous).isClosed
  have hmd : MDifferentiable I 𝓘(ℝ, V) f := hf.mdifferentiable (by norm_num)
  have hinj_tube : InjOn (fun p : M × V ↦ f p.1 + p.2) (TauCeti.normalTube I f ε) :=
    fun p hp q hq heq ↦ congrArg Subtype.val (hemb.injective (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) heq)
  have hunp : tubularNeighborhood (Set.range f) ε ⊆ Metric.unpSet (Set.range f) := by
    intro y hy
    rw [mem_tubularNeighborhood_iff] at hy
    obtain ⟨p₀, hp₀⟩ := Metric.metricProjSet_nonempty (Set.range_nonempty f) hclosed y
    refine Metric.mem_unpSet_iff.mpr
      (Metric.hasUniqueNearestPoint_iff.mpr ⟨p₀, hp₀, fun p hp ↦ ?_⟩)
    obtain ⟨x₀, rfl⟩ := (Metric.mem_metricProjSet_iff.mp hp₀).1
    obtain ⟨x, rfl⟩ := (Metric.mem_metricProjSet_iff.mp hp).1
    have h0_mem : (x₀, y - f x₀) ∈ TauCeti.normalTube I f ε := by
      refine TauCeti.mem_normalTube.mpr
        ⟨Metric.sub_mem_normalSubspace_of_mem_metricProjSet hp₀ (hmd x₀), ?_⟩
      rw [← dist_eq_norm, (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hp₀).2]
      exact hy
    have h_mem : (x, y - f x) ∈ TauCeti.normalTube I f ε := by
      refine TauCeti.mem_normalTube.mpr
        ⟨Metric.sub_mem_normalSubspace_of_mem_metricProjSet hp (hmd x), ?_⟩
      rw [← dist_eq_norm, (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hp).2]
      exact hy
    have heq_add : f x + (y - f x) = f x₀ + (y - f x₀) := by simp
    have hprod := hinj_tube h_mem h0_mem heq_add
    exact congrArg f (congrArg Prod.fst hprod)
  refine ⟨ε, hε, hunp, fun x v hv hvn ↦ ?_⟩
  have hy_tube : f x + v ∈ tubularNeighborhood (Set.range f) ε := by
    rw [mem_tubularNeighborhood_iff]
    refine (Metric.infDist_le_dist_of_mem (mem_range_self x)).trans_lt ?_
    simpa [dist_eq_norm] using hvn
  have hproj_mem := Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet (hunp hy_tube)
  obtain ⟨x', hx'⟩ := (Metric.mem_metricProjSet_iff.mp hproj_mem).1
  have h_mem : (x', (f x + v) - f x') ∈ TauCeti.normalTube I f ε := by
    refine TauCeti.mem_normalTube.mpr
      ⟨Metric.sub_mem_normalSubspace_of_mem_metricProjSet (hx' ▸ hproj_mem) (hmd x'), ?_⟩
    rw [← dist_eq_norm, (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp (hx' ▸ hproj_mem)).2]
    exact hy_tube
  have hv_mem : (x, v) ∈ TauCeti.normalTube I f ε := TauCeti.mem_normalTube.mpr ⟨hv, hvn⟩
  have heq_add : f x' + ((f x + v) - f x') = f x + v := add_sub_cancel _ _
  have hprod := hinj_tube h_mem hv_mem heq_add
  have hx_eq : x' = x := congrArg Prod.fst hprod
  rw [← hx', hx_eq]

end TubularUniqueness

/-! ### $C^n$ regularity of the tubular projection and manifold retraction -/

section TubularSmoothness

private lemma two_le_add_one {n : WithTop ℕ∞} (hn : 1 ≤ n) : (2 : WithTop ℕ∞) ≤ n + 1 :=
  calc (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
    _ ≤ n + 1 := add_le_add hn le_rfl

/-- For `1 ≤ n` and a compact $C^{n+1}$ embedded submanifold `f : M → V` of a finite-dimensional
real inner product space, there exist a radius `r > 0` and a manifold retraction `π : V → M` that
is `C^n` on `tubularNeighborhood (Set.range f) r`, while `Metric.nearestPointProj (Set.range f)`
is `C^n` on `tubularNeighborhood (Set.range f) r`, agrees with `f ∘ π`, and maps every
`f x + v` with `v ∈ TauCeti.normalSubspace I f x`, `‖v‖ < r` to `f x`. -/
theorem exists_tubular_nearestPointProj_contMDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [CompactSpace M] [Nonempty M] [I.Boundaryless]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {n : WithTop ℕ∞} [IsManifold I (n + 1) M] {f : M → V}
    (hn : 1 ≤ n) (hf : ContMDiff I 𝓘(ℝ, V) (n + 1) f)
    (himm : ∀ x, Injective (mfderiv I 𝓘(ℝ, V) f x)) (hinj : Injective f) :
    ∃ r > 0, ∃ π : V → M,
      tubularNeighborhood (Set.range f) r ⊆ Metric.unpSet (Set.range f) ∧
      ContMDiffOn 𝓘(ℝ, V) I n π (tubularNeighborhood (Set.range f) r) ∧
      ContDiffOn ℝ n (Metric.nearestPointProj (Set.range f))
        (tubularNeighborhood (Set.range f) r) ∧
      (∀ y ∈ tubularNeighborhood (Set.range f) r,
        f (π y) = Metric.nearestPointProj (Set.range f) y) ∧
      (∀ x : M, π (f x) = x) ∧
      (∀ x : M, ∀ v ∈ TauCeti.normalSubspace I f x, ‖v‖ < r →
        π (f x + v) = x ∧ Metric.nearestPointProj (Set.range f) (f x + v) = f x) := by
  have h2_le : (2 : WithTop ℕ∞) ≤ n + 1 := two_le_add_one hn
  have : IsManifold I 2 M := IsManifold.of_le h2_le
  have : IsManifold I 1 M := IsManifold.of_le (n := n + 1) le_add_self
  have : IsManifold I n M := IsManifold.of_le (le_self_add : n ≤ n + 1)
  have : FiniteDimensional ℝ E :=
    Module.Finite.of_injective
      (mfderiv I 𝓘(ℝ, V) f (Classical.arbitrary M) : E →L[ℝ] V).toLinearMap
      (himm (Classical.arbitrary M))
  obtain ⟨ε, hε, hunp_ε, hproj_ε⟩ :=
    exists_pos_tubularNeighborhood_subset_unpSet (hf.of_le h2_le) himm hinj
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ V - Module.finrank ℝ E))
  have hdim : Module.finrank ℝ F = Module.finrank ℝ V - Module.finrank ℝ E :=
    finrank_euclideanSpace_fin
  let := TauCeti.normalFiberBundle (hf.of_le le_add_self) himm hdim
  let := TauCeti.normalVectorBundle (hf.of_le le_add_self) himm hdim
  let := TauCeti.normalContMDiffVectorBundle hf himm hdim
  let N_tot := Bundle.TotalSpace F (fun x : M ↦ TauCeti.normalSubspace I f x)
  let A : N_tot → V := fun p ↦ f p.proj + (p.2 : V)
  let U : Set N_tot := {p | IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, V) n A p}
  have hU_open : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ hp ↦ hp.eventually
  have hU_zero : ∀ x : M,
      Bundle.zeroSection F (fun x ↦ TauCeti.normalSubspace I f x) x ∈ U :=
    fun x ↦ TauCeti.isLocalDiffeomorphAt_normalBundle_add_zeroSection hf himm hdim x hn
  let ι : N_tot → M × V := fun p ↦ (p.proj, (p.2 : V))
  have hι : IsEmbedding ι := TauCeti.isEmbedding_totalSpace_normalSubspace f
  obtain ⟨O, hO_open, hO_eq⟩ := hι.isInducing.isOpen_iff.mp hU_open
  have hO_zero : ∀ x : M, (x, (0 : V)) ∈ O := fun x ↦ by
    have hz : ι (Bundle.zeroSection F (fun x ↦ TauCeti.normalSubspace I f x) x) ∈ O := by
      rw [← mem_preimage, hO_eq]
      exact hU_zero x
    simpa [ι, Bundle.zeroSection] using hz
  have hloc_prod : ∀ x : M, ∃ W : Set M, IsOpen W ∧ x ∈ W ∧
      ∃ δ : ℝ, 0 < δ ∧ W ×ˢ Metric.ball (0 : V) δ ⊆ O := fun x ↦ by
    obtain ⟨W, hW_nhds, B, hB_nhds, hWB⟩ := mem_nhds_prod_iff.mp (hO_open.mem_nhds (hO_zero x))
    obtain ⟨W₀, hW₀W, hW₀_open, hxW₀⟩ := mem_nhds_iff.mp hW_nhds
    obtain ⟨δ, hδ_pos, hδB⟩ := Metric.mem_nhds_iff.mp hB_nhds
    exact ⟨W₀, hW₀_open, hxW₀, δ, hδ_pos,
      (Set.prod_mono hW₀W (by simpa using hδB)).trans hWB⟩
  choose W hW_open hxW δ hδ_pos hWO using hloc_prod
  obtain ⟨t, ht⟩ :=
    isCompact_univ.elim_finite_subcover W hW_open fun x _ ↦ mem_iUnion.mpr ⟨x, hxW x⟩
  have ht_ne : t.Nonempty := by
    by_contra ht_empty
    rw [Finset.not_nonempty_iff_eq_empty] at ht_empty
    have hmem := ht (mem_univ (Classical.arbitrary M))
    simp [ht_empty] at hmem
  let δ₀ : ℝ := t.inf' ht_ne δ
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff ht_ne).mpr fun x _ ↦ hδ_pos x
  let r : ℝ := min ε δ₀
  have hr_pos : 0 < r := lt_min hε hδ₀_pos
  let S_r : Set N_tot := {p | ‖(p.2 : V)‖ < r}
  have hSr_open : IsOpen S_r :=
    isOpen_lt (hι.continuous.snd.norm) continuous_const
  have hSr_sub_U : S_r ⊆ U := by
    intro p hp
    rw [← hO_eq, mem_preimage]
    obtain ⟨x, hxt, hpx⟩ := mem_iUnion₂.mp (ht (mem_univ p.proj))
    have hnorm_lt : ‖(p.2 : V)‖ < δ x :=
      hp.trans_le ((min_le_right ε δ₀).trans (Finset.inf'_le δ hxt))
    exact hWO x ⟨hpx, Metric.mem_ball.mpr (by rwa [dist_zero_right])⟩
  have hloc_Sr : IsLocalDiffeomorphOn (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, V) n A S_r :=
    fun p ↦ hSr_sub_U p.2
  have hinj_Sr : InjOn A S_r := by
    intro p hp q hq heq
    have hpε : ‖(p.2 : V)‖ < ε := hp.trans_le (min_le_left ε δ₀)
    have hqε : ‖(q.2 : V)‖ < ε := hq.trans_le (min_le_left ε δ₀)
    have hfp := hproj_ε p.proj (p.2 : V) p.2.2 hpε
    have hfq := hproj_ε q.proj (q.2 : V) q.2.2 hqε
    have heq' : f p.proj + (p.2 : V) = f q.proj + (q.2 : V) := heq
    have hproj_eq : p.proj = q.proj := hinj (by rw [← hfp, ← hfq, heq'])
    have hv_eq : (p.2 : V) = (q.2 : V) := by
      have : f p.proj + (p.2 : V) = f p.proj + (q.2 : V) := by simpa [A, hproj_eq] using heq
      exact add_left_cancel this
    exact hι.injective (Prod.ext hproj_eq hv_eq)
  have : Nonempty N_tot := ⟨Bundle.zeroSection F _ (Classical.arbitrary M)⟩
  let Φ := hloc_Sr.partialDiffeomorphOfInjOn hSr_open hinj_Sr
  have hΦ_target : Φ.target = tubularNeighborhood (Set.range f) r := by
    rw [IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target]
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [mem_tubularNeighborhood_iff]
      refine (Metric.infDist_le_dist_of_mem (mem_range_self p.proj)).trans_lt ?_
      have hp' : ‖(p.2 : V)‖ < r := hp
      simpa [A, dist_eq_norm] using hp'
    · intro hy
      have hy_ε : y ∈ tubularNeighborhood (Set.range f) ε :=
        mem_tubularNeighborhood_iff.mpr
          ((mem_tubularNeighborhood_iff.mp hy).trans_le (min_le_left ε δ₀))
      have hproj_mem := Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet (hunp_ε hy_ε)
      obtain ⟨x, hx⟩ := (Metric.mem_metricProjSet_iff.mp hproj_mem).1
      have hmd : MDifferentiable I 𝓘(ℝ, V) f := (hf.of_le h2_le).mdifferentiable (by norm_num)
      have hv_norm : y - f x ∈ TauCeti.normalSubspace I f x :=
        Metric.sub_mem_normalSubspace_of_mem_metricProjSet (hx ▸ hproj_mem) (hmd x)
      have hv_lt : ‖y - f x‖ < r := by
        rw [← dist_eq_norm, (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp (hx ▸ hproj_mem)).2]
        exact mem_tubularNeighborhood_iff.mp hy
      exact ⟨⟨x, ⟨y - f x, hv_norm⟩⟩, hv_lt, add_sub_cancel _ _⟩
  let π : V → M := fun y ↦ (Φ.toPartialEquiv.symm y).proj
  have hπ_C : ContMDiffOn 𝓘(ℝ, V) I n π (tubularNeighborhood (Set.range f) r) := by
    have hΦ_symm : ContMDiffOn 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) n Φ.toPartialEquiv.symm
        (tubularNeighborhood (Set.range f) r) := by
      simpa [← hΦ_target] using Φ.symm.contMDiffOn
    exact ((TauCeti.contMDiffOn_normalBundle_iff hf himm hdim).mp hΦ_symm).1
  have hπ_norm : ∀ x : M, ∀ v ∈ TauCeti.normalSubspace I f x, ‖v‖ < r →
      π (f x + v) = x ∧ Metric.nearestPointProj (Set.range f) (f x + v) = f x := by
    intro x v hv hvr
    let p : N_tot := ⟨x, ⟨v, hv⟩⟩
    have hpS : p ∈ Φ.source := by
      rw [IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source]
      exact hvr
    have hleft : Φ.toPartialEquiv.symm (f x + v) = p := by
      have hΦp : Φ.toPartialEquiv p = f x + v := by
        simp [Φ, A, p]
      rw [← hΦp]
      exact Φ.toPartialEquiv.left_inv hpS
    refine ⟨by simp [π, hleft, p], hproj_ε x v hv (hvr.trans_le (min_le_left ε δ₀))⟩
  have hπ_fib : ∀ y ∈ tubularNeighborhood (Set.range f) r,
      f (π y) = Metric.nearestPointProj (Set.range f) y := by
    intro y hy
    rw [← hΦ_target] at hy
    have hmem_src : Φ.toPartialEquiv.symm y ∈ Φ.source := Φ.toPartialEquiv.map_target hy
    rw [IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source] at hmem_src
    have hright : A (Φ.toPartialEquiv.symm y) = y := by
      simpa [Φ] using Φ.toPartialEquiv.right_inv hy
    have hproj_eq := hproj_ε (π y) ((Φ.toPartialEquiv.symm y).2 : V)
      (Φ.toPartialEquiv.symm y).2.2 (hmem_src.trans_le (min_le_left ε δ₀))
    change f (π y) + ((Φ.toPartialEquiv.symm y).2 : V) = y at hright
    rw [hright] at hproj_eq
    exact hproj_eq.symm
  have hP_C : ContDiffOn ℝ n (Metric.nearestPointProj (Set.range f))
      (tubularNeighborhood (Set.range f) r) := by
    have hcomp : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) n (f ∘ π) (tubularNeighborhood (Set.range f) r) :=
      ((hf.of_le le_self_add).comp_contMDiffOn hπ_C)
    exact contMDiffOn_iff_contDiffOn.mp (hcomp.congr fun y hy ↦ (hπ_fib y hy).symm)
  refine ⟨r, hr_pos, π, ?_, hπ_C, hP_C, hπ_fib, fun x ↦ ?_, hπ_norm⟩
  · intro y hy
    exact hunp_ε
      (mem_tubularNeighborhood_iff.mpr
        ((mem_tubularNeighborhood_iff.mp hy).trans_le (min_le_left ε δ₀)))
  · have h := (hπ_norm x 0 (TauCeti.normalSubspace I f x).zero_mem (by simpa using hr_pos)).1
    simpa using h

/-- Projection-only corollary of `EuclideanGeometry.exists_tubular_nearestPointProj_contMDiffOn`:
for `1 ≤ n` and a compact $C^{n+1}$ embedded submanifold `f : M → V`, there exists `r > 0` such
that `Metric.nearestPointProj (Set.range f)` is `C^n` on `tubularNeighborhood (Set.range f) r`
and agrees with `f x` along every normal ray `f x + v` (`‖v‖ < r`). -/
theorem exists_tubular_nearestPointProj_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [CompactSpace M] [Nonempty M] [I.Boundaryless]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {n : WithTop ℕ∞} [IsManifold I (n + 1) M] {f : M → V}
    (hn : 1 ≤ n) (hf : ContMDiff I 𝓘(ℝ, V) (n + 1) f)
    (himm : ∀ x, Injective (mfderiv I 𝓘(ℝ, V) f x)) (hinj : Injective f) :
    ∃ r > 0,
      tubularNeighborhood (Set.range f) r ⊆ Metric.unpSet (Set.range f) ∧
      ContDiffOn ℝ n (Metric.nearestPointProj (Set.range f))
        (tubularNeighborhood (Set.range f) r) ∧
      (∀ x : M, ∀ v ∈ TauCeti.normalSubspace I f x, ‖v‖ < r →
        Metric.nearestPointProj (Set.range f) (f x + v) = f x) := by
  obtain ⟨r, hr, _, hunp, _, hP_C, _, _, hnorm⟩ :=
    exists_tubular_nearestPointProj_contMDiffOn hn hf himm hinj
  exact ⟨r, hr, hunp, hP_C, fun x v hv hvr ↦ (hnorm x v hv hvr).2⟩

end TubularSmoothness

end EuclideanGeometry

/-! ### Lewis--Malick differential formula for the nearest-point projection -/

namespace Metric

section LewisMalick

/-- **Lewis--Malick differential formula.** If `Metric.nearestPointProj (Set.range f)` is Fréchet
differentiable at `f x` and constant along `f x + v` for small normal vectors
`v ∈ TauCeti.normalSubspace I f x`, and `f` is differentiable at `x`, then the differential of
`Metric.nearestPointProj (Set.range f)` at `f x` equals orthogonal projection onto the tangent
space `(mvfderiv I f x).range`. -/
theorem fderiv_nearestPointProj_eq_starProjection
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : M → V} {x : M} {r : ℝ}
    [(mvfderiv I f x).range.HasOrthogonalProjection]
    (hr : 0 < r)
    (hP : DifferentiableAt ℝ (nearestPointProj (Set.range f)) (f x))
    (hnorm : ∀ v ∈ TauCeti.normalSubspace I f x, ‖v‖ < r →
      nearestPointProj (Set.range f) (f x + v) = f x)
    (hf : MDifferentiableAt I 𝓘(ℝ, V) f x) :
    fderiv ℝ (nearestPointProj (Set.range f)) (f x) =
      (mvfderiv I f x).range.starProjection := by
  let P := nearestPointProj (Set.range f)
  let L : V →L[ℝ] V := fderiv ℝ P (f x)
  let T : Submodule ℝ V := (mvfderiv I f x).range
  have hT_fix : ∀ u : E, L ((mfderiv I 𝓘(ℝ, V) f x : E →L[ℝ] V) u) =
      (mfderiv I 𝓘(ℝ, V) f x : E →L[ℝ] V) u := by
    set e := extChartAt I x
    set u₀ : E := e x
    set g : E → V := f ∘ e.symm
    set D : E →L[ℝ] V :=
      (tangentSpaceCastModel 𝓘(ℝ, V) (f x)).toContinuousLinearMap ∘L
        mfderiv I 𝓘(ℝ, V) f x ∘L (tangentSpaceCastModel I x).symm.toContinuousLinearMap
    have hg : HasFDerivWithinAt g D (range I) u₀ := by
      have h := hf.hasMFDerivAt.2
      simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id,
        PartialEquiv.refl_coe, id_comp] using h
    have hgu₀ : g u₀ = f x := by
      simp only [g, u₀, Function.comp_apply, e.left_inv (mem_extChartAt_source x)]
    have hP_at : HasFDerivAt P L (g u₀) := by
      rw [hgu₀]
      exact hP.hasFDerivAt
    have hcomp_deriv : HasFDerivWithinAt (P ∘ g) (L.comp D) (range I) u₀ :=
      hP_at.comp_hasFDerivWithinAt u₀ hg
    have hev : P ∘ g =ᶠ[𝓝[range I] u₀] g :=
      Filter.Eventually.of_forall fun u ↦ nearestPointProj_of_mem ⟨e.symm u, rfl⟩
    have hPg : HasFDerivWithinAt (P ∘ g) D (range I) u₀ :=
      hg.congr_of_eventuallyEq hev (nearestPointProj_of_mem ⟨x, by rw [hgu₀]⟩)
    have huniq : UniqueDiffWithinAt ℝ (range I) u₀ := I.uniqueDiffOn u₀ (mem_range_self _)
    have heq_clm := huniq.eq hcomp_deriv hPg
    intro u
    have hDu : D u = (mfderiv I 𝓘(ℝ, V) f x : E →L[ℝ] V) u := rfl
    rw [← hDu]
    exact DFunLike.congr_fun heq_clm u
  have hN_zero : ∀ v ∈ TauCeti.normalSubspace I f x, L v = 0 := by
    intro v hv
    have haff : HasDerivAt (fun t : ℝ ↦ f x + t • v) v 0 := by
      have h := (hasDerivAt_const (0 : ℝ) (f x)).add ((hasDerivAt_id (0 : ℝ)).smul_const v)
      rwa [zero_add, one_smul] at h
    have hP_at : HasFDerivAt P L (f x + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hP.hasFDerivAt
    have hray : HasDerivAt (fun t : ℝ ↦ P (f x + t • v)) (L v) 0 :=
      hP_at.comp_hasDerivAt 0 haff
    have hev : (fun t : ℝ ↦ P (f x + t • v)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ f x := by
      have hcont : Continuous (fun t : ℝ ↦ ‖t • v‖) := by fun_prop
      filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds (by simpa using hr)] with t ht
      exact hnorm (t • v) ((TauCeti.normalSubspace I f x).smul_mem t hv) ht
    have hzero : HasDerivAt (fun t : ℝ ↦ P (f x + t • v)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (f x)).congr_of_eventuallyEq hev
    exact hray.unique hzero
  have hN_sub : ∀ v ∈ Tᗮ, v ∈ TauCeti.normalSubspace I f x := by
    intro v hv
    rw [TauCeti.mem_normalSubspace_iff]
    intro u
    have hu : (mfderiv I 𝓘(ℝ, V) f x : E →L[ℝ] V) u ∈ T := by
      refine ⟨(tangentSpaceCastModel I x).symm u, ?_⟩
      change mvfderiv I f x ((tangentSpaceCastModel I x).symm u) = _
      rw [mvfderiv_apply_eq_mfderiv_apply]
      rfl
    exact Submodule.inner_left_of_mem_orthogonal hu hv
  ext w
  have hw_decomp := T.starProjection_add_starProjection_orthogonal w
  calc L w
      = L (T.starProjection w + Tᗮ.starProjection w) := by rw [hw_decomp]
    _ = L (T.starProjection w) + L (Tᗮ.starProjection w) := L.map_add _ _
    _ = T.starProjection w + 0 := by
        congr 1
        · obtain ⟨u, hu⟩ := T.starProjection_apply_mem w
          rw [← hu]
          change L (mvfderiv I f x u) = mvfderiv I f x u
          rw [mvfderiv_apply_eq_mfderiv_apply]
          exact hT_fix (tangentSpaceCastModel I x u)
        · exact hN_zero _ (hN_sub _ (Tᗮ.starProjection_apply_mem w))
    _ = T.starProjection w := add_zero _

/-- On a compact $C^{n+1}$ ($1 \le n$) embedded submanifold `f : M → V`,
`Metric.nearestPointProj (Set.range f)` is Fréchet differentiable at every point `f x` of the
submanifold. -/
theorem differentiableAt_nearestPointProj_tubular
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [CompactSpace M] [Nonempty M] [I.Boundaryless]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {n : WithTop ℕ∞} [IsManifold I (n + 1) M] {f : M → V}
    (hn : 1 ≤ n) (hf : ContMDiff I 𝓘(ℝ, V) (n + 1) f)
    (himm : ∀ x, Injective (mfderiv I 𝓘(ℝ, V) f x)) (hinj : Injective f) (x : M) :
    DifferentiableAt ℝ (nearestPointProj (Set.range f)) (f x) := by
  obtain ⟨r, hr, _, hP_C, _⟩ :=
    EuclideanGeometry.exists_tubular_nearestPointProj_contDiffOn hn hf himm hinj
  have hmem : f x ∈ EuclideanGeometry.tubularNeighborhood (Set.range f) r := by
    rw [EuclideanGeometry.mem_tubularNeighborhood_iff, infDist_zero_of_mem (mem_range_self x)]
    exact hr
  have hn0 : n ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hn)
  exact ((hP_C.differentiableOn hn0).differentiableAt
    ((EuclideanGeometry.isOpen_tubularNeighborhood (Set.range f) r).mem_nhds hmem))

/-- On a compact $C^{n+1}$ ($1 \le n$) embedded submanifold `f : M → V`, the Fréchet derivative of
`Metric.nearestPointProj (Set.range f)` at `f x` equals orthogonal projection onto the tangent
space `(mvfderiv I f x).range`. -/
theorem fderiv_nearestPointProj_tubular
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [CompactSpace M] [Nonempty M] [I.Boundaryless]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {n : WithTop ℕ∞} [IsManifold I (n + 1) M] {f : M → V}
    (hn : 1 ≤ n) (hf : ContMDiff I 𝓘(ℝ, V) (n + 1) f)
    (himm : ∀ x, Injective (mfderiv I 𝓘(ℝ, V) f x)) (hinj : Injective f) (x : M) :
    fderiv ℝ (nearestPointProj (Set.range f)) (f x) =
      (mvfderiv I f x).range.starProjection := by
  obtain ⟨r, hr, _, hP_C, hnorm⟩ :=
    EuclideanGeometry.exists_tubular_nearestPointProj_contDiffOn hn hf himm hinj
  have hmem : f x ∈ EuclideanGeometry.tubularNeighborhood (Set.range f) r := by
    rw [EuclideanGeometry.mem_tubularNeighborhood_iff, infDist_zero_of_mem (mem_range_self x)]
    exact hr
  have hn0 : n ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hn)
  have hP_diff : DifferentiableAt ℝ (nearestPointProj (Set.range f)) (f x) :=
    (hP_C.differentiableOn hn0).differentiableAt
      ((EuclideanGeometry.isOpen_tubularNeighborhood (Set.range f) r).mem_nhds hmem)
  have hf_diff : MDifferentiableAt I 𝓘(ℝ, V) f x :=
    (hf x).mdifferentiableAt (zero_lt_one.trans_le (le_add_self : (1 : WithTop ℕ∞) ≤ n + 1)).ne'
  exact fderiv_nearestPointProj_eq_starProjection hr hP_diff (hnorm x) hf_diff

end LewisMalick

end Metric

/-! ### Uniform retraction $L$-smoothness on compact $C^3$ submanifolds -/

namespace EuclideanGeometry

section RetractionLSmoothness

/-- For a compact $C^3$ embedded submanifold `f : M → V` of a finite-dimensional real inner
product space, there exist a tubular radius `r > 0` and a Lipschitz constant `L > 0` such that
`tubularNeighborhood (Set.range f) r ⊆ Metric.unpSet (Set.range f)`,
`Metric.nearestPointProj (Set.range f)` is $C^2$ on `tubularNeighborhood (Set.range f) r`, and
`‖fderiv ℝ (Metric.nearestPointProj (Set.range f)) (f x + u) -
  fderiv ℝ (Metric.nearestPointProj (Set.range f)) (f x)‖ ≤ L * ‖u‖`
for all `x : M` and `‖u‖ < r`. -/
theorem exists_tubular_fderiv_nearestPointProj_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [CompactSpace M] [Nonempty M] [I.Boundaryless] [IsManifold I 3 M]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) 3 f)
    (himm : ∀ x, Injective (mfderiv I 𝓘(ℝ, V) f x)) (hinj : Injective f) :
    ∃ r > 0, ∃ L > 0,
      tubularNeighborhood (Set.range f) r ⊆ Metric.unpSet (Set.range f) ∧
      ContDiffOn ℝ 2 (Metric.nearestPointProj (Set.range f))
        (tubularNeighborhood (Set.range f) r) ∧
      ∀ x : M, ∀ u : V, ‖u‖ < r →
        ‖fderiv ℝ (Metric.nearestPointProj (Set.range f)) (f x + u) -
          fderiv ℝ (Metric.nearestPointProj (Set.range f)) (f x)‖ ≤ L * ‖u‖ := by
  have h21 : (2 : WithTop ℕ∞) + 1 = 3 := by norm_num
  have : IsManifold I ((2 : WithTop ℕ∞) + 1) M := by rw [h21]; infer_instance
  have hf3 : ContMDiff I 𝓘(ℝ, V) ((2 : WithTop ℕ∞) + 1) f := by rw [h21]; exact hf
  obtain ⟨r₀, hr₀, hunp₀, hP₀, _⟩ :=
    exists_tubular_nearestPointProj_contDiffOn (n := (2 : WithTop ℕ∞)) (by norm_num) hf3 himm hinj
  let P := Metric.nearestPointProj (Set.range f)
  let U₀ := tubularNeighborhood (Set.range f) r₀
  have hU₀_open : IsOpen U₀ := isOpen_tubularNeighborhood (Set.range f) r₀
  have hP1 : ContDiffOn ℝ 1 (fderiv ℝ P) U₀ := hP₀.fderiv_of_isOpen hU₀_open (by norm_num)
  have hP2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ P)) U₀ :=
    hP1.continuousOn_fderiv_of_isOpen hU₀_open le_rfl
  let r : ℝ := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  let K : Set V := (fun p : M × V ↦ f p.1 + p.2) '' (univ ×ˢ Metric.closedBall (0 : V) r)
  have hK_compact : IsCompact K := by
    have hcont : Continuous fun p : M × V ↦ f p.1 + p.2 :=
      (hf.continuous.comp continuous_fst).add continuous_snd
    exact (isCompact_univ.prod (isCompact_closedBall (0 : V) r)).image hcont
  have hK_sub : K ⊆ U₀ := by
    rintro _ ⟨⟨x, u⟩, ⟨_, hu⟩, rfl⟩
    rw [mem_tubularNeighborhood_iff]
    refine (Metric.infDist_le_dist_of_mem (mem_range_self x)).trans_lt ?_
    rw [dist_eq_norm, add_sub_cancel_left]
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    exact hu.trans_lt (half_lt_self hr₀)
  obtain ⟨M₀, hM₀⟩ := hK_compact.exists_bound_of_continuousOn
    (continuous_norm.comp_continuousOn (hP2_cont.mono hK_sub))
  let L : ℝ := max M₀ 1
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hbound : ∀ z ∈ K, ‖fderiv ℝ (fderiv ℝ P) z‖ ≤ L := fun z hz ↦ by
    have h1 := hM₀ z hz
    simp only [Function.comp_apply, Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left M₀ 1)
  refine ⟨r, hr, L, hL, ?_, hP₀.mono ?_, fun x u hu ↦ ?_⟩
  · intro y hy
    exact hunp₀
      (mem_tubularNeighborhood_iff.mpr
        ((mem_tubularNeighborhood_iff.mp hy).trans (half_lt_self hr₀)))
  · intro y hy
    exact mem_tubularNeighborhood_iff.mpr
      ((mem_tubularNeighborhood_iff.mp hy).trans (half_lt_self hr₀))
  · have hball_sub : Metric.ball (f x) r ⊆ K := fun z hz ↦ by
      refine ⟨(x, z - f x), ⟨mem_univ x, ?_⟩, add_sub_cancel _ _⟩
      rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
      exact (Metric.mem_ball.mp hz).le
    have hdiff_ball : ∀ z ∈ Metric.ball (f x) r, DifferentiableAt ℝ (fderiv ℝ P) z := fun z hz ↦
      (hP1.differentiableOn one_ne_zero).differentiableAt
        (hU₀_open.mem_nhds (hK_sub (hball_sub hz)))
    have hle_ball : ∀ z ∈ Metric.ball (f x) r, ‖fderiv ℝ (fderiv ℝ P) z‖ ≤ L := fun z hz ↦
      hbound z (hball_sub hz)
    have hmvt := (convex_ball (f x) r).norm_image_sub_le_of_norm_fderiv_le hdiff_ball hle_ball
      (Metric.mem_ball_self hr)
      (Metric.mem_ball.mpr (by rw [dist_eq_norm, add_sub_cancel_left]; exact hu))
    simpa [add_sub_cancel_left] using hmvt

/-- Corollary combining uniform retraction $L$-smoothness with the Lewis--Malick tangent
projection formula: `‖fderiv ℝ (Metric.nearestPointProj (Set.range f)) (f x + u) -
  (mvfderiv I f x).range.starProjection‖ ≤ L * ‖u‖` for all `x : M` and `‖u‖ < r`. -/
theorem exists_tubular_fderiv_nearestPointProj_sub_starProjection_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [CompactSpace M] [Nonempty M] [I.Boundaryless] [IsManifold I 3 M]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) 3 f)
    (himm : ∀ x, Injective (mfderiv I 𝓘(ℝ, V) f x)) (hinj : Injective f) :
    ∃ r > 0, ∃ L > 0,
      tubularNeighborhood (Set.range f) r ⊆ Metric.unpSet (Set.range f) ∧
      ContDiffOn ℝ 2 (Metric.nearestPointProj (Set.range f))
        (tubularNeighborhood (Set.range f) r) ∧
      ∀ x : M, ∀ u : V, ‖u‖ < r →
        ‖fderiv ℝ (Metric.nearestPointProj (Set.range f)) (f x + u) -
          (mvfderiv I f x).range.starProjection‖ ≤ L * ‖u‖ := by
  have h21 : (2 : WithTop ℕ∞) + 1 = 3 := by norm_num
  have : IsManifold I ((2 : WithTop ℕ∞) + 1) M := by rw [h21]; infer_instance
  have hf3 : ContMDiff I 𝓘(ℝ, V) ((2 : WithTop ℕ∞) + 1) f := by rw [h21]; exact hf
  obtain ⟨r, hr, L, hL, hunp, hP_C, hlip⟩ :=
    exists_tubular_fderiv_nearestPointProj_lipschitz hf himm hinj
  refine ⟨r, hr, L, hL, hunp, hP_C, fun x u hu ↦ ?_⟩
  rw [← Metric.fderiv_nearestPointProj_tubular
    (n := (2 : WithTop ℕ∞)) (by norm_num) hf3 himm hinj x]
  exact hlip x u hu

end RetractionLSmoothness

end EuclideanGeometry

/-! ### Unit-sphere examples -/

namespace Metric

section UnitSphere

/-- At every nonzero vector `x` in a real inner product space, the metric projection set onto the
unit sphere `Metric.sphere (0 : E) 1` is the singleton `{‖x‖⁻¹ • x}`. -/
theorem metricProjSet_sphere_unit
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x : E} (hx : x ≠ 0) :
    metricProjSet (sphere (0 : E) 1) x = {‖x‖⁻¹ • x} := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let p : E := ‖x‖⁻¹ • x
  have hp_norm : ‖p‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le), inv_mul_cancel₀ hxn.ne']
  have hp_mem : p ∈ sphere (0 : E) 1 := by simpa [mem_sphere_zero_iff_norm] using hp_norm
  have hdiff : ∀ q ∈ sphere (0 : E) 1, ‖x‖ * ‖q - p‖ ^ 2 = ‖x - q‖ ^ 2 - ‖x - p‖ ^ 2 := by
    intro q hq
    have hq_norm : ‖q‖ = 1 := mem_sphere_zero_iff_norm.mp hq
    have hqp : ‖q - p‖ ^ 2 = 2 - 2 * ‖x‖⁻¹ * ⟪x, q⟫ := by
      rw [norm_sub_sq_real, hq_norm, hp_norm]
      have hinner : ⟪q, p⟫ = ‖x‖⁻¹ * ⟪x, q⟫ := by
        rw [real_inner_comm, real_inner_smul_left]
      rw [hinner]
      ring
    have hxp : ‖x - p‖ ^ 2 = ‖x‖ ^ 2 - 2 * ‖x‖ + 1 := by
      rw [norm_sub_sq_real, hp_norm]
      have hinner : ⟪x, p⟫ = ‖x‖ := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hxn.ne', one_mul]
      rw [hinner]
      ring
    have hxq : ‖x - q‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, q⟫ + 1 := by
      rw [norm_sub_sq_real, hq_norm]
      ring
    rw [hqp, hxp, hxq]
    have hmul : ‖x‖ * (2 - 2 * ‖x‖⁻¹ * ⟪x, q⟫) = 2 * ‖x‖ - 2 * ⟪x, q⟫ := by
      calc ‖x‖ * (2 - 2 * ‖x‖⁻¹ * ⟪x, q⟫)
          = 2 * ‖x‖ - 2 * (‖x‖ * ‖x‖⁻¹) * ⟪x, q⟫ := by ring
        _ = 2 * ‖x‖ - 2 * ⟪x, q⟫ := by rw [mul_inv_cancel₀ hxn.ne', mul_one]
    linarith
  have hp_proj : p ∈ metricProjSet (sphere (0 : E) 1) x := by
    rw [mem_metricProjSet_iff_norm]
    refine ⟨hp_mem, fun q hq ↦ ?_⟩
    have hsq_le : ‖x - p‖ ^ 2 ≤ ‖x - q‖ ^ 2 := by
      linarith [hdiff q hq, mul_nonneg hxn.le (sq_nonneg ‖q - p‖)]
    nlinarith [norm_nonneg (x - p), norm_nonneg (x - q)]
  ext q
  simp only [mem_singleton_iff]
  refine ⟨fun hq ↦ ?_, fun hq ↦ hq ▸ hp_proj⟩
  have hle := (mem_metricProjSet_iff_norm.mp hq).2 p hp_mem
  have hsq_le : ‖x - q‖ ^ 2 ≤ ‖x - p‖ ^ 2 := by gcongr
  have hzero : ‖q - p‖ ^ 2 ≤ 0 := by nlinarith [hdiff q (mem_metricProjSet_iff.mp hq).1]
  have hnorm0 : ‖q - p‖ = 0 := by nlinarith [norm_nonneg (q - p), sq_nonneg ‖q - p‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Every nonzero point `x` lies in `Metric.unpSet (Metric.sphere (0 : E) 1)`. -/
theorem mem_unpSet_sphere_unit
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x : E} (hx : x ≠ 0) :
    x ∈ unpSet (sphere (0 : E) 1) := by
  rw [mem_unpSet_iff, hasUniqueNearestPoint_iff, metricProjSet_sphere_unit hx]
  exact ⟨‖x‖⁻¹ • x, rfl, fun _ h ↦ h⟩

/-- For every nonzero point `x` in a real inner product space,
`Metric.nearestPointProj (Metric.sphere (0 : E) 1) x = ‖x‖⁻¹ • x`. -/
theorem nearestPointProj_sphere_unit
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x : E} (hx : x ≠ 0) :
    nearestPointProj (sphere (0 : E) 1) x = ‖x‖⁻¹ • x := by
  have hp : ‖x‖⁻¹ • x ∈ metricProjSet (sphere (0 : E) 1) x := by
    rw [metricProjSet_sphere_unit hx]
    exact mem_singleton _
  exact (eq_nearestPointProj_of_mem_unpSet (mem_unpSet_sphere_unit hx) hp).symm

/-- On any nontrivial real inner product space, the center `0` does not belong to
`Metric.unpSet (Metric.sphere (0 : E) 1)`. -/
theorem zero_notMem_unpSet_sphere_unit
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] :
    (0 : E) ∉ unpSet (sphere (0 : E) 1) := by
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let u : E := ‖w‖⁻¹ • w
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn.le), inv_mul_cancel₀ hwn.ne']
  have hu_mem : u ∈ metricProjSet (sphere (0 : E) 1) 0 := by
    refine mem_metricProjSet_iff.mpr ⟨by simpa [mem_sphere_zero_iff_norm] using hu, fun q hq ↦ ?_⟩
    rw [dist_zero_left, dist_zero_left, hu, mem_sphere_zero_iff_norm.mp hq]
  have hneg_mem : -u ∈ metricProjSet (sphere (0 : E) 1) 0 := by
    refine mem_metricProjSet_iff.mpr ⟨by simpa [mem_sphere_zero_iff_norm] using hu, fun q hq ↦ ?_⟩
    rw [dist_zero_left, dist_zero_left, norm_neg, hu, mem_sphere_zero_iff_norm.mp hq]
  have hne : u ≠ -u := fun h ↦ by
    have h2 : (2 : ℝ) • u = 0 := by
      have : u + u = 0 := by nth_rw 2 [h]; exact add_neg_cancel u
      rwa [← two_smul ℝ] at this
    have h0 : u = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [h0, norm_zero] at hu
    norm_num at hu
  intro hunp
  exact hne ((hasUniqueNearestPoint_iff.mp (mem_unpSet_iff.mp hunp)).unique hu_mem hneg_mem)

/-- At every point `x` of the unit sphere `Metric.sphere (0 : E) 1` in a finite-dimensional real
inner product space of dimension `n + 1`, the Fréchet derivative of
`Metric.nearestPointProj (Metric.sphere (0 : E) 1)` satisfies the Lewis--Malick formula. -/
theorem fderiv_nearestPointProj_sphere_unit
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (x : sphere (0 : E) 1) :
    fderiv ℝ (nearestPointProj (sphere (0 : E) 1)) (x : E) =
      (mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) x).range.starProjection := by
  have hrange : Set.range ((↑) : sphere (0 : E) 1 → E) = sphere (0 : E) 1 := Subtype.range_coe
  have hinj : Injective ((↑) : sphere (0 : E) 1 → E) := Subtype.coe_injective
  have himm : ∀ u : sphere (0 : E) 1,
      Injective (mfderiv (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) u) := fun u ↦ by
    have hmv := injective_mvfderiv_subtypeVal_sphere (E := E) (n := n) u
    intro v₁ v₂ hv
    apply hmv
    rwa [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply]
  have hf : ContMDiff (𝓡 n) 𝓘(ℝ, E) ((1 : WithTop ℕ∞) + 1)
      ((↑) : sphere (0 : E) 1 → E) := contMDiff_coe_sphere
  have : Nonempty (sphere (0 : E) 1) := ⟨x⟩
  have hres := fderiv_nearestPointProj_tubular (n := (1 : WithTop ℕ∞)) le_rfl hf himm hinj x
  rw [hrange] at hres
  exact hres

/-- At every point `x` of the unit sphere `Metric.sphere (0 : E) 1` (`dim E = n + 1`),
`fderiv ℝ (Metric.nearestPointProj (Metric.sphere (0 : E) 1)) (x : E)` equals orthogonal
projection onto the tangent hyperplane `(ℝ ∙ (x : E))ᗮ`. -/
theorem fderiv_nearestPointProj_sphere_unit_eq_orthogonal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (x : sphere (0 : E) 1) :
    fderiv ℝ (nearestPointProj (sphere (0 : E) 1)) (x : E) = (ℝ ∙ (x : E))ᗮ.starProjection := by
  rw [fderiv_nearestPointProj_sphere_unit (n := n) x]
  simp only [range_mvfderiv_subtypeVal]

/-- On the unit 2-sphere in `ℝ³`, the center `0` does not belong to
`Metric.unpSet (Metric.sphere (0 : ℝ³) 1)`. -/
theorem zero_notMem_unpSet_sphere_fin_three :
    (0 : EuclideanSpace ℝ (Fin 3)) ∉ unpSet (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  zero_notMem_unpSet_sphere_unit

/-- Lewis--Malick formula on the unit 2-sphere in `ℝ³`: at every point `x ∈ S²`,
`fderiv ℝ (Metric.nearestPointProj (Metric.sphere (0 : ℝ³) 1)) x = (ℝ ∙ x)ᗮ.starProjection`. -/
theorem fderiv_nearestPointProj_sphere_fin_three
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    fderiv ℝ (nearestPointProj (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (x : _) =
      (ℝ ∙ (x : EuclideanSpace ℝ (Fin 3)))ᗮ.starProjection := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  exact fderiv_nearestPointProj_sphere_unit_eq_orthogonal (n := 2) x

end UnitSphere

end Metric
