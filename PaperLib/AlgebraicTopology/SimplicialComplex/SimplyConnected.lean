module

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.AlgebraicTopology.SimplicialComplex.SphericalNeighborhood.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Neighborhood

import Mathlib.SetTheory.Cardinal.Order
import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Restriction
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Skeleton
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Retraction
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.BoundarySphere
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.Geometry.Sphere.Circle
import TauCeti.Topology.CWComplex.Classical.Skeleton.Compression
import TauCeti.Topology.Homotopy.Path

/-!
# Simplicial Simple Connectivity: Two-Skeleta, Edge-Walk Paths, and Simplicial van Kampen

This module develops combinatorial criteria and decomposition theorems for path connectivity and
simple connectivity of geometric realizations `K.Realization` of abstract simplicial complexes `K`
over arbitrary vertex types `ι` under standard Lean axioms, without finiteness, decidable equality,
or linear-order hypotheses on `ι`.

## Main declarations

- **Skeleton invariance**:
  `AbstractSimplicialComplex.pathConnectedSpace_realization_skeleton_iff`,
  `AbstractSimplicialComplex.simplyConnectedSpace_realization_skeleton_iff`,
  `AbstractSimplicialComplex.simplyConnectedSpace_realization_skeleton_two_iff`.
- **Combinatorial edge-paths, walk-paths, and face homotopies**:
  `AbstractSimplicialComplex.edgePath`, `AbstractSimplicialComplex.edgePath_def`,
  `AbstractSimplicialComplex.walkPath`,
  `AbstractSimplicialComplex.edgePath_symm_eq`,
  `AbstractSimplicialComplex.edgePath_trans_symm_homotopic`,
  `AbstractSimplicialComplex.walkPath_append_homotopic`,
  `AbstractSimplicialComplex.walkPath_reverse_homotopic`,
  `AbstractSimplicialComplex.edgePath_trans_homotopic_of_exists_mem`,
  `AbstractSimplicialComplex.edgePath_trans_homotopic_of_mem`,
  `AbstractSimplicialComplex.edgePath_square_homotopic_of_diagonal_mem`.
- **Open-star simple connectivity, walk approximation, and edge-loop criterion**:
  `AbstractSimplicialComplex.isSimplyConnected_openStarRealization`,
  `AbstractSimplicialComplex.exists_walkPath_homotopic`,
  `AbstractSimplicialComplex.pathConnectedSpace_realization_iff_connected`,
  `AbstractSimplicialComplex.simplyConnectedSpace_realization_of_forall_walk_homotopic`,
  `AbstractSimplicialComplex.simplyConnectedSpace_realization_iff_forall_walk_homotopic`.
- **Simplicial Seifert–van Kampen and concrete separation witnesses**:
  `AbstractSimplicialComplex.openSimplicialNeighborhoodHomotopyEquiv`,
  `AbstractSimplicialComplex.openSimplicialNeighborhoodHomotopyEquiv_def`,
  `AbstractSimplicialComplex.openSimplicialNeighborhood_inf`,
  `AbstractSimplicialComplex.openSimplicialNeighborhood_sup`,
  `AbstractSimplicialComplex.simplyConnectedSpace_realization_of_sup`,
  `AbstractSimplicialComplex.simplyConnectedSpace_realization_of_sup_realization`,
  `AbstractSimplicialComplex.simplyConnectedSpace_realization_of_restrict_cover`,
  `AbstractSimplicialComplex.simplyConnectedSpace_realization_top`,
  `AbstractSimplicialComplex.simplyConnectedSpace_realization_top_fin_three`,
  `AbstractSimplicialComplex.not_simplyConnectedSpace_realization_simplexBoundaryUniv_fin_three`.
-/

public section

universe u

open Set Topology
open scoped ContinuousMap

namespace AbstractSimplicialComplex

/-! ### 1. Homotopy Equivalence Invariance and Skeleton Simple Connectivity -/

section SkeletonInvariance
variable {ι : Type u}

private lemma pathConnectedSpace_of_homotopyEquiv {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y)
    (hX : PathConnectedSpace X) : PathConnectedSpace Y := by
  let _ := hX
  refine ⟨Nonempty.map e.toFun hX.nonempty, fun b₁ b₂ ↦ ?_⟩
  obtain ⟨H⟩ := e.right_inv
  have h₁ : Joined (e.toFun (e.invFun b₁)) b₁ := ⟨H.evalAt b₁⟩
  have h₂ : Joined (e.toFun (e.invFun b₂)) b₂ := ⟨H.evalAt b₂⟩
  have hmid : Joined (e.toFun (e.invFun b₁)) (e.toFun (e.invFun b₂)) :=
    (PathConnectedSpace.joined (e.invFun b₁) (e.invFun b₂)).map e.toFun.continuous
  exact h₁.symm.trans (hmid.trans h₂)

private lemma pathConnectedSpace_iff_of_homotopyEquiv {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y) :
    PathConnectedSpace X ↔ PathConnectedSpace Y :=
  ⟨pathConnectedSpace_of_homotopyEquiv e, pathConnectedSpace_of_homotopyEquiv e.symm⟩

private noncomputable def skeletonRealizationHomeomorph (K : AbstractSimplicialComplex ι)
    (n : ℕ) : (K.skeleton n).Realization ≃ₜ {x : K.Realization | x.1.support.card ≤ n + 1} :=
  ((isClosedEmbedding_realizationMap (K.skeleton_le n)).isEmbedding.toHomeomorph).trans
    (Homeomorph.setCongr (K.range_realizationMap_skeleton n))

/-- For `1 ≤ n`, the geometric realization of the `n`-skeleton `K.skeleton n` is path-connected if
and only if `K.Realization` is path-connected. -/
theorem pathConnectedSpace_realization_skeleton_iff (K : AbstractSimplicialComplex ι)
    {n : ℕ} (hn : 1 ≤ n) :
    PathConnectedSpace (K.skeleton n).Realization ↔ PathConnectedSpace K.Realization := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let _ : CWComplex (Set.univ : Set K.Realization) := K.realizationCWComplex
  let A : Set K.Realization := {x : K.Realization | x.1.support.card ≤ n + 1}
  let C : Set K.Realization := Set.univ
  have hAC : A ⊆ C := Set.subset_univ A
  have hA : (RelCWComplex.skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set K.Realization) = A := by
    ext x
    simp only [C, A, K.skeletonLT_realizationCWComplex, mem_ofPred_eq]
    norm_cast
  have heA := pathConnectedSpace_iff_of_homotopyEquiv
    (K.skeletonRealizationHomeomorph n).toHomotopyEquiv
  have heC := pathConnectedSpace_iff_of_homotopyEquiv
    (Homeomorph.Set.univ K.Realization).toHomotopyEquiv
  rw [heA, ← heC]
  have hn0 : 0 < n := by omega
  constructor
  · intro hA_pc
    let _ := hA_pc
    refine ⟨Nonempty.map (Set.inclusion hAC) hA_pc.nonempty, fun x y ↦ ?_⟩
    obtain ⟨a, ha⟩ := TauCeti.exists_joined_skeletonLT hA hAC x
    obtain ⟨b, hb⟩ := TauCeti.exists_joined_skeletonLT hA hAC y
    have hab : Joined (Set.inclusion hAC a) (Set.inclusion hAC b) :=
      (PathConnectedSpace.joined a b).map (continuous_inclusion hAC)
    exact ha.symm.trans (hab.trans hb)
  · intro hC_pc
    let _ := hC_pc
    obtain ⟨x₀⟩ := hC_pc.nonempty
    obtain ⟨a₀, _⟩ := TauCeti.exists_joined_skeletonLT hA hAC x₀
    refine ⟨⟨a₀⟩, fun a b ↦ ?_⟩
    exact (TauCeti.joined_skeletonLT_iff hn0 hA hAC).mp
      (PathConnectedSpace.joined (Set.inclusion hAC a) (Set.inclusion hAC b))

/-- For `2 ≤ n`, the geometric realization of the `n`-skeleton `K.skeleton n` is simply connected
if and only if `K.Realization` is simply connected. -/
theorem simplyConnectedSpace_realization_skeleton_iff (K : AbstractSimplicialComplex ι)
    {n : ℕ} (hn : 2 ≤ n) :
    SimplyConnectedSpace (K.skeleton n).Realization ↔ SimplyConnectedSpace K.Realization := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let _ : CWComplex (Set.univ : Set K.Realization) := K.realizationCWComplex
  let A : Set K.Realization := {x : K.Realization | x.1.support.card ≤ n + 1}
  let C : Set K.Realization := Set.univ
  have hAC : A ⊆ C := Set.subset_univ A
  have hA : (RelCWComplex.skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set K.Realization) = A := by
    ext x
    simp only [C, A, K.skeletonLT_realizationCWComplex, mem_ofPred_eq]
    norm_cast
  have heA := (K.skeletonRealizationHomeomorph n).toHomotopyEquiv.simplyConnectedSpace_iff
  have heC := (Homeomorph.Set.univ K.Realization).toHomotopyEquiv.simplyConnectedSpace_iff
  have hpc_iff : PathConnectedSpace A ↔ PathConnectedSpace C := by
    have h := K.pathConnectedSpace_realization_skeleton_iff (by omega : 1 ≤ n)
    rwa [pathConnectedSpace_iff_of_homotopyEquiv
      (K.skeletonRealizationHomeomorph n).toHomotopyEquiv,
      ← pathConnectedSpace_iff_of_homotopyEquiv
      (Homeomorph.Set.univ K.Realization).toHomotopyEquiv] at h
  rw [heA, ← heC, simply_connected_iff_loops_nullhomotopic,
    simply_connected_iff_loops_nullhomotopic]
  have hn0 : 0 < n := by omega
  constructor
  · rintro ⟨hpcA, hloopsA⟩
    have hpcC : PathConnectedSpace C := hpc_iff.mp hpcA
    let _ := hpcA; let _ := hpcC
    refine ⟨hpcC, fun x γ ↦ ?_⟩
    obtain ⟨a₀⟩ := hpcA.nonempty
    let x₀ : C := Set.inclusion hAC a₀
    let α : Path x₀ x := PathConnectedSpace.somePath x₀ x
    refine Path.Homotopic.of_conj_nullhomotopic (α := α) ?_
    obtain ⟨γ', hγ'⟩ := TauCeti.exists_path_homotopic_skeletonLT hn0 hA hAC
      ((α.trans γ).trans α.symm)
    have hnullA : γ'.Homotopic (Path.refl a₀) := hloopsA a₀ γ'
    have hmap : (γ'.map (continuous_inclusion hAC)).Homotopic (Path.refl x₀) :=
      hnullA.map ⟨Set.inclusion hAC, continuous_inclusion hAC⟩
    exact hγ'.symm.trans hmap
  · rintro ⟨hpcC, hloopsC⟩
    have hpcA : PathConnectedSpace A := hpc_iff.mpr hpcC
    refine ⟨hpcA, fun a γ ↦ ?_⟩
    let x : C := Set.inclusion hAC a
    let γC : Path x x := γ.map (continuous_inclusion hAC)
    obtain ⟨H⟩ := hloopsC x γC
    let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
    have hfinrank : Module.finrank ℝ (ℝ × ℝ) ≤ n := by
      have : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
      omega
    let toProdI : C(S, unitInterval × unitInterval) :=
      ⟨fun p ↦ (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩), by fun_prop⟩
    let f : C(S, C) := H.toContinuousMap.comp toProdI
    obtain ⟨g, hfg, hg⟩ := TauCeti.exists_homotopicRel_skeletonLT_finrank hS hfinrank f
    let q : unitInterval × unitInterval → S := fun p ↦ ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
    have hq_cont : Continuous q := by fun_prop
    have hfix : ∀ p : S, (f p : K.Realization) ∈ A → g p = f p := by
      intro p hp
      exact (hfg.fst_eq_snd (by rw [hA]; exact hp)).symm
    refine Path.homotopic_of_continuous_square
      (fun p ↦ ⟨(g (q p)).1, by change (g (q p) : K.Realization) ∈ A; rw [← hA]; exact hg (q p)⟩)
      (by fun_prop)
      (fun s ↦ ?_) (fun s ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_)
    · apply Subtype.ext
      have hp : (f (q (0, s)) : K.Realization) ∈ A := by
        have hf0 : f (q (0, s)) = γC s := H.apply_zero s
        rw [hf0]
        exact (γ s).2
      have hgf := congrArg Subtype.val (hfix (q (0, s)) hp)
      have hf0 : f (q (0, s)) = γC s := H.apply_zero s
      simpa [hf0, γC] using hgf
    · apply Subtype.ext
      have hf1 : f (q (1, s)) = x := H.apply_one s
      have hp : (f (q (1, s)) : K.Realization) ∈ A := by
        rw [hf1]; exact a.2
      have hgf := congrArg Subtype.val (hfix (q (1, s)) hp)
      simpa [hf1, x] using hgf
    · apply Subtype.ext
      have hl : f (q (t, 0)) = x := by
        simp [f, toProdI, q]
      have hp : (f (q (t, 0)) : K.Realization) ∈ A := by
        rw [hl]; exact a.2
      have hgf := congrArg Subtype.val (hfix (q (t, 0)) hp)
      simpa [hl, x] using hgf
    · apply Subtype.ext
      have hr : f (q (t, 1)) = x := by
        simp [f, toProdI, q]
      have hp : (f (q (t, 1)) : K.Realization) ∈ A := by
        rw [hr]; exact a.2
      have hgf := congrArg Subtype.val (hfix (q (t, 1)) hp)
      simpa [hr, x] using hgf

/-- The geometric realization of the `2`-skeleton `K.skeleton 2` is simply connected if and only
if `K.Realization` is simply connected. -/
theorem simplyConnectedSpace_realization_skeleton_two_iff (K : AbstractSimplicialComplex ι) :
    SimplyConnectedSpace (K.skeleton 2).Realization ↔ SimplyConnectedSpace K.Realization :=
  K.simplyConnectedSpace_realization_skeleton_iff (le_refl 2)

end SkeletonInvariance

/-! ### 2. Combinatorial Edge-Paths, Walk-Paths, and Face Homotopies -/

section EdgeAndWalkPaths
variable {ι : Type u}

private lemma mem_standardSimplex_of_support_subset (K : AbstractSimplicialComplex ι)
    {σ : Finset ι} (x : K.Realization) (hx : x.1.support ⊆ σ) :
    x.1 ∈ convexHull ℝ ((fun v ↦ Finsupp.single v (1 : ℝ)) '' (σ : Set ι)) := by
  rw [mem_standardSimplex_iff]
  exact ⟨Realization.nonneg K x, Realization.sum_eq_one K x, hx⟩

private lemma line_mem_standardSimplex (K : AbstractSimplicialComplex ι) {σ : Finset ι}
    {x y : K.Realization} (hx : x.1.support ⊆ σ) (hy : y.1.support ⊆ σ) (t : unitInterval) :
    (1 - (t : ℝ)) • x.1 + (t : ℝ) • y.1 ∈
      convexHull ℝ ((fun v ↦ Finsupp.single v (1 : ℝ)) '' (σ : Set ι)) :=
  (convex_convexHull ℝ _) (K.mem_standardSimplex_of_support_subset x hx)
    (K.mem_standardSimplex_of_support_subset y hy)
    (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))

private lemma line_mem_realization_of_face (K : AbstractSimplicialComplex ι) {σ : Finset ι}
    (hσ : σ ∈ K) {x y : K.Realization} (hx : x.1.support ⊆ σ) (hy : y.1.support ⊆ σ)
    (t : unitInterval) :
    (1 - (t : ℝ)) • x.1 + (t : ℝ) • y.1 ∈ (standardGeometricComplex K).space := by
  classical
  rw [K.mem_realization_iff]
  refine ⟨σ, hσ, ?_⟩
  simpa only [Finset.coe_image] using K.line_mem_standardSimplex hx hy t

private lemma continuous_line_in_face (K : AbstractSimplicialComplex ι) {σ : Finset ι}
    (hσ : σ ∈ K) {X : Type*} [TopologicalSpace X] {f g : X → K.Realization}
    (hf : Continuous f) (hg : Continuous g)
    (hfs : ∀ a, (f a).1.support ⊆ σ) (hgs : ∀ a, (g a).1.support ⊆ σ)
    {τ : X → unitInterval} (hτ : Continuous τ) :
    Continuous (fun a : X ↦ (⟨(1 - (τ a : ℝ)) • (f a).1 + (τ a : ℝ) • (g a).1,
      K.line_mem_realization_of_face hσ (hfs a) (hgs a) (τ a)⟩ : K.Realization)) := by
  let L : X → StandardSimplex σ := fun a ↦
    ⟨(1 - (τ a : ℝ)) • (f a).1 + (τ a : ℝ) • (g a).1, by
      classical
      simpa only [Finset.coe_image] using K.line_mem_standardSimplex (hfs a) (hgs a) (τ a)⟩
  have hL : Continuous L := by
    refine continuous_induced_rng.mpr (continuous_pi fun w ↦ ?_)
    have hfw : Continuous (fun a : X ↦ (f a).1 w) :=
      (continuous_apply w).comp ((K.continuous_realization_coe).comp hf)
    have hgw : Continuous (fun a : X ↦ (g a).1 w) :=
      (continuous_apply w).comp ((K.continuous_realization_coe).comp hg)
    have hτr : Continuous (fun a : X ↦ (τ a : ℝ)) := continuous_subtype_val.comp hτ
    change Continuous (fun a : X ↦ (1 - (τ a : ℝ)) * (f a).1 w + (τ a : ℝ) * (g a).1 w)
    exact ((continuous_const.sub hτr).mul hfw).add (hτr.mul hgw)
  exact ((K.continuous_faceInclusion ⟨σ, hσ⟩).comp hL).congr fun a ↦
    Subtype.ext (K.faceInclusion_val ⟨σ, hσ⟩ (L a))

private noncomputable def simplexSegment (K : AbstractSimplicialComplex ι)
    {σ : Finset ι} (hσ : σ ∈ K) {x y : K.Realization}
    (hx : x.1.support ⊆ σ) (hy : y.1.support ⊆ σ) : Path x y where
  toFun t := ⟨(1 - (t : ℝ)) • x.1 + (t : ℝ) • y.1,
    K.line_mem_realization_of_face hσ hx hy t⟩
  continuous_toFun :=
    K.continuous_line_in_face hσ continuous_const continuous_const
      (fun _ ↦ hx) (fun _ ↦ hy) continuous_id
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

private lemma support_line_subset {x y : ι →₀ ℝ} {σ : Finset ι}
    (hx : x.support ⊆ σ) (hy : y.support ⊆ σ) (t : unitInterval) :
    ((1 - (t : ℝ)) • x + (t : ℝ) • y).support ⊆ σ := by
  classical
  exact Finsupp.support_add.trans
    (Finset.union_subset (Finsupp.support_smul.trans hx) (Finsupp.support_smul.trans hy))

private lemma homotopic_of_support_subset_face (K : AbstractSimplicialComplex ι)
    {σ : Finset ι} (hσ : σ ∈ K) {x y : K.Realization} {γ₀ γ₁ : Path x y}
    (h₀ : ∀ t, (γ₀ t).1.support ⊆ σ) (h₁ : ∀ t, (γ₁ t).1.support ⊆ σ) :
    γ₀.Homotopic γ₁ := by
  refine Path.homotopic_of_continuous_square
    (fun p ↦ ⟨(1 - (p.1 : ℝ)) • (γ₀ p.2).1 + (p.1 : ℝ) • (γ₁ p.2).1,
      K.line_mem_realization_of_face hσ (h₀ p.2) (h₁ p.2) p.1⟩)
    (K.continuous_line_in_face hσ (γ₀.continuous.comp continuous_snd)
      (γ₁.continuous.comp continuous_snd) (fun p ↦ h₀ p.2) (fun p ↦ h₁ p.2) continuous_fst)
    (fun s ↦ Subtype.ext (by simp))
    (fun s ↦ Subtype.ext (by simp))
    (fun t ↦ Subtype.ext (by
      simp only [γ₀.source, γ₁.source, ← add_smul, sub_add_cancel, one_smul]))
    (fun t ↦ Subtype.ext (by
      simp only [γ₀.target, γ₁.target, ← add_smul, sub_add_cancel, one_smul]))

private lemma edge_point_mem_realization (K : AbstractSimplicialComplex ι) {u v : ι}
    (h : K.oneSkeleton.Adj u v) (t : unitInterval) :
    (1 - (t : ℝ)) • Finsupp.single u (1 : ℝ) + (t : ℝ) • Finsupp.single v (1 : ℝ) ∈
      (standardGeometricComplex K).space := by
  obtain ⟨_, σ, hσ, hset⟩ := K.oneSkeleton_adj_iff.mp h
  have hu : (K.vertex u).1.support ⊆ σ := by
    rw [K.support_vertex, Finset.singleton_subset_iff, ← Finset.mem_coe, hset]
    exact Or.inl rfl
  have hv : (K.vertex v).1.support ⊆ σ := by
    rw [K.support_vertex, Finset.singleton_subset_iff, ← Finset.mem_coe, hset]
    exact Or.inr rfl
  simpa only [K.vertex_val] using K.line_mem_realization_of_face hσ hu hv t

/-- The affine straight-line path from `K.vertex u` to `K.vertex v` in `K.Realization` along an
edge `h : K.oneSkeleton.Adj u v`. -/
noncomputable def edgePath (K : AbstractSimplicialComplex ι) {u v : ι}
    (h : K.oneSkeleton.Adj u v) : Path (K.vertex u) (K.vertex v) where
  toFun t := ⟨(1 - (t : ℝ)) • Finsupp.single u 1 + (t : ℝ) • Finsupp.single v 1,
    K.edge_point_mem_realization h t⟩
  continuous_toFun := by
    obtain ⟨_, σ, hσ, hset⟩ := K.oneSkeleton_adj_iff.mp h
    have hu : (K.vertex u).1.support ⊆ σ := by
      rw [K.support_vertex, Finset.singleton_subset_iff, ← Finset.mem_coe, hset]
      exact Or.inl rfl
    have hv : (K.vertex v).1.support ⊆ σ := by
      rw [K.support_vertex, Finset.singleton_subset_iff, ← Finset.mem_coe, hset]
      exact Or.inr rfl
    exact (K.simplexSegment hσ hu hv).continuous.congr fun t ↦ Subtype.ext (by
      change (1 - (t : ℝ)) • (K.vertex u).1 + (t : ℝ) • (K.vertex v).1 = _
      simp)
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

/-- Definitional expansion of `AbstractSimplicialComplex.edgePath` at `t : unitInterval`. -/
theorem edgePath_def (K : AbstractSimplicialComplex ι) {u v : ι}
    (h : K.oneSkeleton.Adj u v) (t : unitInterval) :
    ((K.edgePath h t).1 : ι →₀ ℝ) =
      (1 - (t : ℝ)) • Finsupp.single u 1 + (t : ℝ) • Finsupp.single v 1 := by
  rfl

@[simp, grind =]
theorem edgePath_apply_val (K : AbstractSimplicialComplex ι) {u v : ι}
    (h : K.oneSkeleton.Adj u v) (t : unitInterval) :
    ((K.edgePath h t).1 : ι →₀ ℝ) =
      (1 - (t : ℝ)) • Finsupp.single u 1 + (t : ℝ) • Finsupp.single v 1 :=
  (rfl)

private lemma support_edgePath_subset (K : AbstractSimplicialComplex ι) {u v : ι}
    (h : K.oneSkeleton.Adj u v) {σ : Finset ι} (hu : u ∈ σ) (hv : v ∈ σ) (t : unitInterval) :
    (K.edgePath h t).1.support ⊆ σ := by
  rw [edgePath_apply_val]
  refine support_line_subset ?_ ?_ t
  · rw [← K.vertex_val, K.support_vertex, Finset.singleton_subset_iff]; exact hu
  · rw [← K.vertex_val, K.support_vertex, Finset.singleton_subset_iff]; exact hv

/-- Reversing the oriented edge `h : K.oneSkeleton.Adj u v` reverses `K.edgePath h`. -/
theorem edgePath_symm_eq (K : AbstractSimplicialComplex ι) {u v : ι}
    (h : K.oneSkeleton.Adj u v) : K.edgePath h.symm = (K.edgePath h).symm := by
  apply Path.ext
  funext t
  apply Subtype.ext
  ext w
  simp only [edgePath_apply_val, Path.symm_apply, Function.comp_apply,
    unitInterval.coe_symm_eq, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  ring

/-- Traversing an edge forward and immediately backward is path-homotopic to the constant loop. -/
theorem edgePath_trans_symm_homotopic (K : AbstractSimplicialComplex ι) {u v : ι}
    (h : K.oneSkeleton.Adj u v) :
    ((K.edgePath h).trans (K.edgePath h.symm)).Homotopic (Path.refl (K.vertex u)) := by
  rw [K.edgePath_symm_eq h]
  exact Path.Homotopic.trans_symm (K.edgePath h)

/-- The piecewise-affine path in `K.Realization` induced by a graph walk in `K.oneSkeleton`. -/
noncomputable def walkPath (K : AbstractSimplicialComplex ι) :
    ∀ {u v : ι}, K.oneSkeleton.Walk u v → Path (K.vertex u) (K.vertex v)
  | _, _, .nil => Path.refl _
  | _, _, .cons h p => (K.edgePath h).trans (K.walkPath p)

@[simp, grind =]
theorem walkPath_nil (K : AbstractSimplicialComplex ι) (u : ι) :
    K.walkPath (.nil : K.oneSkeleton.Walk u u) = Path.refl (K.vertex u) :=
  (rfl)

@[simp, grind =]
theorem walkPath_cons (K : AbstractSimplicialComplex ι) {u v w : ι}
    (h : K.oneSkeleton.Adj u v) (p : K.oneSkeleton.Walk v w) :
    K.walkPath (.cons h p) = (K.edgePath h).trans (K.walkPath p) :=
  (rfl)

/-- `walkPath` carries walk concatenation to path concatenation up to homotopy rel endpoints. -/
theorem walkPath_append_homotopic (K : AbstractSimplicialComplex ι) {u v w : ι}
    (p : K.oneSkeleton.Walk u v) (q : K.oneSkeleton.Walk v w) :
    (K.walkPath (p.append q)).Homotopic ((K.walkPath p).trans (K.walkPath q)) := by
  induction p with
  | nil =>
    simpa using (Path.Homotopic.refl_trans (K.walkPath q)).symm
  | @cons a b _ h p ih =>
    simp only [SimpleGraph.Walk.cons_append, walkPath_cons]
    exact (Path.Homotopic.hcomp (.refl (K.edgePath h)) (ih q)).trans
      (Path.Homotopic.trans_assoc (K.edgePath h) (K.walkPath p) (K.walkPath q)).symm

/-- `walkPath` carries walk reversal to path reversal up to homotopy rel endpoints. -/
theorem walkPath_reverse_homotopic (K : AbstractSimplicialComplex ι) {u v : ι}
    (p : K.oneSkeleton.Walk u v) :
    (K.walkPath p.reverse).Homotopic (K.walkPath p).symm := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.reverse_nil, walkPath_nil, Path.refl_symm]
    exact .refl _
  | @cons a b _ h p ih =>
    rw [SimpleGraph.Walk.reverse_cons, walkPath_cons, Path.trans_symm]
    refine (K.walkPath_append_homotopic p.reverse (.cons h.symm .nil)).trans ?_
    simp only [walkPath_cons, walkPath_nil]
    have hr : ((K.edgePath h.symm).trans (Path.refl (K.vertex a))).Homotopic (K.edgePath h).symm :=
      (Path.Homotopic.trans_refl (K.edgePath h.symm)).trans
        (K.edgePath_symm_eq h ▸ Path.Homotopic.refl _)
    exact Path.Homotopic.hcomp ih hr

/-- **Triangle homotopy.** Whenever three vertices `u, v, w` lie in a common face of `K`, the
two-edge concatenation `(K.edgePath hab).trans (K.edgePath hbc)` is homotopic rel endpoints to
the direct edge `K.edgePath hac`. -/
theorem edgePath_trans_homotopic_of_exists_mem (K : AbstractSimplicialComplex ι) {u v w : ι}
    (hab : K.oneSkeleton.Adj u v) (hbc : K.oneSkeleton.Adj v w) (hac : K.oneSkeleton.Adj u w)
    (hσ : ∃ σ ∈ K, u ∈ σ ∧ v ∈ σ ∧ w ∈ σ) :
    ((K.edgePath hab).trans (K.edgePath hbc)).Homotopic (K.edgePath hac) := by
  obtain ⟨σ, hσK, hu, hv, hw⟩ := hσ
  refine K.homotopic_of_support_subset_face hσK (fun t ↦ ?_)
    (K.support_edgePath_subset hac hu hw)
  rw [Path.trans_apply]
  split_ifs
  · exact K.support_edgePath_subset hab hu hv _
  · exact K.support_edgePath_subset hbc hv hw _

/-- **Triangle homotopy (`{u, v, w} ∈ K`).** Over `[DecidableEq ι]`, if `{u, v, w} ∈ K`, the
two-edge path through `v` is homotopic rel endpoints to the direct edge `K.edgePath hac`. -/
theorem edgePath_trans_homotopic_of_mem [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    {u v w : ι} (hab : K.oneSkeleton.Adj u v) (hbc : K.oneSkeleton.Adj v w)
    (hac : K.oneSkeleton.Adj u w) (hmem : ({u, v, w} : Finset ι) ∈ K) :
    ((K.edgePath hab).trans (K.edgePath hbc)).Homotopic (K.edgePath hac) :=
  K.edgePath_trans_homotopic_of_exists_mem hab hbc hac
    ⟨{u, v, w}, hmem, by simp, by simp, by simp⟩

/-- **Triangulated four-cycle homotopy.** If `u - v - w` and `u - z - w` are two-edge paths in
`K.oneSkeleton` and either diagonal `{u, w}` or `{v, z}` spans two `2`-simplices in `K`, then the
two halves of the four-cycle are path-homotopic rel endpoints. -/
theorem edgePath_square_homotopic_of_diagonal_mem [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) {u v w z : ι}
    (huv : K.oneSkeleton.Adj u v) (hvw : K.oneSkeleton.Adj v w)
    (huz : K.oneSkeleton.Adj u z) (hzw : K.oneSkeleton.Adj z w)
    (hdiag :
      (∃ _ : K.oneSkeleton.Adj u w,
        ({u, v, w} : Finset ι) ∈ K ∧ ({u, z, w} : Finset ι) ∈ K) ∨
      (∃ _ : K.oneSkeleton.Adj v z,
        ({u, v, z} : Finset ι) ∈ K ∧ ({v, w, z} : Finset ι) ∈ K)) :
    ((K.edgePath huv).trans (K.edgePath hvw)).Homotopic
      ((K.edgePath huz).trans (K.edgePath hzw)) := by
  rcases hdiag with ⟨huw, huvw, huzw⟩ | ⟨hvz, huvz, hvwz⟩
  · exact (K.edgePath_trans_homotopic_of_mem huv hvw huw huvw).trans
      (K.edgePath_trans_homotopic_of_mem huz hzw huw huzw).symm
  · have h₁ : (K.edgePath huz).Homotopic ((K.edgePath huv).trans (K.edgePath hvz)) :=
      (K.edgePath_trans_homotopic_of_mem huv hvz huz huvz).symm
    have h₂ : (K.edgePath hvw).Homotopic ((K.edgePath hvz).trans (K.edgePath hzw)) :=
      (K.edgePath_trans_homotopic_of_exists_mem hvz hzw hvw
        ⟨{v, w, z}, hvwz, by simp, by simp, by simp⟩).symm
    exact (Path.Homotopic.hcomp (.refl (K.edgePath huv)) h₂).trans
      ((Path.Homotopic.trans_assoc (K.edgePath huv) (K.edgePath hvz) (K.edgePath hzw)).symm.trans
        (Path.Homotopic.hcomp h₁.symm (.refl (K.edgePath hzw))))

end EdgeAndWalkPaths

/-! ### 3. Open-Star Simple Connectivity, Walk Approximation, and Edge-Loop Criterion -/

section WalkApproximation
variable {ι : Type u}

/-- The open star `K.openStarRealization v` of any vertex `v` in `K.Realization` is simply
connected. -/
theorem isSimplyConnected_openStarRealization (K : AbstractSimplicialComplex ι) (v : ι) :
    IsSimplyConnected (K.openStarRealization v) := by
  rw [IsSimplyConnected, ← K.openStarRealizationSet_singleton v]
  let V : Set K.Realization := {x : K.Realization | (x.1.support : Set ι) ⊆ ({v} : Set ι)}
  have hsub : Subsingleton V := ⟨fun a b ↦ Subtype.ext <| by
    have ha : a.1 = K.vertex v := by
      refine Realization.eq_vertex_of_support_eq K a.1 ?_
      obtain ⟨w, hw⟩ := K.isRelLowerSet_faces.prop_of_mem (K.support_mem a.1)
      ext z
      simp only [Finset.mem_singleton]
      exact ⟨fun hz ↦ a.2 hz, fun hz ↦ hz ▸ (a.2 hw ▸ hw)⟩
    have hb : b.1 = K.vertex v := by
      refine Realization.eq_vertex_of_support_eq K b.1 ?_
      obtain ⟨w, hw⟩ := K.isRelLowerSet_faces.prop_of_mem (K.support_mem b.1)
      ext z
      simp only [Finset.mem_singleton]
      exact ⟨fun hz ↦ b.2 hz, fun hz ↦ hz ▸ (b.2 hw ▸ hw)⟩
    exact ha.trans hb.symm⟩
  have hneV : Nonempty V := ⟨⟨K.vertex v, by dsimp [V]; simp⟩⟩
  let _ : Unique V := @uniqueOfSubsingleton _ hsub hneV.some
  let e : V ≃ₕ K.openStarRealizationSet {v} :=
    { toFun := ContinuousMap.inclusion (K.setOf_support_subset_subset_openStarRealizationSet {v})
      invFun := K.openStarRetraction {v}
      left_inv := by
        have hid : (K.openStarRetraction {v}).comp
            (ContinuousMap.inclusion (K.setOf_support_subset_subset_openStarRealizationSet {v})) =
            ContinuousMap.id V :=
          ContinuousMap.ext fun x ↦ K.openStarRetraction_inclusion {v} x
        rw [hid]
      right_inv := ⟨(K.openStarDeformation {v}).toHomotopy.symm⟩ }
  exact e.simplyConnectedSpace_iff.mp inferInstance

private noncomputable def starVertexSegment (K : AbstractSimplicialComplex ι)
    (x : K.Realization) (v : ι) (hv : x ∈ K.openStarRealization v) :
    Path x (K.vertex v) :=
  K.simplexSegment (K.support_mem x) Finset.Subset.rfl <| by
    rw [K.support_vertex, Finset.singleton_subset_iff]
    exact (K.mem_openStarRealization_iff_mem_support).mp hv

private lemma range_starVertexSegment_subset (K : AbstractSimplicialComplex ι)
    (x : K.Realization) (v : ι) (hv : x ∈ K.openStarRealization v) :
    Set.range (K.starVertexSegment x v hv) ⊆ K.openStarRealization v := by
  rintro _ ⟨s, rfl⟩
  rw [K.mem_openStarRealization]
  have hx : 0 < x.1 v := (K.mem_openStarRealization).mp hv
  change 0 < ((1 - (s : ℝ)) • x.1 + (s : ℝ) • (K.vertex v).1) v
  rw [K.vertex_val]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same, mul_one]
  rcases s.2.1.eq_or_lt with hs | hs
  · simpa [← hs] using hx
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr s.2.2) hx.le) hs

private lemma starVertexSegment_vertex_eq_refl (K : AbstractSimplicialComplex ι) (v : ι)
    (hv : K.vertex v ∈ K.openStarRealization v) :
    K.starVertexSegment (K.vertex v) v hv = Path.refl (K.vertex v) := by
  apply Path.ext
  funext s
  apply Subtype.ext
  change (1 - (s : ℝ)) • (K.vertex v).1 + (s : ℝ) • (K.vertex v).1 = (K.vertex v).1
  rw [← add_smul, sub_add_cancel, one_smul]

private lemma starVertexSegment_step_homotopic (K : AbstractSimplicialComplex ι)
    (z : K.Realization) {c₁ c₂ : ι}
    (h₁ : z ∈ K.openStarRealization c₁) (h₂ : z ∈ K.openStarRealization c₂) :
    ∃ w : K.oneSkeleton.Walk c₁ c₂,
      ((K.starVertexSegment z c₁ h₁).symm.trans (K.starVertexSegment z c₂ h₂)).Homotopic
        (K.walkPath w) := by
  by_cases hEq : c₁ = c₂
  · subst hEq
    exact ⟨.nil, Path.Homotopic.symm_trans (K.starVertexSegment z c₁ h₁)⟩
  · have hc₁ : c₁ ∈ z.1.support := K.mem_openStarRealization_iff_mem_support.mp h₁
    have hc₂ : c₂ ∈ z.1.support := K.mem_openStarRealization_iff_mem_support.mp h₂
    have hadj : K.oneSkeleton.Adj c₁ c₂ :=
      K.oneSkeleton_adj_of_mem (K.support_mem z) hc₁ hc₂ hEq
    refine ⟨.cons hadj .nil, ?_⟩
    simp only [walkPath_cons, walkPath_nil]
    refine (K.homotopic_of_support_subset_face (K.support_mem z) (fun t ↦ ?_)
      (K.support_edgePath_subset hadj hc₁ hc₂)).trans
      (Path.Homotopic.trans_refl (K.edgePath hadj)).symm
    rw [Path.trans_apply]
    split_ifs
    · rw [Path.symm_apply]
      refine support_line_subset Finset.Subset.rfl ?_ _
      rw [K.support_vertex, Finset.singleton_subset_iff]; exact hc₁
    · refine support_line_subset Finset.Subset.rfl ?_ _
      rw [K.support_vertex, Finset.singleton_subset_iff]; exact hc₂

/-- **Combinatorial path approximation.** Every continuous path `γ` in `K.Realization` between two
vertices `K.vertex u` and `K.vertex v` is path-homotopic rel endpoints to `K.walkPath w` for some
walk `w` in `K.oneSkeleton` from `u` to `v`. -/
theorem exists_walkPath_homotopic (K : AbstractSimplicialComplex ι) {u v : ι}
    (γ : Path (K.vertex u) (K.vertex v)) :
    ∃ w : K.oneSkeleton.Walk u v, γ.Homotopic (K.walkPath w) := by
  have hcover : ∀ s : unitInterval, ∃ c : ι, γ ⁻¹' K.openStarRealization c ∈ 𝓝 s := by
    intro s
    obtain ⟨c, hc⟩ := K.exists_mem_openStarRealization (γ s)
    exact ⟨c, ((K.isOpen_openStarRealization c).preimage γ.continuous).mem_nhds hc⟩
  obtain ⟨n, t, ht0, htn, _, hsub⟩ := γ.exists_monotone_range_subpath_subset hcover
  choose c hc using hsub
  have hn : 0 < n := by
    by_contra h0
    have h0' : n = 0 := by omega
    subst h0'
    have hEq : (0 : unitInterval) = 1 := ht0.symm.trans htn
    exact zero_ne_one hEq
  have hmem_left : ∀ k : Fin n, γ (t k.castSucc) ∈ K.openStarRealization (c k) := fun k ↦
    hc k ⟨0, (γ.subpath (t k.castSucc) (t k.succ)).source⟩
  have hmem_right : ∀ k : Fin n, γ (t k.succ) ∈ K.openStarRealization (c k) := fun k ↦
    hc k ⟨1, (γ.subpath (t k.castSucc) (t k.succ)).target⟩
  have hc0 : c ⟨0, hn⟩ = u := by
    have h := K.mem_openStarRealization_iff_mem_support.mp (hmem_left ⟨0, hn⟩)
    have hzero : (⟨0, hn⟩ : Fin n).castSucc = 0 := rfl
    rw [hzero, ht0, γ.source, K.support_vertex, Finset.mem_singleton] at h
    exact h
  have hseg_hom : ∀ k : Fin n,
      (γ.subpath (t k.castSucc) (t k.succ)).Homotopic
        ((K.starVertexSegment (γ (t k.castSucc)) (c k) (hmem_left k)).trans
          (K.starVertexSegment (γ (t k.succ)) (c k) (hmem_right k)).symm) := by
    intro k
    refine (isPathHomotopyTrivial_def.mp
      (K.isSimplyConnected_openStarRealization (c k)).isPathHomotopyTrivial) _ _ (hc k) ?_
    rintro _ ⟨s, rfl⟩
    rw [Path.trans_apply]
    split_ifs
    · exact K.range_starVertexSegment_subset _ _ _ ⟨_, rfl⟩
    · rw [Path.symm_apply]
      exact K.range_starVertexSegment_subset _ _ _ ⟨_, rfl⟩
  have hstart : γ (t 0) = K.vertex u := by rw [ht0, γ.source]
  have hprefix : ∀ (m : ℕ) (hm : m < n),
      ∃ w : K.oneSkeleton.Walk u (c ⟨m, hm⟩),
        Path.Homotopic.Quotient.mk
          (((γ.subpath (t 0) (t ⟨m + 1, Nat.succ_lt_succ hm⟩)).cast hstart.symm rfl).trans
            (K.starVertexSegment (γ (t ⟨m + 1, Nat.succ_lt_succ hm⟩)) (c ⟨m, hm⟩)
              (hmem_right ⟨m, hm⟩))) =
        Path.Homotopic.Quotient.mk (K.walkPath w) := by
    intro m
    induction m with
    | zero =>
      intro hm
      refine ⟨SimpleGraph.Walk.nil.copy rfl hc0.symm, ?_⟩
      let k0 : Fin n := ⟨0, hm⟩
      let σ0 := K.starVertexSegment (γ (t 0)) (c k0) (hmem_left k0)
      let σ1 := K.starVertexSegment (γ (t k0.succ)) (c k0) (hmem_right k0)
      have h0_eq : Path.Homotopic.Quotient.mk
          ((γ.subpath (t 0) (t k0.succ)).cast hstart.symm rfl) =
          Path.Homotopic.Quotient.mk ((σ0.cast hstart.symm rfl).trans σ1.symm) := by
        apply Path.Homotopic.Quotient.eq.mpr
        have hcast :
            (σ0.trans σ1.symm).cast hstart.symm rfl =
              (σ0.cast hstart.symm rfl).trans σ1.symm := by
          apply Path.ext
          funext s
          simp only [Path.cast_coe, Path.trans_apply]
        rw [← hcast]
        exact ⟨(hseg_hom k0).some.pathCast hstart.symm rfl⟩
      rw [Path.Homotopic.Quotient.mk_trans]
      change (Path.Homotopic.Quotient.mk
          ((γ.subpath (t 0) (t k0.succ)).cast hstart.symm rfl)).trans
          (Path.Homotopic.Quotient.mk σ1) =
        Path.Homotopic.Quotient.mk (K.walkPath (SimpleGraph.Walk.nil.copy rfl hc0.symm))
      rw [h0_eq, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans σ1.symm σ1,
        Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.symm_trans σ1),
        Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]
      subst hc0
      have hσ0 : σ0.cast hstart.symm rfl = Path.refl (K.vertex (c k0)) := by
        apply Path.ext
        funext s
        simp only [Path.cast_coe, Path.refl_apply]
        have hpt : γ (t 0) = K.vertex (c k0) := hstart
        have hval : (σ0 s).1 = (K.vertex (c k0)).1 := by
          change (1 - (s : ℝ)) • (γ (t 0)).1 + (s : ℝ) • (K.vertex (c k0)).1 =
            (K.vertex (c k0)).1
          rw [hpt, ← add_smul, sub_add_cancel, one_smul]
        exact Subtype.ext hval
      rw [hσ0]
      rfl
    | succ m ih =>
      intro hm
      have hm' : m < n := Nat.lt_of_succ_lt hm
      obtain ⟨w₀, hw₀⟩ := ih hm'
      let k_prev : Fin n := ⟨m, hm'⟩
      let k_cur : Fin n := ⟨m + 1, hm⟩
      have ht_eq : k_prev.succ = k_cur.castSucc := rfl
      obtain ⟨w_step, hw_step⟩ := K.starVertexSegment_step_homotopic
        (γ (t k_prev.succ)) (hmem_right k_prev) (ht_eq ▸ hmem_left k_cur)
      refine ⟨w₀.append w_step, ?_⟩
      let A := (γ.subpath (t 0) (t k_prev.succ)).cast hstart.symm rfl
      let B := γ.subpath (t k_cur.castSucc) (t k_cur.succ)
      let S_prev := K.starVertexSegment (γ (t k_prev.succ)) (c k_prev) (hmem_right k_prev)
      let S_mid : Path (γ (t k_prev.succ)) (K.vertex (c k_cur)) :=
        K.starVertexSegment (γ (t k_prev.succ)) (c k_cur) (ht_eq ▸ hmem_left k_cur)
      let S_next := K.starVertexSegment (γ (t k_cur.succ)) (c k_cur) (hmem_right k_cur)
      have hAB : Path.Homotopic.Quotient.mk
          ((γ.subpath (t 0) (t k_cur.succ)).cast hstart.symm rfl) =
          (Path.Homotopic.Quotient.mk A).trans (Path.Homotopic.Quotient.mk B) :=
        (Path.Homotopic.Quotient.subpath_cast_trans γ (t 0) (t k_prev.succ) (t k_cur.succ)
          hstart.symm rfl rfl).symm
      have hB : Path.Homotopic.Quotient.mk B =
          (Path.Homotopic.Quotient.mk S_mid).trans (Path.Homotopic.Quotient.mk S_next.symm) := by
        rw [← Path.Homotopic.Quotient.mk_trans]
        exact Path.Homotopic.Quotient.eq.mpr (hseg_hom k_cur)
      rw [Path.Homotopic.Quotient.mk_trans]
      change (Path.Homotopic.Quotient.mk
          ((γ.subpath (t 0) (t k_cur.succ)).cast hstart.symm rfl)).trans
          (Path.Homotopic.Quotient.mk S_next) =
        Path.Homotopic.Quotient.mk (K.walkPath (w₀.append w_step))
      rw [hAB, hB, Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.trans_assoc,
        ← Path.Homotopic.Quotient.mk_trans S_next.symm S_next,
        Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.symm_trans S_next),
        Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]
      have hinsert : Path.Homotopic.Quotient.mk S_mid =
          (Path.Homotopic.Quotient.mk S_prev).trans
            ((Path.Homotopic.Quotient.mk S_prev.symm).trans
              (Path.Homotopic.Quotient.mk S_mid)) := by
        rw [← Path.Homotopic.Quotient.trans_assoc,
          ← Path.Homotopic.Quotient.mk_trans S_prev S_prev.symm,
          Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.trans_symm S_prev),
          Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans]
      have hw₀' :
          Path.Homotopic.Quotient.mk (A.trans S_prev) =
            Path.Homotopic.Quotient.mk (K.walkPath w₀) := hw₀
      rw [hinsert, ← Path.Homotopic.Quotient.trans_assoc,
        ← Path.Homotopic.Quotient.mk_trans A S_prev,
        hw₀', ← Path.Homotopic.Quotient.mk_trans S_prev.symm S_mid,
        Path.Homotopic.Quotient.eq.mpr hw_step, ← Path.Homotopic.Quotient.mk_trans,
        ← Path.Homotopic.Quotient.eq.mpr (K.walkPath_append_homotopic w₀ w_step)]
  have hlast_lt : n - 1 < n := Nat.sub_lt hn Nat.one_pos
  obtain ⟨w_last, hw_last⟩ := hprefix (n - 1) hlast_lt
  have hfin_last : (⟨n - 1 + 1, Nat.succ_lt_succ hlast_lt⟩ : Fin (n + 1)) = Fin.last n := by
    ext; simp; omega
  have hcn : c ⟨n - 1, hlast_lt⟩ = v := by
    have h := K.mem_openStarRealization_iff_mem_support.mp (hmem_right ⟨n - 1, hlast_lt⟩)
    have hsucc : (⟨n - 1, hlast_lt⟩ : Fin n).succ = Fin.last n := hfin_last
    rw [hsucc, htn, γ.target, K.support_vertex, Finset.mem_singleton] at h
    exact h
  refine ⟨w_last.copy rfl hcn, ?_⟩
  apply Path.Homotopic.Quotient.exact
  cases hcn
  simp only [SimpleGraph.Walk.copy_rfl_rfl] at *
  rw [← hw_last]
  have hend : γ (t ⟨n - 1 + 1, Nat.succ_lt_succ hlast_lt⟩) = K.vertex (c ⟨n - 1, hlast_lt⟩) := by
    rw [hfin_last, htn, γ.target]
  have hLHS : Path.Homotopic.Quotient.mk
      (((γ.subpath (t 0) (t ⟨n - 1 + 1, Nat.succ_lt_succ hlast_lt⟩)).cast hstart.symm rfl).trans
        (K.starVertexSegment (γ (t ⟨n - 1 + 1, Nat.succ_lt_succ hlast_lt⟩))
          (c ⟨n - 1, hlast_lt⟩) (hmem_right ⟨n - 1, hlast_lt⟩))) =
      Path.Homotopic.Quotient.mk γ := by
    have hseg_refl : K.starVertexSegment (γ (t ⟨n - 1 + 1, Nat.succ_lt_succ hlast_lt⟩))
        (c ⟨n - 1, hlast_lt⟩) (hmem_right ⟨n - 1, hlast_lt⟩) =
        (Path.refl (K.vertex (c ⟨n - 1, hlast_lt⟩))).cast hend rfl := by
      apply Path.ext
      funext s
      apply Subtype.ext
      change (1 - (s : ℝ)) • (γ (t ⟨n - 1 + 1, Nat.succ_lt_succ hlast_lt⟩)).1 +
          (s : ℝ) • (K.vertex (c ⟨n - 1, hlast_lt⟩)).1 =
        (K.vertex (c ⟨n - 1, hlast_lt⟩)).1
      rw [hend, ← add_smul, sub_add_cancel, one_smul]
    have hcast_trans_refl : ∀ {y z : K.Realization}
        (p : Path.Homotopic.Quotient (K.vertex u) z) (h : y = z),
        (p.cast rfl h).trans ((Path.Homotopic.Quotient.refl z).cast h rfl) = p := by
      rintro y z p rfl
      simp
    have hfinish : ∀ (a b : unitInterval) (ha0 : a = 0) (hb1 : b = 1)
        (ha : K.vertex u = γ a) (hb : γ b = K.vertex (c ⟨n - 1, hlast_lt⟩)),
        (Path.Homotopic.Quotient.mk ((γ.subpath a b).cast ha rfl)).trans
          (Path.Homotopic.Quotient.mk
            ((Path.refl (K.vertex (c ⟨n - 1, hlast_lt⟩))).cast hb rfl)) =
          Path.Homotopic.Quotient.mk γ := by
      rintro a b rfl rfl ha hb
      rw [Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.subpath_zero_one,
        Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.mk_cast,
        Path.Homotopic.Quotient.mk_refl]
      exact hcast_trans_refl (Path.Homotopic.Quotient.mk γ) hb
    rw [hseg_refl, Path.Homotopic.Quotient.mk_trans]
    exact hfinish (t 0) (t ⟨n - 1 + 1, Nat.succ_lt_succ hlast_lt⟩)
      ht0 (by rw [hfin_last, htn]) hstart.symm hend
  exact hLHS.symm

/-- `K.Realization` is path-connected if and only if the `1`-skeleton graph `K.oneSkeleton` is
connected. -/
theorem pathConnectedSpace_realization_iff_connected (K : AbstractSimplicialComplex ι) :
    PathConnectedSpace K.Realization ↔ K.oneSkeleton.Connected := by
  constructor
  · intro hpc
    let _ := hpc
    obtain ⟨x₀⟩ := hpc.nonempty
    obtain ⟨v₀, _⟩ := K.isRelLowerSet_faces.prop_of_mem (K.support_mem x₀)
    refine { preconnected := fun u v ↦ ?_, nonempty := ⟨v₀⟩ }
    obtain ⟨w, _⟩ := K.exists_walkPath_homotopic
      (PathConnectedSpace.somePath (K.vertex u) (K.vertex v))
    exact ⟨w⟩
  · intro hconn
    obtain ⟨v₀⟩ := hconn.nonempty
    refine ⟨⟨K.vertex v₀⟩, fun x y ↦ ?_⟩
    obtain ⟨u, hu⟩ := K.isRelLowerSet_faces.prop_of_mem (K.support_mem x)
    obtain ⟨v, hv⟩ := K.isRelLowerSet_faces.prop_of_mem (K.support_mem y)
    obtain ⟨w⟩ := hconn.preconnected u v
    have hx : x ∈ K.openStarRealization u :=
      K.mem_openStarRealization_iff_mem_support.mpr hu
    have hy : y ∈ K.openStarRealization v :=
      K.mem_openStarRealization_iff_mem_support.mpr hv
    exact ⟨((K.starVertexSegment x u hx).trans (K.walkPath w)).trans
      (K.starVertexSegment y v hy).symm⟩

/-- **Combinatorial edge-loop criterion for simple connectivity.** If `K.oneSkeleton` is connected
and every closed walk in `K.oneSkeleton` based at `v₀` induces a nullhomotopic loop in
`K.Realization`, then `K.Realization` is simply connected. -/
theorem simplyConnectedSpace_realization_of_forall_walk_homotopic
    (K : AbstractSimplicialComplex ι) (hconn : K.oneSkeleton.Connected) (v₀ : ι)
    (hloops : ∀ w : K.oneSkeleton.Walk v₀ v₀,
      (K.walkPath w).Homotopic (Path.refl (K.vertex v₀))) :
    SimplyConnectedSpace K.Realization := by
  have hpc : PathConnectedSpace K.Realization :=
    K.pathConnectedSpace_realization_iff_connected.mpr hconn
  let _ := hpc
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨hpc, fun x γ ↦ ?_⟩
  let α : Path (K.vertex v₀) x := PathConnectedSpace.somePath (K.vertex v₀) x
  refine Path.Homotopic.of_conj_nullhomotopic (α := α) ?_
  obtain ⟨w, hw⟩ := K.exists_walkPath_homotopic ((α.trans γ).trans α.symm)
  exact hw.trans (hloops w)

/-- `K.Realization` is simply connected if and only if `K.oneSkeleton` is connected and every
closed walk based at `v₀` realizes to a nullhomotopic loop. -/
theorem simplyConnectedSpace_realization_iff_forall_walk_homotopic
    (K : AbstractSimplicialComplex ι) (v₀ : ι) :
    SimplyConnectedSpace K.Realization ↔
      K.oneSkeleton.Connected ∧
        ∀ w : K.oneSkeleton.Walk v₀ v₀,
          (K.walkPath w).Homotopic (Path.refl (K.vertex v₀)) := by
  constructor
  · intro hsc
    rw [simply_connected_iff_loops_nullhomotopic] at hsc
    exact ⟨K.pathConnectedSpace_realization_iff_connected.mp hsc.1,
      fun w ↦ hsc.2 (K.vertex v₀) (K.walkPath w)⟩
  · exact fun ⟨hconn, hloops⟩ ↦
      K.simplyConnectedSpace_realization_of_forall_walk_homotopic hconn v₀ hloops

end WalkApproximation

/-! ### 4. Simplicial Seifert–van Kampen and Concrete Simplex Witnesses -/

section SimplicialVanKampen
variable {ι : Type u}

/-- The open simplicial neighborhood `K.openSimplicialNeighborhood P` is homotopy equivalent to
the subpolyhedron `{y : K.Realization // y.1.support ∈ P}` via inclusion and open simplicial
neighborhood retraction. -/
noncomputable def openSimplicialNeighborhoodHomotopyEquiv'
    (K : AbstractSimplicialComplex ι) (P : PreAbstractSimplicialComplex ι) :
    {y : K.Realization // y.1.support ∈ P} ≃ₕ K.openSimplicialNeighborhood P where
  toFun := ContinuousMap.inclusion (K.setOf_support_mem_subset_openSimplicialNeighborhood P)
  invFun := K.openSimplicialNeighborhoodRetraction P
  left_inv := by
    have hid : (K.openSimplicialNeighborhoodRetraction P).comp
        (ContinuousMap.inclusion (K.setOf_support_mem_subset_openSimplicialNeighborhood P)) =
        ContinuousMap.id _ :=
      ContinuousMap.ext fun y ↦ K.openSimplicialNeighborhoodRetraction_inclusion P y
    rw [hid]
    exact ContinuousMap.Homotopic.refl _
  right_inv := ⟨(K.openSimplicialNeighborhoodDeformation P).toHomotopy.symm⟩

/-- Definitional expansion of `openSimplicialNeighborhoodHomotopyEquiv` giving its inclusion and
retraction maps. -/
theorem openSimplicialNeighborhoodHomotopyEquiv_def
    (K : AbstractSimplicialComplex ι) (P : PreAbstractSimplicialComplex ι) :
    (K.openSimplicialNeighborhoodHomotopyEquiv' P).toFun =
        ContinuousMap.inclusion (K.setOf_support_mem_subset_openSimplicialNeighborhood P) ∧
      (K.openSimplicialNeighborhoodHomotopyEquiv' P).invFun =
        K.openSimplicialNeighborhoodRetraction P :=
  ⟨rfl, rfl⟩

@[simp, grind =]
theorem openSimplicialNeighborhoodHomotopyEquiv_toFun
    (K : AbstractSimplicialComplex ι) (P : PreAbstractSimplicialComplex ι) :
    (K.openSimplicialNeighborhoodHomotopyEquiv' P).toFun =
      ContinuousMap.inclusion (K.setOf_support_mem_subset_openSimplicialNeighborhood P) :=
  (rfl)

@[simp, grind =]
theorem openSimplicialNeighborhoodHomotopyEquiv_invFun
    (K : AbstractSimplicialComplex ι) (P : PreAbstractSimplicialComplex ι) :
    (K.openSimplicialNeighborhoodHomotopyEquiv' P).invFun =
      K.openSimplicialNeighborhoodRetraction P :=
  (rfl)

private noncomputable def argmaxSupport (K : AbstractSimplicialComplex ι) (y : K.Realization) :
    Finset ι := by
  classical
  exact y.1.support.filter fun v ↦ ∀ w : ι, y.1 w ≤ y.1 v

private lemma argmaxSupport_spec (K : AbstractSimplicialComplex ι) (y : K.Realization) :
    (K.argmaxSupport y).Nonempty ∧ K.argmaxSupport y ⊆ y.1.support ∧
      ∀ v : ι, v ∈ K.argmaxSupport y ↔ ∀ w : ι, y.1 w ≤ y.1 v := by
  classical
  have hne : y.1.support.Nonempty := K.isRelLowerSet_faces.prop_of_mem (K.support_mem y)
  obtain ⟨v₀, hv₀, hmax⟩ := y.1.support.exists_max_image (fun v ↦ y.1 v) hne
  have hv₀_pos : 0 < y.1 v₀ := Realization.pos_of_mem_support K y hv₀
  have hv₀_all : ∀ w : ι, y.1 w ≤ y.1 v₀ := by
    intro w
    by_cases hw : w ∈ y.1.support
    · exact hmax w hw
    · rw [Finsupp.notMem_support_iff.mp hw]
      exact hv₀_pos.le
  refine ⟨⟨v₀, ?_⟩, Finset.filter_subset _ _, fun v ↦ ?_⟩
  · change v₀ ∈ y.1.support.filter _
    exact Finset.mem_filter.mpr ⟨hv₀, hv₀_all⟩
  · change v ∈ y.1.support.filter _ ↔ _
    rw [Finset.mem_filter]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    exact Finsupp.mem_support_iff.mpr (hv₀_pos.trans_le (h v₀)).ne'

private lemma mem_openSimplicialNeighborhood_iff_argmaxSupport
    (K : AbstractSimplicialComplex ι) (P : PreAbstractSimplicialComplex ι) (y : K.Realization) :
    y ∈ K.openSimplicialNeighborhood P ↔ K.argmaxSupport y ∈ P := by
  obtain ⟨_, _, hiff⟩ := K.argmaxSupport_spec y
  rw [K.mem_openSimplicialNeighborhood_iff]
  constructor
  · rintro ⟨σ, hσP, hσ⟩
    have hEq : σ = K.argmaxSupport y := by
      ext v
      exact (hσ v).trans (hiff v).symm
    exact hEq ▸ hσP
  · exact fun hP ↦ ⟨K.argmaxSupport y, hP, hiff⟩

/-- Open simplicial neighborhoods commute with binary intersections of precomplexes. -/
theorem openSimplicialNeighborhood_inf (K : AbstractSimplicialComplex ι)
    (P₁ P₂ : PreAbstractSimplicialComplex ι) :
    K.openSimplicialNeighborhood (P₁ ⊓ P₂) =
      K.openSimplicialNeighborhood P₁ ∩ K.openSimplicialNeighborhood P₂ := by
  ext y
  simp only [Set.mem_inter_iff, K.mem_openSimplicialNeighborhood_iff_argmaxSupport]
  rfl

/-- Open simplicial neighborhoods commute with binary unions (`⊔`) of precomplexes. -/
theorem openSimplicialNeighborhood_sup (K : AbstractSimplicialComplex ι)
    (P₁ P₂ : PreAbstractSimplicialComplex ι) :
    K.openSimplicialNeighborhood (P₁ ⊔ P₂) =
      K.openSimplicialNeighborhood P₁ ∪ K.openSimplicialNeighborhood P₂ := by
  ext y
  simp only [Set.mem_union, K.mem_openSimplicialNeighborhood_iff_argmaxSupport]
  rfl

/-- **Simplicial Seifert–van Kampen for simply connected subcomplexes.** If two precomplexes
`P₁, P₂` satisfy `P₁ ⊔ P₂ = K.toPreAbstractSimplicialComplex`, their subpolyhedra inside
`K.Realization` are simply connected, and the intersection subpolyhedron is path-connected, then
`K.Realization` is simply connected. -/
theorem simplyConnectedSpace_realization_of_sup (K : AbstractSimplicialComplex ι)
    (P₁ P₂ : PreAbstractSimplicialComplex ι)
    (hsup : P₁ ⊔ P₂ = K.toPreAbstractSimplicialComplex)
    (h₁ : SimplyConnectedSpace {y : K.Realization // y.1.support ∈ P₁})
    (h₂ : SimplyConnectedSpace {y : K.Realization // y.1.support ∈ P₂})
    (h₁₂ : PathConnectedSpace {y : K.Realization // y.1.support ∈ P₁ ⊓ P₂}) :
    SimplyConnectedSpace K.Realization := by
  let U₁ := K.openSimplicialNeighborhood P₁
  let U₂ := K.openSimplicialNeighborhood P₂
  have hsc₁ : SimplyConnectedSpace U₁ :=
    (K.openSimplicialNeighborhoodHomotopyEquiv' P₁).simplyConnectedSpace_iff.mp h₁
  have hsc₂ : SimplyConnectedSpace U₂ :=
    (K.openSimplicialNeighborhoodHomotopyEquiv' P₂).simplyConnectedSpace_iff.mp h₂
  have hpc₁₂ : PathConnectedSpace (K.openSimplicialNeighborhood (P₁ ⊓ P₂)) :=
    (pathConnectedSpace_iff_of_homotopyEquiv
      (K.openSimplicialNeighborhoodHomotopyEquiv' (P₁ ⊓ P₂))).mp h₁₂
  have hinter : IsPathConnected (U₁ ∩ U₂) := by
    rw [← K.openSimplicialNeighborhood_inf P₁ P₂, isPathConnected_iff_pathConnectedSpace]
    exact hpc₁₂
  have hcover : interior U₁ ∪ interior U₂ = Set.univ := by
    rw [(K.isOpen_openSimplicialNeighborhood P₁).interior_eq,
      (K.isOpen_openSimplicialNeighborhood P₂).interior_eq,
      ← K.openSimplicialNeighborhood_sup P₁ P₂, hsup]
    apply Set.eq_univ_of_forall
    intro y
    rw [K.mem_openSimplicialNeighborhood_iff_argmaxSupport]
    obtain ⟨hne, hsub, _⟩ := K.argmaxSupport_spec y
    exact K.isRelLowerSet_faces.mem_of_le (K.support_mem y) hsub hne
  let _ := hsc₁; let _ := hsc₂
  exact TauCeti.simplyConnectedSpace_of_interior_union hcover hinter

/-- **Simplicial Seifert–van Kampen (`PreAbstractSimplicialComplex.Realization` form).** -/
theorem simplyConnectedSpace_realization_of_sup_realization (K : AbstractSimplicialComplex ι)
    (P₁ P₂ : PreAbstractSimplicialComplex ι)
    (hsup : P₁ ⊔ P₂ = K.toPreAbstractSimplicialComplex)
    (h₁ : SimplyConnectedSpace P₁.Realization)
    (h₂ : SimplyConnectedSpace P₂.Realization)
    (h₁₂ : PathConnectedSpace (P₁ ⊓ P₂).Realization) :
    SimplyConnectedSpace K.Realization := by
  have hP₁ : P₁ ≤ K.toPreAbstractSimplicialComplex := hsup ▸ le_sup_left
  have hP₂ : P₂ ≤ K.toPreAbstractSimplicialComplex := hsup ▸ le_sup_right
  have hP₁₂ : P₁ ⊓ P₂ ≤ K.toPreAbstractSimplicialComplex := inf_le_left.trans hP₁
  exact K.simplyConnectedSpace_realization_of_sup P₁ P₂ hsup
    ((PreAbstractSimplicialComplex.Realization.homeomorphSubtype P₁ hP₁).toHomotopyEquiv
      |>.simplyConnectedSpace_iff.mp h₁)
    ((PreAbstractSimplicialComplex.Realization.homeomorphSubtype P₂ hP₂).toHomotopyEquiv
      |>.simplyConnectedSpace_iff.mp h₂)
    ((pathConnectedSpace_iff_of_homotopyEquiv
      (PreAbstractSimplicialComplex.Realization.homeomorphSubtype (P₁ ⊓ P₂)
        hP₁₂).toHomotopyEquiv).mp h₁₂)

/-- **Simplicial Seifert–van Kampen for induced subcomplexes `K.restrict S₁` and
`K.restrict S₂`.** -/
theorem simplyConnectedSpace_realization_of_restrict_cover (K : AbstractSimplicialComplex ι)
    (S₁ S₂ : Set ι) (hcover : ∀ σ ∈ K, (σ : Set ι) ⊆ S₁ ∨ (σ : Set ι) ⊆ S₂)
    (h₁ : SimplyConnectedSpace (K.restrict S₁).Realization)
    (h₂ : SimplyConnectedSpace (K.restrict S₂).Realization)
    (h₁₂ : PathConnectedSpace (K.restrict (S₁ ∩ S₂)).Realization) :
    SimplyConnectedSpace K.Realization := by
  let P : Set ι → PreAbstractSimplicialComplex ι := fun S ↦
    { faces := {σ ∈ K.faces | (σ : Set ι) ⊆ S}
      isRelLowerSet_faces := fun {_} ⟨hσK, hσS⟩ ↦
        ⟨K.isRelLowerSet_faces.prop_of_mem hσK, fun _ hτσ hτne ↦
          ⟨K.isRelLowerSet_faces.mem_of_le hσK hτσ hτne,
            (Finset.coe_subset.mpr hτσ).trans hσS⟩⟩ }
  have hhomeo : ∀ S : Set ι,
      (K.restrict S).Realization ≃ₜ {y : K.Realization // y.1.support ∈ P S} := fun S ↦
    (K.restrictRealizationHomeomorph S).trans
      { toFun := fun y ↦ ⟨y.1, ⟨K.support_mem y.1, y.2⟩⟩
        invFun := fun y ↦ ⟨y.1, y.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_subtype_val.subtype_mk _
        continuous_invFun := continuous_subtype_val.subtype_mk _ }
  have hsup : P S₁ ⊔ P S₂ = K.toPreAbstractSimplicialComplex := by
    ext σ
    exact ⟨fun h ↦ h.elim (fun h₁ ↦ h₁.1) (fun h₂ ↦ h₂.1),
      fun hσ ↦ (hcover σ hσ).imp (fun h₁ ↦ ⟨hσ, h₁⟩) (fun h₂ ↦ ⟨hσ, h₂⟩)⟩
  have hinf : P S₁ ⊓ P S₂ = P (S₁ ∩ S₂) := by
    ext σ
    exact ⟨fun ⟨⟨hK, h₁⟩, _, h₂⟩ ↦ ⟨hK, Set.subset_inter h₁ h₂⟩,
      fun ⟨hK, h₁₂⟩ ↦ ⟨⟨hK, h₁₂.trans Set.inter_subset_left⟩,
        ⟨hK, h₁₂.trans Set.inter_subset_right⟩⟩⟩
  refine K.simplyConnectedSpace_realization_of_sup (P S₁) (P S₂) hsup
    ((hhomeo S₁).toHomotopyEquiv.simplyConnectedSpace_iff.mp h₁)
    ((hhomeo S₂).toHomotopyEquiv.simplyConnectedSpace_iff.mp h₂) ?_
  rw [hinf]
  exact (pathConnectedSpace_iff_of_homotopyEquiv (hhomeo (S₁ ∩ S₂)).toHomotopyEquiv).mp h₁₂

end SimplicialVanKampen

section SimplexWitnesses

/-- The geometric realization of the full simplex `(⊤ : AbstractSimplicialComplex ι)` on any
nonempty vertex type `ι` is simply connected. -/
theorem simplyConnectedSpace_realization_top {ι : Type u} [Nonempty ι] :
    SimplyConnectedSpace (⊤ : AbstractSimplicialComplex ι).Realization := by
  classical
  let K : AbstractSimplicialComplex ι := ⊤
  obtain ⟨v₀⟩ := ‹Nonempty ι›
  have hconn : K.oneSkeleton.Connected := by
    rw [oneSkeleton_top]
    exact {
      preconnected := fun u v ↦ by
        by_cases h : u = v
        · subst h; exact SimpleGraph.Reachable.refl u
        · exact SimpleGraph.Adj.reachable h
      nonempty := ⟨v₀⟩ }
  let canon : ∀ u v : ι, Path (K.vertex u) (K.vertex v) := fun u v ↦
    if h : u = v then (Path.refl (K.vertex u)).cast rfl (congrArg K.vertex h.symm)
    else K.edgePath (oneSkeleton_top (ι := ι) ▸ h)
  have hwalk : ∀ {u v : ι} (w : K.oneSkeleton.Walk u v),
      (K.walkPath w).Homotopic (canon u v) := by
    intro u v w
    induction w with
    | @nil u =>
      simp only [walkPath_nil, canon, ↓reduceDIte, Path.cast_rfl_rfl]
      exact .refl _
    | @cons u m v hadj p ih =>
      rw [walkPath_cons]
      refine (Path.Homotopic.hcomp (.refl (K.edgePath hadj)) ih).trans ?_
      have hum : u ≠ m := hadj.ne
      by_cases hmv : m = v
      · subst hmv
        have hcm : canon m m = Path.refl (K.vertex m) := dite_eq_left rfl
        have hcu : canon u m = K.edgePath hadj := dite_eq_right hum
        rw [hcm, hcu]
        exact Path.Homotopic.trans_refl _
      · have hcm : canon m v = K.edgePath (oneSkeleton_top (ι := ι) ▸ hmv) := dite_eq_right hmv
        rw [hcm]
        by_cases huv : u = v
        · subst huv
          have hcu : canon u u = Path.refl (K.vertex u) := dite_eq_left rfl
          rw [hcu]
          exact K.edgePath_trans_symm_homotopic hadj
        · have hcu : canon u v = K.edgePath (oneSkeleton_top (ι := ι) ▸ huv) := dite_eq_right huv
          rw [hcu]
          exact K.edgePath_trans_homotopic_of_exists_mem hadj
            (oneSkeleton_top (ι := ι) ▸ hmv) (oneSkeleton_top (ι := ι) ▸ huv)
            ⟨{u, m, v}, Finset.insert_nonempty u {m, v}, by simp, by simp, by simp⟩
  refine K.simplyConnectedSpace_realization_of_forall_walk_homotopic hconn v₀ fun w ↦ ?_
  simpa [canon] using hwalk w

/-- Concrete benchmark: the geometric realization of the filled triangle
`(⊤ : AbstractSimplicialComplex (Fin 3))` is simply connected. -/
theorem simplyConnectedSpace_realization_top_fin_three :
    SimplyConnectedSpace (⊤ : AbstractSimplicialComplex (Fin 3)).Realization :=
  simplyConnectedSpace_realization_top

/-- Concrete sharpness witness: the geometric realization of the hollow triangle
`simplexBoundaryUniv (Fin 3)` (whose `1`-skeleton is `⊤`) is not simply connected. -/
theorem not_simplyConnectedSpace_realization_simplexBoundaryUniv_fin_three :
    ¬ SimplyConnectedSpace (simplexBoundaryUniv (Fin 3)).Realization := by
  have hEq : simplexBoundaryUniv (Fin 3) = standardSuccSimplexBoundary 1 :=
    toPreAbstractSimplicialComplex_injective <| by
      rw [simplexBoundaryUniv_toPreAbstractSimplicialComplex,
        standardSuccSimplexBoundary_toPreAbstractSimplicialComplex]
  rw [hEq]
  let e : (standardSuccSimplexBoundary 1).Realization ≃ₜ Circle :=
    (realizationStandardSuccSimplexBoundaryHomeomorphSphere 1).trans
      TauCeti.EuclideanSpace.sphereHomeomorphCircle
  rw [e.toHomotopyEquiv.simplyConnectedSpace_iff]
  exact Circle.not_simplyConnectedSpace

end SimplexWitnesses

end AbstractSimplicialComplex
