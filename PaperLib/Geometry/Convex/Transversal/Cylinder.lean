module

public import PaperLib.Geometry.Convex.Transversal.Basic
public import PaperLib.Geometry.Convex.Transversal.PlanarSlab

import PaperLib.Geometry.Convex.Plank.CubeSlice
import Mathlib.Analysis.Convex.Topology

/-!
# Cylinder Disconnection, Planar Projections, and Slab-Line Lifting in $\mathbb{R}^3$

Reusable spatial-to-planar cylinder reduction infrastructure in `EuclideanSpace ℝ (Fin 3)` and
real inner product spaces, supporting Helly-type line transversal theorems for cylinders:

- **Compact-base cylinder extraction and closure**: Minkowski sums `K + ℝ ∙ u` with compact base
  `K` and unit direction `u` are closed (`Convex.isClosed_add_spanSingleton_of_isCompact`), and any
  finite unipartite or bipartite pairwise-intersecting cylinder family contains a compact-base
  subcylinder family preserving all pairwise intersections.
- **Cylinder disconnection obstruction (`\label{lem:cylinder-disconnection-transversal}`(i))**:
  non-parallel compact-base cylinders have bounded intersection
  (`Convex.isBounded_cylinder_inter_of_spanSingleton_ne`), so `¬ IsPreconnected (A \ B)` forces
  every axial line `p + ℝ ∙ uA ⊆ A` (`p ∈ KA`) to intersect `B`.
- **Orthogonal planar projection and line lifting (`\label{lem:cylinder-disconnection-transversal}`
  (ii))**: projection `Convex.orthogonalPlaneProj` onto `(ℝ ∙ u)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)`
  preserves preconnectivity of `A \ B`, maps non-parallel cylinders onto planar closed slabs of
  width at least their intrinsic cross-sectional minimal width
  `(KA.map (orthogonalPlaneProj uA huA)).minimalWidth`, yields a unified 12-point slab piercing
  lemma covering both positive and zero minimal width, lifts ≤ 12 points to parallel lines for
  non-parallel cylinders, and pierces parallel cylinders via 1 line (pairwise intersecting) or ≤ 2
  lines (bipartite).

## Main declarations

- `Convex.spanSingleton_eq_spanSingleton_iff_of_norm_eq_one`,
  `Convex.abs_inner_lt_one_iff_spanSingleton_ne`,
  `Convex.isClosed_add_spanSingleton_of_isCompact`,
  `Convex.exists_compact_cylinder_subset_of_pairwise_nonempty`,
  `Convex.exists_compact_bipartite_cylinder_subset_of_nonempty`.
- `Convex.isBounded_cylinder_inter_of_spanSingleton_ne`,
  `Convex.isPreconnected_cylinder_diff_of_disjoint_line`,
  `Convex.exists_line_inter_of_not_isPreconnected_cylinder_diff`.
- `Convex.orthogonalPlaneEquiv`, `Convex.orthogonalPlaneProj`, `Convex.orthogonalPlaneLift`,
  `Convex.orthogonalPlaneProj_orthogonalPlaneLift`, `Convex.sub_orthogonalPlaneLift_mem_span`,
  `Convex.preimage_orthogonalPlaneProj_cylinder`,
  `Convex.isPreconnected_image_orthogonalPlaneProj_diff`,
  `Convex.exists_finset_pierce_slab_of_minimalWidth`,
  `Convex.exists_finset_lines_pierce_nonparallel_cylinders`,
  `Convex.minimalWidth_map_orthogonalPlaneProj_eq_of_spanSingleton_eq`,
  `Convex.exists_line_pierce_pairwise_parallel_cylinders`,
  `Convex.exists_two_lines_pierce_parallel_cylinders`.
- Concrete witnesses: `Convex.skewOrthoCylinders_bounded_inter_witness`,
  `Convex.parallelUnitCylinders_witness`.
-/

@[expose] public section

open Metric Set
open scoped Pointwise RealInnerProductSpace

namespace Convex

/-! ### 1. Unit direction equivalence, closedness, and compact-base reduction -/

section DirectionEquivalence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two unit vectors `u` and `v` span the same 1-dimensional subspace iff `u = v` or `u = -v`. -/
theorem spanSingleton_eq_spanSingleton_iff_of_norm_eq_one {u v : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (ℝ ∙ u : Submodule ℝ E) = ℝ ∙ v ↔ u = v ∨ u = -v := by
  constructor
  · intro heq
    have hu_mem : u ∈ ℝ ∙ v := heq ▸ Submodule.mem_span_singleton_self u
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu_mem
    have hnorm : |c| = 1 := by
      simpa [norm_smul, Real.norm_eq_abs, hv, hu] using congrArg norm hc
    rcases (abs_eq zero_le_one).mp hnorm with rfl | rfl
    · exact Or.inl (by simpa using hc.symm)
    · exact Or.inr (by simpa using hc.symm)
  · rintro (h | h)
    · rw [h]
    · rw [h, show (-v : E) = (-1 : ℝ) • v by simp]
      exact Submodule.span_singleton_smul_eq (show IsUnit (-1 : ℝ) from isUnit_one.neg) v

/-- For unit vectors `u` and `v`, `|⟪u, v⟫| < 1` iff `ℝ ∙ u ≠ ℝ ∙ v`. -/
theorem abs_inner_lt_one_iff_spanSingleton_ne {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    |⟪u, v⟫| < 1 ↔ (ℝ ∙ u : Submodule ℝ E) ≠ ℝ ∙ v := by
  rw [ne_eq, spanSingleton_eq_spanSingleton_iff_of_norm_eq_one hu hv]
  have hle : |⟪u, v⟫| ≤ 1 := by simpa [hu, hv] using abs_real_inner_le_norm u v
  rw [lt_iff_le_and_ne]
  refine ⟨fun ⟨_, hne⟩ hor ↦ ?_, fun hne ↦ ⟨hle, fun heq ↦ hne ?_⟩⟩
  · rcases hor with rfl | rfl
    · exact hne (by rw [real_inner_self_eq_norm_sq, hu, one_pow, abs_one])
    · exact hne (by rw [inner_neg_left, real_inner_self_eq_norm_sq, hv, one_pow, abs_neg, abs_one])
  · rcases (abs_eq zero_le_one).mp heq with h1 | hneg1
    · exact Or.inl ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hu hv).mp h1)
    · exact Or.inr ((inner_eq_neg_one_iff_of_norm_eq_one (𝕜 := ℝ) hu hv).mp hneg1)

/-- The Minkowski sum `K + ℝ ∙ u` of a compact set `K` and a line `ℝ ∙ u` (`‖u‖ = 1`) in a real
inner product space is closed. -/
theorem isClosed_add_spanSingleton_of_isCompact {K : Set E} (hK : IsCompact K)
    {u : E} (hu : ‖u‖ = 1) : IsClosed (K + (ℝ ∙ u : Set E)) := by
  let πu : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - (innerSL ℝ u).smulRight u
  have hπu_apply (x : E) : πu x = x - ⟪x, u⟫ • u := by
    simp [πu, real_inner_comm]
  have hπu_eq (x k : E) : πu x = πu k ↔ x - k ∈ (ℝ ∙ u : Submodule ℝ E) := by
    rw [← sub_eq_zero, ← map_sub, hπu_apply, sub_eq_zero]
    refine ⟨fun h ↦ Submodule.mem_span_singleton.mpr ⟨⟪x - k, u⟫, h.symm⟩, fun h ↦ ?_⟩
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp h
    rw [← ht, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  have hS_eq : K + (ℝ ∙ u : Set E) = πu ⁻¹' (πu '' K) := by
    ext x
    simp only [Set.mem_add, SetLike.mem_coe, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨k, hk, y, hy, rfl⟩
      refine ⟨k, hk, ((hπu_eq (k + y) k).mpr ?_).symm⟩
      simpa [add_sub_cancel_left] using hy
    · rintro ⟨k, hk, hπ⟩
      exact ⟨k, hk, x - k, (hπu_eq x k).mp hπ.symm, add_sub_cancel k x⟩
  rw [hS_eq]
  exact (hK.image πu.continuous).isClosed.preimage πu.continuous

end DirectionEquivalence

section CompactBase

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Unipartite compact-base reduction: given a finite family `F` of pairwise intersecting
cylinders in a real normed space, there exist convex bodies `K i ⊆ F i` and unit vectors `u i`
such that `K i + ℝ ∙ u i ⊆ F i` and `((K i : Set E) ∩ (K j : Set E)).Nonempty` for all `i, j`. -/
theorem exists_compact_cylinder_subset_of_pairwise_nonempty {ι : Type*} [Finite ι]
    {F : ι → Set E} (hF : ∀ i, IsCylinder (F i))
    (hinter : ∀ i j, (F i ∩ F j).Nonempty) :
    ∃ (K : ι → ConvexBody E) (u : ι → E),
      (∀ i, ‖u i‖ = 1) ∧
      (∀ i, (K i : Set E) + (ℝ ∙ u i : Set E) ⊆ F i) ∧
      (∀ i j, ((K i : Set E) ∩ (K j : Set E)).Nonempty) := by
  classical
  have := Fintype.ofFinite ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  choose u hu_norm hu_add using fun i ↦ (hF i).exists_unit_add_dir_eq
  choose z_raw hz_raw using hinter
  let z : ι → ι → E := fun i j ↦ if e i ≤ e j then z_raw i j else z_raw j i
  have hz_mem : ∀ i j, z i j ∈ F i ∧ z i j ∈ F j := fun i j ↦ by
    dsimp [z]
    split_ifs
    · exact hz_raw i j
    · exact (hz_raw j i).symm
  have hz_symm : ∀ i j, z i j = z j i := fun i j ↦ by
    dsimp [z]
    by_cases h : e i = e j
    · have hij : i = j := e.injective h
      subst hij; simp
    · rcases lt_or_gt_of_ne h with hlt | hgt
      · have hle : e i ≤ e j := hlt.le
        have hnot : ¬ e j ≤ e i := not_le.mpr hlt
        simp [hle, hnot]
      · have hnot : ¬ e i ≤ e j := not_le.mpr hgt
        have hle : e j ≤ e i := hgt.le
        simp [hnot, hle]
  let pts : ι → Finset E := fun i ↦ Finset.univ.image (z i)
  let K : ι → ConvexBody E := fun i ↦
    { carrier := convexHull ℝ (pts i : Set E)
      convex' := convex_convexHull ℝ (pts i : Set E)
      isCompact' := (pts i).finite_toSet.isCompact_convexHull ℝ
      nonempty' :=
        ⟨z i i, subset_convexHull ℝ (pts i : Set E)
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩ }
  refine ⟨K, u, hu_norm, fun i ↦ ?_, fun i j ↦ ?_⟩
  · have hK_sub : (K i : Set E) ⊆ F i := by
      change convexHull ℝ (pts i : Set E) ⊆ F i
      refine convexHull_min ?_ (hF i).convex
      intro y hy
      rw [Finset.mem_coe, Finset.mem_image] at hy
      rcases hy with ⟨j, _, rfl⟩
      exact (hz_mem i j).1
    calc (K i : Set E) + (ℝ ∙ u i : Set E) ⊆ F i + (ℝ ∙ u i : Set E) :=
          Set.add_subset_add_right hK_sub
      _ = F i := hu_add i
  · refine ⟨z i j,
      subset_convexHull ℝ (pts i : Set E)
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j))), ?_⟩
    rw [hz_symm i j]
    exact subset_convexHull ℝ (pts j : Set E)
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

/-- Bipartite compact-base reduction: given nonempty finite families `A : ι₁ → Set E` and
`B : ι₂ → Set E` of cylinders with `(A i ∩ B j).Nonempty` for all `i, j`, there exist convex bodies
`KA i ⊆ A i`, `KB j ⊆ B j` and unit vectors `uA i`, `uB j` such that `KA i + ℝ ∙ uA i ⊆ A i`,
`KB j + ℝ ∙ uB j ⊆ B j`, and `((KA i : Set E) ∩ (KB j : Set E)).Nonempty` for all `i, j`. -/
theorem exists_compact_bipartite_cylinder_subset_of_nonempty {ι₁ ι₂ : Type*}
    [Finite ι₁] [Finite ι₂] [Nonempty ι₁] [Nonempty ι₂]
    {A : ι₁ → Set E} {B : ι₂ → Set E}
    (hA : ∀ i, IsCylinder (A i)) (hB : ∀ j, IsCylinder (B j))
    (hAB : ∀ i j, (A i ∩ B j).Nonempty) :
    ∃ (KA : ι₁ → ConvexBody E) (uA : ι₁ → E) (KB : ι₂ → ConvexBody E) (uB : ι₂ → E),
      (∀ i, ‖uA i‖ = 1) ∧ (∀ j, ‖uB j‖ = 1) ∧
      (∀ i, (KA i : Set E) + (ℝ ∙ uA i : Set E) ⊆ A i) ∧
      (∀ j, (KB j : Set E) + (ℝ ∙ uB j : Set E) ⊆ B j) ∧
      (∀ i j, ((KA i : Set E) ∩ (KB j : Set E)).Nonempty) := by
  classical
  have := Fintype.ofFinite ι₁
  have := Fintype.ofFinite ι₂
  choose uA huA_norm huA_add using fun i ↦ (hA i).exists_unit_add_dir_eq
  choose uB huB_norm huB_add using fun j ↦ (hB j).exists_unit_add_dir_eq
  choose z hz using hAB
  let ptsA : ι₁ → Finset E := fun i ↦ Finset.univ.image (fun j ↦ z i j)
  let ptsB : ι₂ → Finset E := fun j ↦ Finset.univ.image (fun i ↦ z i j)
  let KA : ι₁ → ConvexBody E := fun i ↦
    { carrier := convexHull ℝ (ptsA i : Set E)
      convex' := convex_convexHull ℝ (ptsA i : Set E)
      isCompact' := (ptsA i).finite_toSet.isCompact_convexHull ℝ
      nonempty' := by
        obtain ⟨j₀⟩ := (inferInstance : Nonempty ι₂)
        exact ⟨z i j₀, subset_convexHull ℝ (ptsA i : Set E)
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j₀)))⟩ }
  let KB : ι₂ → ConvexBody E := fun j ↦
    { carrier := convexHull ℝ (ptsB j : Set E)
      convex' := convex_convexHull ℝ (ptsB j : Set E)
      isCompact' := (ptsB j).finite_toSet.isCompact_convexHull ℝ
      nonempty' := by
        obtain ⟨i₀⟩ := (inferInstance : Nonempty ι₁)
        exact ⟨z i₀ j, subset_convexHull ℝ (ptsB j : Set E)
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i₀)))⟩ }
  refine ⟨KA, uA, KB, uB, huA_norm, huB_norm, fun i ↦ ?_, fun j ↦ ?_, fun i j ↦ ?_⟩
  · have hsub : (KA i : Set E) ⊆ A i := by
      refine convexHull_min (fun y hy ↦ ?_) (hA i).convex
      rw [Finset.mem_coe, Finset.mem_image] at hy
      rcases hy with ⟨j, _, rfl⟩
      exact (hz i j).1
    exact (Set.add_subset_add_right hsub).trans_eq (huA_add i)
  · have hsub : (KB j : Set E) ⊆ B j := by
      refine convexHull_min (fun y hy ↦ ?_) (hB j).convex
      rw [Finset.mem_coe, Finset.mem_image] at hy
      rcases hy with ⟨i, _, rfl⟩
      exact (hz i j).2
    exact (Set.add_subset_add_right hsub).trans_eq (huB_add j)
  · exact ⟨z i j,
      subset_convexHull ℝ (ptsA i : Set E)
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j))),
      subset_convexHull ℝ (ptsB j : Set E)
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩

end CompactBase

/-! ### 2. Spatial cylinder disconnection (`\label{lem:cylinder-disconnection-transversal}`(i)) -/

section Disconnection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two non-parallel compact-base cylinders have bounded intersection in any real inner product
space. -/
theorem isBounded_cylinder_inter_of_spanSingleton_ne (KA KB : ConvexBody E) {uA uB : E}
    (huA : ‖uA‖ = 1) (huB : ‖uB‖ = 1) (hne : (ℝ ∙ uA : Submodule ℝ E) ≠ ℝ ∙ uB) :
    Bornology.IsBounded (((KA : Set E) + (ℝ ∙ uA : Set E)) ∩
      ((KB : Set E) + (ℝ ∙ uB : Set E))) := by
  obtain ⟨RA, hRA_pos, hRA⟩ := KA.isBounded.subset_closedBall_lt (0 : ℝ) (0 : E)
  obtain ⟨RB, hRB_pos, hRB⟩ := KB.isBounded.subset_closedBall_lt (0 : ℝ) (0 : E)
  have hlt : |⟪uA, uB⟫| < 1 := (abs_inner_lt_one_iff_spanSingleton_ne huA huB).mpr hne
  set c : ℝ := ⟪uA, uB⟫
  have hc2 : 0 < 1 - c ^ 2 := by
    have : c ^ 2 < 1 := by simpa [sq_abs] using pow_lt_pow_left₀ hlt (abs_nonneg c) two_ne_zero
    linarith
  set M : ℝ := 4 * (RA + RB) / (1 - c ^ 2)
  refine (Metric.isBounded_iff_subset_closedBall (0 : E)).mpr ⟨RA + M, fun x ⟨hxA, hxB⟩ ↦ ?_⟩
  rcases hxA with ⟨kA, hkA, vA, hvA, hxkA⟩
  rcases hxB with ⟨kB, hkB, vB, hvB, hxkB⟩
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp (SetLike.mem_coe.mp hvA)
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp (SetLike.mem_coe.mp hvB)
  have hkA_norm : ‖kA‖ ≤ RA := by simpa [Metric.mem_closedBall, dist_zero_right] using hRA hkA
  have hkB_norm : ‖kB‖ ≤ RB := by simpa [Metric.mem_closedBall, dist_zero_right] using hRB hkB
  have h1A : ⟪x, uA⟫ = ⟪kA, uA⟫ + s := by
    rw [← hxkA, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, huA, one_pow,
      mul_one]
  have h1B : ⟪x, uB⟫ = ⟪kA, uB⟫ + s * c := by
    rw [← hxkA, inner_add_left, real_inner_smul_left]
  have h2A : ⟪x, uA⟫ = ⟪kB, uA⟫ + t * c := by
    rw [← hxkB, inner_add_left, real_inner_smul_left, real_inner_comm uA uB]
  have h2B : ⟪x, uB⟫ = ⟪kB, uB⟫ + t := by
    rw [← hxkB, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, huB, one_pow,
      mul_one]
  have hs_id : s * (1 - c ^ 2) = (⟪kB, uA⟫ - c * ⟪kB, uB⟫) - (⟪kA, uA⟫ - c * ⟪kA, uB⟫) := by
    rw [h1A] at h2A
    rw [h1B] at h2B
    linear_combination h2A - c * h2B
  have hinner_bd (k u : E) (hk : ‖k‖ ≤ RA + RB) (hu : ‖u‖ = 1) :
      |⟪k, u⟫| ≤ RA + RB := by
    calc |⟪k, u⟫| ≤ ‖k‖ * ‖u‖ := abs_real_inner_le_norm k u
      _ ≤ (RA + RB) * 1 := mul_le_mul hk hu.le (norm_nonneg u) (by linarith)
      _ = RA + RB := mul_one _
  have hc_le : |c| ≤ 1 := hlt.le
  have hcomb_bd (k : E) (hk : ‖k‖ ≤ RA + RB) : |⟪k, uA⟫ - c * ⟪k, uB⟫| ≤ 2 * (RA + RB) := by
    calc |⟪k, uA⟫ - c * ⟪k, uB⟫| ≤ |⟪k, uA⟫| + |c * ⟪k, uB⟫| := abs_sub _ _
      _ ≤ (RA + RB) + |c| * |⟪k, uB⟫| := by
          rw [abs_mul]; gcongr; exact hinner_bd k uA hk huA
      _ ≤ (RA + RB) + 1 * (RA + RB) := by
          gcongr; exact hinner_bd k uB hk huB
      _ = 2 * (RA + RB) := by ring
  have h_abs_s_mul : |s| * (1 - c ^ 2) ≤ 4 * (RA + RB) := by
    rw [← abs_of_pos hc2, ← abs_mul, hs_id]
    calc |(⟪kB, uA⟫ - c * ⟪kB, uB⟫) - (⟪kA, uA⟫ - c * ⟪kA, uB⟫)|
        ≤ |⟪kB, uA⟫ - c * ⟪kB, uB⟫| + |⟪kA, uA⟫ - c * ⟪kA, uB⟫| := abs_sub _ _
      _ ≤ 2 * (RA + RB) + 2 * (RA + RB) :=
          add_le_add (hcomb_bd kB (by linarith)) (hcomb_bd kA (by linarith))
      _ = 4 * (RA + RB) := by ring
  have h_abs_s : |s| ≤ M := (le_div_iff₀ hc2).mpr h_abs_s_mul
  rw [Metric.mem_closedBall, dist_zero_right, ← hxkA]
  calc ‖kA + s • uA‖ ≤ ‖kA‖ + ‖s • uA‖ := norm_add_le _ _
    _ = ‖kA‖ + |s| := by rw [norm_smul, Real.norm_eq_abs, huA, mul_one]
    _ ≤ RA + M := add_le_add hkA_norm h_abs_s

/-- If `A = KA + ℝ ∙ uA` and `B = KB + ℝ ∙ uB` are non-parallel compact-base cylinders and some
axial line `p + ℝ ∙ uA` (`p ∈ KA`) avoids `B`, then `A \ B` is preconnected. -/
theorem isPreconnected_cylinder_diff_of_disjoint_line (KA KB : ConvexBody E) {uA uB : E}
    (huA : ‖uA‖ = 1) (huB : ‖uB‖ = 1) (hne : (ℝ ∙ uA : Submodule ℝ E) ≠ ℝ ∙ uB)
    {p : E} (hp : p ∈ (KA : Set E))
    (hdisj : ((AffineSubspace.mk' p (ℝ ∙ uA) : Set E) ∩
      ((KB : Set E) + (ℝ ∙ uB : Set E))) = ∅) :
    IsPreconnected (((KA : Set E) + (ℝ ∙ uA : Set E)) \ ((KB : Set E) + (ℝ ∙ uB : Set E))) := by
  let A : Set E := (KA : Set E) + (ℝ ∙ uA : Set E)
  let B : Set E := (KB : Set E) + (ℝ ∙ uB : Set E)
  let W : Set E := A \ B
  have hB_conv : Convex ℝ B := KB.convex.add (ℝ ∙ uB).convex
  obtain ⟨R₀, hR₀_pos, hR₀⟩ :=
    (isBounded_cylinder_inter_of_spanSingleton_ne KA KB huA huB hne).subset_closedBall_lt
      (0 : ℝ) (0 : E)
  obtain ⟨RA, hRA_pos, hRA⟩ := KA.isBounded.subset_closedBall_lt (0 : ℝ) (0 : E)
  let M : ℝ := R₀ + RA + 1
  have hM_pos : 0 < M := by positivity
  have hout_notB : ∀ {k : E} {τ : ℝ}, k ∈ (KA : Set E) → M ≤ |τ| → k + τ • uA ∉ B := by
    intro k τ hk hτ hmemB
    have hmemA : k + τ • uA ∈ A := ⟨k, hk, τ • uA, Submodule.mem_span_singleton.mpr ⟨τ, rfl⟩, rfl⟩
    have hnorm : ‖k + τ • uA‖ ≤ R₀ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ ⟨hmemA, hmemB⟩
    have hk_norm : ‖k‖ ≤ RA := by simpa [Metric.mem_closedBall, dist_zero_right] using hRA hk
    have htri : |τ| ≤ ‖k + τ • uA‖ + ‖k‖ := by
      calc |τ| = ‖τ • uA‖ := by rw [norm_smul, Real.norm_eq_abs, huA, mul_one]
        _ = ‖(k + τ • uA) - k‖ := by simp
        _ ≤ ‖k + τ • uA‖ + ‖k‖ := norm_sub_le _ _
    linarith
  have hline_notB : ∀ s : ℝ, p + s • uA ∉ B := fun s hsB ↦ by
    have hsL : p + s • uA ∈ (AffineSubspace.mk' p (ℝ ∙ uA) : Set E) := by
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left]
      exact Submodule.mem_span_singleton.mpr ⟨s, rfl⟩
    exact Set.eq_empty_iff_forall_notMem.mp hdisj _ ⟨hsL, hsB⟩
  let w₀ : E := p + M • uA
  have hw₀W : w₀ ∈ W := ⟨⟨p, hp, M • uA, Submodule.mem_span_singleton.mpr ⟨M, rfl⟩, rfl⟩,
    hline_notB M⟩
  have h_all_in : ∀ O : Set E, (∀ {a b : E}, segment ℝ a b ⊆ W → a ∈ O → b ∈ O) →
      w₀ ∈ O → W ⊆ O := by
    intro O hseg hw₀O x hxW
    rcases hxW with ⟨⟨k, hk, vk, hvk, rfl⟩, hxB⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp (SetLike.mem_coe.mp hvk)
    change k + t • uA ∉ B at hxB
    let wm : E := p - M • uA
    have hseg_line : segment ℝ w₀ wm ⊆ W := by
      rintro y ⟨α, β, hα, hβ, hαβ, rfl⟩
      have hy_eq : α • w₀ + β • wm = p + ((α - β) * M) • uA := by
        dsimp only [w₀, wm]
        rw [smul_add, smul_sub, smul_smul, smul_smul]
        have hp_eq : α • p + β • p = p := by rw [← add_smul, hαβ, one_smul]
        calc α • p + (α * M) • uA + (β • p - (β * M) • uA)
            = (α • p + β • p) + (α * M - β * M) • uA := by
              rw [sub_smul]; abel
          _ = p + ((α - β) * M) • uA := by rw [hp_eq]; congr 2; ring
      rw [hy_eq]
      exact ⟨⟨p, hp, _, Submodule.mem_span_singleton.mpr ⟨(α - β) * M, rfl⟩, rfl⟩,
        hline_notB _⟩
    have hwmO : wm ∈ O := hseg hseg_line hw₀O
    have hseg_cap : ∀ {σ : ℝ}, M ≤ |σ| → segment ℝ (p + σ • uA) (k + σ • uA) ⊆ W := by
      intro σ hσ y ⟨α, β, hα, hβ, hαβ, hy⟩
      have hy_eq : y = (α • p + β • k) + σ • uA := by
        rw [← hy, smul_add, smul_add]
        have hσ_eq : α • (σ • uA) + β • (σ • uA) = σ • uA := by
          rw [← add_smul, hαβ, one_smul]
        calc α • p + α • (σ • uA) + (β • k + β • (σ • uA))
            = (α • p + β • k) + (α • (σ • uA) + β • (σ • uA)) := by abel
          _ = (α • p + β • k) + σ • uA := by rw [hσ_eq]
      have hk_conv : α • p + β • k ∈ (KA : Set E) := KA.convex hp hk hα hβ hαβ
      rw [hy_eq]
      exact ⟨⟨α • p + β • k, hk_conv, _, Submodule.mem_span_singleton.mpr ⟨σ, rfl⟩, rfl⟩,
        hout_notB hk_conv hσ⟩
    have hkPlusO : k + M • uA ∈ O := hseg (hseg_cap (by rw [abs_of_pos hM_pos])) hw₀O
    have hkMinusO : k + (-M) • uA ∈ O :=
      hseg (hseg_cap (by rw [abs_neg, abs_of_pos hM_pos]))
        (by simpa [wm, sub_eq_add_neg, neg_smul] using hwmO)
    by_cases hsegP : segment ℝ (k + M • uA) (k + t • uA) ⊆ W
    · exact hseg hsegP hkPlusO
    · by_cases hsegM : segment ℝ (k + (-M) • uA) (k + t • uA) ⊆ W
      · exact hseg hsegM hkMinusO
      · exfalso
        have hmem_seg_A : ∀ {s₀ : ℝ}, segment ℝ (k + s₀ • uA) (k + t • uA) ⊆ A := by
          rintro s₀ y ⟨α, β, _, _, hαβ, rfl⟩
          have hy_eq : α • (k + s₀ • uA) + β • (k + t • uA) = k + (α * s₀ + β * t) • uA := by
            rw [smul_add, smul_add, smul_smul, smul_smul]
            have hk_eq : α • k + β • k = k := by rw [← add_smul, hαβ, one_smul]
            calc α • k + (α * s₀) • uA + (β • k + (β * t) • uA)
                = (α • k + β • k) + ((α * s₀) • uA + (β * t) • uA) := by abel
              _ = k + (α * s₀ + β * t) • uA := by rw [hk_eq, ← add_smul]
          rw [hy_eq]
          exact ⟨k, hk, _, Submodule.mem_span_singleton.mpr ⟨α * s₀ + β * t, rfl⟩, rfl⟩
        rw [Set.not_subset] at hsegP hsegM
        obtain ⟨y₁, hy₁_seg, hy₁W⟩ := hsegP
        obtain ⟨y₂, hy₂_seg, hy₂W⟩ := hsegM
        have hy₁B : y₁ ∈ B := by
          by_contra h
          exact hy₁W ⟨hmem_seg_A hy₁_seg, h⟩
        have hy₂B : y₂ ∈ B := by
          by_contra h
          exact hy₂W ⟨hmem_seg_A hy₂_seg, h⟩
        rcases hy₁_seg with ⟨α₁, β₁, hα₁, hβ₁, hαβ₁, hy₁_eq⟩
        rcases hy₂_seg with ⟨α₂, β₂, hα₂, hβ₂, hαβ₂, hy₂_eq⟩
        let τ₁ : ℝ := α₁ * M + β₁ * t
        let τ₂ : ℝ := α₂ * (-M) + β₂ * t
        have hy₁_param : y₁ = k + τ₁ • uA := by
          rw [← hy₁_eq, smul_add, smul_add, smul_smul, smul_smul]
          have hk_eq : α₁ • k + β₁ • k = k := by rw [← add_smul, hαβ₁, one_smul]
          calc α₁ • k + (α₁ * M) • uA + (β₁ • k + (β₁ * t) • uA)
              = (α₁ • k + β₁ • k) + (α₁ * M + β₁ * t) • uA := by rw [add_smul]; abel
            _ = k + τ₁ • uA := by rw [hk_eq]
        have hy₂_param : y₂ = k + τ₂ • uA := by
          rw [← hy₂_eq, smul_add, smul_add, smul_smul, smul_smul]
          have hk_eq : α₂ • k + β₂ • k = k := by rw [← add_smul, hαβ₂, one_smul]
          calc α₂ • k + (α₂ * -M) • uA + (β₂ • k + (β₂ * t) • uA)
              = (α₂ • k + β₂ • k) + (α₂ * -M + β₂ * t) • uA := by rw [add_smul]; abel
            _ = k + τ₂ • uA := by rw [hk_eq]
        have hτ₁_bd : |τ₁| < M := by
          by_contra! hle; exact hout_notB hk hle (hy₁_param ▸ hy₁B)
        have hτ₂_bd : |τ₂| < M := by
          by_contra! hle; exact hout_notB hk hle (hy₂_param ▸ hy₂B)
        have ht_in : |t| < M := by
          rcases abs_lt.mp hτ₁_bd with ⟨h1lo, h1hi⟩
          rcases abs_lt.mp hτ₂_bd with ⟨h2lo, h2hi⟩
          have hβ₁_pos : 0 < β₁ := by
            rcases eq_or_lt_of_le hβ₁ with h0 | hpos
            · exfalso; have hα1 : α₁ = 1 := by linarith
              dsimp only [τ₁] at h1hi; rw [hα1, ← h0, one_mul, zero_mul, add_zero] at h1hi
              linarith
            · exact hpos
          have hβ₂_pos : 0 < β₂ := by
            rcases eq_or_lt_of_le hβ₂ with h0 | hpos
            · exfalso; have hα2 : α₂ = 1 := by linarith
              dsimp only [τ₂] at h2lo; rw [hα2, ← h0, one_mul, zero_mul, add_zero] at h2lo
              linarith
            · exact hpos
          have ht_lt_M : t < M := by
            nlinarith [show τ₁ < M from h1hi, show α₁ * M + β₁ * t = τ₁ from rfl]
          have hnegM_lt_t : -M < t := by
            nlinarith [show -M < τ₂ from h2lo, show α₂ * (-M) + β₂ * t = τ₂ from rfl]
          exact abs_lt.mpr ⟨hnegM_lt_t, ht_lt_M⟩
        have ht_gt_τ₂ : τ₂ < t := by
          have hnegM_lt_t : -M < t := (abs_lt.mp ht_in).1
          rcases eq_or_lt_of_le hα₂ with rfl | hα₂_pos
          · exfalso; have hβ1 : β₂ = 1 := by linarith
            rw [show τ₂ = t by dsimp only [τ₂]; rw [hβ1]; ring] at hy₂_param
            exact hxB (hy₂_param ▸ hy₂B)
          · dsimp only [τ₂]; nlinarith
        have hτ₁_gt_t : t < τ₁ := by
          have ht_lt_M : t < M := (abs_lt.mp ht_in).2
          rcases eq_or_lt_of_le hα₁ with rfl | hα₁_pos
          · exfalso; have hβ1 : β₁ = 1 := by linarith
            rw [show τ₁ = t by dsimp only [τ₁]; rw [hβ1]; ring] at hy₁_param
            exact hxB (hy₁_param ▸ hy₁B)
          · dsimp only [τ₁]; nlinarith
        let γ : ℝ := (t - τ₂) / (τ₁ - τ₂)
        have hden : 0 < τ₁ - τ₂ := by linarith
        have hγ0 : 0 ≤ γ := div_nonneg (by linarith) hden.le
        have hγ1 : γ ≤ 1 := (div_le_one hden).mpr (by linarith)
        have hcomb_t : (1 - γ) * τ₂ + γ * τ₁ = t := by
          dsimp only [γ]; field_simp [hden.ne']; ring
        have hmem_comb : k + t • uA = (1 - γ) • y₂ + γ • y₁ := by
          rw [hy₁_param, hy₂_param, smul_add, smul_add, smul_smul, smul_smul]
          have hk_eq : (1 - γ) • k + γ • k = k := by rw [← add_smul, sub_add_cancel, one_smul]
          calc k + t • uA = ((1 - γ) • k + γ • k) + ((1 - γ) * τ₂ + γ * τ₁) • uA := by
                rw [hk_eq, hcomb_t]
            _ = (1 - γ) • k + ((1 - γ) * τ₂) • uA + (γ • k + (γ * τ₁) • uA) := by
                rw [add_smul]; abel
        exact hxB (hmem_comb ▸ hB_conv hy₂B hy₁B (by linarith) hγ0 (by ring))
  intro U V hU hV hcov hUne hVne
  by_contra hdisjUV
  have hnot_both : ∀ x ∈ W, ¬ (x ∈ U ∧ x ∈ V) := fun x hx h ↦ hdisjUV ⟨x, hx, h.1, h.2⟩
  have hstep : ∀ (O₁ O₂ : Set E), IsOpen O₁ → IsOpen O₂ → W ⊆ O₁ ∪ O₂ →
      (∀ x ∈ W, ¬ (x ∈ O₁ ∧ x ∈ O₂)) → w₀ ∈ O₁ → (W ∩ O₂).Nonempty → False := by
    intro O₁ O₂ hO₁ hO₂ hWc hWd hw₀O₁ ⟨v, hvW, hvO₂⟩
    have hvO₁ : v ∈ O₁ := h_all_in O₁ (fun {a b} hseg haO₁ ↦ by
      by_contra hbO₁
      have hbO₂ : b ∈ O₂ := (hWc (hseg (right_mem_segment ℝ a b))).resolve_left hbO₁
      obtain ⟨z, hz_seg, hz1, hz2⟩ := (convex_segment a b).isPreconnected O₁ O₂ hO₁ hO₂
        (hseg.trans hWc) ⟨a, left_mem_segment ℝ a b, haO₁⟩ ⟨b, right_mem_segment ℝ a b, hbO₂⟩
      exact hWd z (hseg hz_seg) ⟨hz1, hz2⟩) hw₀O₁ hvW
    exact hWd v hvW ⟨hvO₁, hvO₂⟩
  rcases hcov hw₀W with hw₀U | hw₀V
  · exact hstep U V hU hV hcov hnot_both hw₀U hVne
  · exact hstep V U hV hU (fun x hx ↦ (hcov hx).symm)
      (fun x hx h ↦ hnot_both x hx ⟨h.2, h.1⟩) hw₀V hUne

/-- **Cylinder disconnection lemma**: if `A = KA + ℝ ∙ uA` and `B = KB + ℝ ∙ uB` are non-parallel
compact-base cylinders with `¬ IsPreconnected (A \ B)`, then every axial line
`AffineSubspace.mk' p (ℝ ∙ uA)` (`p ∈ KA`) intersects `B`. -/
theorem exists_line_inter_of_not_isPreconnected_cylinder_diff (KA KB : ConvexBody E) {uA uB : E}
    (huA : ‖uA‖ = 1) (huB : ‖uB‖ = 1) (hne : (ℝ ∙ uA : Submodule ℝ E) ≠ ℝ ∙ uB)
    (hdisc : ¬ IsPreconnected (((KA : Set E) + (ℝ ∙ uA : Set E)) \
      ((KB : Set E) + (ℝ ∙ uB : Set E)))) :
    ∀ p ∈ (KA : Set E),
      ((AffineSubspace.mk' p (ℝ ∙ uA) : Set E) ∩ ((KB : Set E) + (ℝ ∙ uB : Set E))).Nonempty := by
  intro p hp
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  exact hdisc (isPreconnected_cylinder_diff_of_disjoint_line KA KB huA huB hne hp hemp)

end Disconnection

/-! ### 3. Orthogonal planar projection, slab piercing, and line lifting -/

section PlanarProjection

/-- Canonical linear isometric equivalence between `(ℝ ∙ u)ᗮ` in `ℝ³` and `ℝ²` for a unit vector
`u : EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def orthogonalPlaneEquiv (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) :
    (ℝ ∙ u)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((stdOrthonormalBasis ℝ (ℝ ∙ u)ᗮ).reindex (finCongr (by
    have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero)
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    rw [finrank_span_singleton hu0, finrank_euclideanSpace_fin] at hadd
    omega))).repr

/-- Orthogonal projection `ℝ³ →L[ℝ] ℝ²` onto `(ℝ ∙ u)ᗮ ≃ₗᵢ[ℝ] ℝ²` for a unit vector `u`. -/
noncomputable def orthogonalPlaneProj (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (orthogonalPlaneEquiv u hu).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ℝ ∙ u)ᗮ.orthogonalProjectionOnto

/-- Isometric lifting `ℝ² →ₗᵢ[ℝ] ℝ³` onto `(ℝ ∙ u)ᗮ ⊆ ℝ³` right-inverse to
`Convex.orthogonalPlaneProj u hu`. -/
noncomputable def orthogonalPlaneLift (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) :
    EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((ℝ ∙ u)ᗮ.subtypeₗᵢ).comp (orthogonalPlaneEquiv u hu).symm.toLinearIsometry

@[simp, grind =]
theorem orthogonalPlaneProj_orthogonalPlaneLift (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1)
    (y : EuclideanSpace ℝ (Fin 2)) :
    orthogonalPlaneProj u hu (orthogonalPlaneLift u hu y) = y := by
  dsimp only [orthogonalPlaneProj, orthogonalPlaneLift, ContinuousLinearMap.comp_apply,
    LinearIsometry.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry]
  have hproj : (ℝ ∙ u)ᗮ.orthogonalProjectionOnto
      ((((ℝ ∙ u)ᗮ.subtypeₗᵢ) ((orthogonalPlaneEquiv u hu).symm y))) =
      (orthogonalPlaneEquiv u hu).symm y := by
    apply Subtype.ext
    simp
  change (orthogonalPlaneEquiv u hu) ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto
      ((((ℝ ∙ u)ᗮ.subtypeₗᵢ) ((orthogonalPlaneEquiv u hu).symm y)))) = y
  rw [hproj]
  exact (orthogonalPlaneEquiv u hu).apply_symm_apply y

/-- Vectors in the axial span `ℝ ∙ u` project to `0` under `Convex.orthogonalPlaneProj u hu`. -/
theorem orthogonalPlaneProj_apply_mem_span (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ (ℝ ∙ u : Submodule ℝ _)) :
    orthogonalPlaneProj u hu x = 0 := by
  dsimp only [orthogonalPlaneProj, ContinuousLinearMap.comp_apply]
  have h0 : (ℝ ∙ u)ᗮ.orthogonalProjectionOnto x = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_zero,
      Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
    exact hx
  rw [h0, map_zero]

/-- Any vector projecting to `0` under `Convex.orthogonalPlaneProj u hu` lies in `ℝ ∙ u`. -/
theorem mem_span_of_orthogonalPlaneProj_eq_zero (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : orthogonalPlaneProj u hu x = 0) :
    x ∈ (ℝ ∙ u : Submodule ℝ _) := by
  dsimp only [orthogonalPlaneProj, ContinuousLinearMap.comp_apply] at hx
  have h0 : (ℝ ∙ u)ᗮ.orthogonalProjectionOnto x = 0 :=
    (orthogonalPlaneEquiv u hu).injective (by simpa using hx)
  have hstar : (ℝ ∙ u)ᗮ.starProjection x = 0 := by
    simpa [Submodule.coe_orthogonalProjectionOnto_apply] using congrArg Subtype.val h0
  rw [← Submodule.orthogonal_orthogonal (ℝ ∙ u)]
  exact (Submodule.starProjection_apply_eq_zero_iff (K := (ℝ ∙ u)ᗮ)).mp hstar

/-- Subtracting the lifted orthogonal projection `orthogonalPlaneLift u hu (orthogonalPlaneProj u
hu x)` from `x` yields a vector in `ℝ ∙ u`. -/
theorem sub_orthogonalPlaneLift_mem_span (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1)
    (x : EuclideanSpace ℝ (Fin 3)) :
    x - orthogonalPlaneLift u hu (orthogonalPlaneProj u hu x) ∈ (ℝ ∙ u : Submodule ℝ _) := by
  apply mem_span_of_orthogonalPlaneProj_eq_zero u hu
  rw [map_sub, orthogonalPlaneProj_orthogonalPlaneLift, sub_self]

/-- For a cylinder `B = K + ℝ ∙ u` along `u`, a point `x` lies in `B` iff `π x ∈ π '' K`. -/
theorem mem_add_span_iff_orthogonalPlaneProj_mem (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1)
    (K : Set (EuclideanSpace ℝ (Fin 3))) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ K + (ℝ ∙ u : Set (EuclideanSpace ℝ (Fin 3))) ↔
      orthogonalPlaneProj u hu x ∈ orthogonalPlaneProj u hu '' K := by
  constructor
  · rintro ⟨k, hk, v, hv, rfl⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp (SetLike.mem_coe.mp hv)
    refine ⟨k, hk, ?_⟩
    rw [map_add, orthogonalPlaneProj_apply_mem_span u hu
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)), add_zero]
  · rintro ⟨k, hk, hkx⟩
    have hdiff : x - k ∈ (ℝ ∙ u : Submodule ℝ _) :=
      mem_span_of_orthogonalPlaneProj_eq_zero u hu (by rw [map_sub, hkx, sub_self])
    exact ⟨k, hk, x - k, hdiff, add_sub_cancel k x⟩

/-- **Cylinder projection preimage identity**: for `B = K + ℝ ∙ u`, `π ⁻¹' (π '' K) = B`. -/
theorem preimage_orthogonalPlaneProj_cylinder (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1)
    (K : Set (EuclideanSpace ℝ (Fin 3))) :
    orthogonalPlaneProj u hu ⁻¹' (orthogonalPlaneProj u hu '' K) =
      K + (ℝ ∙ u : Set (EuclideanSpace ℝ (Fin 3))) := by
  ext x; exact (mem_add_span_iff_orthogonalPlaneProj_mem u hu K x).symm

/-- **Planar disconnection preservation**: if `A \ (K + ℝ ∙ u)` is preconnected in `ℝ³`, then
`(π '' A) \ (π '' K)` is preconnected in `ℝ²`. -/
theorem isPreconnected_image_orthogonalPlaneProj_diff (u : EuclideanSpace ℝ (Fin 3))
    (hu : ‖u‖ = 1) (A K : Set (EuclideanSpace ℝ (Fin 3)))
    (hconn : IsPreconnected (A \ (K + (ℝ ∙ u : Set (EuclideanSpace ℝ (Fin 3)))))) :
    IsPreconnected
      ((orthogonalPlaneProj u hu '' A) \ (orthogonalPlaneProj u hu '' K)) := by
  let π := orthogonalPlaneProj u hu
  have himg : (π '' A) \ (π '' K) = π '' (A \ (K + (ℝ ∙ u : Set (EuclideanSpace ℝ (Fin 3))))) := by
    ext y
    constructor
    · rintro ⟨⟨x, hxA, rfl⟩, hyK⟩
      refine ⟨x, ⟨hxA, fun hxB ↦ hyK ?_⟩, rfl⟩
      exact (mem_add_span_iff_orthogonalPlaneProj_mem u hu K x).mp hxB
    · rintro ⟨x, ⟨hxA, hxB⟩, rfl⟩
      exact ⟨⟨x, hxA, rfl⟩, fun hyK ↦
        hxB ((mem_add_span_iff_orthogonalPlaneProj_mem u hu K x).mpr hyK)⟩
  rw [himg]
  exact hconn.image π π.continuous.continuousOn

private lemma planar_orth_vanish_eq_smul' {v w : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    (hw : ⟪w, planarOrthVec v⟫ = 0) : ∃ s : ℝ, w = s • v := by
  have hnorm_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hsq : v 0 ^ 2 + v 1 ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hperp : w 1 * v 0 - w 0 * v 1 = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hw
    simp only [star_trivial, dotProduct, Fin.sum_univ_two,
      planarOrthVec_apply_zero, planarOrthVec_apply_one] at hw
    linarith
  refine ⟨⟪w, v⟫ / ‖v‖ ^ 2, ?_⟩
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  · rw [div_mul_eq_mul_div, eq_div_iff hnorm_sq.ne', ← hsq]; linear_combination -(v 1) * hperp
  · rw [div_mul_eq_mul_div, eq_div_iff hnorm_sq.ne', ← hsq]; linear_combination (v 0) * hperp

/-- The orthogonal projection `π '' (KA + ℝ ∙ uA)` of any non-parallel cylinder `A = KA + ℝ ∙ uA`
onto `P = (ℝ ∙ u)ᗮ ≃ ℝ²` (`ℝ ∙ uA ≠ ℝ ∙ u`) is a closed slab `{y | a ≤ ⟪y, n⟫ ∧ ⟪y, n⟫ ≤ b}` of
unit normal `n` and width `b - a ≥ (KA.map (orthogonalPlaneProj uA huA)).minimalWidth` (the
intrinsic cross-sectional minimal width of cylinder `A`). -/
theorem image_orthogonalPlaneProj_cylinder_eq_slab (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1)
    (KA : ConvexBody (EuclideanSpace ℝ (Fin 3))) {uA : EuclideanSpace ℝ (Fin 3)}
    (huA : ‖uA‖ = 1) (hne : (ℝ ∙ uA : Submodule ℝ _) ≠ ℝ ∙ u) :
    ∃ (n : EuclideanSpace ℝ (Fin 2)) (a b : ℝ), ‖n‖ = 1 ∧
      (KA.map (orthogonalPlaneProj uA huA)).minimalWidth ≤ b - a ∧
      orthogonalPlaneProj u hu '' ((KA : Set _) + (ℝ ∙ uA : Set _)) =
        {y : EuclideanSpace ℝ (Fin 2) | a ≤ ⟪y, n⟫ ∧ ⟪y, n⟫ ≤ b} := by
  let π := orthogonalPlaneProj u hu
  let K' : ConvexBody (EuclideanSpace ℝ (Fin 2)) := KA.map π
  let wA : EuclideanSpace ℝ (Fin 2) := π uA
  have hwA_ne : wA ≠ 0 := fun h0 ↦ hne <|
    (spanSingleton_eq_spanSingleton_iff_of_norm_eq_one huA hu).mpr <| by
      have huA_mem : uA ∈ (ℝ ∙ u : Submodule ℝ _) :=
        mem_span_of_orthogonalPlaneProj_eq_zero u hu h0
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp huA_mem
      have hc_abs : |c| = 1 := by
        simpa [norm_smul, Real.norm_eq_abs, hu, huA] using congrArg norm hc
      rcases (abs_eq zero_le_one).mp hc_abs with rfl | rfl
      · exact Or.inl (by simpa using hc.symm)
      · exact Or.inr (by simpa using hc.symm)
  let orth : EuclideanSpace ℝ (Fin 2) := planarOrthVec wA
  have horth_norm : ‖orth‖ ≠ 0 := by simp [orth, hwA_ne]
  let n : EuclideanSpace ℝ (Fin 2) := ‖orth‖⁻¹ • orth
  have hn_norm : ‖n‖ = 1 := norm_smul_inv_norm (norm_ne_zero_iff.mp horth_norm)
  have hwA_orth : ⟪wA, n⟫ = 0 := by
    dsimp [n, orth]
    rw [real_inner_smul_right, inner_planarOrthVec, mul_zero]
  let b : ℝ := K'.innerSupportFun n
  let a : ℝ := -K'.innerSupportFun (-n)
  let ι_lift := orthogonalPlaneLift u hu
  let πA := orthogonalPlaneProj uA huA
  let ι_liftA := orthogonalPlaneLift uA huA
  let K_sec : ConvexBody (EuclideanSpace ℝ (Fin 2)) := KA.map πA
  let n₃ : EuclideanSpace ℝ (Fin 3) := ι_lift n
  have hn₃_norm : ‖n₃‖ = 1 := by rw [LinearIsometry.norm_map, hn_norm]
  have hinner_π (x : EuclideanSpace ℝ (Fin 3)) : ⟪π x, n⟫ = ⟪x, n₃⟫ := by
    have hmem : x - ι_lift (π x) ∈ (ℝ ∙ u : Submodule ℝ _) :=
      sub_orthogonalPlaneLift_mem_span u hu x
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
    have hxn : ⟪x - ι_lift (π x), n₃⟫ = 0 := by
      rw [← ht, real_inner_smul_left]
      have hn₃_orth : n₃ ∈ (ℝ ∙ u)ᗮ :=
        ((orthogonalPlaneEquiv u hu).symm n).2
      rw [(Submodule.mem_orthogonal_singleton_iff_inner_right).mp hn₃_orth, mul_zero]
    rw [inner_sub_left, sub_eq_zero] at hxn
    rw [hxn, LinearIsometry.inner_map_map]
  have hn₃_orth_uA : ⟪uA, n₃⟫ = 0 := by rw [← hinner_π uA]; exact hwA_orth
  let nA : EuclideanSpace ℝ (Fin 2) := πA n₃
  have hinner_πA (x : EuclideanSpace ℝ (Fin 3)) : ⟪πA x, nA⟫ = ⟪x, n₃⟫ := by
    have hmemA : n₃ - ι_liftA nA ∈ (ℝ ∙ uA : Submodule ℝ _) :=
      sub_orthogonalPlaneLift_mem_span uA huA n₃
    have hn₃_mem_orth : n₃ ∈ (ℝ ∙ uA)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]; exact hn₃_orth_uA
    have hlift_mem_orth : ι_liftA nA ∈ (ℝ ∙ uA)ᗮ :=
      ((orthogonalPlaneEquiv uA huA).symm nA).2
    have hdiff_orth : n₃ - ι_liftA nA ∈ (ℝ ∙ uA)ᗮ :=
      Submodule.sub_mem _ hn₃_mem_orth hlift_mem_orth
    have hzero : n₃ - ι_liftA nA = 0 :=
      Submodule.disjoint_def.mp (Submodule.orthogonal_disjoint (ℝ ∙ uA)) _ hmemA hdiff_orth
    have hn₃_eq : n₃ = ι_liftA nA := sub_eq_zero.mp hzero
    have hmx : x - ι_liftA (πA x) ∈ (ℝ ∙ uA : Submodule ℝ _) :=
      sub_orthogonalPlaneLift_mem_span uA huA x
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmx
    have hxnA : ⟪x - ι_liftA (πA x), n₃⟫ = 0 := by
      rw [← ht, real_inner_smul_left, hn₃_orth_uA, mul_zero]
    rw [inner_sub_left, sub_eq_zero] at hxnA
    rw [hxnA, hn₃_eq, LinearIsometry.inner_map_map]
  have hnA_norm : ‖nA‖ = 1 := by
    have hsq : ‖nA‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hinner_πA n₃, real_inner_self_eq_norm_sq, hn₃_norm, one_pow]
    nlinarith [norm_nonneg nA]
  have hsupp_eq (sgn : ℝ) : K'.innerSupportFun (sgn • n) = K_sec.innerSupportFun (sgn • nA) := by
    rw [ConvexBody.innerSupportFun_def, ConvexBody.innerSupportFun_def]
    dsimp only [K', K_sec]
    rw [ConvexBody.coe_map, ConvexBody.coe_map]
    congr 1
    ext r
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      refine ⟨πA k, ⟨k, hk, rfl⟩, ?_⟩
      rw [real_inner_smul_right (πA k) nA sgn, real_inner_smul_right (π k) n sgn,
        hinner_π k, hinner_πA k]
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      refine ⟨π k, ⟨k, hk, rfl⟩, ?_⟩
      rw [real_inner_smul_right (π k) n sgn, real_inner_smul_right (πA k) nA sgn,
        hinner_π k, hinner_πA k]
  have hba_width : b - a = K_sec.width (InnerProductSpace.toDual ℝ _ nA) := by
    have h1 := hsupp_eq 1
    have h2 := hsupp_eq (-1)
    simp only [one_smul, neg_one_smul] at h1 h2
    rw [ConvexBody.width_def, ← K_sec.innerSupportFun_eq_supportFun_toDual nA,
      ← map_neg, ← K_sec.innerSupportFun_eq_supportFun_toDual (-nA)]
    dsimp [a, b]; linarith
  have hmin_le : K_sec.minimalWidth ≤ b - a := by
    rw [hba_width]
    exact K_sec.minimalWidth_le_width (by simp [hnA_norm])
  obtain ⟨k_max, hk_maxK, hk_max⟩ := K'.exists_mem_inner_eq_innerSupportFun n
  obtain ⟨k_min, hk_minK, hk_min⟩ := K'.exists_mem_inner_eq_innerSupportFun (-n)
  have hk_min_val : ⟪k_min, n⟫ = a := by rw [inner_neg_right] at hk_min; dsimp [a]; linarith
  have hab_le : a ≤ b := by
    have h1 := K'.inner_le_innerSupportFun n hk_minK
    linarith [hk_min_val]
  refine ⟨n, a, b, hn_norm, hmin_le, ?_⟩
  ext y
  simp only [Set.mem_image, Set.mem_add, SetLike.mem_coe, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨k, hk, v, hv, rfl⟩, rfl⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp (SetLike.mem_coe.mp hv)
    have hπ : π (k + t • uA) = π k + t • wA := by simp [π, wA, map_add, map_smul]
    rw [hπ, inner_add_left, real_inner_smul_left, hwA_orth, mul_zero, add_zero]
    have hmem : π k ∈ K' := ConvexBody.mem_map.mpr ⟨k, hk, rfl⟩
    have hhi := K'.inner_le_innerSupportFun n hmem
    have hlo := K'.inner_le_innerSupportFun (-n) hmem
    rw [inner_neg_right] at hlo
    exact ⟨by dsimp [a]; linarith, hhi⟩
  · rintro ⟨hy_lo, hy_hi⟩
    let s : ℝ := if b = a then 0 else (⟪y, n⟫ - a) / (b - a)
    have hs0 : 0 ≤ s := by
      dsimp [s]; split_ifs with h
      · exact le_rfl
      · exact div_nonneg (sub_nonneg.mpr hy_lo) (sub_nonneg.mpr hab_le)
    have hs1 : s ≤ 1 := by
      dsimp [s]; split_ifs with h
      · exact zero_le_one
      · exact (div_le_one (sub_pos.mpr (lt_of_le_of_ne hab_le (Ne.symm h)))).mpr
          (by linarith)
    let k₀ : EuclideanSpace ℝ (Fin 2) := (1 - s) • k_min + s • k_max
    have hk₀K' : k₀ ∈ K' := K'.convex hk_minK hk_maxK (sub_nonneg.mpr hs1) hs0 (by ring)
    have hk₀_inner : ⟪k₀, n⟫ = ⟪y, n⟫ := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hk_min_val, hk_max]
      dsimp [s]; split_ifs with h
      · linarith
      · have hne' : b - a ≠ 0 := sub_ne_zero.mpr h
        field_simp [hne']; ring
    have horth_diff : ⟪y - k₀, planarOrthVec wA⟫ = 0 := by
      have h0 : ⟪y - k₀, n⟫ = 0 := by rw [inner_sub_left, hk₀_inner, sub_self]
      dsimp [n, orth] at h0
      rw [real_inner_smul_right, mul_eq_zero] at h0
      exact h0.resolve_left (inv_ne_zero horth_norm)
    obtain ⟨r, hr⟩ := planar_orth_vanish_eq_smul' hwA_ne horth_diff
    rw [ConvexBody.mem_map] at hk₀K'
    obtain ⟨k, hk, hkq⟩ := hk₀K'
    refine ⟨k + r • uA, ⟨k, hk, r • uA, Submodule.mem_span_singleton.mpr ⟨r, rfl⟩, rfl⟩, ?_⟩
    rw [map_add, map_smul, hkq]
    change k₀ + r • wA = y
    rw [← hr]; abel

private lemma eq_convex_combo_of_snd_zero' {pL pR z : EuclideanSpace ℝ (Fin 2)}
    (hpL1 : pL 1 = 0) (hpR1 : pR 1 = 0) (hz1 : z 1 = 0) (hL : pL 0 ≤ z 0) (hR : z 0 ≤ pR 0) :
    ∃ s ∈ Icc (0 : ℝ) 1, z = (1 - s) • pL + s • pR := by
  let s : ℝ := if pL 0 = pR 0 then 0 else (z 0 - pL 0) / (pR 0 - pL 0)
  have hs : s ∈ Icc (0 : ℝ) 1 := by
    dsimp [s]; split_ifs with h
    · exact ⟨le_rfl, zero_le_one⟩
    · have hd : 0 < pR 0 - pL 0 := sub_pos.mpr (lt_of_le_of_ne (hL.trans hR) h)
      exact ⟨div_nonneg (sub_nonneg.mpr hL) hd.le, (div_le_one hd).mpr (by linarith)⟩
  refine ⟨s, hs, ?_⟩
  ext i; fin_cases i
  · change z 0 = (1 - s) * pL 0 + s * pR 0; dsimp [s]; split_ifs with h
    · linarith
    · have hne : pR 0 - pL 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h); field_simp [hne]; ring
  · change z 1 = (1 - s) * pL 1 + s * pR 1; rw [hz1, hpL1, hpR1]; ring

/-- Unified 12-point planar slab piercing theorem for a planar convex body `K : ConvexBody ℝ²`,
handling both positive minimal width (`0 < K.minimalWidth`) and zero minimal width
(`K.minimalWidth = 0`, including `a = b` boundary slabs). -/
theorem exists_finset_pierce_slab_of_minimalWidth (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin 2)),
      T.card ≤ 12 ∧
      ∀ (n : EuclideanSpace ℝ (Fin 2)), ‖n‖ = 1 → ∀ a b : ℝ,
        K.minimalWidth ≤ b - a →
        ({y : EuclideanSpace ℝ (Fin 2) | a ≤ ⟪y, n⟫ ∧ ⟪y, n⟫ ≤ b} ∩
          (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty →
        IsPreconnected ({y : EuclideanSpace ℝ (Fin 2) | a ≤ ⟪y, n⟫ ∧ ⟪y, n⟫ ≤ b} \
          (K : Set (EuclideanSpace ℝ (Fin 2)))) →
        ({y : EuclideanSpace ℝ (Fin 2) | a ≤ ⟪y, n⟫ ∧ ⟪y, n⟫ ≤ b} ∩
          (T : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := by
  classical
  rcases eq_or_lt_of_le K.minimalWidth_nonneg with hK0 | hKpos
  · obtain ⟨e, c, hslab, _, _, _⟩ := exists_slab_isometry_of_minimalWidth K
    let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ e x + c
    let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ e.symm (y - c)
    have hψφ : ∀ x, ψ (φ x) = x := fun x ↦ by simp [φ, ψ]
    have hφψ : ∀ y, φ (ψ y) = y := fun y ↦ by simp [φ, ψ]
    let K' : Set (EuclideanSpace ℝ (Fin 2)) := φ '' (K : Set (EuclideanSpace ℝ (Fin 2)))
    have hK'_cpt : IsCompact K' := K.isCompact.image (e.continuous.add continuous_const)
    have hK'_zero : ∀ y ∈ K', y 1 = 0 := fun y hy ↦ by
      have h1 := hslab hy; rw [← hK0, zero_div] at h1; exact abs_nonpos_iff.mp h1
    obtain ⟨pL, hpLK', hpL_min⟩ :=
      hK'_cpt.exists_isMinOn (K.nonempty.image φ) (PiLp.continuous_apply 2 _ 0).continuousOn
    obtain ⟨pR, hpRK', hpR_max⟩ :=
      hK'_cpt.exists_isMaxOn (K.nonempty.image φ) (PiLp.continuous_apply 2 _ 0).continuousOn
    let T' : Finset (EuclideanSpace ℝ (Fin 2)) := {pL, pR}
    refine ⟨T'.image ψ, Finset.card_image_le.trans (Finset.card_le_two.trans (by omega)), ?_⟩
    intro n hn a b hab hSK hconn
    by_contra hnone
    let n' : EuclideanSpace ℝ (Fin 2) := e n
    let a' : ℝ := a + ⟪c, n'⟫
    let b' : ℝ := b + ⟪c, n'⟫
    let S' : Set (EuclideanSpace ℝ (Fin 2)) := {z | a' ≤ ⟪z, n'⟫ ∧ ⟪z, n'⟫ ≤ b'}
    have hS_iff : ∀ x, x ∈ {y | a ≤ ⟪y, n⟫ ∧ ⟪y, n⟫ ≤ b} ↔ φ x ∈ S' := fun x ↦ by
      simp only [Set.mem_ofPred_eq, S', φ, inner_add_left, a', b']
      have hin : ⟪e x, n'⟫ = ⟪x, n⟫ := by dsimp [n']; rw [e.inner_map_map]
      rw [hin]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hS'_eq : S' = φ '' {y | a ≤ ⟪y, n⟫ ∧ ⟪y, n⟫ ≤ b} := by
      ext z; constructor
      · intro hz; refine ⟨ψ z, (hS_iff (ψ z)).mpr ?_, hφψ z⟩; rwa [hφψ]
      · rintro ⟨x, hx, rfl⟩; exact (hS_iff x).mp hx
    have hS'_conn : IsPreconnected (S' \ K') := by
      have himg : S' \ K' = φ '' ({y | a ≤ ⟪y, n⟫ ∧ ⟪y, n⟫ ≤ b} \ (K : Set _)) := by
        rw [hS'_eq]
        ext z
        constructor
        · rintro ⟨⟨x, hxS, rfl⟩, hzK'⟩
          exact ⟨x, ⟨hxS, fun hxK ↦ hzK' ⟨x, hxK, rfl⟩⟩, rfl⟩
        · rintro ⟨x, ⟨hxS, hxK⟩, rfl⟩
          refine ⟨⟨x, hxS, rfl⟩, fun ⟨x', hx'K, hxx'⟩ ↦ ?_⟩
          have heq : x' = x := by have := congrArg ψ hxx'; rwa [hψφ, hψφ] at this
          exact hxK (heq ▸ hx'K)
      rw [himg]
      exact hconn.image φ (e.continuous.add continuous_const).continuousOn
    have hpL_not : pL ∉ S' := fun h ↦ hnone ⟨ψ pL, (hS_iff _).mpr (by simpa [hφψ] using h),
      Finset.mem_image_of_mem ψ (by simp [T'])⟩
    have hpR_not : pR ∉ S' := fun h ↦ hnone ⟨ψ pR, (hS_iff _).mpr (by simpa [hφψ] using h),
      Finset.mem_image_of_mem ψ (by simp [T'])⟩
    obtain ⟨x₀, hx₀S, hx₀K⟩ := hSK
    let q : EuclideanSpace ℝ (Fin 2) := φ x₀
    have hqS' : q ∈ S' := (hS_iff x₀).mp hx₀S
    have hqK' : q ∈ K' := ⟨x₀, hx₀K, rfl⟩
    obtain ⟨sq, ⟨hsq0, hsq1⟩, hq_eq⟩ := eq_convex_combo_of_snd_zero' (hK'_zero pL hpLK')
      (hK'_zero pR hpRK') (hK'_zero q hqK') (hpL_min hqK') (hpR_max hqK')
    have hq_val : ⟪q, n'⟫ = (1 - sq) * ⟪pL, n'⟫ + sq * ⟪pR, n'⟫ := by
      rw [hq_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hL_out : ⟪pL, n'⟫ < a' ∨ b' < ⟪pL, n'⟫ := by
      by_contra hnot; push Not at hnot; exact hpL_not hnot
    have hR_out : ⟪pR, n'⟫ < a' ∨ b' < ⟪pR, n'⟫ := by
      by_contra hnot; push Not at hnot; exact hpR_not hnot
    have hab' : a' ≤ b' := by
      have h0ba : 0 ≤ b - a := by rw [← hK0] at hab; exact hab
      dsimp [a', b']; linarith
    have hn'0_ne : n' 0 ≠ 0 := by
      intro hn0
      have hpL_zero : ⟪pL, n'⟫ = 0 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, hn0,
          hK'_zero pL hpLK']
      have hpR_zero : ⟪pR, n'⟫ = 0 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, hn0,
          hK'_zero pR hpRK']
      have hq_zero : ⟪q, n'⟫ = 0 := by rw [hq_val, hpL_zero, hpR_zero]; ring
      rcases hL_out with hL_lo | hL_hi <;> linarith [hqS'.1, hqS'.2]
    have h_split : (⟪pL, n'⟫ < a' ∧ b' < ⟪pR, n'⟫) ∨ (b' < ⟪pL, n'⟫ ∧ ⟪pR, n'⟫ < a') := by
      rcases hL_out with hL_lo | hL_hi <;> rcases hR_out with hR_lo | hR_hi
      · exfalso
        have h1 : (1 - sq) * ⟪pL, n'⟫ + sq * ⟪pR, n'⟫ < a' := by
          rcases eq_or_lt_of_le hsq0 with rfl | hsq0_pos
          · linarith
          · nlinarith [sub_nonneg.mpr hsq1]
        linarith [hqS'.1, hq_val]
      · exact Or.inl ⟨hL_lo, hR_hi⟩
      · exact Or.inr ⟨hL_hi, hR_lo⟩
      · exfalso
        have h1 : b' < (1 - sq) * ⟪pL, n'⟫ + sq * ⟪pR, n'⟫ := by
          rcases eq_or_lt_of_le hsq0 with rfl | hsq0_pos
          · linarith
          · nlinarith [sub_nonneg.mpr hsq1]
        linarith [hqS'.2, hq_val]
    have hcov : S' \ K' ⊆ {z : EuclideanSpace ℝ (Fin 2) | 0 < z 1} ∪
        {z : EuclideanSpace ℝ (Fin 2) | z 1 < 0} := by
      intro z ⟨hzS', hzK'⟩
      by_contra h0
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at h0
      have hz1 : z 1 = 0 := le_antisymm h0.1 h0.2
      have hzn : ⟪z, n'⟫ = z 0 * n' 0 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, hz1]; ring
      have hpLn : ⟪pL, n'⟫ = pL 0 * n' 0 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
          hK'_zero pL hpLK']; ring
      have hpRn : ⟪pR, n'⟫ = pR 0 * n' 0 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
          hK'_zero pR hpRK']; ring
      have hbounds : pL 0 ≤ z 0 ∧ z 0 ≤ pR 0 := by
        rcases lt_or_gt_of_ne hn'0_ne with hn0_neg | hn0_pos
        · rcases h_split with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exfalso
            have hlt : ⟪pL, n'⟫ < ⟪pR, n'⟫ := by linarith
            rw [hpLn, hpRn] at hlt
            have hpL_le : pL 0 ≤ pR 0 := hpL_min hpRK'
            nlinarith
          · exact ⟨by nlinarith [hzS'.2, hzn, hpLn], by nlinarith [hzS'.1, hzn, hpRn]⟩
        · rcases h_split with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨by nlinarith [hzS'.1, hzn, hpLn], by nlinarith [hzS'.2, hzn, hpRn]⟩
          · exfalso
            have hlt : ⟪pR, n'⟫ < ⟪pL, n'⟫ := by linarith
            rw [hpLn, hpRn] at hlt
            have hpL_le : pL 0 ≤ pR 0 := hpL_min hpRK'
            nlinarith
      obtain ⟨s, ⟨hs0, hs1⟩, hz_comb⟩ := eq_convex_combo_of_snd_zero' (hK'_zero pL hpLK')
        (hK'_zero pR hpRK') hz1 hbounds.1 hbounds.2
      rcases hpLK' with ⟨xL, hxLK, rfl⟩
      rcases hpRK' with ⟨xR, hxRK, rfl⟩
      have hx_mem : (1 - s) • xL + s • xR ∈ (K : Set _) :=
        K.convex hxLK hxRK (sub_nonneg.mpr hs1) hs0 (by ring)
      have hφ_comb : φ ((1 - s) • xL + s • xR) = (1 - s) • φ xL + s • φ xR := by
        simp only [φ, map_add, map_smul]; module
      exact hzK' ⟨(1 - s) • xL + s • xR, hx_mem, hz_comb ▸ hφ_comb⟩
    let v : EuclideanSpace ℝ (Fin 2) := planarOrthVec n'
    have hv_inner : ⟪v, n'⟫ = 0 := inner_planarOrthVec_left n'
    have hqPlus : q + v ∈ S' := by
      refine ⟨?_, ?_⟩ <;> rw [inner_add_left, hv_inner, add_zero]
      · exact hqS'.1
      · exact hqS'.2
    have hqMinus : q - v ∈ S' := by
      refine ⟨?_, ?_⟩ <;> rw [inner_sub_left, hv_inner, sub_zero]
      · exact hqS'.1
      · exact hqS'.2
    have hqPlus_1 : (q + v) 1 = n' 0 := by simp [v, hK'_zero q hqK']
    have hqMinus_1 : (q - v) 1 = -n' 0 := by simp [v, hK'_zero q hqK']
    have hqPlus_notK' : q + v ∉ K' := fun h ↦ hn'0_ne (by simpa [hqPlus_1] using hK'_zero _ h)
    have hqMinus_notK' : q - v ∉ K' :=
      fun h ↦ hn'0_ne (by linarith [show (q - v) 1 = 0 from hK'_zero _ h, hqMinus_1])
    have hdisj : Disjoint {z : EuclideanSpace ℝ (Fin 2) | 0 < z 1}
        {z : EuclideanSpace ℝ (Fin 2) | z 1 < 0} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by dsimp at h1 h2; linarith
    have hopen1 : IsOpen {z : EuclideanSpace ℝ (Fin 2) | 0 < z 1} :=
      isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)
    have hopen2 : IsOpen {z : EuclideanSpace ℝ (Fin 2) | z 1 < 0} :=
      isOpen_lt (PiLp.continuous_apply 2 _ 1) continuous_const
    rcases hS'_conn.subset_or_subset hopen1 hopen2 hdisj hcov with hsub1 | hsub2
    · rcases lt_or_gt_of_ne hn'0_ne with hn0_neg | hn0_pos
      · have : (q + v) 1 > 0 := hsub1 ⟨hqPlus, hqPlus_notK'⟩
        linarith
      · have : (q - v) 1 > 0 := hsub1 ⟨hqMinus, hqMinus_notK'⟩
        linarith
    · rcases lt_or_gt_of_ne hn'0_ne with hn0_neg | hn0_pos
      · have : (q - v) 1 < 0 := hsub2 ⟨hqMinus, hqMinus_notK'⟩
        linarith
      · have : (q + v) 1 < 0 := hsub2 ⟨hqPlus, hqPlus_notK'⟩
        linarith
  · obtain ⟨T, hT_card, _, hT_pierce⟩ := exists_finset_pierce_plank_of_minimalWidth_pos K hKpos
    refine ⟨T, hT_card, fun n hn a b hab hSK hconn ↦ ?_⟩
    have hw_pos : 0 < b - a := lt_of_lt_of_le hKpos hab
    let P := Plank.ofUnitNormal n hn (b - a) hw_pos ((a + b) / 2)
    have hP_set : P.closedSet = {y : EuclideanSpace ℝ (Fin 2) | a ≤ ⟪y, n⟫ ∧ ⟪y, n⟫ ≤ b} := by
      ext y
      simp only [P, Plank.mem_closedSet_iff, Plank.unitNormal_ofUnitNormal,
        Plank.width_ofUnitNormal, Plank.shift_ofUnitNormal, abs_le, Set.mem_ofPred_eq]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [← hP_set]
    exact hT_pierce P (by simpa [P] using hab) (by simpa [hP_set] using hSK)
      (by simpa [hP_set] using hconn)

/-- **Cylinder slab-line lifting**: given a base cylinder `B = KB + ℝ ∙ u` and a family of
non-parallel cylinders `A i = KA i + ℝ ∙ uA i` (`ℝ ∙ uA i ≠ ℝ ∙ u`) meeting `B`, having intrinsic
cross-sectional minimal width at least that of `B`, and satisfying `IsPreconnected (A i \ B)`,
there exists a finset `L` of at most `12` affine lines in `ℝ³` (parallel to `u`) meeting every
`A i`. -/
theorem exists_finset_lines_pierce_nonparallel_cylinders {ι : Type*}
    (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1)
    (KB : ConvexBody (EuclideanSpace ℝ (Fin 3)))
    (KA : ι → ConvexBody (EuclideanSpace ℝ (Fin 3))) (uA : ι → EuclideanSpace ℝ (Fin 3))
    (huA : ∀ i, ‖uA i‖ = 1) (hne : ∀ i, (ℝ ∙ uA i : Submodule ℝ _) ≠ ℝ ∙ u)
    (hwidth : ∀ i, (KB.map (orthogonalPlaneProj u hu)).minimalWidth ≤
      ((KA i).map (orthogonalPlaneProj (uA i) (huA i))).minimalWidth)
    (hinter : ∀ i, (((KA i : Set (EuclideanSpace ℝ (Fin 3))) +
        (ℝ ∙ uA i : Set (EuclideanSpace ℝ (Fin 3)))) ∩
      ((KB : Set (EuclideanSpace ℝ (Fin 3))) +
        (ℝ ∙ u : Set (EuclideanSpace ℝ (Fin 3))))).Nonempty)
    (hconn : ∀ i, IsPreconnected (((KA i : Set (EuclideanSpace ℝ (Fin 3))) +
        (ℝ ∙ uA i : Set (EuclideanSpace ℝ (Fin 3)))) \
      ((KB : Set (EuclideanSpace ℝ (Fin 3))) +
        (ℝ ∙ u : Set (EuclideanSpace ℝ (Fin 3)))))) :
    ∃ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))),
      L.card ≤ 12 ∧ (∀ l ∈ L, Module.finrank ℝ l.direction = 1) ∧
      ∀ i, ∃ l ∈ L,
        (((KA i : Set (EuclideanSpace ℝ (Fin 3))) +
          (ℝ ∙ uA i : Set (EuclideanSpace ℝ (Fin 3)))) ∩ (l : Set _)).Nonempty := by
  classical
  let π := orthogonalPlaneProj u hu
  let ι_lift := orthogonalPlaneLift u hu
  obtain ⟨T, hT_card, hT_pierce⟩ :=
    exists_finset_pierce_slab_of_minimalWidth (KB.map π)
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero)
  let lineOf : EuclideanSpace ℝ (Fin 2) → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) :=
    fun t ↦ AffineSubspace.mk' (ι_lift t) (ℝ ∙ u)
  let L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) := T.image lineOf
  refine ⟨L, Finset.card_image_le.trans hT_card, ?_, ?_⟩
  · intro l hl
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hl
    rw [AffineSubspace.direction_mk', finrank_span_singleton hu0]
  · intro i
    obtain ⟨n, a, b, hn_norm, hba_w, hslab_eq⟩ :=
      image_orthogonalPlaneProj_cylinder_eq_slab u hu (KA i) (huA i) (hne i)
    have hSK : ({y : EuclideanSpace ℝ (Fin 2) | a ≤ ⟪y, n⟫ ∧ ⟪y, n⟫ ≤ b} ∩
        ((KB.map π : ConvexBody _) : Set _)).Nonempty := by
      rw [← hslab_eq, ConvexBody.coe_map]
      obtain ⟨x, hxA, hxB⟩ := hinter i
      have hxKB : π x ∈ π '' (KB : Set _) :=
        (mem_add_span_iff_orthogonalPlaneProj_mem u hu (KB : Set _) x).mp hxB
      exact ⟨π x, ⟨x, hxA, rfl⟩, hxKB⟩
    have hS_conn : IsPreconnected ({y : EuclideanSpace ℝ (Fin 2) | a ≤ ⟪y, n⟫ ∧ ⟪y, n⟫ ≤ b} \
        ((KB.map π : ConvexBody _) : Set _)) := by
      rw [← hslab_eq, ConvexBody.coe_map]
      exact isPreconnected_image_orthogonalPlaneProj_diff u hu _ (KB : Set _) (hconn i)
    obtain ⟨t, htS, htT⟩ :=
      hT_pierce n hn_norm a b ((hwidth i).trans hba_w) hSK hS_conn
    rw [← hslab_eq] at htS
    rcases htS with ⟨x, hxA, hxt⟩
    have hx_mem : x ∈ (lineOf t : Set _) := by
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
      exact mem_span_of_orthogonalPlaneProj_eq_zero u hu (by
        rw [map_sub, hxt, orthogonalPlaneProj_orthogonalPlaneLift, sub_self])
    exact ⟨lineOf t, Finset.mem_image_of_mem lineOf htT, ⟨x, hxA, hx_mem⟩⟩

/-- Parallel unit directions `ℝ ∙ u = ℝ ∙ v` induce isometric orthogonal plane projections, hence
preserve the cross-sectional minimal width `(K.map (orthogonalPlaneProj · ·)).minimalWidth`. -/
theorem minimalWidth_map_orthogonalPlaneProj_eq_of_spanSingleton_eq
    {u v : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (heq : (ℝ ∙ u : Submodule ℝ _) = ℝ ∙ v)
    (K : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    (K.map (orthogonalPlaneProj u hu)).minimalWidth =
      (K.map (orthogonalPlaneProj v hv)).minimalWidth := by
  let πu := orthogonalPlaneProj u hu
  let ιu := orthogonalPlaneLift u hu
  let πv := orthogonalPlaneProj v hv
  let ιv := orthogonalPlaneLift v hv
  have horth_eq : (ℝ ∙ u)ᗮ = (ℝ ∙ v)ᗮ := congrArg Submodule.orthogonal heq
  have hcomp_v (x : EuclideanSpace ℝ (Fin 3)) : πv (ιu (πu x)) = πv x := by
    have hmem : x - ιu (πu x) ∈ (ℝ ∙ v : Submodule ℝ _) :=
      heq ▸ sub_orthogonalPlaneLift_mem_span u hu x
    have h0 := orthogonalPlaneProj_apply_mem_span v hv hmem
    rw [map_sub, sub_eq_zero] at h0; exact h0.symm
  have hcomp_u (x : EuclideanSpace ℝ (Fin 3)) : πu (ιv (πv x)) = πu x := by
    have hmem : x - ιv (πv x) ∈ (ℝ ∙ u : Submodule ℝ _) :=
      heq.symm ▸ sub_orthogonalPlaneLift_mem_span v hv x
    have h0 := orthogonalPlaneProj_apply_mem_span u hu hmem
    rw [map_sub, sub_eq_zero] at h0; exact h0.symm
  let φ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun y ↦ πv (ιu y)
      invFun := fun z ↦ πu (ιv z)
      map_add' := fun x y ↦ by simp [map_add]
      map_smul' := fun c x ↦ by simp [map_smul]
      left_inv := fun y ↦ by
        dsimp only; rw [hcomp_u (ιu y), orthogonalPlaneProj_orthogonalPlaneLift]
      right_inv := fun z ↦ by
        dsimp only; rw [hcomp_v (ιv z), orthogonalPlaneProj_orthogonalPlaneLift]
      norm_map' := fun y ↦ by
        have hmem_u : ιu y ∈ (ℝ ∙ u)ᗮ := ((orthogonalPlaneEquiv u hu).symm y).2
        have hmem_v : ιu y ∈ (ℝ ∙ v)ᗮ := horth_eq ▸ hmem_u
        have hproj : (ℝ ∙ v)ᗮ.orthogonalProjectionOnto (ιu y) = ⟨ιu y, hmem_v⟩ := by
          apply Subtype.ext
          rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_eq_self_iff]
          exact hmem_v
        dsimp only [πv, orthogonalPlaneProj, ContinuousLinearMap.comp_apply]
        change ‖(orthogonalPlaneEquiv v hv) ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto (ιu y))‖ = ‖y‖
        rw [hproj, LinearIsometryEquiv.norm_map]
        exact LinearIsometry.norm_map ιu y }
  rw [ConvexBody.minimalWidth_eq_sInf_innerSupportFun,
    ConvexBody.minimalWidth_eq_sInf_innerSupportFun]
  congr 1
  ext w
  constructor
  · rintro ⟨n, hn, rfl⟩
    refine ⟨φ n, by rw [mem_sphere_zero_iff_norm] at hn ⊢; simpa using hn, ?_⟩
    have hsupp (sgn : ℝ) : (K.map πv).innerSupportFun (sgn • φ n) =
        (K.map πu).innerSupportFun (sgn • n) := by
      rw [ConvexBody.innerSupportFun_def, ConvexBody.innerSupportFun_def,
        ConvexBody.coe_map, ConvexBody.coe_map]
      congr 1; ext r
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
        refine ⟨πu k, ⟨k, hk, rfl⟩, ?_⟩
        rw [← hcomp_v k]
        change ⟪πu k, sgn • n⟫ = ⟪φ (πu k), sgn • φ n⟫
        rw [← map_smul φ, φ.inner_map_map]
      · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
        refine ⟨πv k, ⟨k, hk, rfl⟩, ?_⟩
        rw [← hcomp_v k]
        change ⟪φ (πu k), sgn • φ n⟫ = ⟪πu k, sgn • n⟫
        rw [← map_smul φ, φ.inner_map_map]
    have h1 := hsupp 1; have h2 := hsupp (-1)
    simp only [one_smul, neg_one_smul] at h1 h2
    dsimp only; linarith
  · rintro ⟨n, hn, rfl⟩
    refine ⟨φ.symm n, by rw [mem_sphere_zero_iff_norm] at hn ⊢; simpa using hn, ?_⟩
    have hsupp (sgn : ℝ) : (K.map πu).innerSupportFun (sgn • φ.symm n) =
        (K.map πv).innerSupportFun (sgn • n) := by
      rw [ConvexBody.innerSupportFun_def, ConvexBody.innerSupportFun_def,
        ConvexBody.coe_map, ConvexBody.coe_map]
      congr 1; ext r
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
        refine ⟨πv k, ⟨k, hk, rfl⟩, ?_⟩
        rw [← hcomp_u k]
        change ⟪πv k, sgn • n⟫ = ⟪φ.symm (πv k), sgn • φ.symm n⟫
        rw [← map_smul φ.symm, φ.symm.inner_map_map]
      · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
        refine ⟨πu k, ⟨k, hk, rfl⟩, ?_⟩
        rw [← hcomp_u k]
        change ⟪φ.symm (πv k), sgn • φ.symm n⟫ = ⟪πv k, sgn • n⟫
        rw [← map_smul φ.symm, φ.symm.inner_map_map]
    have h1 := hsupp 1; have h2 := hsupp (-1)
    simp only [one_smul, neg_one_smul] at h1 h2
    dsimp only; linarith

private lemma finrank_map_linearIsometry_eq {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (f : E₁ →ₗᵢ[ℝ] E₂)
    (p : Submodule ℝ E₁) :
    Module.finrank ℝ (p.map f.toLinearMap) = Module.finrank ℝ p := by
  have heq : p.map f.toLinearMap = LinearMap.range (f.toLinearMap.comp p.subtype) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hinj : Function.Injective (f.toLinearMap.comp p.subtype) :=
    f.injective.comp p.injective_subtype
  rw [heq, LinearMap.finrank_range_of_inj hinj]

/-- Every finite pairwise-intersecting family of convex sets in `ℝ³` invariant along a common
unit direction `u` admits a single affine line in `(ℝ ∙ u)ᗮ` meeting all of them (via 1D Helly in
`ℝ²`). -/
theorem exists_line_pierce_pairwise_parallel_cylinders {ι : Type*} [Finite ι]
    (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1)
    {F : ι → Set (EuclideanSpace ℝ (Fin 3))} (hconv : ∀ i, Convex ℝ (F i))
    (hinv : ∀ i, F i + (ℝ ∙ u : Set (EuclideanSpace ℝ (Fin 3))) = F i)
    (hinter : ∀ i j, (F i ∩ F j).Nonempty) :
    ∃ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)),
      Module.finrank ℝ L.direction = 1 ∧ ∀ i, (F i ∩ (L : Set _)).Nonempty := by
  let π := orthogonalPlaneProj u hu
  let ι_lift := orthogonalPlaneLift u hu
  obtain ⟨f, t, hf, hhit⟩ := exists_hyperplane_inter_nonempty_of_pairwise_nonempty
    (fun i ↦ (hconv i).linear_image π.toLinearMap)
    (fun i j ↦ let ⟨x, hxi, hxj⟩ := hinter i j; ⟨π x, ⟨x, hxi, rfl⟩, ⟨x, hxj, rfl⟩⟩)
  have hf0 : f.toLinearMap ≠ 0 := fun h ↦ hf (by ext y; exact DFunLike.congr_fun h y)
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, f v₀ ≠ 0 := by
    by_contra! h; exact hf0 (LinearMap.ext h)
  let y₀ : EuclideanSpace ℝ (Fin 2) := (t / f v₀) • v₀
  have hy₀ : f y₀ = t := by simp [y₀, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv₀]
  let L₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
    AffineSubspace.mk' y₀ (LinearMap.ker f.toLinearMap)
  have hker_rank : Module.finrank ℝ (LinearMap.ker f.toLinearMap) = 1 := by
    have hrange : LinearMap.range f.toLinearMap = ⊤ :=
      Submodule.eq_top_iff'.mpr fun r ↦ ⟨(r / f v₀) • v₀, by simp [div_mul_cancel₀ _ hv₀]⟩
    have hsum := LinearMap.finrank_range_add_finrank_ker f.toLinearMap
    rw [hrange, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hsum
    omega
  refine ⟨L₂.map ι_lift.toLinearMap.toAffineMap, ?_, fun i ↦ ?_⟩
  · rw [AffineSubspace.map_direction]
    exact (finrank_map_linearIsometry_eq ι_lift L₂.direction).trans
      (by rw [AffineSubspace.direction_mk']; exact hker_rank)
  · obtain ⟨y, ⟨x, hxF, rfl⟩, hyf⟩ := hhit i
    have hfx : f (π x) = t := hyf
    have hyL₂ : π x ∈ L₂ := by
      rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub]
      change f (π x) - f y₀ = 0
      linarith [hfx, hy₀]
    refine ⟨ι_lift (π x), ?_, AffineSubspace.mem_map_of_mem _ hyL₂⟩
    have hsub : ι_lift (π x) - x ∈ (ℝ ∙ u : Submodule ℝ _) := by
      simpa using Submodule.neg_mem _ (sub_orthogonalPlaneLift_mem_span u hu x)
    rw [← hinv i]
    exact ⟨x, hxF, ι_lift (π x) - x, hsub, add_sub_cancel x (ι_lift (π x))⟩

/-- Given a base cylinder `B = KB + ℝ ∙ u` and a family of parallel cylinders
`A i = KA i + ℝ ∙ u` meeting `B` with minimal projected width at least that of `KB`, at most `2`
lines in `(ℝ ∙ u)ᗮ` suffice to meet every `A i`. -/
theorem exists_two_lines_pierce_parallel_cylinders {ι : Type*}
    (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1)
    (KB : ConvexBody (EuclideanSpace ℝ (Fin 3))) (KA : ι → ConvexBody (EuclideanSpace ℝ (Fin 3)))
    (hwidth : ∀ i, (KB.map (orthogonalPlaneProj u hu)).minimalWidth ≤
      ((KA i).map (orthogonalPlaneProj u hu)).minimalWidth)
    (hinter : ∀ i, (((KA i : Set (EuclideanSpace ℝ (Fin 3))) +
        (ℝ ∙ u : Set (EuclideanSpace ℝ (Fin 3)))) ∩
      ((KB : Set (EuclideanSpace ℝ (Fin 3))) +
        (ℝ ∙ u : Set (EuclideanSpace ℝ (Fin 3))))).Nonempty) :
    ∃ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))),
      L.card ≤ 2 ∧ (∀ l ∈ L, Module.finrank ℝ l.direction = 1) ∧
      ∀ i, ∃ l ∈ L,
        (((KA i : Set (EuclideanSpace ℝ (Fin 3))) +
          (ℝ ∙ u : Set (EuclideanSpace ℝ (Fin 3)))) ∩ (l : Set _)).Nonempty := by
  classical
  let π := orthogonalPlaneProj u hu
  let ι_lift := orthogonalPlaneLift u hu
  let KB' : ConvexBody (EuclideanSpace ℝ (Fin 2)) := KB.map π
  let w : ℝ := KB'.minimalWidth
  obtain ⟨e, c, hslab, _, _, _⟩ := exists_slab_isometry_of_minimalWidth KB'
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ e.symm (y - c)
  let dir0 : EuclideanSpace ℝ (Fin 2) := e.symm (EuclideanSpace.single 0 1)
  have hdir0 : dir0 ≠ 0 := by simp [dir0]
  let lineOf : ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) := fun s ↦
    (AffineSubspace.mk' (ψ (WithLp.toLp 2 ![0, s])) (ℝ ∙ dir0)).map ι_lift.toLinearMap.toAffineMap
  let L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) := {lineOf (w / 2), lineOf (-w / 2)}
  have hL_dim : ∀ l ∈ L, Module.finrank ℝ l.direction = 1 := fun l hl ↦ by
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;>
    · rw [AffineSubspace.map_direction]
      exact (finrank_map_linearIsometry_eq ι_lift _).trans
        (by rw [AffineSubspace.direction_mk', finrank_span_singleton hdir0])
  refine ⟨L, Finset.card_le_two, hL_dim, fun i ↦ ?_⟩
  let KA' : ConvexBody (EuclideanSpace ℝ (Fin 2)) := (KA i).map π
  let u₁ : EuclideanSpace ℝ (Fin 2) := e.symm (EuclideanSpace.single 1 1)
  have hu₁ : ‖u₁‖ = 1 := by simp [u₁]
  obtain ⟨x_max, hx_maxK, hx_max⟩ := KA'.exists_mem_inner_eq_innerSupportFun u₁
  obtain ⟨x_min, hx_minK, hx_min⟩ := KA'.exists_mem_inner_eq_innerSupportFun (-u₁)
  have hx_min_val : ⟪x_min, u₁⟫ = -KA'.innerSupportFun (-u₁) := by
    rw [inner_neg_right] at hx_min; linarith
  have hw_le_diff : w ≤ ⟪x_max, u₁⟫ - ⟪x_min, u₁⟫ := by
    have hwid : ⟪x_max, u₁⟫ - ⟪x_min, u₁⟫ = KA'.width (InnerProductSpace.toDual ℝ _ u₁) := by
      rw [ConvexBody.width_def, ← KA'.innerSupportFun_eq_supportFun_toDual u₁, ← map_neg,
        ← KA'.innerSupportFun_eq_supportFun_toDual (-u₁), hx_max, hx_min_val]
      ring
    rw [hwid]
    exact (hwidth i).trans (KA'.minimalWidth_le_width (by simp [hu₁]))
  obtain ⟨x_int, hxA_int, hxB_int⟩ := hinter i
  have hπxA : π x_int ∈ KA' := by
    rcases hxA_int with ⟨k, hk, v, hv, rfl⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp (SetLike.mem_coe.mp hv)
    exact ConvexBody.mem_map.mpr ⟨k, hk, by rw [map_add, orthogonalPlaneProj_apply_mem_span u hu
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)), add_zero]⟩
  have hπxB : π x_int ∈ KB' := by
    rcases hxB_int with ⟨k, hk, v, hv, rfl⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp (SetLike.mem_coe.mp hv)
    exact ConvexBody.mem_map.mpr ⟨k, hk, by rw [map_add, orthogonalPlaneProj_apply_mem_span u hu
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)), add_zero]⟩
  have he1 (x : EuclideanSpace ℝ (Fin 2)) : (e x + c) 1 = ⟪x, u₁⟫ + c 1 := by
    have h1 : (e x) 1 = ⟪x, u₁⟫ := by
      dsimp [u₁]
      rw [← LinearIsometryEquiv.inner_map_map e, e.apply_symm_apply,
        EuclideanSpace.inner_single_right]
      simp
    simp [PiLp.add_apply, h1]
  have hq_slab : |(e (π x_int) + c) 1| ≤ w / 2 := hslab ⟨π x_int, hπxB, rfl⟩
  have hq_bounds := abs_le.mp hq_slab
  have hmin_le_q : (e x_min + c) 1 ≤ (e (π x_int) + c) 1 := by
    rw [he1, he1]
    have h1 := KA'.inner_le_innerSupportFun (-u₁) hπxA
    rw [← hx_min, inner_neg_right, inner_neg_right] at h1
    linarith
  have hq_le_max : (e (π x_int) + c) 1 ≤ (e x_max + c) 1 := by
    rw [he1, he1]
    have h1 := KA'.inner_le_innerSupportFun u₁ hπxA
    rw [← hx_max] at h1
    linarith
  have hdiff_ge : w ≤ (e x_max + c) 1 - (e x_min + c) 1 := by
    rw [he1, he1]; linarith
  have hhit_y : ∃ y₀ ∈ ({w / 2, -w / 2} : Finset ℝ),
      (e x_min + c) 1 ≤ y₀ ∧ y₀ ≤ (e x_max + c) 1 := by
    by_cases hlo : (e x_min + c) 1 ≤ -w / 2
    · exact ⟨-w / 2, by simp, hlo, by linarith⟩
    · push Not at hlo
      exact ⟨w / 2, by simp, by linarith, by linarith⟩
  obtain ⟨y₀, hy₀_mem, hy₀_lo, hy₀_hi⟩ := hhit_y
  set yMin : ℝ := (e x_min + c) 1
  set yMax : ℝ := (e x_max + c) 1
  let s : ℝ := if yMax = yMin then 0 else (y₀ - yMin) / (yMax - yMin)
  have hs0 : 0 ≤ s := by
    dsimp only [s]; split_ifs with h
    · exact le_rfl
    · exact div_nonneg (sub_nonneg.mpr hy₀_lo) (sub_nonneg.mpr (hy₀_lo.trans hy₀_hi))
  have hs1 : s ≤ 1 := by
    dsimp only [s]; split_ifs with h
    · exact zero_le_one
    · exact (div_le_one (sub_pos.mpr (lt_of_le_of_ne (hy₀_lo.trans hy₀_hi) (Ne.symm h)))).mpr
        (by linarith)
  let x_hit : EuclideanSpace ℝ (Fin 2) := (1 - s) • x_min + s • x_max
  have hx_hit_K : x_hit ∈ KA' :=
    KA'.convex hx_minK hx_maxK (sub_nonneg.mpr hs1) hs0 (by ring)
  have he_hit1 : (e x_hit + c) 1 = y₀ := by
    have hcomb : (e x_hit + c) 1 = (1 - s) * yMin + s * yMax := by
      dsimp only [yMin, yMax]
      simp only [x_hit, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hcomb]; dsimp only [s]; split_ifs with h
    · linarith
    · field_simp [sub_ne_zero.mpr h]; ring
  have hx_hit_L : ι_lift x_hit ∈ (lineOf y₀ : Set _) := by
    refine AffineSubspace.mem_map_of_mem _ ?_
    rw [AffineSubspace.mem_mk', vsub_eq_sub]
    have hdiff_eq : x_hit - ψ (WithLp.toLp 2 ![0, y₀]) =
        ((e x_hit + c) 0) • dir0 := by
      have hvec : (e x_hit + c - c) - (WithLp.toLp 2 ![0, y₀] - c) =
          ((e x_hit + c) 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
        ext j; fin_cases j
        · simp
        · rw [← he_hit1]
          simp
      dsimp only [ψ, dir0]
      calc x_hit - e.symm (WithLp.toLp 2 ![0, y₀] - c)
          = e.symm (e x_hit + c - c) - e.symm (WithLp.toLp 2 ![0, y₀] - c) := by simp
        _ = e.symm ((e x_hit + c - c) - (WithLp.toLp 2 ![0, y₀] - c)) := (map_sub e.symm _ _).symm
        _ = e.symm (((e x_hit + c) 0) • EuclideanSpace.single 0 1) := by rw [hvec]
        _ = ((e x_hit + c) 0) • e.symm (EuclideanSpace.single 0 1) := map_smul e.symm _ _
    rw [hdiff_eq]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self dir0)
  have hy₀L : lineOf y₀ ∈ L := by
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at hy₀_mem ⊢
    rcases Finset.mem_insert.mp (by simpa using hy₀_mem : y₀ ∈ insert (w / 2) {-w / 2}) with rfl | h
    · exact Or.inl rfl
    · rw [Finset.mem_singleton] at h; exact Or.inr (congrArg lineOf h)
  rw [ConvexBody.mem_map] at hx_hit_K
  obtain ⟨k, hk, hkx⟩ := hx_hit_K
  have hsub : ι_lift x_hit - k ∈ (ℝ ∙ u : Submodule ℝ _) :=
    mem_span_of_orthogonalPlaneProj_eq_zero u hu (by
      rw [map_sub, orthogonalPlaneProj_orthogonalPlaneLift, hkx, sub_self])
  exact ⟨lineOf y₀, hy₀L, ⟨ι_lift x_hit, ⟨k, hk, ι_lift x_hit - k, hsub, add_sub_cancel k _⟩,
    hx_hit_L⟩⟩

end PlanarProjection

/-! ### 4. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness: two orthogonal unit circular cylinders in `ℝ³` have bounded intersection. -/
theorem skewOrthoCylinders_bounded_inter_witness :
    let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    let B := ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 zero_le_one
    Bornology.IsBounded (((B : Set (EuclideanSpace ℝ (Fin 3))) +
        (ℝ ∙ e0 : Set (EuclideanSpace ℝ (Fin 3)))) ∩
      ((B : Set (EuclideanSpace ℝ (Fin 3))) +
        (ℝ ∙ e1 : Set (EuclideanSpace ℝ (Fin 3))))) := by
  intro e0 e1 B
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have he1 : ‖e1‖ = 1 := by simp [e1]
  have hne : (ℝ ∙ e0 : Submodule ℝ _) ≠ ℝ ∙ e1 := by
    intro h
    have h0 : e0 ∈ ℝ ∙ e1 := h ▸ Submodule.mem_span_singleton_self e0
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hc
    simp [e0, e1] at hcoord
  exact isBounded_cylinder_inter_of_spanSingleton_ne B B he0 he1 hne

/-- Positive witness: two intersecting parallel unit cylinders in `ℝ³` are pierced by a single
line. -/
theorem parallelUnitCylinders_witness :
    let u : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    let F : Fin 2 → Set (EuclideanSpace ℝ (Fin 3)) := fun i ↦
      if i = 0 then Metric.closedBall 0 1 + (ℝ ∙ u : Set (EuclideanSpace ℝ (Fin 3)))
      else Metric.closedBall (EuclideanSpace.single 0 1) 1 +
        (ℝ ∙ u : Set (EuclideanSpace ℝ (Fin 3)))
    ∃ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)),
      Module.finrank ℝ L.direction = 1 ∧ ∀ i, (F i ∩ (L : Set _)).Nonempty := by
  intro u F
  have hu : ‖u‖ = 1 := by simp [u]
  refine exists_line_pierce_pairwise_parallel_cylinders u hu (fun i ↦ ?_) (fun i ↦ ?_)
    (fun i j ↦ ?_)
  · fin_cases i
    · exact (convex_closedBall 0 1).add (ℝ ∙ u).convex
    · exact (convex_closedBall (EuclideanSpace.single 0 1) 1).add (ℝ ∙ u).convex
  · fin_cases i <;>
    · dsimp [F]; rw [add_assoc]; congr 1; ext x; simp only [Set.mem_add, SetLike.mem_coe]
      exact ⟨fun ⟨_, ha, _, hb, h⟩ ↦ h ▸ Submodule.add_mem _ ha hb,
        fun hx ↦ ⟨x, hx, 0, Submodule.zero_mem _, add_zero x⟩⟩
  · refine ⟨EuclideanSpace.single 0 (1 / 2 : ℝ), ?_, ?_⟩
    · fin_cases i <;>
      · refine ⟨_, Metric.mem_closedBall.mpr ?_, 0, Submodule.zero_mem _, add_zero _⟩
        simp [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num
    · fin_cases j <;>
      · refine ⟨_, Metric.mem_closedBall.mpr ?_, 0, Submodule.zero_mem _, add_zero _⟩
        simp [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num

end Witnesses

end Convex
