module

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Geometry.Metric.FermatSteiner.Basic

import PaperLib.Analysis.PolyhedralBanach.FacePoly
import PaperLib.Geometry.Convex.Polytope.NormalCone

/-!
# Polytope Conditioning: Pyramidal Width and Vertex-Facet Distance

Metric and facial conditioning invariants of convex polytopes in real normed spaces, built on
`Convex.IsPolytope`, `Convex.IsFace`, `Convex.IsFacet`, `Convex.affineDim`, and
`PaperLib.Metric.setDist` following Lacoste-Julien and Jaggi (*Advances in Neural Information
Processing Systems* 28, 2015), Beck and Shtern (*Mathematical Programming* 164, 2017), and Peña and
Rodríguez (*Mathematics of Operations Research* 44(1), 2019):

- **Set-to-set distance attainment**: `Metric.exists_dist_eq_setDist_of_isClosed_of_isCompact`
  establishing attainment of `PaperLib.Metric.setDist` between closed nonempty and compact
  nonempty subsets in proper pseudometric spaces (in particular finite-dimensional real normed
  spaces).
- **Proper nonempty faces and opposite-vertex hulls**: `Convex.properNonemptyFaces`, finiteness on
  polytopes, equivalences between having a nonempty proper face, having at least two distinct
  extreme points, having `1 ≤ affineDim P`, and having a facet, together with the opposite-vertex
  hull `Convex.oppositeVertexHull` ($P^F = \mathrm{conv}(\mathrm{ext}(P) \setminus F)$).
- **Pyramidal width (facial distance)**: `Convex.facePyramidalWidth` and `Convex.pyramidalWidth`,
  strict positivity and minimum attainment on polytopes with at least two extreme points, diameter
  upper bound `Convex.pyramidalWidth_le_diam`, and facial monotonicity
  `Convex.pyramidalWidth_le_of_isFace` ($\mathrm{pwidth}(P) \le \mathrm{pwidth}(F)$).
- **Vertex-facet distance**: `Convex.facetVertexDist` and `Convex.vertexFacetDist`, strict
  positivity, minimum attainment over facets, and diameter upper bound
  `Convex.vertexFacetDist_le_diam`, together with exact evaluations on singletons and on the unit
  segment $[0, 1] \subset \mathbb{R}$.

## Main declarations

- `Metric.exists_dist_eq_setDist_of_isClosed_of_isCompact`
- `Convex.properNonemptyFaces`, `Convex.oppositeVertexHull`,
  `Convex.oppositeVertexHull_eq_sdiff_extremePoints`,
  `Convex.IsPolytope.finite_properNonemptyFaces`,
  `Convex.IsPolytope.isCompact_oppositeVertexHull`,
  `Convex.IsPolytope.oppositeVertexHull_nonempty_of_ne`,
  `Convex.IsPolytope.properNonemptyFaces_nonempty_iff_exists_ne_extremePoints`,
  `Convex.IsPolytope.one_le_affineDim_iff_exists_ne_extremePoints`,
  `Convex.IsPolytope.nonempty_facets_iff_exists_ne_extremePoints`
- `Convex.facePyramidalWidth`, `Convex.pyramidalWidth`,
  `Convex.pyramidalWidth_le_facePyramidalWidth`, `Convex.facePyramidalWidth_pos`,
  `Convex.exists_isMin_facePyramidalWidth`, `Convex.pyramidalWidth_pos`,
  `Convex.pyramidalWidth_le_diam`, `Convex.pyramidalWidth_le_of_isFace`
- `Convex.facetVertexDist`, `Convex.vertexFacetDist`,
  `Convex.vertexFacetDist_le_facetVertexDist`, `Convex.facetVertexDist_pos`,
  `Convex.exists_isMin_facetVertexDist`, `Convex.vertexFacetDist_pos`,
  `Convex.vertexFacetDist_le_diam`
- `Convex.pyramidalWidth_singleton`, `Convex.vertexFacetDist_singleton`,
  `Convex.pyramidalWidth_Icc_zero_one`, `Convex.vertexFacetDist_Icc_zero_one`.
-/

public section

open Set

/-! ### 1. Set-to-set distance attainment in proper pseudometric spaces -/

namespace Metric

section SetDistAttainment

variable {E : Type*} [PseudoMetricSpace E] [ProperSpace E]

/-- In a proper pseudometric space (for instance, a finite-dimensional real normed space), the
set-to-set distance `PaperLib.Metric.setDist A B` between a closed nonempty set `A` and a compact
nonempty set `B` is attained at some pair `a ∈ A`, `b ∈ B`. -/
theorem exists_dist_eq_setDist_of_isClosed_of_isCompact {A B : Set E}
    (hAcl : IsClosed A) (hAne : A.Nonempty) (hB : IsCompact B) (hBne : B.Nonempty) :
    ∃ a ∈ A, ∃ b ∈ B, dist a b = PaperLib.Metric.setDist A B := by
  obtain ⟨b, hbB, hbmin⟩ := hB.exists_isMinOn hBne (continuous_infDist_pt A).continuousOn
  obtain ⟨a, haA, hadist⟩ := hAcl.exists_infDist_eq_dist hAne b
  refine ⟨a, haA, b, hbB, le_antisymm ?_ (PaperLib.Metric.setDist_le_dist_of_mem haA hbB)⟩
  rw [dist_comm, ← hadist]
  refine (PaperLib.Metric.le_setDist_iff hAne hBne).mpr fun x hx y hy ↦ ?_
  calc
    infDist b A ≤ infDist y A := hbmin hy
    _ ≤ dist y x := infDist_le_dist_of_mem hx
    _ = dist x y := dist_comm y x

end SetDistAttainment

end Metric

namespace Convex

/-! ### 2. Proper nonempty faces and opposite-vertex hulls -/

section ProperNonemptyFaces

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The collection of nonempty proper faces of a subset `P`. -/
def properNonemptyFaces (P : Set E) : Set (Set E) :=
  {F : Set E | IsFace P F ∧ F.Nonempty ∧ F ≠ P}

/-- Definitional unfolding of `Convex.properNonemptyFaces`. -/
theorem properNonemptyFaces_def (P : Set E) :
    properNonemptyFaces P = {F : Set E | IsFace P F ∧ F.Nonempty ∧ F ≠ P} := by rfl

/-- Membership characterization for `Convex.properNonemptyFaces`. -/
@[simp, grind =]
theorem mem_properNonemptyFaces_iff {P F : Set E} :
    F ∈ properNonemptyFaces P ↔ IsFace P F ∧ F.Nonempty ∧ F ≠ P := by rfl

end ProperNonemptyFaces

section OppositeVertexHull

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The **opposite-vertex hull** $P^F = \mathrm{conv}(\mathrm{ext}(P) \setminus F)$ associated to a
subset `F` of `P`. -/
def oppositeVertexHull (P F : Set E) : Set E := convexHull ℝ (P.extremePoints ℝ \ F)

/-- Definitional unfolding of `Convex.oppositeVertexHull`. -/
theorem oppositeVertexHull_def (P F : Set E) :
    oppositeVertexHull P F = convexHull ℝ (P.extremePoints ℝ \ F) := by rfl

/-- Membership characterization for `Convex.oppositeVertexHull`. -/
@[simp, grind =]
theorem mem_oppositeVertexHull_iff {P F : Set E} {x : E} :
    x ∈ oppositeVertexHull P F ↔ x ∈ convexHull ℝ (P.extremePoints ℝ \ F) := by rfl

/-- For a face `F` of `P`, `oppositeVertexHull P F` equals
`convexHull ℝ (P.extremePoints ℝ \ F.extremePoints ℝ)`. -/
theorem oppositeVertexHull_eq_sdiff_extremePoints [TopologicalSpace E] {P F : Set E}
    (hF : IsFace P F) :
    oppositeVertexHull P F = convexHull ℝ (P.extremePoints ℝ \ F.extremePoints ℝ) := by
  rw [oppositeVertexHull_def, hF.extremePoints_eq]
  congr 1
  ext x
  simp only [Set.mem_sdiff, mem_inter_iff, not_and]
  exact ⟨fun ⟨hxP, hxnotF⟩ ↦ ⟨hxP, fun _ ↦ hxnotF⟩, fun ⟨hxP, hxnot⟩ ↦ ⟨hxP, hxnot hxP⟩⟩

/-- `oppositeVertexHull P` is antitone in `F`. -/
theorem oppositeVertexHull_antitone (P : Set E) : Antitone (oppositeVertexHull P) :=
  fun _ _ h ↦ convexHull_mono (Set.sdiff_subset_sdiff_right h)

end OppositeVertexHull

section PolytopeFaceHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every convex polytope has only finitely many nonempty proper faces. -/
theorem IsPolytope.finite_properNonemptyFaces {P : Set E} (hP : IsPolytope P) :
    (properNonemptyFaces P).Finite :=
  hP.finite_faces.subset fun _ h ↦ h.1

/-- For a convex polytope `P`, `oppositeVertexHull P F` is compact. -/
theorem IsPolytope.isCompact_oppositeVertexHull {P : Set E} (hP : IsPolytope P) (F : Set E) :
    IsCompact (oppositeVertexHull P F) :=
  (hP.extremePoints_finite.subset Set.sdiff_subset).isCompact_convexHull ℝ

/-- For a convex polytope `P` and a proper face `F ≠ P`, `oppositeVertexHull P F` is nonempty. -/
theorem IsPolytope.oppositeVertexHull_nonempty_of_ne {P F : Set E} (hP : IsPolytope P)
    (hF : IsFace P F) (hFP : F ≠ P) : (oppositeVertexHull P F).Nonempty := by
  rw [oppositeVertexHull_def, convexHull_nonempty_iff]
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
  apply hFP
  rw [hF.eq_convexHull_extremePoints hP, Set.inter_eq_left.mpr hemp, ← hP.convexHull_extremePoints]

/-- Every point of `oppositeVertexHull P F` lies in `P`. -/
theorem IsPolytope.oppositeVertexHull_subset {P : Set E} (hP : IsPolytope P) (F : Set E) :
    oppositeVertexHull P F ⊆ P :=
  convexHull_min (Set.sdiff_subset.trans extremePoints_subset) hP.convex

private lemma sdiff_extremePoints_nonempty_of_ne {P F : Set E} (hP : IsPolytope P)
    (hF : IsFace P F) (hFP : F ≠ P) : (P.extremePoints ℝ \ F).Nonempty :=
  convexHull_nonempty_iff.mp (hP.oppositeVertexHull_nonempty_of_ne hF hFP)

private lemma isPolytope_isBounded {P : Set E} (hP : IsPolytope P) : Bornology.IsBounded P := by
  rw [hP.convexHull_extremePoints]
  exact (hP.extremePoints_finite.isCompact_convexHull ℝ).isBounded

private lemma isPolytope_subsingleton_of_extremePoints_subsingleton {P : Set E} (hP : IsPolytope P)
    (hsubV : (P.extremePoints ℝ).Subsingleton) : P.Subsingleton := by
  rcases (P.extremePoints ℝ).eq_empty_or_nonempty with hemp | ⟨u, hu⟩
  · rw [hP.convexHull_extremePoints, hemp, convexHull_empty]
    exact Set.subsingleton_empty
  · have hPsub : P ⊆ {u} :=
      hP.convexHull_extremePoints ▸ convexHull_min (fun _ hw ↦ hsubV hw hu) (convex_singleton u)
    exact Set.subsingleton_singleton.anti hPsub

private lemma disjoint_affineSpan_oppositeVertexHull {P F : Set E} (hP : IsPolytope P)
    (hF : IsFace P F) (hFne : F.Nonempty) :
    Disjoint (affineSpan ℝ F : Set E) (oppositeVertexHull P F) := by
  classical
  obtain ⟨l, hl⟩ := hF hFne
  obtain ⟨x₀, hx₀F⟩ := hFne
  let c : ℝ := l x₀
  have hl_eq_on : F.EqOn l.toAffineMap (AffineMap.const ℝ E c) := fun y hy ↦ by
    have hy' : y ∈ {x ∈ P | ∀ z ∈ P, l z ≤ l x} := hl ▸ hy
    have hx₀' : x₀ ∈ {x ∈ P | ∀ z ∈ P, l z ≤ l x} := hl ▸ hx₀F
    exact le_antisymm (hx₀'.2 y hy'.1) (hy'.2 x₀ hx₀'.1)
  have hl_aff : ∀ p ∈ affineSpan ℝ F, l p = c := fun p hp ↦
    AffineMap.eqOn_affineSpan hl_eq_on hp
  have hl_opp : ∀ q ∈ oppositeVertexHull P F, l q < c := by
    intro q hq
    rw [mem_oppositeVertexHull_iff] at hq
    have hfin : (P.extremePoints ℝ \ F).Finite := hP.extremePoints_finite.subset Set.sdiff_subset
    set S := hfin.toFinset
    have hS : (S : Set E) = P.extremePoints ℝ \ F := hfin.coe_toFinset
    rw [← hS, Finset.convexHull_eq] at hq
    obtain ⟨w, hw_nn, hw_sum, rfl⟩ := hq
    have hlt : ∀ v ∈ S, l v < c := fun v hv ↦ by
      have hv_mem : v ∈ P.extremePoints ℝ \ F := (Set.Finite.mem_toFinset _).mp hv
      have hvP : v ∈ P := extremePoints_subset hv_mem.1
      refine lt_of_le_of_ne ((hl ▸ hx₀F).2 v hvP) fun heq ↦ hv_mem.2 ?_
      rw [hl]
      exact ⟨hvP, fun z hzP ↦ heq ▸ (hl ▸ hx₀F).2 z hzP⟩
    rw [Finset.centerMass_eq_of_sum_1 S id hw_sum, map_sum]
    calc
      ∑ v ∈ S, l (w v • v) = ∑ v ∈ S, w v * l v :=
        Finset.sum_congr rfl fun v _ ↦ by rw [map_smul, smul_eq_mul]
      _ < ∑ v ∈ S, w v * c := by
        have hpos_ex : ∃ v ∈ S, 0 < w v := by
          by_contra hall; push Not at hall
          have hsum0 : ∑ v ∈ S, w v = 0 := Finset.sum_eq_zero fun v hv ↦
            le_antisymm (hall v hv) (hw_nn v hv)
          linarith
        obtain ⟨v₀, hv₀, hwv₀⟩ := hpos_ex
        exact Finset.sum_lt_sum (fun v hv ↦ mul_le_mul_of_nonneg_left (hlt v hv).le (hw_nn v hv))
          ⟨v₀, hv₀, mul_lt_mul_of_pos_left (hlt v₀ hv₀) hwv₀⟩
      _ = c := by rw [← Finset.sum_mul, hw_sum, one_mul]
  exact Set.disjoint_left.mpr fun p hpA hpO ↦ (hl_opp p hpO).ne (hl_aff p hpA)

variable [FiniteDimensional ℝ E]

/-- A convex polytope in a finite-dimensional real normed space has a nonempty proper face if and
only if it has at least two distinct extreme points. -/
theorem IsPolytope.properNonemptyFaces_nonempty_iff_exists_ne_extremePoints
    {P : Set E} (hP : IsPolytope P) :
    (properNonemptyFaces P).Nonempty ↔
      ∃ u ∈ P.extremePoints ℝ, ∃ v ∈ P.extremePoints ℝ, u ≠ v := by
  constructor
  · rintro ⟨F, hF, hFne, hFP⟩
    have hdim : 1 ≤ affineDim P := by
      have := affineDim_lt_of_isFace_ne hP.convex hF hFne hFP; omega
    have hnotSub : ¬ P.Subsingleton := fun hsub ↦ by
      have := affineDim_eq_zero_iff_subsingleton.mpr hsub; omega
    by_contra hnone; push Not at hnone
    exact hnotSub (isPolytope_subsingleton_of_extremePoints_subsingleton hP
      fun u hu v hv ↦ hnone u hu v hv)
  · rintro ⟨u, hu, v, hv, huv⟩
    have huF : IsFace P ({u} : Set E) :=
      (hP.isFace_iff_isExtreme (convex_singleton u)).mpr (isExtreme_singleton.mpr hu)
    refine ⟨{u}, huF, singleton_nonempty u, fun heq ↦ huv ?_⟩
    have hvP : v ∈ P := extremePoints_subset hv
    rw [← heq, mem_singleton_iff] at hvP
    exact hvP.symm

/-- A convex polytope in a finite-dimensional real normed space satisfies `1 ≤ affineDim P` if and
only if it has at least two distinct extreme points. -/
theorem IsPolytope.one_le_affineDim_iff_exists_ne_extremePoints {P : Set E} (hP : IsPolytope P) :
    1 ≤ affineDim P ↔ ∃ u ∈ P.extremePoints ℝ, ∃ v ∈ P.extremePoints ℝ, u ≠ v := by
  constructor
  · intro hdim
    have hnotSub : ¬ P.Subsingleton := fun hsub ↦ by
      have := affineDim_eq_zero_iff_subsingleton.mpr hsub; omega
    by_contra hnone; push Not at hnone
    exact hnotSub (isPolytope_subsingleton_of_extremePoints_subsingleton hP
      fun u hu v hv ↦ hnone u hu v hv)
  · intro h2
    obtain ⟨F, hF, hFne, hFP⟩ := hP.properNonemptyFaces_nonempty_iff_exists_ne_extremePoints.mpr h2
    have := affineDim_lt_of_isFace_ne hP.convex hF hFne hFP
    omega

/-- A convex polytope in a finite-dimensional real normed space has a facet if and only if it has
at least two distinct extreme points. -/
theorem IsPolytope.nonempty_facets_iff_exists_ne_extremePoints {P : Set E} (hP : IsPolytope P) :
    {F : Set E | IsFacet P F}.Nonempty ↔
      ∃ u ∈ P.extremePoints ℝ, ∃ v ∈ P.extremePoints ℝ, u ≠ v := by
  constructor
  · rintro ⟨F, hF⟩
    exact hP.properNonemptyFaces_nonempty_iff_exists_ne_extremePoints.mp
      ⟨F, hF.isFace, hF.nonempty, hF.ne⟩
  · rintro ⟨u, hu, v, hv, huv⟩
    have huF : IsFace P ({u} : Set E) :=
      (hP.isFace_iff_isExtreme (convex_singleton u)).mpr (isExtreme_singleton.mpr hu)
    have hne : ({u} : Set E) ≠ P := fun heq ↦ huv <| by
      have hvP : v ∈ P := extremePoints_subset hv
      rw [← heq, mem_singleton_iff] at hvP
      exact hvP.symm
    obtain ⟨F, hF, -⟩ := exists_isFacet_superset hP huF (singleton_nonempty u) hne
    exact ⟨F, hF⟩

end PolytopeFaceHelpers

/-! ### 3. Pyramidal width (facial distance) -/

section PyramidalWidthDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **pyramidal width** (facial distance) of a subset `P` at `F`: the set-to-set distance
between `F` and the opposite-vertex hull `oppositeVertexHull P F`. -/
noncomputable def facePyramidalWidth (P F : Set E) : ℝ :=
  PaperLib.Metric.setDist F (oppositeVertexHull P F)

/-- Definitional unfolding of `Convex.facePyramidalWidth`. -/
theorem facePyramidalWidth_def (P F : Set E) :
    facePyramidalWidth P F = PaperLib.Metric.setDist F (oppositeVertexHull P F) := by rfl

/-- The **pyramidal width** of `P`: the infimum of `facePyramidalWidth P F` over all nonempty
proper faces `F ∈ properNonemptyFaces P` (totalized to `0` when `P` has no nonempty proper
faces). -/
noncomputable def pyramidalWidth (P : Set E) : ℝ :=
  sInf (facePyramidalWidth P '' properNonemptyFaces P)

/-- Definitional unfolding of `Convex.pyramidalWidth`. -/
theorem pyramidalWidth_def (P : Set E) :
    pyramidalWidth P = sInf (facePyramidalWidth P '' properNonemptyFaces P) := by rfl

/-- `Convex.facePyramidalWidth` is always nonnegative. -/
theorem facePyramidalWidth_nonneg (P F : Set E) : 0 ≤ facePyramidalWidth P F := by
  exact PaperLib.Metric.setDist_nonneg _ _

/-- `Convex.pyramidalWidth` is always nonnegative. -/
theorem pyramidalWidth_nonneg (P : Set E) : 0 ≤ pyramidalWidth P := by
  rw [pyramidalWidth_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨F, -, rfl⟩
  exact facePyramidalWidth_nonneg P F

/-- `pyramidalWidth P` is bounded above by `facePyramidalWidth P F` for every nonempty proper face
`F` of `P`. -/
theorem pyramidalWidth_le_facePyramidalWidth {P F : Set E} (hF : F ∈ properNonemptyFaces P) :
    pyramidalWidth P ≤ facePyramidalWidth P F := by
  rw [pyramidalWidth_def]
  exact csInf_le ⟨0, by rintro _ ⟨G, -, rfl⟩; exact facePyramidalWidth_nonneg P G⟩ ⟨F, hF, rfl⟩

/-- Totalization of `Convex.pyramidalWidth` on a singleton: a singleton has no proper nonempty
faces, so its pyramidal width is `0`. -/
@[simp]
theorem pyramidalWidth_singleton (x : E) : pyramidalWidth ({x} : Set E) = 0 := by
  have hemp : properNonemptyFaces ({x} : Set E) = ∅ := by
    ext F
    simp only [mem_properNonemptyFaces_iff, mem_empty_iff_false, iff_false, not_and]
    intro hF hFne hne
    obtain ⟨z, hz⟩ := hFne
    exact hne (Subset.antisymm hF.subset
      (singleton_subset_iff.mpr (mem_singleton_iff.mp (hF.subset hz) ▸ hz)))
  rw [pyramidalWidth_def, hemp, image_empty, Real.sInf_empty]

/-- For every convex polytope `P`, `pyramidalWidth P ≤ Metric.diam P`. -/
theorem pyramidalWidth_le_diam {P : Set E} (hP : IsPolytope P) :
    pyramidalWidth P ≤ Metric.diam P := by
  rcases (properNonemptyFaces P).eq_empty_or_nonempty with hemp | ⟨F, hF⟩
  · rw [pyramidalWidth_def, hemp, image_empty, Real.sInf_empty]
    exact Metric.diam_nonneg
  · obtain ⟨p, hpF⟩ := hF.2.1
    obtain ⟨q, hq⟩ := hP.oppositeVertexHull_nonempty_of_ne hF.1 hF.2.2
    calc
      pyramidalWidth P ≤ facePyramidalWidth P F := pyramidalWidth_le_facePyramidalWidth hF
      _ ≤ dist p q := PaperLib.Metric.setDist_le_dist_of_mem hpF hq
      _ ≤ Metric.diam P :=
        Metric.dist_le_diam_of_mem (isPolytope_isBounded hP)
          (hF.1.subset hpF) (hP.oppositeVertexHull_subset F hq)

end PyramidalWidthDefs

private lemma exists_isMin_of_finite {α : Type*} {T : Set α} (hTfin : T.Finite)
    (hTne : T.Nonempty) (f : α → ℝ) (hf_nn : ∀ x ∈ T, 0 ≤ f x) :
    ∃ x ∈ T, f x = sInf (f '' T) ∧ ∀ y ∈ T, f x ≤ f y := by
  classical
  let S := hTfin.toFinset
  obtain ⟨x, hxS, hxmin⟩ := S.exists_min_image f (hTfin.toFinset_nonempty.mpr hTne)
  have hx : x ∈ T := (Set.Finite.mem_toFinset _).mp hxS
  have hxmin' : ∀ y ∈ T, f x ≤ f y := fun y hy ↦ hxmin y ((Set.Finite.mem_toFinset _).mpr hy)
  refine ⟨x, hx, le_antisymm (le_csInf (hTne.image f) ?_) ?_, hxmin'⟩
  · rintro _ ⟨y, hy, rfl⟩; exact hxmin' y hy
  · exact csInf_le ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact hf_nn y hy⟩ ⟨x, hx, rfl⟩

section PyramidalWidthFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a convex polytope `P` in a finite-dimensional real normed space and any nonempty proper
face `F ∈ properNonemptyFaces P`, `0 < facePyramidalWidth P F`. -/
theorem facePyramidalWidth_pos {P F : Set E} (hP : IsPolytope P)
    (hF : F ∈ properNonemptyFaces P) : 0 < facePyramidalWidth P F := by
  have hopp_ne := hP.oppositeVertexHull_nonempty_of_ne hF.1 hF.2.2
  have hpos_aff :
      0 < PaperLib.Metric.setDist (affineSpan ℝ F : Set E) (oppositeVertexHull P F) := by
    rw [PaperLib.Metric.setDist_comm]
    exact PaperLib.IsCompact.setDist_pos_of_disjoint (hP.isCompact_oppositeVertexHull F)
      (AffineSubspace.isClosed_of_finiteDimensional _) hopp_ne
      (hF.2.1.mono (subset_affineSpan ℝ F))
      (disjoint_affineSpan_oppositeVertexHull hP hF.1 hF.2.1).symm
  exact hpos_aff.trans_le
    (PaperLib.Metric.setDist_mono hF.2.1 hopp_ne (subset_affineSpan ℝ F) Subset.rfl)

/-- When a convex polytope `P` has at least two distinct extreme points, `facePyramidalWidth P`
attains its minimum over `properNonemptyFaces P`. -/
theorem exists_isMin_facePyramidalWidth {P : Set E} (hP : IsPolytope P)
    (h2 : ∃ u ∈ P.extremePoints ℝ, ∃ v ∈ P.extremePoints ℝ, u ≠ v) :
    ∃ F ∈ properNonemptyFaces P,
      facePyramidalWidth P F = pyramidalWidth P ∧
      ∀ G ∈ properNonemptyFaces P, facePyramidalWidth P F ≤ facePyramidalWidth P G :=
  exists_isMin_of_finite hP.finite_properNonemptyFaces
    (hP.properNonemptyFaces_nonempty_iff_exists_ne_extremePoints.mpr h2)
    (facePyramidalWidth P) fun _ _ ↦ facePyramidalWidth_nonneg _ _

/-- Strictly positive pyramidal width for any convex polytope in a finite-dimensional real normed
space with at least two distinct extreme points. -/
theorem pyramidalWidth_pos {P : Set E} (hP : IsPolytope P)
    (h2 : ∃ u ∈ P.extremePoints ℝ, ∃ v ∈ P.extremePoints ℝ, u ≠ v) :
    0 < pyramidalWidth P := by
  obtain ⟨F, hF, heq, -⟩ := exists_isMin_facePyramidalWidth hP h2
  exact heq ▸ facePyramidalWidth_pos hP hF

/-- Facial monotonicity of pyramidal width: for any face `F` of a convex polytope `P` having at
least two distinct extreme points, `pyramidalWidth P ≤ pyramidalWidth F`. -/
theorem pyramidalWidth_le_of_isFace {P F : Set E} (hP : IsPolytope P) (hF : IsFace P F)
    (h2 : ∃ u ∈ F.extremePoints ℝ, ∃ v ∈ F.extremePoints ℝ, u ≠ v) :
    pyramidalWidth P ≤ pyramidalWidth F := by
  have hPF : IsPolytope F := hP.of_isFace hF
  have hneF : (properNonemptyFaces F).Nonempty :=
    hPF.properNonemptyFaces_nonempty_iff_exists_ne_extremePoints.mpr h2
  rw [pyramidalWidth_def (P := F)]
  refine le_csInf (hneF.image _) ?_
  rintro _ ⟨G, ⟨hGF, hGne, hG_ne_F⟩, rfl⟩
  have hGP : G ∈ properNonemptyFaces P := by
    refine ⟨hF.trans hP hGF, hGne, fun hGP_eq ↦ hG_ne_F ?_⟩
    exact Subset.antisymm hGF.subset (hGP_eq ▸ hF.subset)
  have hopp_sub : oppositeVertexHull F G ⊆ oppositeVertexHull P G := by
    refine convexHull_mono (Set.sdiff_subset_sdiff ?_ Subset.rfl)
    rw [hF.extremePoints_eq]
    exact inter_subset_left
  calc
    pyramidalWidth P ≤ facePyramidalWidth P G := pyramidalWidth_le_facePyramidalWidth hGP
    _ ≤ facePyramidalWidth F G :=
      PaperLib.Metric.setDist_mono hGne (hPF.oppositeVertexHull_nonempty_of_ne hGF hG_ne_F)
        Subset.rfl hopp_sub

end PyramidalWidthFiniteDim

/-! ### 4. Vertex-facet distance -/

section VertexFacetDistDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Distance between the affine span of a subset `F` and the complementary extreme points
`P.extremePoints ℝ \ F`. -/
noncomputable def facetVertexDist (P F : Set E) : ℝ :=
  PaperLib.Metric.setDist (affineSpan ℝ F : Set E) (P.extremePoints ℝ \ F)

/-- Definitional unfolding of `Convex.facetVertexDist`. -/
theorem facetVertexDist_def (P F : Set E) :
    facetVertexDist P F =
      PaperLib.Metric.setDist (affineSpan ℝ F : Set E) (P.extremePoints ℝ \ F) := by
  rfl

/-- The **vertex-facet distance** of `P`: the infimum of `facetVertexDist P F` over all facets
`IsFacet P F` (totalized to `0` when `P` has no facets). -/
noncomputable def vertexFacetDist (P : Set E) : ℝ :=
  sInf (facetVertexDist P '' {F : Set E | IsFacet P F})

/-- Definitional unfolding of `Convex.vertexFacetDist`. -/
theorem vertexFacetDist_def (P : Set E) :
    vertexFacetDist P = sInf (facetVertexDist P '' {F : Set E | IsFacet P F}) := by rfl

/-- `Convex.facetVertexDist` is always nonnegative. -/
theorem facetVertexDist_nonneg (P F : Set E) : 0 ≤ facetVertexDist P F := by
  exact PaperLib.Metric.setDist_nonneg _ _

/-- `Convex.vertexFacetDist` is always nonnegative. -/
theorem vertexFacetDist_nonneg (P : Set E) : 0 ≤ vertexFacetDist P := by
  rw [vertexFacetDist_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨F, -, rfl⟩
  exact facetVertexDist_nonneg P F

/-- `vertexFacetDist P` is bounded above by `facetVertexDist P F` for every facet `F` of `P`. -/
theorem vertexFacetDist_le_facetVertexDist {P F : Set E} (hF : IsFacet P F) :
    vertexFacetDist P ≤ facetVertexDist P F := by
  rw [vertexFacetDist_def]
  exact csInf_le ⟨0, by rintro _ ⟨G, -, rfl⟩; exact facetVertexDist_nonneg P G⟩ ⟨F, hF, rfl⟩

/-- Totalization of `Convex.vertexFacetDist` on a singleton: a singleton has no facets, so its
vertex-facet distance is `0`. -/
@[simp]
theorem vertexFacetDist_singleton (x : E) : vertexFacetDist ({x} : Set E) = 0 := by
  have hemp : {F : Set E | IsFacet ({x} : Set E) F} = ∅ := by
    ext F
    simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro hF
    obtain ⟨z, hz⟩ := hF.nonempty
    exact hF.ne (Subset.antisymm hF.isFace.subset
      (singleton_subset_iff.mpr (mem_singleton_iff.mp (hF.isFace.subset hz) ▸ hz)))
  rw [vertexFacetDist_def, hemp, image_empty, Real.sInf_empty]

/-- For every convex polytope `P`, `vertexFacetDist P ≤ Metric.diam P`. -/
theorem vertexFacetDist_le_diam {P : Set E} (hP : IsPolytope P) :
    vertexFacetDist P ≤ Metric.diam P := by
  rcases {F : Set E | IsFacet P F}.eq_empty_or_nonempty with hemp | ⟨F, hF⟩
  · rw [vertexFacetDist_def, hemp, image_empty, Real.sInf_empty]
    exact Metric.diam_nonneg
  · obtain ⟨p, hpF⟩ := hF.nonempty
    obtain ⟨v, hv⟩ := sdiff_extremePoints_nonempty_of_ne hP hF.isFace hF.ne
    calc
      vertexFacetDist P ≤ facetVertexDist P F := vertexFacetDist_le_facetVertexDist hF
      _ ≤ dist p v := PaperLib.Metric.setDist_le_dist_of_mem (subset_affineSpan ℝ F hpF) hv
      _ ≤ Metric.diam P :=
        Metric.dist_le_diam_of_mem (isPolytope_isBounded hP)
          (hF.isFace.subset hpF) (extremePoints_subset hv.1)

end VertexFacetDistDefs

section VertexFacetDistFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a convex polytope `P` in a finite-dimensional real normed space and any facet `F` of `P`,
`0 < facetVertexDist P F`. -/
theorem facetVertexDist_pos {P F : Set E} (hP : IsPolytope P) (hF : IsFacet P F) :
    0 < facetVertexDist P F := by
  rw [facetVertexDist_def, PaperLib.Metric.setDist_comm]
  exact PaperLib.IsCompact.setDist_pos_of_disjoint
    (hP.extremePoints_finite.subset Set.sdiff_subset).isCompact
    (AffineSubspace.isClosed_of_finiteDimensional _)
    (sdiff_extremePoints_nonempty_of_ne hP hF.isFace hF.ne)
    (hF.nonempty.mono (subset_affineSpan ℝ F))
    ((disjoint_affineSpan_oppositeVertexHull hP hF.isFace hF.nonempty).mono_right
      (subset_convexHull ℝ _)).symm

/-- When a convex polytope `P` has at least two distinct extreme points, `facetVertexDist P`
attains its minimum over the facets of `P`. -/
theorem exists_isMin_facetVertexDist {P : Set E} (hP : IsPolytope P)
    (h2 : ∃ u ∈ P.extremePoints ℝ, ∃ v ∈ P.extremePoints ℝ, u ≠ v) :
    ∃ F, IsFacet P F ∧ facetVertexDist P F = vertexFacetDist P ∧
      ∀ G, IsFacet P G → facetVertexDist P F ≤ facetVertexDist P G := by
  obtain ⟨F, hF, heq, hmin⟩ := exists_isMin_of_finite hP.finite_facets
    (hP.nonempty_facets_iff_exists_ne_extremePoints.mpr h2)
    (facetVertexDist P) fun _ _ ↦ facetVertexDist_nonneg _ _
  exact ⟨F, hF, heq, fun G hG ↦ hmin G hG⟩

/-- Strictly positive vertex-facet distance for any convex polytope in a finite-dimensional real
normed space with at least two distinct extreme points. -/
theorem vertexFacetDist_pos {P : Set E} (hP : IsPolytope P)
    (h2 : ∃ u ∈ P.extremePoints ℝ, ∃ v ∈ P.extremePoints ℝ, u ≠ v) :
    0 < vertexFacetDist P := by
  obtain ⟨F, hF, heq, -⟩ := exists_isMin_facetVertexDist hP h2
  exact heq ▸ facetVertexDist_pos hP hF

end VertexFacetDistFiniteDim

/-! ### 5. Exact evaluation on the unit segment `[0, 1]` -/

section UnitSegment

private lemma extremePoints_Icc_zero_one :
    (Set.Icc (0 : ℝ) 1).extremePoints ℝ = {0, 1} := by
  refine Subset.antisymm ?_ ?_
  · have hconv : Set.Icc (0 : ℝ) 1 = convexHull ℝ ({0, 1} : Set ℝ) := by
      rw [convexHull_pair, segment_eq_Icc zero_le_one]
    exact hconv ▸ extremePoints_convexHull_subset
  · intro x hx
    rcases hx with rfl | rfl
    · have h0 : (0 : ℝ) ∈ ({0} : Set ℝ).extremePoints ℝ := by simp
      rw [isFacet_Icc_zero_one_zero.isFace.extremePoints_eq] at h0
      exact h0.1
    · have h1 : (1 : ℝ) ∈ ({1} : Set ℝ).extremePoints ℝ := by simp
      rw [isFacet_Icc_zero_one_one.isFace.extremePoints_eq] at h1
      exact h1.1

private lemma properNonemptyFaces_Icc_zero_one :
    properNonemptyFaces (Set.Icc (0 : ℝ) 1) = {{0}, {1}} := by
  ext F
  simp only [mem_properNonemptyFaces_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hF, hFne, hFP⟩
    have hlt : affineDim F < affineDim (Set.Icc (0 : ℝ) 1) :=
      affineDim_lt_of_isFace_ne (convex_Icc 0 1) hF hFne hFP
    have hle : affineDim (Set.Icc (0 : ℝ) 1) ≤ 1 := by
      rw [affineDim_def]
      exact (Submodule.finrank_le _).trans_eq (Module.finrank_self ℝ)
    have hsub : F.Subsingleton := affineDim_eq_zero_iff_subsingleton.mp (by omega)
    obtain ⟨x, hxF⟩ := hFne
    have hFeq : F = {x} :=
      Subset.antisymm (fun y hy ↦ mem_singleton_iff.mpr (hsub hy hxF))
        (singleton_subset_iff.mpr hxF)
    subst hFeq
    have hx : x ∈ ({x} : Set ℝ).extremePoints ℝ := by simp
    rw [hF.extremePoints_eq, extremePoints_Icc_zero_one] at hx
    rcases hx.1 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨isFacet_Icc_zero_one_zero.isFace, isFacet_Icc_zero_one_zero.nonempty,
        isFacet_Icc_zero_one_zero.ne⟩
    · exact ⟨isFacet_Icc_zero_one_one.isFace, isFacet_Icc_zero_one_one.nonempty,
        isFacet_Icc_zero_one_one.ne⟩

private lemma facets_Icc_zero_one :
    {F : Set ℝ | IsFacet (Set.Icc (0 : ℝ) 1) F} = {{0}, {1}} := by
  ext F
  simp only [Set.mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun hF ↦ ?_, ?_⟩
  · have hmem : F ∈ properNonemptyFaces (Set.Icc (0 : ℝ) 1) :=
      ⟨hF.isFace, hF.nonempty, hF.ne⟩
    rwa [properNonemptyFaces_Icc_zero_one] at hmem
  · rintro (rfl | rfl)
    · exact isFacet_Icc_zero_one_zero
    · exact isFacet_Icc_zero_one_one

private lemma sdiff_zero_one_zero : ({(0 : ℝ), 1} : Set ℝ) \ {0} = {1} := by
  ext x
  simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
  exact ⟨fun ⟨h, h0⟩ ↦ h.resolve_left h0, fun h ↦ ⟨Or.inr h, by norm_num [h]⟩⟩

private lemma sdiff_zero_one_one : ({(0 : ℝ), 1} : Set ℝ) \ {1} = {0} := by
  ext x
  simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
  exact ⟨fun ⟨h, h1⟩ ↦ h.resolve_right h1, fun h ↦ ⟨Or.inl h, by norm_num [h]⟩⟩

/-- The pyramidal width of the unit segment `[0, 1]` in `ℝ` equals `1`. -/
theorem pyramidalWidth_Icc_zero_one : pyramidalWidth (Set.Icc (0 : ℝ) 1) = 1 := by
  have h0 : facePyramidalWidth (Set.Icc (0 : ℝ) 1) {0} = 1 := by
    rw [facePyramidalWidth_def, oppositeVertexHull_def, extremePoints_Icc_zero_one,
      sdiff_zero_one_zero, convexHull_singleton, PaperLib.Metric.setDist_singleton_left,
      Metric.infDist_singleton, Real.dist_eq]
    norm_num
  have h1 : facePyramidalWidth (Set.Icc (0 : ℝ) 1) {1} = 1 := by
    rw [facePyramidalWidth_def, oppositeVertexHull_def, extremePoints_Icc_zero_one,
      sdiff_zero_one_one, convexHull_singleton, PaperLib.Metric.setDist_singleton_left,
      Metric.infDist_singleton, Real.dist_eq]
    norm_num
  rw [pyramidalWidth_def, properNonemptyFaces_Icc_zero_one, image_pair, h0, h1, pair_eq_singleton,
    csInf_singleton]

/-- The vertex-facet distance of the unit segment `[0, 1]` in `ℝ` equals `1`. -/
theorem vertexFacetDist_Icc_zero_one : vertexFacetDist (Set.Icc (0 : ℝ) 1) = 1 := by
  have haff : ∀ x : ℝ, (affineSpan ℝ ({x} : Set ℝ) : Set ℝ) = {x} := fun x ↦ by simp
  have h0 : facetVertexDist (Set.Icc (0 : ℝ) 1) {0} = 1 := by
    rw [facetVertexDist_def, extremePoints_Icc_zero_one, sdiff_zero_one_zero,
      haff 0, PaperLib.Metric.setDist_singleton_left, Metric.infDist_singleton, Real.dist_eq]
    norm_num
  have h1 : facetVertexDist (Set.Icc (0 : ℝ) 1) {1} = 1 := by
    rw [facetVertexDist_def, extremePoints_Icc_zero_one, sdiff_zero_one_one,
      haff 1, PaperLib.Metric.setDist_singleton_left, Metric.infDist_singleton, Real.dist_eq]
    norm_num
  rw [vertexFacetDist_def, facets_Icc_zero_one, image_pair, h0, h1, pair_eq_singleton,
    csInf_singleton]

end UnitSegment

end Convex
