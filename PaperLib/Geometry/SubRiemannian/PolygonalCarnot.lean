module

public import PaperLib.Geometry.Convex.Busemann.Basic
public import PaperLib.Geometry.Convex.Zonotope
public import PaperLib.Geometry.SubRiemannian.HeisenbergCalculus

import PaperLib.Analysis.PolyhedralBanach.Polytope

/-!
# Polygonal Minkowski Carnot–Carathéodory Metrics on `H_3(ℝ)`

Centrally symmetric convex polygons (`Convex.IsSymmetricConvexPolygon`) and their adjacent
extreme-ray cones in `ℝ²`, piecewise-linear horizontal paths (`Heisenberg.HorizPolygonalPath`) and
symplectic balayage areas, and polygonal Minkowski Carnot–Carathéodory norms and left-invariant
metrics on `H_3(ℝ)` (`ℝ × ℝ × ℝ` with `Heisenberg.symmMul`), including discrete Stokes quadratic
area bounds, parabolic Carnot dilation homogeneity, and central commutator scaling.

## Main declarations

- `Convex.IsSymmetricConvexPolygon`, `Convex.IsAdjacentExtremePair`,
  `Convex.IsSymmetricConvexPolygon.exists_cone_combo`,
  `Convex.IsSymmetricConvexPolygon.even_ncard_extremePoints`,
  `Convex.IsSymmetricConvexPolygon.four_le_ncard_extremePoints`,
  `Convex.planarL1Diamond`, `Convex.isSymmetricConvexPolygon_planarL1Diamond`,
  `Convex.not_isSymmetricConvexPolygon_closedBall_zero_one`.
- `Heisenberg.horizProj`, `Heisenberg.horizSegment`, `Heisenberg.HorizPolygonalPath`,
  `Heisenberg.HorizPolygonalPath.balayageArea`, `Heisenberg.HorizPolygonalPath.minkowskiLength`,
  `Heisenberg.HorizPolygonalPath.abs_balayageArea_le_half_euclideanLength_sq`.
- `Heisenberg.polygonalCCNorm`, `Heisenberg.polygonalCCDist`, `Heisenberg.WithPolygonalCCMetric`,
  `Heisenberg.polygonalCCNorm_symmDilation`, `Heisenberg.polygonalCCNorm_vertical`,
  `Heisenberg.polygonalCCNorm_pos_of_ne_zero`.
-/

@[expose] public section

open Set Metric
open scoped Pointwise RealInnerProductSpace Topology

noncomputable section

namespace Convex

/-! ### 1. Centrally Symmetric Convex Polygons and Adjacent Extreme-Ray Cones -/

section
variable {L : Set (EuclideanSpace ℝ (Fin 2))}

/-- A subset `L ⊆ ℝ²` is a centrally symmetric convex polygon if it is a centered symmetric convex
body (`IsCenteredSymmetricConvexBody L`) and a convex polytope (`IsPolytope L`). -/
def IsSymmetricConvexPolygon (L : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  IsCenteredSymmetricConvexBody L ∧ IsPolytope L

lemma isSymmetricConvexPolygon_def (L : Set (EuclideanSpace ℝ (Fin 2))) :
    IsSymmetricConvexPolygon L = (IsCenteredSymmetricConvexBody L ∧ IsPolytope L) := rfl

@[simp, grind =] lemma isSymmetricConvexPolygon_iff :
    IsSymmetricConvexPolygon L ↔ IsCenteredSymmetricConvexBody L ∧ IsPolytope L := Iff.rfl

/-- Two points `s₁, s₂` form an adjacent extreme pair of `L` if they are distinct extreme points
whose closed segment `[s₁, s₂]` lies in `frontier L`. -/
def IsAdjacentExtremePair (L : Set (EuclideanSpace ℝ (Fin 2)))
    (s₁ s₂ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  s₁ ∈ L.extremePoints ℝ ∧ s₂ ∈ L.extremePoints ℝ ∧ s₁ ≠ s₂ ∧ segment ℝ s₁ s₂ ⊆ frontier L

lemma isAdjacentExtremePair_def (L : Set (EuclideanSpace ℝ (Fin 2)))
    (s₁ s₂ : EuclideanSpace ℝ (Fin 2)) : IsAdjacentExtremePair L s₁ s₂ =
      (s₁ ∈ L.extremePoints ℝ ∧ s₂ ∈ L.extremePoints ℝ ∧ s₁ ≠ s₂ ∧ segment ℝ s₁ s₂ ⊆ frontier L) :=
  rfl

@[simp, grind =] lemma isAdjacentExtremePair_iff {s₁ s₂ : EuclideanSpace ℝ (Fin 2)} :
    IsAdjacentExtremePair L s₁ s₂ ↔
      s₁ ∈ L.extremePoints ℝ ∧ s₂ ∈ L.extremePoints ℝ ∧ s₁ ≠ s₂ ∧ segment ℝ s₁ s₂ ⊆ frontier L :=
  Iff.rfl

/-- Symmetry of adjacent extreme pairs under swapping the two endpoints. -/
theorem IsAdjacentExtremePair.symm {s₁ s₂ : EuclideanSpace ℝ (Fin 2)}
    (h : IsAdjacentExtremePair L s₁ s₂) : IsAdjacentExtremePair L s₂ s₁ :=
  ⟨h.2.1, h.1, h.2.2.1.symm, segment_symm ℝ s₁ s₂ ▸ h.2.2.2⟩

/-- Antipodal invariance of adjacent extreme pairs of a centered symmetric convex body. -/
theorem IsAdjacentExtremePair.neg (hL : IsCenteredSymmetricConvexBody L)
    {s₁ s₂ : EuclideanSpace ℝ (Fin 2)} (h : IsAdjacentExtremePair L s₁ s₂) :
    IsAdjacentExtremePair L (-s₁) (-s₂) :=
  ⟨hL.neg_mem_extremePoints_iff.mpr h.1, hL.neg_mem_extremePoints_iff.mpr h.2.1,
    fun heq ↦ h.2.2.1 (neg_inj.mp heq), fun _ ⟨a, b, ha, hb, hab, hx⟩ ↦ by
      rw [← hx, hL.mem_frontier_iff_gauge_eq_one, ← hL.gauge_neg,
        ← hL.mem_frontier_iff_gauge_eq_one]
      exact h.2.2.2 ⟨a, b, ha, hb, hab, by simp [smul_neg, add_comm]⟩⟩

/-- On the nonnegative cone spanned by an adjacent extreme pair `(s₁, s₂)` of `L`,
`gauge L (a • s₁ + b • s₂) = a + b`. -/
theorem IsAdjacentExtremePair.gauge_combo (hL : IsCenteredSymmetricConvexBody L)
    {s₁ s₂ : EuclideanSpace ℝ (Fin 2)} (hadj : IsAdjacentExtremePair L s₁ s₂) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : gauge L (a • s₁ + b • s₂) = a + b := by
  by_cases hab : a + b = 0
  · simp [show a = 0 by linarith, show b = 0 by linarith]
  · have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    let w := (a / (a + b)) • s₁ + (b / (a + b)) • s₂
    have hw := hL.mem_frontier_iff_gauge_eq_one.mp (hadj.2.2.2
      ⟨a / (a + b), b / (a + b), div_nonneg ha hpos.le, div_nonneg hb hpos.le, by field_simp, rfl⟩)
    rw [show a • s₁ + b • s₂ = (a + b) • w by
        simp [w, smul_add, smul_smul, mul_div_cancel₀ _ hpos.ne'],
      hL.gauge_smul, hw, mul_one, abs_of_pos hpos]

/-- Distinct rays spanned by an adjacent extreme pair `(s₁, s₂)` satisfy `planarCross s₁ s₂ ≠ 0`. -/
theorem IsAdjacentExtremePair.planarCross_ne_zero (hL : IsCenteredSymmetricConvexBody L)
    {s₁ s₂ : EuclideanSpace ℝ (Fin 2)} (hadj : IsAdjacentExtremePair L s₁ s₂) :
    EuclideanGeometry.planarCross s₁ s₂ ≠ 0 := fun hcross ↦ by
  have hs₁_g := hL.mem_frontier_iff_gauge_eq_one.mp (hadj.2.2.2 (left_mem_segment ℝ s₁ s₂))
  have hs₂_g := hL.mem_frontier_iff_gauge_eq_one.mp (hadj.2.2.2 (right_mem_segment ℝ s₁ s₂))
  have hs₁_ne : s₁ ≠ 0 := fun h0 ↦ by simp [h0] at hs₁_g
  obtain ⟨c, rfl⟩ : ∃ c : ℝ, s₂ = c • s₁ := by
    by_cases h0 : s₁ 0 ≠ 0
    · refine ⟨s₂ 0 / s₁ 0, ?_⟩; ext i; fin_cases i
      · simp [div_mul_cancel₀ _ h0]
      · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul]
        rw [EuclideanGeometry.planarCross_def] at hcross; field_simp [h0]; linarith
    · push Not at h0
      have h1 : s₁ 1 ≠ 0 := fun h1 ↦ hs₁_ne (by ext i; fin_cases i <;> assumption)
      refine ⟨s₂ 1 / s₁ 1, ?_⟩; ext i; fin_cases i
      · rw [EuclideanGeometry.planarCross_def, h0, zero_mul, zero_sub, neg_eq_zero] at hcross
        simp [h0, eq_zero_of_ne_zero_of_mul_left_eq_zero h1 hcross]
      · simp [div_mul_cancel₀ _ h1]
  rw [hL.gauge_smul, hs₁_g, mul_one] at hs₂_g
  rcases abs_eq (zero_le_one' ℝ) |>.mp hs₂_g with rfl | rfl
  · exact hadj.2.2.1 (one_smul ℝ s₁).symm
  · have h0_seg : (0 : EuclideanSpace ℝ (Fin 2)) ∈ segment ℝ s₁ ((-1 : ℝ) • s₁) :=
      ⟨1 / 2, 1 / 2, by positivity, by positivity, by norm_num, by ext i; simp⟩
    have h0g := hL.mem_frontier_iff_gauge_eq_one.mp (hadj.2.2.2 h0_seg)
    simp at h0g

end

private lemma fin2_norm_single_zero (c : ℝ) :
    ‖(EuclideanSpace.single 0 c : EuclideanSpace ℝ (Fin 2))‖ = |c| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.sqrt_sq_eq_abs]

private lemma fin2_eq_zero_of_eq_neg {v : EuclideanSpace ℝ (Fin 2)} (h : v = -v) : v = 0 := by
  ext i; have hi : v i = -v i := by simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) h
  simp only [PiLp.zero_apply]; linarith

namespace IsSymmetricConvexPolygon
variable {L : Set (EuclideanSpace ℝ (Fin 2))}

/-- Underlying centered symmetric convex body of a symmetric convex polygon. -/
theorem isCenteredSymmetricConvexBody (hL : IsSymmetricConvexPolygon L) :
    IsCenteredSymmetricConvexBody L := hL.1

/-- Underlying convex polytope property of a symmetric convex polygon. -/
theorem isPolytope (hL : IsSymmetricConvexPolygon L) : IsPolytope L := hL.2

private theorem isCompactPolyhedron_self (hL : IsSymmetricConvexPolygon L) :
    IsCompactPolyhedron L :=
  isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨hL.1.nonempty, hL.2⟩

/-- Finiteness of `extremePoints ℝ L` for a symmetric convex polygon. -/
theorem extremePoints_finite (hL : IsSymmetricConvexPolygon L) : (L.extremePoints ℝ).Finite :=
  hL.2.extremePoints_finite

/-- Krein–Milman convex-hull recovery `L = convexHull ℝ (L.extremePoints ℝ)`. -/
theorem convexHull_extremePoints (hL : IsSymmetricConvexPolygon L) :
    L = convexHull ℝ (L.extremePoints ℝ) := hL.2.convexHull_extremePoints

/-- Antipodal invariance of `extremePoints ℝ L`. -/
theorem neg_mem_extremePoints_iff (hL : IsSymmetricConvexPolygon L)
    {v : EuclideanSpace ℝ (Fin 2)} : -v ∈ L.extremePoints ℝ ↔ v ∈ L.extremePoints ℝ :=
  hL.1.neg_mem_extremePoints_iff

/-- The origin is never an extreme point of a symmetric convex polygon. -/
theorem zero_notMem_extremePoints (hL : IsSymmetricConvexPolygon L) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉ L.extremePoints ℝ := fun h0 ↦ by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hL.1.mem_nhds_zero
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (r / 2)
  have he₀_mem : e₀ ∈ L := hball (by
    rw [mem_ball_zero_iff, fin2_norm_single_zero, abs_of_pos (by positivity)]; linarith)
  have heq := (mem_extremePoints_iff_left.mp h0).2 e₀ he₀_mem (-e₀) (hL.1.neg_mem he₀_mem)
    ⟨1 / 2, 1 / 2, by positivity, by positivity, by norm_num, by simp⟩
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq; simp [e₀] at h1; linarith

/-- Every extreme point of a symmetric convex polygon has unit Minkowski gauge. -/
theorem gauge_eq_one_of_mem_extremePoints (hL : IsSymmetricConvexPolygon L)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ L.extremePoints ℝ) : gauge L v = 1 := by
  rw [← hL.1.mem_frontier_iff_gauge_eq_one, frontier, hL.1.isClosed.closure_eq]
  refine ⟨hv.1, fun hint ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior v hint
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (r / 2)
  have hvp : v + u ∈ L := interior_subset (hball (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, fin2_norm_single_zero,
      abs_of_pos (by positivity)]; linarith))
  have hvm : v - u ∈ L := interior_subset (hball (by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, fin2_norm_single_zero,
      abs_of_pos (by positivity)]; linarith))
  have heq := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w - v) 0)
    ((mem_extremePoints_iff_left.mp hv).2 (v + u) hvp (v - u) hvm
      ⟨1 / 2, 1 / 2, by positivity, by positivity, by norm_num, by ext i; simp; ring⟩)
  simp [u] at heq; linarith

private theorem affineDim_self (hL : IsSymmetricConvexPolygon L) : affineDim L = 2 := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hL.1.mem_nhds_zero
  refine le_antisymm
    (by have h := Submodule.finrank_le (vectorSpan ℝ L); rwa [finrank_euclideanSpace_fin] at h) ?_
  have h := affineDim_mono ((closedBall_subset_ball (half_lt_self hr)).trans hball)
  rwa [affineDim_closedBall_eq_finrank _ (by positivity), finrank_euclideanSpace_fin] at h

private theorem exists_isAdjacentExtremePair_of_isFacet_aux (hL : IsSymmetricConvexPolygon L)
    {F : Set (EuclideanSpace ℝ (Fin 2))} (hF : IsFacet L F) :
    ∃ s₁ s₂ : EuclideanSpace ℝ (Fin 2), IsAdjacentExtremePair L s₁ s₂ ∧ F = segment ℝ s₁ s₂ := by
  have hdimF : affineDim F = 1 := by have := hF.2.2.2; rw [hL.affineDim_self] at this; omega
  have hF_hull := (hL.2.of_isFace hF.1).convexHull_extremePoints
  have hExt_not_sub : ¬ (F.extremePoints ℝ).Subsingleton := fun hsub ↦ one_ne_zero
    (hdimF.symm.trans (affineDim_eq_zero_iff_subsingleton.mpr (by
      rcases (F.extremePoints ℝ).eq_empty_or_nonempty with hemp | ⟨x, hx⟩
      · rw [hF_hull, hemp, convexHull_empty]; exact subsingleton_empty
      · rw [hF_hull, Subset.antisymm (fun y hy ↦ mem_singleton_iff.mpr (hsub hy hx))
          (singleton_subset_iff.mpr hx), convexHull_singleton]; exact subsingleton_singleton)))
  obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := Set.not_subsingleton_iff.mp hExt_not_sub
  have hdir_sub : vectorSpan ℝ F = Submodule.span ℝ {s₁ - s₂} := (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (singleton_subset_iff.mpr (vsub_mem_vectorSpan ℝ hs₁.1 hs₂.1)))
    (by rw [vsub_eq_sub, finrank_span_singleton (sub_ne_zero.mpr hne),
          ← affineDim_def, hdimF])).symm
  have hExt_sub : F.extremePoints ℝ ⊆ {s₁, s₂} := fun x hx ↦ by
    by_contra hx_not; simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx_not
    obtain ⟨r, hr_eq⟩ := Submodule.mem_span_singleton.mp
      (hdir_sub ▸ vsub_mem_vectorSpan ℝ hx.1 hs₂.1)
    have hx_line : x = r • s₁ + (1 - r) • s₂ := by
      ext i; have hi := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) hr_eq
      simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
      linarith
    have hray : ∀ {a b : EuclideanSpace ℝ (Fin 2)} {t : ℝ}, a ∈ F.extremePoints ℝ → b ∈ F →
        a ≠ x → 1 < t → x = t • a + (1 - t) • b → False := fun {a b t} ha hb hax ht1 hxl ↦
      hax.symm ((mem_extremePoints_iff_left.mp ha).2 x hx.1 b hb
        ⟨1 / t, (t - 1) / t, div_pos zero_lt_one (by linarith), div_pos (by linarith) (by linarith),
          by field_simp [(by linarith : t ≠ 0)]; ring,
          by rw [hxl]; ext i; simp; field_simp [(by linarith : t ≠ 0)]; ring⟩)
    rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
    · exact hray (t := 1 - r) hs₂ hs₁.1 (Ne.symm hx_not.2) (by linarith)
        (by rw [hx_line, sub_sub_cancel, add_comm])
    · exact hx_not.2 (by simpa using hx_line)
    · rcases lt_trichotomy r 1 with hr_lt1 | rfl | hr_gt1
      · exact hx_not.1 ((mem_extremePoints_iff_left.mp hx).2 s₁ hs₁.1 s₂ hs₂.1
          ⟨r, 1 - r, hr_pos, by linarith, by ring, hx_line.symm⟩).symm
      · exact hx_not.1 (by simpa using hx_line)
      · exact hray hs₁ hs₂.1 (Ne.symm hx_not.1) hr_gt1 hx_line
  have hF_seg : F = segment ℝ s₁ s₂ := by
    rw [hF_hull, Subset.antisymm hExt_sub (insert_subset hs₁ (singleton_subset_iff.mpr hs₂)),
      convexHull_pair]
  have hF_fr : F ⊆ frontier L := by
    have hF_disj : F = L ∨ ∃ (l : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) (c : ℝ),
        l ≠ 0 ∧ L ⊆ l.supportingHalfspace c ∧ F = L ∩ frontier (l.supportingHalfspace c) :=
      ((hL.isCompactPolyhedron_self.isFace_tfae hF.2.1).out 1 3).mp hF.1
    obtain ⟨l, c, hl_ne, hL_sub, hF_inter⟩ := hF_disj.resolve_left hF.2.2.1
    intro y hy; rw [frontier, hL.1.isClosed.closure_eq]; refine ⟨hF.1.subset hy, fun hy_int ↦ ?_⟩
    have hy_fl := (hF_inter ▸ hy).2; have hy_in := interior_mono hL_sub hy_int
    rw [ContinuousLinearMap.frontier_supportingHalfspace hl_ne] at hy_fl
    rw [ContinuousLinearMap.interior_supportingHalfspace hl_ne] at hy_in; exact hy_in.ne hy_fl
  exact ⟨s₁, s₂, ⟨(hF.1.extremePoints_eq ▸ hs₁).1, (hF.1.extremePoints_eq ▸ hs₂).1, hne,
    hF_seg ▸ hF_fr⟩, hF_seg⟩

private lemma exists_facet_for_unit_ray (hL : IsSymmetricConvexPolygon L)
    {w : EuclideanSpace ℝ (Fin 2)} (hw_fr : w ∈ frontier L) :
    ∃ s₁ s₂ : EuclideanSpace ℝ (Fin 2), IsAdjacentExtremePair L s₁ s₂ ∧ w ∈ segment ℝ s₁ s₂ := by
  have hw_L : w ∈ L := (hL.1.isClosed.closure_eq ▸ frontier_subset_closure) hw_fr
  have hne_self : minimalFace L w ≠ L := fun heq ↦ by
    obtain ⟨_, _, r, l, c, _, hl_ne, hL_eq⟩ :=
      isCompactPolyhedron_iff_exists_ne_zero_supportingHalfspace
        (E := EuclideanSpace ℝ (Fin 2)).mp hL.isCompactPolyhedron_self
    have hw_not_int : w ∉ interior L := hw_fr.2
    rw [hL_eq, interior_iInter_of_finite] at hw_not_int
    simp only [mem_iInter, ContinuousLinearMap.interior_supportingHalfspace (hl_ne _),
      mem_ofPred_eq, not_forall, not_lt] at hw_not_int
    obtain ⟨i, hci_le⟩ := hw_not_int
    have hsub_i : L ⊆ (l i).supportingHalfspace (c i) := fun x hx ↦ (hL_eq ▸ hx |> mem_iInter.mp) i
    let H : Set (EuclideanSpace ℝ (Fin 2)) := L ∩ frontier ((l i).supportingHalfspace (c i))
    have hw_H : w ∈ H := ⟨hw_L, by
      rw [ContinuousLinearMap.frontier_supportingHalfspace (hl_ne i)]
      exact le_antisymm (hsub_i hw_L) hci_le⟩
    have hH_disj : H = L ∨ ∃ (l' : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) (c' : ℝ),
        l' ≠ 0 ∧ L ⊆ l'.supportingHalfspace c' ∧ H = L ∩ frontier (l'.supportingHalfspace c') :=
      Or.inr ⟨l i, c i, hl_ne i, hsub_i, rfl⟩
    have hH_face : IsFace L H :=
      ((hL.isCompactPolyhedron_self.isFace_tfae ⟨w, hw_H⟩).out 3 1).mp hH_disj
    have h0_in := interior_mono hsub_i hL.1.zero_mem_interior
    have h0_fr := ((heq ▸ minimalFace_subset hH_face hw_H) hL.1.zero_mem).2
    rw [ContinuousLinearMap.interior_supportingHalfspace (hl_ne i)] at h0_in
    rw [ContinuousLinearMap.frontier_supportingHalfspace (hl_ne i)] at h0_fr; exact h0_in.ne h0_fr
  obtain ⟨F, hF, hmin_sub⟩ := exists_isFacet_superset hL.2 (isFace_minimalFace hL.2 hw_L)
    (minimalFace_nonempty L w) hne_self
  obtain ⟨s₁, s₂, hadj, hF_eq⟩ := hL.exists_isAdjacentExtremePair_of_isFacet_aux hF
  exact ⟨s₁, s₂, hadj, hF_eq ▸ hmin_sub (mem_minimalFace L w)⟩

/-- Every symmetric convex polygon admits at least one adjacent extreme pair. -/
theorem exists_isAdjacentExtremePair (hL : IsSymmetricConvexPolygon L) :
    ∃ s₁ s₂ : EuclideanSpace ℝ (Fin 2), IsAdjacentExtremePair L s₁ s₂ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hg_pos := hL.1.pos_gauge_of_ne_zero (x := e₀) fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [e₀] at this
  obtain ⟨s₁, s₂, hadj, _⟩ := hL.exists_facet_for_unit_ray (by
    rw [hL.1.mem_frontier_iff_gauge_eq_one, hL.1.gauge_smul, abs_of_pos (inv_pos.mpr hg_pos),
      inv_mul_cancel₀ hg_pos.ne'])
  exact ⟨s₁, s₂, hadj⟩

/-- **Adjacent extreme-ray cone decomposition**: for any symmetric convex polygon `L ⊆ ℝ²` and
vector `v`, there exist an adjacent extreme pair `(s₁, s₂)` and `α, β ≥ 0` with
`v = α • s₁ + β • s₂` and `gauge L v = α + β`. -/
theorem exists_cone_combo (hL : IsSymmetricConvexPolygon L) (v : EuclideanSpace ℝ (Fin 2)) :
    ∃ s₁ s₂ : EuclideanSpace ℝ (Fin 2), ∃ α β : ℝ,
      IsAdjacentExtremePair L s₁ s₂ ∧ 0 ≤ α ∧ 0 ≤ β ∧
        v = α • s₁ + β • s₂ ∧ gauge L v = α + β := by
  by_cases hv : v = 0
  · obtain ⟨s₁, s₂, hadj⟩ := hL.exists_isAdjacentExtremePair
    exact ⟨s₁, s₂, 0, 0, hadj, le_rfl, le_rfl, by simp [hv], by simp [hv]⟩
  · have hg_pos : 0 < gauge L v := hL.1.pos_gauge_of_ne_zero hv
    obtain ⟨s₁, s₂, hadj, t₁, t₂, ht₁, ht₂, ht_sum, hw_comb⟩ := hL.exists_facet_for_unit_ray
      (w := (gauge L v)⁻¹ • v) (by
        rw [hL.1.mem_frontier_iff_gauge_eq_one, hL.1.gauge_smul, abs_of_pos (inv_pos.mpr hg_pos),
          inv_mul_cancel₀ hg_pos.ne'])
    refine ⟨s₁, s₂, gauge L v * t₁, gauge L v * t₂, hadj, mul_nonneg hg_pos.le ht₁,
      mul_nonneg hg_pos.le ht₂, ?_, by linear_combination -(gauge L v) * ht_sum⟩
    simpa [smul_add, smul_smul, mul_inv_cancel₀ hg_pos.ne'] using
      congrArg (gauge L v • ·) hw_comb.symm

/-- The set of extreme points of a symmetric convex polygon has even cardinality. -/
theorem even_ncard_extremePoints (hL : IsSymmetricConvexPolygon L) :
    Even (L.extremePoints ℝ).ncard := by
  classical
  let E := hL.extremePoints_finite.toFinset
  rw [Set.ncard_eq_toFinset_card _ hL.extremePoints_finite]
  have hinv : ∀ x ∈ E, -x ∈ E := fun x hx ↦ by
    rw [Finite.mem_toFinset] at hx ⊢; exact hL.neg_mem_extremePoints_iff.mpr hx
  let posPred (x : EuclideanSpace ℝ (Fin 2)) : Prop := 0 < x 0 ∨ (x 0 = 0 ∧ 0 < x 1)
  have hbij : (E.filter posPred).card = (E.filter (fun x ↦ ¬ posPred x)).card := by
    refine Finset.card_bij (fun x _ ↦ -x) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ neg_inj.mp h)
      (fun y hy ↦ ?_)
    · rw [Finset.mem_filter] at hx ⊢; refine ⟨hinv x hx.1, ?_⟩
      rcases hx.2 with h0 | ⟨h0, h1⟩
      · rintro (hn0 | ⟨hn0, _⟩) <;> (simp only [PiLp.neg_apply] at hn0; linarith)
      · rintro (hn0 | ⟨_, hn1⟩) <;> simp only [PiLp.neg_apply, h0] at * <;> linarith
    · rw [Finset.mem_filter] at hy
      refine ⟨-y, Finset.mem_filter.mpr ⟨hinv y hy.1, ?_⟩, neg_neg y⟩; by_contra hnot
      have hy_ne0 : y ≠ 0 := fun h0 ↦ hL.zero_notMem_extremePoints
        (h0 ▸ hL.extremePoints_finite.mem_toFinset.mp hy.1)
      rcases lt_trichotomy (y 0) 0 with hy0 | hy0 | hy0
      · exact hnot (Or.inl (by simp; linarith))
      · rcases lt_trichotomy (y 1) 0 with hy1 | hy1 | hy1
        · exact hnot (Or.inr ⟨by simp [hy0], by simp; linarith⟩)
        · exact hy_ne0 (by ext i; fin_cases i <;> assumption)
        · exact hy.2 (Or.inr ⟨hy0, hy1⟩)
      · exact hy.2 (Or.inl hy0)
  rw [(Finset.card_filter_add_card_filter_not posPred).symm, hbij]
  exact ⟨(E.filter (fun x ↦ ¬ posPred x)).card, rfl⟩

/-- Every symmetric convex polygon in `ℝ²` has at least `4` extreme points. -/
theorem four_le_ncard_extremePoints (hL : IsSymmetricConvexPolygon L) :
    4 ≤ (L.extremePoints ℝ).ncard := by
  obtain ⟨s₁, s₂, hadj⟩ := hL.exists_isAdjacentExtremePair
  have hcross := hadj.planarCross_ne_zero hL.1
  have h13 : s₁ ≠ -s₁ := fun h ↦ hL.zero_notMem_extremePoints (fin2_eq_zero_of_eq_neg h ▸ hadj.1)
  have h14 : s₁ ≠ -s₂ := fun h ↦ hcross (by
    rw [h, show -s₂ = (-1 : ℝ) • s₂ by simp, EuclideanGeometry.planarCross_smul_left,
      EuclideanGeometry.planarCross_self, mul_zero])
  have h23 : s₂ ≠ -s₁ := fun h ↦ hcross (by
    rw [h, show -s₁ = (-1 : ℝ) • s₁ by simp, EuclideanGeometry.planarCross_smul_right,
      EuclideanGeometry.planarCross_self, mul_zero])
  have h24 : s₂ ≠ -s₂ := fun h ↦ hL.zero_notMem_extremePoints (fin2_eq_zero_of_eq_neg h ▸ hadj.2.1)
  classical
  let F : Finset (EuclideanSpace ℝ (Fin 2)) := {s₁, s₂, -s₁, -s₂}
  calc 4 = F.card := by symm; simp [F, hadj.2.2.1, h13, h14, h23, h24, neg_inj]
    _ = (F : Set (EuclideanSpace ℝ (Fin 2))).ncard := (Set.ncard_coe_finset F).symm
    _ ≤ (L.extremePoints ℝ).ncard := Set.ncard_le_ncard
        (by simp [F, insert_subset_iff, hadj.1, hadj.2.1, hL.neg_mem_extremePoints_iff])
        hL.extremePoints_finite

end IsSymmetricConvexPolygon

/-- Concrete positive witness: the planar `ℓ¹` diamond `{v ∈ ℝ² | |v 0| + |v 1| ≤ 1}`. -/
def planarL1Diamond : Set (EuclideanSpace ℝ (Fin 2)) := {v | |v 0| + |v 1| ≤ 1}

lemma planarL1Diamond_def :
    planarL1Diamond = {v : EuclideanSpace ℝ (Fin 2) | |v 0| + |v 1| ≤ 1} := rfl

@[simp, grind =] lemma mem_planarL1Diamond_iff {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ planarL1Diamond ↔ |v 0| + |v 1| ≤ 1 := Iff.rfl

/-- The planar `ℓ¹` diamond equals `convexHull ℝ {±e₀, ±e₁}` and is a symmetric convex polygon. -/
theorem isSymmetricConvexPolygon_planarL1Diamond : IsSymmetricConvexPolygon planarL1Diamond := by
  classical
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := {e₀, e₁, -e₀, -e₁}
  have hconv : Convex ℝ planarL1Diamond := fun x hx y hy a b ha hb hab ↦ by
    rw [mem_planarL1Diamond_iff] at hx hy ⊢
    calc |a • x 0 + b • y 0| + |a • x 1 + b • y 1|
        ≤ (|a • x 0| + |b • y 0|) + (|a • x 1| + |b • y 1|) :=
          add_le_add (abs_add_le _ _) (abs_add_le _ _)
      _ = a * (|x 0| + |x 1|) + b * (|y 0| + |y 1|) := by
          simp only [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]; ring
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
          (mul_le_mul_of_nonneg_left hy hb)
      _ = 1 := by linear_combination hab
  have hpoly : IsPolytope planarL1Diamond := ⟨S, Subset.antisymm (convexHull_min (fun v hv ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff,
        S] at hv; rcases hv with rfl | rfl | rfl | rfl <;> simp [e₀, e₁]) hconv) fun x hx ↦ by
    rw [mem_planarL1Diamond_iff] at hx
    let r : ℝ := 1 - (|x 0| + |x 1|)
    let w₀p : ℝ := (|x 0| + x 0) / 2 + r / 2; let w₀m : ℝ := (|x 0| - x 0) / 2 + r / 2
    let w₁p : ℝ := (|x 1| + x 1) / 2; let w₁m : ℝ := (|x 1| - x 1) / 2
    let H := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))
    have hH := convex_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))
    have hpair : ∀ (u : EuclideanSpace ℝ (Fin 2)) (p q : ℝ), u ∈ H → -u ∈ H → 0 ≤ p → 0 ≤ q →
        ∃ z ∈ H, (p + q) • z = p • u + q • (-u) := fun u p q hu hnu hp hq ↦ by
      by_cases hpq : p + q = 0
      · exact ⟨u, hu, by simp [show p = 0 by linarith, show q = 0 by linarith]⟩
      · exact ⟨(p / (p + q)) • u + (q / (p + q)) • (-u), hH hu hnu (div_nonneg hp (by linarith))
          (div_nonneg hq (by linarith)) (by rw [← add_div, div_self hpq]),
          by simp [smul_add, smul_smul, mul_div_cancel₀ _ hpq]⟩
    obtain ⟨u₀, hu₀, hdu₀⟩ := hpair e₀ w₀p w₀m (subset_convexHull ℝ _ (by simp [S]))
      (subset_convexHull ℝ _ (by simp [S])) (by dsimp only [w₀p, r]; linarith [neg_abs_le (x 0)])
      (by dsimp only [w₀m, r]; linarith [le_abs_self (x 0)])
    obtain ⟨u₁, hu₁, hdu₁⟩ := hpair e₁ w₁p w₁m (subset_convexHull ℝ _ (by simp [S]))
      (subset_convexHull ℝ _ (by simp [S])) (by dsimp only [w₁p]; linarith [neg_abs_le (x 1)])
      (by dsimp only [w₁m]; linarith [le_abs_self (x 1)])
    have hx_comb : (w₀p + w₀m) • u₀ + (w₁p + w₁m) • u₁ = x := by
      rw [hdu₀, hdu₁]; ext i; fin_cases i <;> simp [e₀, e₁, w₀p, w₀m, w₁p, w₁m] <;> ring
    exact hx_comb ▸ hH hu₀ hu₁ (by dsimp only [w₀p, w₀m, r]; linarith [abs_nonneg (x 0)])
      (by dsimp only [w₁p, w₁m]; linarith [abs_nonneg (x 1)]) (by ring)⟩
  refine ⟨⟨hconv, hpoly.isCompact.isClosed, hpoly.isBounded, mem_interior.mpr
      ⟨ball 0 (1 / 2), fun x hx ↦ ?_, isOpen_ball, mem_ball_self (by positivity)⟩, fun x hx ↦ by
    rw [mem_planarL1Diamond_iff] at hx ⊢; simpa using hx⟩, hpoly⟩
  rw [mem_ball_zero_iff] at hx; rw [mem_planarL1Diamond_iff]
  linarith [show |x 0| ≤ ‖x‖ by simpa using PiLp.norm_apply_le x 0,
    show |x 1| ≤ ‖x‖ by simpa using PiLp.norm_apply_le x 1]

/-- Negative witness: the closed Euclidean unit disk in `ℝ²` is NOT a symmetric convex polygon. -/
theorem not_isSymmetricConvexPolygon_closedBall_zero_one :
    ¬ IsSymmetricConvexPolygon (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := fun hpoly ↦ by
  let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦ WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
  have hf_norm : ∀ θ : ℝ, ‖f θ‖ = 1 := fun θ ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [f, Real.cos_sq_add_sin_sq]
  have hf_ext : ∀ θ : ℝ, f θ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).extremePoints ℝ := by
    intro θ; rw [mem_extremePoints_iff_left]
    refine ⟨by rw [mem_closedBall_zero_iff, hf_norm], fun x hx y hy ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    rw [mem_closedBall_zero_iff] at hx hy
    have hinner : inner ℝ (a • x + b • y) (f θ) = 1 := by
      rw [hcomb, real_inner_self_eq_norm_sq, hf_norm, one_pow]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at hinner
    have hx_le : inner ℝ x (f θ) ≤ 1 := (real_inner_le_norm x (f θ)).trans (by simp [hf_norm, hx])
    have hy_le : inner ℝ y (f θ) ≤ 1 := (real_inner_le_norm y (f θ)).trans (by simp [hf_norm, hy])
    have hx_eq1 : inner ℝ x (f θ) = 1 := by nlinarith
    have hx_norm1 : ‖x‖ = 1 := le_antisymm hx (by
      have := real_inner_le_norm x (f θ); rwa [hx_eq1, hf_norm, mul_one] at this)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by rw [norm_sub_sq_real, hx_norm1, hf_norm, hx_eq1]; ring)))
  have hinj : Set.InjOn f (Ico 0 (Real.pi / 2)) := fun θ₁ h₁ θ₂ h₂ heq ↦
    Real.injOn_cos ⟨h₁.1, h₁.2.le.trans (by linarith [Real.pi_pos])⟩
      ⟨h₂.1, h₂.2.le.trans (by linarith [Real.pi_pos])⟩
      (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq)
  exact ((Ico_infinite (by positivity : (0 : ℝ) < Real.pi / 2)).image hinj)
    (hpoly.extremePoints_finite.subset fun y ⟨θ, _, hy⟩ ↦ hy ▸ hf_ext θ)

end Convex

namespace Heisenberg

/-! ### 2. Piecewise-Linear Horizontal Curves and Balayage Area on `H_3(ℝ)` -/

/-- Horizontal projection `(x, y, z) ↦ (x, y)` from symmetric coordinates `ℝ × ℝ × ℝ` to `ℝ²`. -/
def horizProj (g : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![g.1, g.2.1]

lemma horizProj_def (g : ℝ × ℝ × ℝ) : horizProj g = WithLp.toLp 2 ![g.1, g.2.1] := rfl

@[simp, grind =] lemma horizProj_apply_zero (g : ℝ × ℝ × ℝ) : horizProj g 0 = g.1 := rfl

@[simp, grind =] lemma horizProj_apply_one (g : ℝ × ℝ × ℝ) : horizProj g 1 = g.2.1 := rfl

@[simp, grind =] lemma horizProj_zero : horizProj (0 : ℝ × ℝ × ℝ) = 0 := by
  ext i; fin_cases i <;> rfl

@[simp, grind =] lemma horizProj_symmMul (g h : ℝ × ℝ × ℝ) :
    horizProj (symmMul g h) = horizProj g + horizProj h := by
  ext i; fin_cases i <;> simp [horizProj_def]

@[simp, grind =] lemma horizProj_symmInv (g : ℝ × ℝ × ℝ) :
    horizProj (symmInv g) = -horizProj g := by ext i; fin_cases i <;> simp [horizProj_def]

@[simp, grind =] lemma horizProj_symmDilation (r : ℝ) (g : ℝ × ℝ × ℝ) :
    horizProj (symmDilation r g) = r • horizProj g := by ext i; fin_cases i <;> simp [horizProj_def]

/-- Straight horizontal lift `v ↦ (v 0, v 1, 0)` of a planar vector into `ℝ × ℝ × ℝ`. -/
def horizSegment (v : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ × ℝ := (v 0, v 1, 0)

lemma horizSegment_def (v : EuclideanSpace ℝ (Fin 2)) : horizSegment v = (v 0, v 1, 0) := rfl

@[simp, grind =] lemma horizProj_horizSegment (v : EuclideanSpace ℝ (Fin 2)) :
    horizProj (horizSegment v) = v := by ext i; fin_cases i <;> rfl

@[simp, grind =] lemma horizSegment_zero :
    horizSegment 0 = (0 : ℝ × ℝ × ℝ) := by simp [horizSegment_def]

lemma symmDilation_horizSegment (r : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    symmDilation r (horizSegment v) = horizSegment (r • v) := by ext <;> simp [horizSegment_def]

/-- A piecewise-linear horizontal curve in `ℝ²` starting at `0`, represented by its step list. -/
@[ext]
structure HorizPolygonalPath where
  /-- Sequence of directed planar segments forming the polygonal curve from `0`. -/
  steps : List (EuclideanSpace ℝ (Fin 2))

namespace HorizPolygonalPath

/-- Trivial constant horizontal path `[]` at the origin. -/
def nil : HorizPolygonalPath := ⟨[]⟩

/-- Single-segment horizontal path `[v]` from `0` to `v`. -/
def single (v : EuclideanSpace ℝ (Fin 2)) : HorizPolygonalPath := ⟨[v]⟩

/-- Concatenation of two piecewise-linear horizontal paths. -/
instance instAppend : Append HorizPolygonalPath where append p q := ⟨p.steps ++ q.steps⟩

@[simp, grind =] lemma steps_nil : (nil : HorizPolygonalPath).steps = [] := rfl

@[simp, grind =] lemma steps_single (v : EuclideanSpace ℝ (Fin 2)) : (single v).steps = [v] := rfl

@[simp, grind =] lemma steps_append (p q : HorizPolygonalPath) :
    (p ++ q).steps = p.steps ++ q.steps := rfl

lemma append_assoc (p q r : HorizPolygonalPath) : (p ++ q) ++ r = p ++ (q ++ r) := by
  ext1; simp [List.append_assoc]

@[simp, grind =] lemma nil_append (p : HorizPolygonalPath) : nil ++ p = p := by ext1; simp

@[simp, grind =] lemma append_nil (p : HorizPolygonalPath) : p ++ nil = p := by ext1; simp

/-- Reversal of a piecewise-linear horizontal path (steps traversed backward and negated). -/
def reverse (p : HorizPolygonalPath) : HorizPolygonalPath := ⟨p.steps.reverse.map (-·)⟩

lemma reverse_def (p : HorizPolygonalPath) : p.reverse = ⟨p.steps.reverse.map (-·)⟩ := rfl

@[simp, grind =] lemma steps_reverse (p : HorizPolygonalPath) :
    p.reverse.steps = p.steps.reverse.map (-·) := rfl

/-- Homogeneous planar scaling of a piecewise-linear horizontal path. -/
instance instSMul : SMul ℝ HorizPolygonalPath where smul r p := ⟨p.steps.map (r • ·)⟩

@[simp, grind =] lemma steps_smul (r : ℝ) (p : HorizPolygonalPath) :
    (r • p).steps = p.steps.map (r • ·) := rfl

lemma smul_append (r : ℝ) (p q : HorizPolygonalPath) : r • (p ++ q) = r • p ++ r • q := by
  ext1; simp

lemma smul_smul (r s : ℝ) (p : HorizPolygonalPath) : r • (s • p) = (r * s) • p := by
  ext1; simp [List.map_map, Function.comp_def, _root_.smul_smul]

@[simp, grind =] lemma one_smul (p : HorizPolygonalPath) : (1 : ℝ) • p = p := by
  ext1; simp [_root_.one_smul]

/-- Element of `ℝ × ℝ × ℝ` (`H_3(ℝ)`) represented by a polygonal horizontal path. -/
def toHeisenberg (p : HorizPolygonalPath) : ℝ × ℝ × ℝ :=
  p.steps.foldl (fun acc v ↦ symmMul acc (horizSegment v)) 0

lemma toHeisenberg_def (p : HorizPolygonalPath) :
    p.toHeisenberg = p.steps.foldl (fun acc v ↦ symmMul acc (horizSegment v)) 0 := rfl

private lemma foldl_symmMul_shift (l : List (EuclideanSpace ℝ (Fin 2))) (g : ℝ × ℝ × ℝ) :
    l.foldl (fun acc v ↦ symmMul acc (horizSegment v)) g =
      symmMul g (l.foldl (fun acc v ↦ symmMul acc (horizSegment v)) 0) := by
  induction l generalizing g with
  | nil => simp
  | cons v vs ih =>
    simp only [List.foldl_cons, zero_symmMul]
    rw [ih (symmMul g (horizSegment v)), ih (horizSegment v), symmMul_assoc]

@[simp, grind =] theorem toHeisenberg_nil : nil.toHeisenberg = 0 := rfl

@[simp, grind =] theorem toHeisenberg_single (v : EuclideanSpace ℝ (Fin 2)) :
    (single v).toHeisenberg = horizSegment v := by simp [toHeisenberg_def, single]

@[simp, grind =] theorem toHeisenberg_append (p q : HorizPolygonalPath) :
    (p ++ q).toHeisenberg = symmMul p.toHeisenberg q.toHeisenberg := by
  simp only [toHeisenberg_def, steps_append, List.foldl_append]; exact foldl_symmMul_shift q.steps _

/-- Planar endpoint `p.steps.sum ∈ ℝ²` of a polygonal horizontal path. -/
def endpoint (p : HorizPolygonalPath) : EuclideanSpace ℝ (Fin 2) := p.steps.sum

lemma endpoint_def (p : HorizPolygonalPath) : p.endpoint = p.steps.sum := rfl

/-- Balayage area swept by `p` around the origin (`p.toHeisenberg.2.2`). -/
def balayageArea (p : HorizPolygonalPath) : ℝ := p.toHeisenberg.2.2

lemma balayageArea_def (p : HorizPolygonalPath) : p.balayageArea = p.toHeisenberg.2.2 := rfl

@[simp, grind =] theorem horizProj_toHeisenberg (p : HorizPolygonalPath) :
    horizProj p.toHeisenberg = p.endpoint := by
  rcases p with ⟨l⟩; induction l with
  | nil => simp [toHeisenberg_def, endpoint_def]
  | cons v vs ih =>
    rw [show (⟨v :: vs⟩ : HorizPolygonalPath) = single v ++ ⟨vs⟩ from rfl, toHeisenberg_append,
      horizProj_symmMul, toHeisenberg_single, horizProj_horizSegment, ih]; simp [endpoint_def]

/-- Coordinate decomposition `p.toHeisenberg = (p.endpoint 0, p.endpoint 1, p.balayageArea)`. -/
theorem toHeisenberg_eq_triple (p : HorizPolygonalPath) :
    p.toHeisenberg = (p.endpoint 0, p.endpoint 1, p.balayageArea) := by
  rw [← p.horizProj_toHeisenberg]; ext <;> rfl

@[simp, grind =] theorem endpoint_nil : nil.endpoint = 0 := by simp [endpoint_def, nil]

@[simp, grind =] theorem endpoint_single (v : EuclideanSpace ℝ (Fin 2)) :
    (single v).endpoint = v := by simp [endpoint_def, single]

@[simp, grind =] theorem endpoint_append (p q : HorizPolygonalPath) :
    (p ++ q).endpoint = p.endpoint + q.endpoint := by simp [endpoint_def]

@[simp, grind =] theorem balayageArea_nil : nil.balayageArea = 0 := rfl

@[simp, grind =] theorem balayageArea_single (v : EuclideanSpace ℝ (Fin 2)) :
    (single v).balayageArea = 0 := by simp [balayageArea_def, horizSegment_def]

/-- Symplectic concatenation formula for balayage area of polygonal horizontal paths. -/
@[simp, grind =] theorem balayageArea_append (p q : HorizPolygonalPath) :
    (p ++ q).balayageArea = p.balayageArea + q.balayageArea +
      (1 / 2) * EuclideanGeometry.planarCross p.endpoint q.endpoint := by
  rw [balayageArea_def, toHeisenberg_append, p.toHeisenberg_eq_triple, q.toHeisenberg_eq_triple,
    symmMul_snd_snd, EuclideanGeometry.planarCross_def]; ring

@[simp, grind =] theorem toHeisenberg_reverse (p : HorizPolygonalPath) :
    p.reverse.toHeisenberg = symmInv p.toHeisenberg := by
  rcases p with ⟨l⟩; induction l with
  | nil => simp [reverse_def, toHeisenberg_def]
  | cons v vs ih =>
    have hrev : (⟨v :: vs⟩ : HorizPolygonalPath).reverse =
        (⟨vs⟩ : HorizPolygonalPath).reverse ++ single (-v) := by ext1; simp [reverse_def, single]
    rw [hrev, show (⟨v :: vs⟩ : HorizPolygonalPath) = single v ++ ⟨vs⟩ from rfl,
      toHeisenberg_append, toHeisenberg_append, ih, toHeisenberg_single, toHeisenberg_single,
      symmInv_symmMul]; congr 1; ext <;> simp [horizSegment_def]

@[simp, grind =] theorem endpoint_reverse (p : HorizPolygonalPath) :
    p.reverse.endpoint = -p.endpoint := by
  rw [← horizProj_toHeisenberg, toHeisenberg_reverse, horizProj_symmInv, horizProj_toHeisenberg]

@[simp, grind =] theorem balayageArea_reverse (p : HorizPolygonalPath) :
    p.reverse.balayageArea = -p.balayageArea := by
  rw [balayageArea_def, toHeisenberg_reverse, symmInv_snd_snd, balayageArea_def]

@[simp, grind =] theorem toHeisenberg_smul (r : ℝ) (p : HorizPolygonalPath) :
    (r • p).toHeisenberg = symmDilation r p.toHeisenberg := by
  rcases p with ⟨l⟩; induction l with
  | nil => simp [toHeisenberg_def]
  | cons v vs ih =>
    rw [show r • (⟨v :: vs⟩ : HorizPolygonalPath) = single (r • v) ++ (r • ⟨vs⟩) from rfl,
      show (⟨v :: vs⟩ : HorizPolygonalPath) = single v ++ ⟨vs⟩ from rfl, toHeisenberg_append,
      toHeisenberg_append, ih, toHeisenberg_single, toHeisenberg_single, symmDilation_symmMul,
      symmDilation_horizSegment]

@[simp, grind =] theorem endpoint_smul (r : ℝ) (p : HorizPolygonalPath) :
    (r • p).endpoint = r • p.endpoint := by
  rw [← horizProj_toHeisenberg, toHeisenberg_smul, horizProj_symmDilation, horizProj_toHeisenberg]

@[simp, grind =] theorem balayageArea_smul (r : ℝ) (p : HorizPolygonalPath) :
    (r • p).balayageArea = r ^ 2 * p.balayageArea := by
  rw [balayageArea_def, toHeisenberg_smul, symmDilation_snd_snd, balayageArea_def]

/-- Minkowski length `∑ v ← p.steps, gauge L v` of a polygonal horizontal path. -/
def minkowskiLength (L : Set (EuclideanSpace ℝ (Fin 2))) (p : HorizPolygonalPath) : ℝ :=
  (p.steps.map (gauge L)).sum

lemma minkowskiLength_def (L : Set (EuclideanSpace ℝ (Fin 2))) (p : HorizPolygonalPath) :
    p.minkowskiLength L = (p.steps.map (gauge L)).sum := rfl

@[simp, grind =] theorem minkowskiLength_nil (L : Set (EuclideanSpace ℝ (Fin 2))) :
    nil.minkowskiLength L = 0 := rfl

@[simp, grind =] theorem minkowskiLength_single (L : Set (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) : (single v).minkowskiLength L = gauge L v := by
  simp [minkowskiLength_def, single]

@[simp, grind =] theorem minkowskiLength_append (L : Set (EuclideanSpace ℝ (Fin 2)))
    (p q : HorizPolygonalPath) :
    (p ++ q).minkowskiLength L = p.minkowskiLength L + q.minkowskiLength L := by
  simp [minkowskiLength_def]

/-- Nonnegativity of `minkowskiLength L p`. -/
theorem minkowskiLength_nonneg (L : Set (EuclideanSpace ℝ (Fin 2))) (p : HorizPolygonalPath) :
    0 ≤ p.minkowskiLength L :=
  List.sum_nonneg (fun _ hx ↦ by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact gauge_nonneg _)

@[grind =] theorem minkowskiLength_reverse {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : Convex.IsCenteredSymmetricConvexBody L) (p : HorizPolygonalPath) :
    p.reverse.minkowskiLength L = p.minkowskiLength L := by
  simp only [minkowskiLength_def, steps_reverse, List.map_map, List.map_reverse, List.sum_reverse]
  congr 1; exact congrArg (fun f ↦ List.map f p.steps) (funext fun v ↦ hL.gauge_neg v)

@[grind =] theorem minkowskiLength_smul {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : Convex.IsCenteredSymmetricConvexBody L) (r : ℝ) (p : HorizPolygonalPath) :
    (r • p).minkowskiLength L = |r| * p.minkowskiLength L := by
  rcases p with ⟨l⟩; induction l with
  | nil => simp [minkowskiLength_def]
  | cons v vs ih =>
    simp only [minkowskiLength_def, steps_smul, List.map_cons, List.sum_cons, hL.gauge_smul] at ih ⊢
    rw [ih]; ring

/-- Triangle inequality lower bound: `gauge L p.endpoint ≤ p.minkowskiLength L`. -/
theorem gauge_endpoint_le_minkowskiLength {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : Convex.IsCenteredSymmetricConvexBody L) (p : HorizPolygonalPath) :
    gauge L p.endpoint ≤ p.minkowskiLength L := by
  rcases p with ⟨l⟩; induction l with
  | nil => simp [endpoint_def, minkowskiLength_def]
  | cons v vs ih =>
    simp only [endpoint_def, minkowskiLength_def, List.sum_cons, List.map_cons] at ih ⊢
    exact (hL.gauge_add_le v vs.sum).trans (add_le_add_right ih _)

/-- Euclidean length `∑ v ← p.steps, ‖v‖` of a polygonal horizontal path. -/
def euclideanLength (p : HorizPolygonalPath) : ℝ := (p.steps.map (‖·‖)).sum

lemma euclideanLength_def (p : HorizPolygonalPath) :
    p.euclideanLength = (p.steps.map (‖·‖)).sum := rfl

lemma norm_endpoint_le_euclideanLength (p : HorizPolygonalPath) :
    ‖p.endpoint‖ ≤ p.euclideanLength := by
  rcases p with ⟨l⟩; induction l with
  | nil => simp [endpoint_def, euclideanLength_def]
  | cons v vs ih =>
    simp only [endpoint_def, euclideanLength_def, List.sum_cons, List.map_cons] at ih ⊢
    exact (norm_add_le v vs.sum).trans (add_le_add_right ih _)

private lemma abs_planarCross_le_mul_norm (u v : EuclideanSpace ℝ (Fin 2)) :
    |EuclideanGeometry.planarCross u v| ≤ ‖u‖ * ‖v‖ := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mul_nonneg (norm_nonneg u) (norm_nonneg v))]
  exact Real.sqrt_le_sqrt
    (by nlinarith [EuclideanGeometry.planarCross_sq_add_inner_sq u v, sq_nonneg (inner ℝ u v)])

/-- Discrete Stokes area bound: `|p.balayageArea| ≤ (1 / 2) * p.euclideanLength ^ 2`. -/
theorem abs_balayageArea_le_half_euclideanLength_sq (p : HorizPolygonalPath) :
    |p.balayageArea| ≤ (1 / 2) * p.euclideanLength ^ 2 := by
  rcases p with ⟨l⟩; induction l with
  | nil => simp [balayageArea_def, toHeisenberg_def, euclideanLength_def]
  | cons v vs ih =>
    let q : HorizPolygonalPath := ⟨vs⟩
    have hq_nn : 0 ≤ q.euclideanLength :=
      List.sum_nonneg (fun _ hx ↦ by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; positivity)
    rw [show (⟨v :: vs⟩ : HorizPolygonalPath).euclideanLength = ‖v‖ + q.euclideanLength by
        simp [euclideanLength_def, q],
      show (⟨v :: vs⟩ : HorizPolygonalPath) = single v ++ q from rfl,
      balayageArea_append, balayageArea_single, zero_add, endpoint_single]
    calc |q.balayageArea + (1 / 2) * EuclideanGeometry.planarCross v q.endpoint|
        ≤ |q.balayageArea| + (1 / 2) * |EuclideanGeometry.planarCross v q.endpoint| := by
          simpa [abs_mul] using abs_add_le q.balayageArea
            ((1 / 2) * EuclideanGeometry.planarCross v q.endpoint)
      _ ≤ (1 / 2) * q.euclideanLength ^ 2 + (1 / 2) * (‖v‖ * ‖q.endpoint‖) :=
          add_le_add ih
            (mul_le_mul_of_nonneg_left (abs_planarCross_le_mul_norm v _) (by positivity))
      _ ≤ (1 / 2) * q.euclideanLength ^ 2 + (1 / 2) * (‖v‖ * q.euclideanLength) := by
          gcongr; exact q.norm_endpoint_le_euclideanLength
      _ ≤ (1 / 2) * (‖v‖ + q.euclideanLength) ^ 2 := by nlinarith [norm_nonneg v, sq_nonneg ‖v‖]

/-- Explicit 4-step commutator square representing `(0, 0, z)` in symmetric coordinates. -/
def commutatorLoop (z : ℝ) : HorizPolygonalPath :=
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  ⟨[e₀, z • e₁, -e₀, -(z • e₁)]⟩

@[simp, grind =] theorem toHeisenberg_commutatorLoop (z : ℝ) :
    (commutatorLoop z).toHeisenberg = (0, 0, z) := by
  ext <;> simp [commutatorLoop, toHeisenberg_def, horizSegment_def]

/-- Canonical polygonal horizontal representative of any `g : ℝ × ℝ × ℝ`. -/
def ofHeisenberg (g : ℝ × ℝ × ℝ) : HorizPolygonalPath :=
  single (horizProj g) ++ commutatorLoop g.2.2

@[simp, grind =] theorem toHeisenberg_ofHeisenberg (g : ℝ × ℝ × ℝ) :
    (ofHeisenberg g).toHeisenberg = g := by
  rw [ofHeisenberg, toHeisenberg_append, toHeisenberg_single, toHeisenberg_commutatorLoop]
  ext <;> simp [horizSegment_def]

end HorizPolygonalPath

/-! ### 3. Polygonal Minkowski Carnot–Carathéodory Norm and Metric on `H_3(ℝ)` -/

/-- Polygonal Minkowski Carnot–Carathéodory norm on `H_3(ℝ)` (`ℝ × ℝ × ℝ` with `symmMul`) induced
by `L ⊆ ℝ²`. -/
def polygonalCCNorm (L : Set (EuclideanSpace ℝ (Fin 2))) (g : ℝ × ℝ × ℝ) : ℝ :=
  sInf {ℓ : ℝ | ∃ p : HorizPolygonalPath, p.toHeisenberg = g ∧ p.minkowskiLength L = ℓ}

lemma polygonalCCNorm_def (L : Set (EuclideanSpace ℝ (Fin 2))) (g : ℝ × ℝ × ℝ) :
    polygonalCCNorm L g =
      sInf {ℓ : ℝ | ∃ p : HorizPolygonalPath, p.toHeisenberg = g ∧ p.minkowskiLength L = ℓ} := rfl

private lemma polygonalCCLengthSet_nonempty (L : Set (EuclideanSpace ℝ (Fin 2)))
    (g : ℝ × ℝ × ℝ) :
    {ℓ : ℝ | ∃ p : HorizPolygonalPath, p.toHeisenberg = g ∧ p.minkowskiLength L = ℓ}.Nonempty :=
  ⟨_, HorizPolygonalPath.ofHeisenberg g, HorizPolygonalPath.toHeisenberg_ofHeisenberg g, rfl⟩

private lemma polygonalCCLengthSet_bddBelow (L : Set (EuclideanSpace ℝ (Fin 2)))
    (g : ℝ × ℝ × ℝ) :
    BddBelow {ℓ : ℝ | ∃ p : HorizPolygonalPath, p.toHeisenberg = g ∧ p.minkowskiLength L = ℓ} :=
  ⟨0, fun _ ⟨p, _, h⟩ ↦ h ▸ p.minkowskiLength_nonneg L⟩

/-- Infimum upper bound `polygonalCCNorm L p.toHeisenberg ≤ p.minkowskiLength L`. -/
theorem polygonalCCNorm_le_minkowskiLength (L : Set (EuclideanSpace ℝ (Fin 2)))
    (p : HorizPolygonalPath) : polygonalCCNorm L p.toHeisenberg ≤ p.minkowskiLength L :=
  csInf_le (polygonalCCLengthSet_bddBelow L p.toHeisenberg) ⟨p, rfl, rfl⟩

/-- Nonnegativity of `polygonalCCNorm L g`. -/
theorem polygonalCCNorm_nonneg (L : Set (EuclideanSpace ℝ (Fin 2))) (g : ℝ × ℝ × ℝ) :
    0 ≤ polygonalCCNorm L g :=
  le_csInf (polygonalCCLengthSet_nonempty L g) fun _ ⟨p, _, h⟩ ↦ h ▸ p.minkowskiLength_nonneg L

/-- Universal lower-bound characterization of `polygonalCCNorm L g`. -/
theorem le_polygonalCCNorm_iff (L : Set (EuclideanSpace ℝ (Fin 2))) (g : ℝ × ℝ × ℝ) (c : ℝ) :
    c ≤ polygonalCCNorm L g ↔
      ∀ p : HorizPolygonalPath, p.toHeisenberg = g → c ≤ p.minkowskiLength L :=
  ⟨fun hc p hp ↦ hc.trans (hp ▸ polygonalCCNorm_le_minkowskiLength L p),
   fun hall ↦ le_csInf (polygonalCCLengthSet_nonempty L g) fun _ ⟨p, hp, h⟩ ↦ h ▸ hall p hp⟩

/-- Existence of `(ε > 0)`-nearly optimal polygonal horizontal paths for `g`. -/
theorem exists_path_minkowskiLength_lt (L : Set (EuclideanSpace ℝ (Fin 2))) (g : ℝ × ℝ × ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : HorizPolygonalPath, p.toHeisenberg = g ∧
      p.minkowskiLength L < polygonalCCNorm L g + ε := by
  obtain ⟨_, ⟨p, hp, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt (polygonalCCLengthSet_nonempty L g) (lt_add_of_pos_right _ hε)
  exact ⟨p, hp, hlt⟩

@[simp, grind =] theorem polygonalCCNorm_zero (L : Set (EuclideanSpace ℝ (Fin 2))) :
    polygonalCCNorm L 0 = 0 :=
  le_antisymm (by simpa using polygonalCCNorm_le_minkowskiLength L HorizPolygonalPath.nil)
    (polygonalCCNorm_nonneg L 0)

/-- Horizontal projection gauge lower bound `gauge L (horizProj g) ≤ polygonalCCNorm L g`. -/
theorem gauge_horizProj_le_polygonalCCNorm {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : Convex.IsCenteredSymmetricConvexBody L) (g : ℝ × ℝ × ℝ) :
    gauge L (horizProj g) ≤ polygonalCCNorm L g := by
  rw [le_polygonalCCNorm_iff]; intro p hp
  rw [← hp, HorizPolygonalPath.horizProj_toHeisenberg]; exact p.gauge_endpoint_le_minkowskiLength hL

@[grind =] theorem polygonalCCNorm_horizSegment {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : Convex.IsCenteredSymmetricConvexBody L) (v : EuclideanSpace ℝ (Fin 2)) :
    polygonalCCNorm L (horizSegment v) = gauge L v :=
  le_antisymm (by simpa using polygonalCCNorm_le_minkowskiLength L (HorizPolygonalPath.single v))
    (by simpa using gauge_horizProj_le_polygonalCCNorm hL (horizSegment v))

/-- Subadditivity of `polygonalCCNorm L` under symmetric Heisenberg multiplication. -/
theorem polygonalCCNorm_symmMul_le (L : Set (EuclideanSpace ℝ (Fin 2))) (g h : ℝ × ℝ × ℝ) :
    polygonalCCNorm L (symmMul g h) ≤ polygonalCCNorm L g + polygonalCCNorm L h := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨p, hp, hplen⟩ := exists_path_minkowskiLength_lt L g (half_pos hε)
  obtain ⟨q, hq, hqlen⟩ := exists_path_minkowskiLength_lt L h (half_pos hε)
  have hcat : (p ++ q).toHeisenberg = symmMul g h := by simp [hp, hq]
  have hle := hcat ▸ polygonalCCNorm_le_minkowskiLength L (p ++ q)
  rw [HorizPolygonalPath.minkowskiLength_append] at hle; linarith

@[grind =] theorem polygonalCCNorm_symmInv {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : Convex.IsCenteredSymmetricConvexBody L) (g : ℝ × ℝ × ℝ) :
    polygonalCCNorm L (symmInv g) = polygonalCCNorm L g := by
  have haux : ∀ x, polygonalCCNorm L (symmInv x) ≤ polygonalCCNorm L x := fun x ↦ by
    rw [le_polygonalCCNorm_iff]; intro p hp
    have hrev : p.reverse.toHeisenberg = symmInv x := by simp [hp]
    exact (hrev ▸ polygonalCCNorm_le_minkowskiLength L p.reverse).trans_eq
      (p.minkowskiLength_reverse hL)
  exact le_antisymm (haux g) (by simpa using haux (symmInv g))

/-- Parabolic Carnot dilation `symmDilation r` scales `polygonalCCNorm L` by `|r|`. -/
@[grind =] theorem polygonalCCNorm_symmDilation {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : Convex.IsCenteredSymmetricConvexBody L) (r : ℝ) (g : ℝ × ℝ × ℝ) :
    polygonalCCNorm L (symmDilation r g) = |r| * polygonalCCNorm L g := by
  by_cases hr : r = 0
  · simp [hr]
  · have haux : ∀ s x, polygonalCCNorm L (symmDilation s x) ≤ |s| * polygonalCCNorm L x := by
      intro s x; by_cases hs : s = 0
      · simp [hs]
      · rw [← div_le_iff₀' (abs_pos.mpr hs), le_polygonalCCNorm_iff]; intro p hp
        rw [div_le_iff₀' (abs_pos.mpr hs)]
        have hsm : (s • p).toHeisenberg = symmDilation s x := by simp [hp]
        exact (hsm ▸ polygonalCCNorm_le_minkowskiLength L (s • p)).trans_eq
          (p.minkowskiLength_smul hL s)
    refine le_antisymm (haux r g) ?_
    have hinv := haux r⁻¹ (symmDilation r g)
    rw [symmDilation_symmDilation, inv_mul_cancel₀ hr, symmDilation_one, abs_inv] at hinv
    have hmul := mul_le_mul_of_nonneg_left hinv (abs_nonneg r)
    rwa [← mul_assoc, mul_inv_cancel₀ (abs_pos.mpr hr).ne', one_mul] at hmul

/-- Uniform quadratic Minkowski-length bound on balayage area for centered symmetric bodies. -/
theorem exists_balayageArea_le_mul_minkowskiLength_sq {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : Convex.IsCenteredSymmetricConvexBody L) :
    ∃ K : ℝ, 0 < K ∧
      ∀ p : HorizPolygonalPath, |p.balayageArea| ≤ K * (p.minkowskiLength L) ^ 2 := by
  obtain ⟨c, _, hc_pos, _, hbound⟩ := hL.exists_gauge_equiv_norm
  refine ⟨(1 / 2) * c⁻¹ ^ 2, by positivity, fun p ↦ ?_⟩
  have helen : p.euclideanLength ≤ c⁻¹ * p.minkowskiLength L := by
    rcases p with ⟨l⟩; induction l with
    | nil => simp [HorizPolygonalPath.euclideanLength_def, HorizPolygonalPath.minkowskiLength_def]
    | cons v vs ih =>
      simp only [HorizPolygonalPath.euclideanLength_def, HorizPolygonalPath.minkowskiLength_def,
        List.map_cons, List.sum_cons] at ih ⊢
      have hv : ‖v‖ ≤ c⁻¹ * gauge L v := by
        calc ‖v‖ = c⁻¹ * (c * ‖v‖) := by rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
          _ ≤ c⁻¹ * gauge L v := mul_le_mul_of_nonneg_left (hbound v).1 (inv_nonneg.mpr hc_pos.le)
      linarith
  have he_nn : 0 ≤ p.euclideanLength :=
    List.sum_nonneg (fun _ hx ↦ by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; positivity)
  calc |p.balayageArea|
      ≤ (1 / 2) * p.euclideanLength ^ 2 := p.abs_balayageArea_le_half_euclideanLength_sq
    _ ≤ (1 / 2) * (c⁻¹ * p.minkowskiLength L) ^ 2 := by gcongr
    _ = ((1 / 2) * c⁻¹ ^ 2) * (p.minkowskiLength L) ^ 2 := by ring

/-- Strict positivity of `polygonalCCNorm L g` for every `g ≠ 0`. -/
theorem polygonalCCNorm_pos_of_ne_zero {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : Convex.IsCenteredSymmetricConvexBody L) {g : ℝ × ℝ × ℝ} (hg : g ≠ 0) :
    0 < polygonalCCNorm L g := by
  by_cases hproj : horizProj g ≠ 0
  · exact (hL.pos_gauge_of_ne_zero hproj).trans_le (gauge_horizProj_le_polygonalCCNorm hL g)
  · push Not at hproj
    have hz_ne : g.2.2 ≠ 0 := fun hz0 ↦ hg (by
      have h0 : g.1 = 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hproj
      have h1 : g.2.1 = 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hproj
      ext <;> simp [h0, h1, hz0])
    obtain ⟨K, hK_pos, hK_area⟩ := exists_balayageArea_le_mul_minkowskiLength_sq hL
    refine (Real.sqrt_pos.mpr (div_pos (abs_pos.mpr hz_ne) hK_pos)).trans_le
      ((le_polygonalCCNorm_iff L g _).mpr fun p hp ↦ ?_)
    have harea : |g.2.2| ≤ K * (p.minkowskiLength L) ^ 2 := by
      simpa [HorizPolygonalPath.balayageArea_def, hp] using hK_area p
    rw [← Real.sqrt_sq (p.minkowskiLength_nonneg L)]
    exact Real.sqrt_le_sqrt ((div_le_iff₀' hK_pos).mpr harea)

@[grind =] theorem polygonalCCNorm_eq_zero_iff {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : Convex.IsCenteredSymmetricConvexBody L) {g : ℝ × ℝ × ℝ} :
    polygonalCCNorm L g = 0 ↔ g = 0 :=
  ⟨fun h0 ↦ by_contra fun hne ↦ (polygonalCCNorm_pos_of_ne_zero hL hne).ne' h0,
   fun h ↦ h ▸ polygonalCCNorm_zero L⟩

/-- Strict positivity of the unit vertical commutator norm `polygonalCCNorm L (0, 0, 1)`. -/
theorem polygonalCCNorm_unit_vertical_pos {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : Convex.IsCenteredSymmetricConvexBody L) : 0 < polygonalCCNorm L (0, 0, 1) :=
  polygonalCCNorm_pos_of_ne_zero hL (by simp)

/-- Left-invariant polygonal Minkowski Carnot–Carathéodory distance on `ℝ × ℝ × ℝ`. -/
def polygonalCCDist (L : Set (EuclideanSpace ℝ (Fin 2))) (g h : ℝ × ℝ × ℝ) : ℝ :=
  polygonalCCNorm L (symmMul (symmInv g) h)

lemma polygonalCCDist_def (L : Set (EuclideanSpace ℝ (Fin 2))) (g h : ℝ × ℝ × ℝ) :
    polygonalCCDist L g h = polygonalCCNorm L (symmMul (symmInv g) h) := rfl

@[simp, grind =] theorem polygonalCCDist_self (L : Set (EuclideanSpace ℝ (Fin 2)))
    (g : ℝ × ℝ × ℝ) : polygonalCCDist L g g = 0 := by simp [polygonalCCDist_def]

@[simp, grind =] theorem polygonalCCDist_zero_left (L : Set (EuclideanSpace ℝ (Fin 2)))
    (g : ℝ × ℝ × ℝ) : polygonalCCDist L 0 g = polygonalCCNorm L g := by simp [polygonalCCDist_def]

/-- Symmetry of `polygonalCCDist L`. -/
theorem polygonalCCDist_comm {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : Convex.IsCenteredSymmetricConvexBody L) (g h : ℝ × ℝ × ℝ) :
    polygonalCCDist L g h = polygonalCCDist L h g := by
  rw [polygonalCCDist_def, polygonalCCDist_def, ← polygonalCCNorm_symmInv hL, symmInv_symmMul,
    symmInv_symmInv]

/-- Triangle inequality for `polygonalCCDist L`. -/
theorem polygonalCCDist_triangle (L : Set (EuclideanSpace ℝ (Fin 2))) (f g h : ℝ × ℝ × ℝ) :
    polygonalCCDist L f h ≤ polygonalCCDist L f g + polygonalCCDist L g h := by
  rw [polygonalCCDist_def, polygonalCCDist_def, polygonalCCDist_def,
    show symmMul (symmInv f) h = symmMul (symmMul (symmInv f) g) (symmMul (symmInv g) h) by
      rw [symmMul_assoc, ← symmMul_assoc g (symmInv g) h, symmMul_inv_self, zero_symmMul]]
  exact polygonalCCNorm_symmMul_le L _ _

@[simp, grind =] theorem polygonalCCDist_symmMul_left (L : Set (EuclideanSpace ℝ (Fin 2)))
    (p g h : ℝ × ℝ × ℝ) :
    polygonalCCDist L (symmMul p g) (symmMul p h) = polygonalCCDist L g h := by
  rw [polygonalCCDist_def, symmInv_symmMul, symmMul_assoc, ← symmMul_assoc (symmInv p) p h,
    symmInv_mul_self, zero_symmMul, polygonalCCDist_def]

@[grind =] theorem polygonalCCDist_symmDilation {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : Convex.IsCenteredSymmetricConvexBody L) (r : ℝ) (g h : ℝ × ℝ × ℝ) :
    polygonalCCDist L (symmDilation r g) (symmDilation r h) = |r| * polygonalCCDist L g h := by
  rw [polygonalCCDist_def, ← symmDilation_symmInv, ← symmDilation_symmMul,
    polygonalCCNorm_symmDilation hL, polygonalCCDist_def]

@[grind =] theorem polygonalCCDist_eq_zero_iff {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : Convex.IsCenteredSymmetricConvexBody L) {g h : ℝ × ℝ × ℝ} :
    polygonalCCDist L g h = 0 ↔ g = h := by
  rw [polygonalCCDist_def, polygonalCCNorm_eq_zero_iff hL]
  refine ⟨fun h0 ↦ ?_, fun heq ↦ by simp [heq]⟩
  have h1 := congrArg (symmMul g) h0
  rw [← symmMul_assoc, symmMul_inv_self, zero_symmMul, symmMul_zero] at h1; exact h1.symm

/-- Type wrapper equipping `ℝ × ℝ × ℝ` with the polygonal Minkowski CC `MetricSpace`. -/
@[ext]
structure WithPolygonalCCMetric (L : Set (EuclideanSpace ℝ (Fin 2)))
    (hL : Convex.IsCenteredSymmetricConvexBody L) where
  /-- Underlying point in symmetric Heisenberg coordinates `ℝ × ℝ × ℝ`. -/
  ofPolygonalCC : ℝ × ℝ × ℝ

/-- Wraps `ℝ × ℝ × ℝ` into `WithPolygonalCCMetric L hL`. -/
def toPolygonalCC (L : Set (EuclideanSpace ℝ (Fin 2)))
    (hL : Convex.IsCenteredSymmetricConvexBody L) (g : ℝ × ℝ × ℝ) :
    WithPolygonalCCMetric L hL := ⟨g⟩

@[simp, grind =] lemma ofPolygonalCC_toPolygonalCC {L : Set (EuclideanSpace ℝ (Fin 2))}
    {hL : Convex.IsCenteredSymmetricConvexBody L} (g : ℝ × ℝ × ℝ) :
    (toPolygonalCC L hL g).ofPolygonalCC = g := rfl

@[simp, grind =] lemma toPolygonalCC_ofPolygonalCC {L : Set (EuclideanSpace ℝ (Fin 2))}
    {hL : Convex.IsCenteredSymmetricConvexBody L} (x : WithPolygonalCCMetric L hL) :
    toPolygonalCC L hL x.ofPolygonalCC = x := rfl

/-- Nonemptiness of `WithPolygonalCCMetric L hL`. -/
instance instNonemptyWithPolygonalCCMetric {L : Set (EuclideanSpace ℝ (Fin 2))}
    {hL : Convex.IsCenteredSymmetricConvexBody L} :
    Nonempty (WithPolygonalCCMetric L hL) := ⟨toPolygonalCC L hL 0⟩

/-- Nontriviality of `WithPolygonalCCMetric L hL`. -/
instance instNontrivialWithPolygonalCCMetric {L : Set (EuclideanSpace ℝ (Fin 2))}
    {hL : Convex.IsCenteredSymmetricConvexBody L} :
    Nontrivial (WithPolygonalCCMetric L hL) :=
  ⟨toPolygonalCC L hL 0, toPolygonalCC L hL (1, 0, 0), fun h ↦ by
    have h1 := congrArg (fun x ↦ x.ofPolygonalCC.1) h; norm_num at h1⟩

/-- Left-invariant polygonal Minkowski Carnot–Carathéodory `MetricSpace` instance. -/
instance instMetricSpaceWithPolygonalCCMetric {L : Set (EuclideanSpace ℝ (Fin 2))}
    {hL : Convex.IsCenteredSymmetricConvexBody L} :
    MetricSpace (WithPolygonalCCMetric L hL) where
  dist x y := polygonalCCDist L x.ofPolygonalCC y.ofPolygonalCC
  dist_self _ := polygonalCCDist_self L _
  dist_comm _ _ := polygonalCCDist_comm hL _ _
  dist_triangle _ _ _ := polygonalCCDist_triangle L _ _ _
  eq_of_dist_eq_zero h := WithPolygonalCCMetric.ext ((polygonalCCDist_eq_zero_iff hL).mp h)

@[simp, grind =] lemma dist_toPolygonalCC {L : Set (EuclideanSpace ℝ (Fin 2))}
    {hL : Convex.IsCenteredSymmetricConvexBody L} (g h : ℝ × ℝ × ℝ) :
    dist (toPolygonalCC L hL g) (toPolygonalCC L hL h) = polygonalCCDist L g h := rfl

/-- Exact central commutator norm scaling: `polygonalCCNorm L (0, 0, A) = √|A| * ‖(0, 0, 1)‖`. -/
theorem polygonalCCNorm_vertical {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : Convex.IsCenteredSymmetricConvexBody L) (A : ℝ) :
    polygonalCCNorm L (0, 0, A) = Real.sqrt |A| * polygonalCCNorm L (0, 0, 1) := by
  rcases lt_trichotomy A 0 with hneg | rfl | hpos
  · have hA : (0, 0, A) = symmInv (symmDilation (Real.sqrt (-A)) (0, 0, 1)) := by
      ext <;> simp [Real.sq_sqrt (by linarith : 0 ≤ -A)]
    rw [hA, polygonalCCNorm_symmInv hL, polygonalCCNorm_symmDilation hL,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_neg hneg]
  · change polygonalCCNorm L 0 = _; simp
  · have hA : (0, 0, A) = symmDilation (Real.sqrt A) (0, 0, 1) := by
      ext <;> simp [Real.sq_sqrt hpos.le]
    rw [hA, polygonalCCNorm_symmDilation hL, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hpos]

end Heisenberg

end
