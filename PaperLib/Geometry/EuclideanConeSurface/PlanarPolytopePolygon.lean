module

public import PaperLib.Geometry.Convex.Polytope.AffineIsometryEmbed
public import PaperLib.Geometry.Polygon.EarClipping
public import PaperLib.Geometry.Polygon.OrientedArea

import Mathlib.Analysis.Convex.KreinMilman
import PaperLib.Geometry.Polygon.Convex.WeylMinkowski

/-!
# Planar Convex Polytopes as Strictly Positively Convex Polygons and Local Sector Charts

This module connects full-dimensional planar convex polytopes
(`ConvexBody (EuclideanSpace ℝ (Fin 2))` with `Convex.IsPolytope` and nonempty interior) to
strictly positively convex planar polygons
(`Polygon.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation`), and establishes their
positive orientation, interior-angle bounds, double-curvature Gauss–Bonnet identity, frontier
decomposition, and local circular-sector characterizations at vertices and open edges.

## Main declarations

- `ConvexBody.exists_strictlyPosConvex_polygon_of_isPolytope`: every planar convex polytope with
  nonempty interior is the convex hull of a strictly positively convex polygon whose vertices
  enumerate its extreme points in counterclockwise cyclic order.
- `Polygon.IsStrictlyPosConvex.isPositivelyOriented_map_planeToComplexL2`: the complex image of a
  strictly positively convex planar polygon is positively oriented (`Polygon.IsPositivelyOriented`).
- `Polygon.IsStrictlyPosConvex.interiorAngle_mem_Ioo_pi`: every interior angle of a strictly
  positively convex planar polygon lies strictly in `(0, π)`.
- `Polygon.IsStrictlyPosConvex.sum_double_curvature_eq_four_pi`: the sum of double-cone vertex
  curvatures `∑ i, (2π - 2θᵢ)` equals `4π`.
- `Polygon.IsStrictlyPosConvex.exists_vertex_local_wedge`: near each vertex `poly i`, `poly.hull ℝ`
  coincides with a closed circular sector of opening `θᵢ` anchored at the outgoing edge direction.
- `Polygon.IsStrictlyPosConvex.exists_openEdge_local_halfDisk`: near each open-edge point,
  `poly.hull ℝ` coincides with a closed half-disk anchored at the edge direction.
- `Polygon.IsStrictlyPosConvex.mem_frontier_hull_iff_vertex_or_openEdge`: a point lies on the
  frontier of `poly.hull ℝ` iff it is a vertex or lies on an open edge.

All results are proved under standard Lean axioms.
-/

public section

open Set Metric Topology Module EuclideanGeometry Complex
open scoped RealInnerProductSpace

section Helpers

private noncomputable def unitDir (α : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos α, Real.sin α]

private theorem planeToComplexL2_unitDir (α : ℝ) :
    planeToComplexL2 (unitDir α) = Complex.exp ((α : ℂ) * I) := by
  apply Complex.ext
  · simp [unitDir, planeToComplexL2_re, Complex.exp_ofReal_mul_I_re]
  · simp [unitDir, planeToComplexL2_im, Complex.exp_ofReal_mul_I_im]

private theorem norm_unitDir (α : ℝ) : ‖unitDir α‖ = 1 := by
  rw [← planeToComplexL2.norm_map, planeToComplexL2_unitDir, Complex.norm_exp_ofReal_mul_I]

private theorem im_div_planeToComplexL2 (u v : EuclideanSpace ℝ (Fin 2)) :
    (planeToComplexL2 v / planeToComplexL2 u).im =
      stdPlaneOrientation.areaForm u v / Complex.normSq (planeToComplexL2 u) := by
  rw [Complex.div_im, stdPlaneOrientation_areaForm_apply,
    planeToComplexL2_re, planeToComplexL2_im, planeToComplexL2_re, planeToComplexL2_im]
  ring

private theorem im_div_planeToComplexL2_pos_iff {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    0 < (planeToComplexL2 v / planeToComplexL2 u).im ↔
      0 < stdPlaneOrientation.areaForm u v := by
  rw [im_div_planeToComplexL2]
  have hns : 0 < Complex.normSq (planeToComplexL2 u) :=
    Complex.normSq_pos.mpr (by simpa using hu)
  exact div_pos_iff_of_pos_right hns

private theorem im_div_planeToComplexL2_neg_iff {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    (planeToComplexL2 v / planeToComplexL2 u).im < 0 ↔
      stdPlaneOrientation.areaForm u v < 0 := by
  rw [im_div_planeToComplexL2]
  have hns : 0 < Complex.normSq (planeToComplexL2 u) :=
    Complex.normSq_pos.mpr (by simpa using hu)
  exact div_neg_iff.trans (by
    constructor
    · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · linarith
      · exact h1
    · intro h1
      exact Or.inr ⟨h1, hns⟩)

private theorem areaForm_unitDir_shift (u : EuclideanSpace ℝ (Fin 2)) (ρ φ : ℝ) :
    stdPlaneOrientation.areaForm u (ρ • unitDir ((planeToComplexL2 u).arg + φ)) =
      ‖u‖ * ρ * Real.sin φ := by
  set ψ₀ := (planeToComplexL2 u).arg
  have hu_polar : planeToComplexL2 u = (‖u‖ : ℂ) * Complex.exp ((ψ₀ : ℂ) * I) := by
    have h := Complex.norm_mul_exp_arg_mul_I (planeToComplexL2 u)
    simpa [ψ₀, planeToComplexL2.norm_map] using h.symm
  have hu0 : u 0 = ‖u‖ * Real.cos ψ₀ := by
    have hre := congr_arg Complex.re hu_polar
    simpa [planeToComplexL2_re, Complex.exp_ofReal_mul_I_re] using hre
  have hu1 : u 1 = ‖u‖ * Real.sin ψ₀ := by
    have him := congr_arg Complex.im hu_polar
    simpa [planeToComplexL2_im, Complex.exp_ofReal_mul_I_im] using him
  rw [stdPlaneOrientation_areaForm_apply]
  have hw0 : (ρ • unitDir (ψ₀ + φ)) 0 = ρ * Real.cos (ψ₀ + φ) := by
    simp [unitDir]
  have hw1 : (ρ • unitDir (ψ₀ + φ)) 1 = ρ * Real.sin (ψ₀ + φ) := by
    simp [unitDir]
  rw [hu0, hu1, hw0, hw1, Real.sin_add, Real.cos_add]
  linear_combination ‖u‖ * ρ * Real.sin φ * Real.cos_sq_add_sin_sq ψ₀

private theorem eq_norm_smul_unitDir_ccwAngle {u w : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (_hw : w ≠ 0) :
    w = ‖w‖ • unitDir ((planeToComplexL2 u).arg +
      Polygon.ccwAngle (planeToComplexL2 u) (planeToComplexL2 w)) := by
  set zu := planeToComplexL2 u
  set zw := planeToComplexL2 w
  set α := Polygon.ccwAngle zu zw
  have hzu : zu ≠ 0 := by simpa [zu] using hu
  apply planeToComplexL2.injective
  rw [map_smul, Complex.real_smul, planeToComplexL2_unitDir]
  have h1 : (‖zw / zu‖ : ℂ) * Complex.exp ((α : ℂ) * I) = zw / zu :=
    Polygon.norm_mul_exp_ccwAngle_mul_I zu zw
  have h2 : (‖zu‖ : ℂ) * Complex.exp ((zu.arg : ℂ) * I) = zu :=
    Complex.norm_mul_exp_arg_mul_I zu
  have hnorm : ‖w‖ = ‖zw / zu‖ * ‖zu‖ := by
    rw [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hzu), planeToComplexL2.norm_map]
  have hexp : Complex.exp (((zu.arg + α : ℝ) : ℂ) * I) =
      Complex.exp ((zu.arg : ℂ) * I) * Complex.exp ((α : ℂ) * I) := by
    push_cast
    rw [add_mul, Complex.exp_add]
  calc
    zw = (zw / zu) * zu := (div_mul_cancel₀ zw hzu).symm
    _ = ((‖zw / zu‖ : ℂ) * Complex.exp ((α : ℂ) * I)) *
          ((‖zu‖ : ℂ) * Complex.exp ((zu.arg : ℂ) * I)) := by rw [h1, h2]
    _ = ((‖zw / zu‖ * ‖zu‖ : ℝ) : ℂ) *
          (Complex.exp ((zu.arg : ℂ) * I) * Complex.exp ((α : ℂ) * I)) := by
        push_cast; ring
    _ = (‖w‖ : ℂ) * Complex.exp (((zu.arg + α : ℝ) : ℂ) * I) := by
        rw [← hnorm, ← hexp]

private theorem finRotate_val_eq {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    (finRotate m i).val = if i.val + 1 < m then i.val + 1 else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [finRotate_apply, Fin.val_add, Fin.val_one]
  by_cases hi : i.val + 1 < k + 2
  · simp [hi, Nat.mod_eq_of_lt hi]
  · have hlast : i.val + 1 = k + 2 := by omega
    simp [hlast]

private theorem finRotate_ne_self_of_three_le {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    finRotate m i ≠ i := by
  intro h
  have hval := congr_arg Fin.val h
  rw [finRotate_val_eq (by omega)] at hval
  split_ifs at hval <;> omega

private theorem finRotate_symm_ne_self_of_three_le {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    (finRotate m).symm i ≠ i := by
  intro h
  have h1 : i = finRotate m i := (Equiv.symm_apply_eq (finRotate m)).mp h
  exact finRotate_ne_self_of_three_le hm i h1.symm

private theorem finRotate_symm_ne_finRotate_of_three_le {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    (finRotate m).symm i ≠ finRotate m i := by
  intro h
  have h2 : i = finRotate m (finRotate m i) := (Equiv.symm_apply_eq (finRotate m)).mp h
  have hval := congr_arg Fin.val h2
  rw [finRotate_val_eq (by omega), finRotate_val_eq (by omega)] at hval
  split_ifs at hval <;> omega

private theorem cramer_decomp_plane {u v w : EuclideanSpace ℝ (Fin 2)}
    (hD : stdPlaneOrientation.areaForm u v ≠ 0) :
    let D := stdPlaneOrientation.areaForm u v
    let a := stdPlaneOrientation.areaForm w v / D
    let b := stdPlaneOrientation.areaForm u w / D
    w = a • u + b • v ∧
      stdPlaneOrientation.areaForm (v - u) (w - u) = (1 - a - b) * D := by
  dsimp only
  set D := stdPlaneOrientation.areaForm u v
  constructor
  · have hscaled : D • w =
        (stdPlaneOrientation.areaForm w v) • u + (stdPlaneOrientation.areaForm u w) • v := by
      ext j
      fin_cases j <;>
      · simp [D, stdPlaneOrientation_areaForm_apply]
        ring
    have hmul := congr_arg (D⁻¹ • ·) hscaled
    rw [inv_smul_smul₀ hD, smul_add, smul_smul, smul_smul] at hmul
    simpa [div_eq_inv_mul] using hmul
  · have hrhs : (1 - stdPlaneOrientation.areaForm w v / D - stdPlaneOrientation.areaForm u w / D) *
        D = D - stdPlaneOrientation.areaForm w v - stdPlaneOrientation.areaForm u w := by
      rw [sub_mul, sub_mul, one_mul, div_mul_cancel₀ _ hD, div_mul_cancel₀ _ hD]
    rw [hrhs]
    simp only [D, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
    ring

private theorem not_mem_interior_of_mem_extremePoints
    {K : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ (K : Set (EuclideanSpace ℝ (Fin 2))).extremePoints ℝ) :
    v ∉ interior (K : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hv_int
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (IsOpen.mem_nhds isOpen_interior hv_int)
  let d : EuclideanSpace ℝ (Fin 2) := (r / 2) • unitDir 0
  have hd_norm : ‖d‖ = r / 2 := by
    simp [d, norm_smul, norm_unitDir, Real.norm_of_nonneg (by linarith : 0 ≤ r / 2)]
  have hd_ne : d ≠ 0 := by
    intro hd0
    have : ‖d‖ = 0 := by rw [hd0, norm_zero]
    linarith
  have hplus : v + d ∈ (K : Set (EuclideanSpace ℝ (Fin 2))) := by
    apply interior_subset (hball _)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hd_norm]
    linarith
  have hminus : v - d ∈ (K : Set (EuclideanSpace ℝ (Fin 2))) := by
    apply interior_subset (hball _)
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hd_norm]
    linarith
  have hseg : v ∈ openSegment ℝ (v + d) (v - d) := by
    refine ⟨(2 : ℝ)⁻¹, (2 : ℝ)⁻¹, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [smul_add, smul_sub]
    ext j
    fin_cases j <;> simp <;> ring
  have heq : v + d = v :=
    (mem_extremePoints_iff_left.mp hv).2 (v + d) hplus (v - d) hminus hseg
  exact hd_ne (add_left_cancel (heq.trans (add_zero v).symm))

end Helpers

namespace ConvexBody

/-- Every planar convex polytope with nonempty interior is the convex hull of a strictly positively
convex polygon whose vertices enumerate its extreme points in counterclockwise cyclic order. -/
theorem exists_strictlyPosConvex_polygon_of_isPolytope
    (K₂ : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hpoly : Convex.IsPolytope (K₂ : Set (EuclideanSpace ℝ (Fin 2))))
    (hint : (interior (K₂ : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) :
    ∃ (m : ℕ) (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m),
      poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation ∧
      poly.hull ℝ = (K₂ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Set.range poly = (K₂ : Set (EuclideanSpace ℝ (Fin 2))).extremePoints ℝ ∧
      m = Set.ncard ((K₂ : Set (EuclideanSpace ℝ (Fin 2))).extremePoints ℝ) := by
  classical
  let E : Set (EuclideanSpace ℝ (Fin 2)) :=
    (K₂ : Set (EuclideanSpace ℝ (Fin 2))).extremePoints ℝ
  obtain ⟨S, hS⟩ := Convex.isPolytope_iff.mp hpoly
  have hE_sub : E ⊆ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    dsimp [E]
    rw [← hS]
    exact extremePoints_convexHull_subset
  have hE_fin : E.Finite := S.finite_toSet.subset hE_sub
  have hE_hull : convexHull ℝ E = (K₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hcl := closure_convexHull_extremePoints K₂.isCompact K₂.convex
    rwa [(hE_fin.isClosed_convexHull ℝ).closure_eq] at hcl
  have hnot_col : ¬ Collinear ℝ (K₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro hcol
    have htop := K₂.vectorSpan_eq_top_of_interior_nonempty hint
    have hle := collinear_iff_finrank_le_one.mp hcol
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at hle
    omega
  have h3_ncard : 3 ≤ Set.ncard E := by
    by_contra hlt
    push Not at hlt
    exact hnot_col (K₂.collinear_of_isPolytope_of_ncard_extremePoints_lt_three hpoly hlt)
  let FE : Finset (EuclideanSpace ℝ (Fin 2)) := hE_fin.toFinset
  have hFE_coe : (FE : Set (EuclideanSpace ℝ (Fin 2))) = E := hE_fin.coe_toFinset
  let m : ℕ := FE.card
  have hm_ncard : m = Set.ncard E := by
    rw [← hFE_coe, Set.ncard_coe_finset]
  have hm3 : 3 ≤ m := hm_ncard ▸ h3_ncard
  obtain ⟨c, hc_int⟩ := hint
  have hc_mem : c ∈ (K₂ : Set (EuclideanSpace ℝ (Fin 2))) := interior_subset hc_int
  have hne_c : ∀ v ∈ E, v ≠ c := by
    intro v hv hvc
    subst hvc
    exact not_mem_interior_of_mem_extremePoints hv hc_int
  let ang : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦
    Polygon.ccwAngle 1 (planeToComplexL2 (v - c))
  have hang_inj : Set.InjOn ang E := by
    intro v₁ hv₁ v₂ hv₂ heq
    have hv₁_ne : v₁ - c ≠ 0 := sub_ne_zero.mpr (hne_c v₁ hv₁)
    have hv₂_ne : v₂ - c ≠ 0 := sub_ne_zero.mpr (hne_c v₂ hv₂)
    set z₁ := planeToComplexL2 (v₁ - c)
    set z₂ := planeToComplexL2 (v₂ - c)
    have hz₁ : z₁ ≠ 0 := mt planeToComplexL2.map_eq_zero_iff.mp hv₁_ne
    have hz₂ : z₂ ≠ 0 := mt planeToComplexL2.map_eq_zero_iff.mp hv₂_ne
    have hexp1 : Complex.exp ((ang v₁ : ℂ) * I) = z₁ / (‖z₁‖ : ℂ) := by
      have h := Polygon.exp_ccwAngle_mul_I one_ne_zero hz₁
      simpa [ang, z₁] using h
    have hexp2 : Complex.exp ((ang v₂ : ℂ) * I) = z₂ / (‖z₂‖ : ℂ) := by
      have h := Polygon.exp_ccwAngle_mul_I one_ne_zero hz₂
      simpa [ang, z₂] using h
    have hdiv : z₁ / (‖z₁‖ : ℂ) = z₂ / (‖z₂‖ : ℂ) := by
      rw [← hexp1, ← hexp2, heq]
    let r : ℝ := ‖z₂‖ / ‖z₁‖
    have hr_pos : 0 < r := div_pos (norm_pos_iff.mpr hz₂) (norm_pos_iff.mpr hz₁)
    have hz₂_eq : z₂ = r • z₁ := by
      have hn₁ : (‖z₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz₁)
      have hn₂ : (‖z₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz₂)
      rw [Complex.real_smul]
      have hmul : z₂ * (‖z₁‖ : ℂ) = z₁ * (‖z₂‖ : ℂ) := by
        have h := congr_arg (fun w ↦ w * (‖z₁‖ : ℂ) * (‖z₂‖ : ℂ)) hdiv
        field_simp [hn₁, hn₂] at h
        linear_combination -h
      dsimp [r]
      push_cast
      field_simp [hn₁]
      linear_combination hmul
    have hv_rel : v₂ - c = r • (v₁ - c) := by
      apply planeToComplexL2.injective
      simpa [z₁, z₂, map_smul] using hz₂_eq
    rcases lt_trichotomy r 1 with hr_lt | hr_eq | hr_gt
    · have hseg : v₂ ∈ openSegment ℝ c v₁ := by
        refine ⟨1 - r, r, by linarith, hr_pos, by ring, ?_⟩
        have hv2 : v₂ = r • (v₁ - c) + c := eq_add_of_sub_eq hv_rel
        rw [hv2, smul_sub, sub_smul, one_smul]
        abel
      have hvc := (mem_extremePoints_iff_left.mp hv₂).2 c hc_mem v₁ (extremePoints_subset hv₁) hseg
      exact False.elim (hne_c v₂ hv₂ hvc.symm)
    · rw [hr_eq, one_smul] at hv_rel
      exact (sub_left_inj.mp hv_rel).symm
    · have hseg : v₁ ∈ openSegment ℝ c v₂ := by
        refine ⟨1 - r⁻¹, r⁻¹, by
          have : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr_gt
          linarith, inv_pos.mpr hr_pos, by ring, ?_⟩
        have hv1 : v₁ - c = r⁻¹ • (v₂ - c) := by
          rw [hv_rel, inv_smul_smul₀ hr_pos.ne']
        have hv1' : v₁ = r⁻¹ • (v₂ - c) + c := eq_add_of_sub_eq hv1
        rw [hv1', smul_sub, sub_smul, one_smul]
        abel
      have hvc := (mem_extremePoints_iff_left.mp hv₁).2 c hc_mem v₂ (extremePoints_subset hv₂) hseg
      exact False.elim (hne_c v₁ hv₁ hvc.symm)
  let A : Finset ℝ := FE.image ang
  have hA_card : A.card = m :=
    Finset.card_image_of_injOn (hFE_coe.symm ▸ hang_inj)
  let emb : Fin m ↪o ℝ := A.orderEmbOfFin hA_card
  have hexists_v : ∀ i : Fin m, ∃ v ∈ FE, ang v = emb i := by
    intro i
    have hmem : emb i ∈ A := A.orderEmbOfFin_mem hA_card i
    exact Finset.mem_image.mp hmem
  let poly : Polygon (EuclideanSpace ℝ (Fin 2)) m :=
    ⟨fun i ↦ (hexists_v i).choose⟩
  have hpoly_mem_FE : ∀ i : Fin m, poly i ∈ FE := fun i ↦ (hexists_v i).choose_spec.1
  have hpoly_mem_E : ∀ i : Fin m, poly i ∈ E := fun i ↦ by
    rw [← hFE_coe]; exact hpoly_mem_FE i
  have hpoly_ang : ∀ i : Fin m, ang (poly i) = emb i := fun i ↦ (hexists_v i).choose_spec.2
  have hpoly_strict : ∀ {i j : Fin m}, i < j → ang (poly i) < ang (poly j) := by
    intro i j hij
    rw [hpoly_ang, hpoly_ang]
    exact emb.strictMono hij
  have hpoly_inj : Function.Injective poly := by
    intro i j hij
    apply emb.injective
    rw [← hpoly_ang, ← hpoly_ang, hij]
  have hrange : Set.range poly = E := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact hpoly_mem_E i
    · intro hx
      have hxFE : x ∈ FE := by rwa [← hFE_coe] at hx
      have hxA : ang x ∈ A := Finset.mem_image_of_mem ang hxFE
      have hx_range : ang x ∈ Set.range emb := by
        simpa [emb, A.range_orderEmbOfFin hA_card] using hxA
      rcases hx_range with ⟨i, hi⟩
      refine ⟨i, hang_inj (hpoly_mem_E i) hx ?_⟩
      rw [hpoly_ang, hi]
  have hhull : poly.hull ℝ = (K₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [Polygon.hull_def, Polygon.vertexSet_def, hrange, hE_hull]
  -- Angle differences around `c`
  let u : Fin m → ℂ := fun k ↦ planeToComplexL2 (poly k - c)
  have hu_ne : ∀ k : Fin m, u k ≠ 0 := by
    intro k
    exact mt planeToComplexL2.map_eq_zero_iff.mp (sub_ne_zero.mpr (hne_c (poly k) (hpoly_mem_E k)))
  have hccw_lt : ∀ {i k : Fin m}, i < k →
      Polygon.ccwAngle (u i) (u k) = ang (poly k) - ang (poly i) := by
    intro i k hik
    have hle : Polygon.ccwAngle 1 (u i) ≤ Polygon.ccwAngle 1 (u k) :=
      le_of_lt (hpoly_strict hik)
    have hadd := Polygon.ccwAngle_add_ccwAngle one_ne_zero (hu_ne k) (hu_ne i) hle
    dsimp [ang, u] at hadd ⊢
    linarith
  have hccw_gt : ∀ {i k : Fin m}, k < i →
      Polygon.ccwAngle (u i) (u k) = 2 * Real.pi + ang (poly k) - ang (poly i) := by
    intro i k hki
    have hki_eq : Polygon.ccwAngle (u k) (u i) = ang (poly i) - ang (poly k) := hccw_lt hki
    have hne0 : Polygon.ccwAngle (u i) (u k) ≠ 0 := by
      intro h0
      rcases (Polygon.ccwAngle_eq_zero_iff (hu_ne i) (hu_ne k)).mp h0 with ⟨r, hr, hr_eq⟩
      have hang_eq : ang (poly k) = ang (poly i) := by
        dsimp [ang]
        change Polygon.ccwAngle 1 (u k) = Polygon.ccwAngle 1 (u i)
        rw [hr_eq]
        simpa using Polygon.ccwAngle_smul zero_lt_one hr (1 : ℂ) (u i)
      exact hki.ne (hpoly_inj (hang_inj (hpoly_mem_E k) (hpoly_mem_E i) hang_eq))
    have hsymm := Polygon.ccwAngle_add_symm (hu_ne i) (hu_ne k) hne0
    linarith
  have hccw_adj_lt : ∀ (i k : Fin m), k ≠ i → k ≠ finRotate m i →
      Polygon.ccwAngle (u i) (u (finRotate m i)) < Polygon.ccwAngle (u i) (u k) := by
    intro i k hki hkj
    by_cases hi : i.val + 1 < m
    · have hj_val : (finRotate m i).val = i.val + 1 := by
        rw [finRotate_val_eq (by omega)]; simp [hi]
      have hij : i < finRotate m i := by
        change i.val < (finRotate m i).val; omega
      rw [hccw_lt hij]
      rcases lt_trichotomy i k with hik | rfl | hki'
      · have hjk : finRotate m i < k := by
          change (finRotate m i).val < k.val
          have hne : (finRotate m i).val ≠ k.val := fun h ↦ hkj (Fin.ext h).symm
          have hik' : i.val < k.val := hik
          omega
        rw [hccw_lt hik]
        linarith [hpoly_strict hjk]
      · exact False.elim (hki rfl)
      · rw [hccw_gt hki']
        have h1 : ang (poly (finRotate m i)) < 2 * Real.pi :=
          Polygon.ccwAngle_lt_two_pi 1 (u (finRotate m i))
        have h2 : 0 ≤ ang (poly k) := Polygon.ccwAngle_nonneg 1 (u k)
        linarith
    · have hi_last : i.val + 1 = m := by omega
      have hj_val : (finRotate m i).val = 0 := by
        rw [finRotate_val_eq (by omega)]; simp [hi]
      have hji : finRotate m i < i := by
        change (finRotate m i).val < i.val; omega
      have hki' : k < i := by
        change k.val < i.val
        have hne : k.val ≠ i.val := fun h ↦ hki (Fin.ext h)
        omega
      have hjk : finRotate m i < k := by
        change (finRotate m i).val < k.val
        have hne : k.val ≠ (finRotate m i).val := fun h ↦ hkj (Fin.ext h)
        omega
      rw [hccw_gt hji, hccw_gt hki']
      linarith [hpoly_strict hjk]
  have hccw_adj_pos : ∀ i : Fin m, 0 < Polygon.ccwAngle (u i) (u (finRotate m i)) := by
    intro i
    by_cases hi : i.val + 1 < m
    · have hj_val : (finRotate m i).val = i.val + 1 := by
        rw [finRotate_val_eq (by omega)]; simp [hi]
      have hij : i < finRotate m i := by
        change i.val < (finRotate m i).val; omega
      rw [hccw_lt hij]
      linarith [hpoly_strict hij]
    · have hj_val : (finRotate m i).val = 0 := by
        rw [finRotate_val_eq (by omega)]; simp [hi]
      have hji : finRotate m i < i := by
        change (finRotate m i).val < i.val; omega
      rw [hccw_gt hji]
      have h1 : ang (poly i) < 2 * Real.pi := Polygon.ccwAngle_lt_two_pi 1 (u i)
      have h2 : 0 ≤ ang (poly (finRotate m i)) := Polygon.ccwAngle_nonneg 1 (u (finRotate m i))
      linarith
  have hccw_adj_lt_pi : ∀ i : Fin m, Polygon.ccwAngle (u i) (u (finRotate m i)) < Real.pi := by
    intro i
    by_contra hge
    push Not at hge
    have hall_le : ∀ k : Fin m, stdPlaneOrientation.areaForm (poly i - c) (poly k - c) ≤ 0 := by
      intro k
      have him_le : (u k / u i).im ≤ 0 := by
        by_cases hki : k = i
        · subst hki; simp [div_self (hu_ne k)]
        · have hge_k : Real.pi ≤ Polygon.ccwAngle (u i) (u k) := by
            by_cases hkj : k = finRotate m i
            · subst hkj; exact hge
            · exact le_of_lt (lt_of_le_of_lt hge (hccw_adj_lt i k hki hkj))
          rcases eq_or_lt_of_le hge_k with heq | hgt
          · rcases (Polygon.ccwAngle_eq_pi_iff (hu_ne i)).mp heq.symm with ⟨r, _, hr⟩
            rw [hr, Complex.real_smul]
            have : (-(↑r * u i)) / u i = -(r : ℂ) := by
              rw [neg_div, mul_div_cancel_right₀ _ (hu_ne i)]
            rw [this]
            simp
          · exact le_of_lt ((Polygon.pi_lt_ccwAngle_iff (u i) (u k)).mp hgt)
      by_contra hpos
      push Not at hpos
      have hpos' := (im_div_planeToComplexL2_pos_iff
        (sub_ne_zero.mpr (hne_c (poly i) (hpoly_mem_E i)))).mpr hpos
      exact absurd hpos' (not_lt.mpr him_le)
    let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := stdPlaneOrientation.areaForm (poly i - c)
    have hK_le : ∀ x ∈ (K₂ : Set (EuclideanSpace ℝ (Fin 2))), L x ≤ L c := by
      have hconv_hs : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | L x ≤ L c} :=
        convex_halfSpace_le L.isLinear (L c)
      have hsub : Set.range poly ⊆ {x : EuclideanSpace ℝ (Fin 2) | L x ≤ L c} := by
        rintro _ ⟨k, rfl⟩
        change L (poly k) ≤ L c
        have hsub0 : L (poly k - c) ≤ 0 := hall_le k
        rw [map_sub] at hsub0
        linarith
      have hmin := convexHull_min hsub hconv_hs
      rw [← Polygon.vertexSet_def, ← Polygon.hull_def, hhull] at hmin
      exact fun x hx ↦ hmin hx
    let d : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![-(poly i - c) 1, (poly i - c) 0]
    have hLd_pos : 0 < L d := by
      change 0 < stdPlaneOrientation.areaForm (poly i - c) d
      rw [stdPlaneOrientation_areaForm_apply]
      have hne : poly i - c ≠ 0 := sub_ne_zero.mpr (hne_c (poly i) (hpoly_mem_E i))
      have hsq_pos : 0 < ((poly i - c) 0) ^ 2 + ((poly i - c) 1) ^ 2 := by
        by_contra hle
        push Not at hle
        have h0 : (poly i - c) 0 = 0 := by
          nlinarith [sq_nonneg ((poly i - c) 0), sq_nonneg ((poly i - c) 1)]
        have h1 : (poly i - c) 1 = 0 := by
          nlinarith [sq_nonneg ((poly i - c) 0), sq_nonneg ((poly i - c) 1)]
        apply hne
        ext j; fin_cases j <;> simp [h0, h1]
      have hd0 : d 0 = -(poly i - c) 1 := by simp [d]
      have hd1 : d 1 = (poly i - c) 0 := by simp [d]
      rw [hd0, hd1]
      nlinarith
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (IsOpen.mem_nhds isOpen_interior hc_int)
    have hd_ne : d ≠ 0 := fun hd0 ↦ by rw [hd0, map_zero] at hLd_pos; exact lt_irrefl 0 hLd_pos
    let t : ℝ := r / (2 * ‖d‖)
    have ht_pos : 0 < t := div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hd_ne))
    have hcd_mem : c + t • d ∈ (K₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
      apply interior_subset (hball _)
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      have : t * ‖d‖ = r / 2 := by
        dsimp [t]; field_simp [(norm_pos_iff.mpr hd_ne).ne']
      linarith
    have hle := hK_le (c + t • d) hcd_mem
    rw [map_add, map_smul, smul_eq_mul] at hle
    have hmul_pos : 0 < t * L d := mul_pos ht_pos hLd_pos
    linarith
  have hconv_poly : poly.IsStrictlyPosConvex stdPlaneOrientation := by
    rw [Polygon.isStrictlyPosConvex_iff]
    refine ⟨hm3, fun i k hki hkj ↦ ?_⟩
    rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub]
    let j := finRotate m i
    let u₀ := poly i - c
    let v₀ := poly j - c
    let w₀ := poly k - c
    have hu₀_ne : u₀ ≠ 0 := sub_ne_zero.mpr (hne_c (poly i) (hpoly_mem_E i))
    have him_uv : 0 < (u j / u i).im :=
      (Polygon.ccwAngle_mem_Ioo_pi_iff (u i) (u j)).mp ⟨hccw_adj_pos i, hccw_adj_lt_pi i⟩
    have hD_pos : 0 < stdPlaneOrientation.areaForm u₀ v₀ :=
      (im_div_planeToComplexL2_pos_iff hu₀_ne).mp him_uv
    obtain ⟨hw_eq, harea_eq⟩ := cramer_decomp_plane (w := w₀) hD_pos.ne'
    set D := stdPlaneOrientation.areaForm u₀ v₀
    set a := stdPlaneOrientation.areaForm w₀ v₀ / D
    set b := stdPlaneOrientation.areaForm u₀ w₀ / D
    have hedge_sub : poly j - poly i = v₀ - u₀ := by dsimp [u₀, v₀]; abel
    have hwk_sub : poly k - poly i = w₀ - u₀ := by dsimp [u₀, w₀]; abel
    rw [hedge_sub, hwk_sub, harea_eq]
    by_contra hle
    push Not at hle
    have hab_ge : 1 ≤ a + b := by
      have h1 : 1 - a - b ≤ 0 := nonpos_of_mul_nonpos_left hle hD_pos
      linarith
    rcases lt_trichotomy a 0 with ha_neg | ha_zero | ha_pos
    · rcases lt_trichotomy b 0 with hb_neg | hb_zero | hb_pos
      · linarith
      · linarith
      · -- `a < 0`, `0 < b`, `1 ≤ a + b`: `poly j` is a convex comb of `poly k, poly i, c`
        let t₁ : ℝ := 1 / b
        let t₂ : ℝ := (-a) / b
        let t₃ : ℝ := (a + b - 1) / b
        have ht₁_pos : 0 < t₁ := by positivity
        have ht₂_pos : 0 < t₂ := div_pos (neg_pos.mpr ha_neg) hb_pos
        have ht₃_nonneg : 0 ≤ t₃ := div_nonneg (by linarith) hb_pos.le
        have ht₂₃_pos : 0 < t₂ + t₃ := by linarith
        have htsum : t₁ + (t₂ + t₃) = 1 := by
          dsimp [t₁, t₂, t₃]; field_simp [hb_pos.ne']; ring
        let p' : EuclideanSpace ℝ (Fin 2) :=
          (t₂ / (t₂ + t₃)) • poly i + (t₃ / (t₂ + t₃)) • c
        have hp'_mem : p' ∈ (K₂ : Set (EuclideanSpace ℝ (Fin 2))) :=
          K₂.convex (extremePoints_subset (hpoly_mem_E i)) hc_mem
            (div_nonneg ht₂_pos.le ht₂₃_pos.le) (div_nonneg ht₃_nonneg ht₂₃_pos.le)
            (by field_simp [ht₂₃_pos.ne'])
        have hseg : poly j ∈ openSegment ℝ (poly k) p' := by
          refine ⟨t₁, t₂ + t₃, ht₁_pos, ht₂₃_pos, htsum, ?_⟩
          have hlin : t₁ • poly k + (t₂ + t₃) • p' = t₁ • poly k + t₂ • poly i + t₃ • c := by
            dsimp [p']
            rw [smul_add, smul_smul, smul_smul,
              mul_div_cancel₀ _ ht₂₃_pos.ne', mul_div_cancel₀ _ ht₂₃_pos.ne', add_assoc]
          rw [hlin]
          have hwk : poly k = w₀ + c := (sub_add_cancel (poly k) c).symm
          have hwi : poly i = u₀ + c := (sub_add_cancel (poly i) c).symm
          have hwj : poly j = v₀ + c := (sub_add_cancel (poly j) c).symm
          rw [hwk, hwi, hwj, hw_eq]
          ext s
          fin_cases s <;>
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t₁, t₂, t₃]
            field_simp [hb_pos.ne']
            ring
        have heq := (mem_extremePoints_iff_left.mp (hpoly_mem_E j)).2
          (poly k) (extremePoints_subset (hpoly_mem_E k)) p' hp'_mem hseg
        exact hkj (hpoly_inj heq)
    · -- `a = 0`, `b ≥ 1`, so `w₀ = b • v₀`
      have hb_pos : 0 < b := by linarith
      rw [ha_zero, zero_smul, zero_add] at hw_eq
      have hang_eq : ang (poly k) = ang (poly j) := by
        dsimp [ang]
        change Polygon.ccwAngle 1 (planeToComplexL2 w₀) = Polygon.ccwAngle 1 (planeToComplexL2 v₀)
        rw [hw_eq, map_smul]
        simpa using Polygon.ccwAngle_smul zero_lt_one hb_pos (1 : ℂ) (planeToComplexL2 v₀)
      exact hkj (hpoly_inj (hang_inj (hpoly_mem_E k) (hpoly_mem_E j) hang_eq))
    · rcases lt_trichotomy b 0 with hb_neg | hb_zero | hb_pos
      · -- `0 < a`, `b < 0`, `1 ≤ a + b`: `poly i` is a convex comb of `poly k, poly j, c`
        let t₁ : ℝ := 1 / a
        let t₂ : ℝ := (-b) / a
        let t₃ : ℝ := (a + b - 1) / a
        have ht₁_pos : 0 < t₁ := by positivity
        have ht₂_pos : 0 < t₂ := div_pos (neg_pos.mpr hb_neg) ha_pos
        have ht₃_nonneg : 0 ≤ t₃ := div_nonneg (by linarith) ha_pos.le
        have ht₂₃_pos : 0 < t₂ + t₃ := by linarith
        have htsum : t₁ + (t₂ + t₃) = 1 := by
          dsimp [t₁, t₂, t₃]; field_simp [ha_pos.ne']; ring
        let p' : EuclideanSpace ℝ (Fin 2) :=
          (t₂ / (t₂ + t₃)) • poly j + (t₃ / (t₂ + t₃)) • c
        have hp'_mem : p' ∈ (K₂ : Set (EuclideanSpace ℝ (Fin 2))) :=
          K₂.convex (extremePoints_subset (hpoly_mem_E j)) hc_mem
            (div_nonneg ht₂_pos.le ht₂₃_pos.le) (div_nonneg ht₃_nonneg ht₂₃_pos.le)
            (by field_simp [ht₂₃_pos.ne'])
        have hseg : poly i ∈ openSegment ℝ (poly k) p' := by
          refine ⟨t₁, t₂ + t₃, ht₁_pos, ht₂₃_pos, htsum, ?_⟩
          have hlin : t₁ • poly k + (t₂ + t₃) • p' = t₁ • poly k + t₂ • poly j + t₃ • c := by
            dsimp [p']
            rw [smul_add, smul_smul, smul_smul,
              mul_div_cancel₀ _ ht₂₃_pos.ne', mul_div_cancel₀ _ ht₂₃_pos.ne', add_assoc]
          rw [hlin]
          have hwk : poly k = w₀ + c := (sub_add_cancel (poly k) c).symm
          have hwi : poly i = u₀ + c := (sub_add_cancel (poly i) c).symm
          have hwj : poly j = v₀ + c := (sub_add_cancel (poly j) c).symm
          rw [hwk, hwi, hwj, hw_eq]
          ext s
          fin_cases s <;>
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t₁, t₂, t₃]
            field_simp [ha_pos.ne']
            ring
        have heq := (mem_extremePoints_iff_left.mp (hpoly_mem_E i)).2
          (poly k) (extremePoints_subset (hpoly_mem_E k)) p' hp'_mem hseg
        exact hki (hpoly_inj heq)
      · -- `b = 0`, `a ≥ 1`, so `w₀ = a • u₀`
        rw [hb_zero, zero_smul, add_zero] at hw_eq
        have hang_eq : ang (poly k) = ang (poly i) := by
          dsimp [ang]
          change Polygon.ccwAngle 1 (planeToComplexL2 w₀) = Polygon.ccwAngle 1 (planeToComplexL2 u₀)
          rw [hw_eq, map_smul]
          simpa using Polygon.ccwAngle_smul zero_lt_one ha_pos (1 : ℂ) (planeToComplexL2 u₀)
        exact hki (hpoly_inj (hang_inj (hpoly_mem_E k) (hpoly_mem_E i) hang_eq))
      · -- `0 < a`, `0 < b`: `u k` lies in open CCW sector between `u i` and `u j`
        have huk_eq : u k = a • u i + b • u j := by
          dsimp [u]
          rw [show poly k - c = w₀ from rfl, hw_eq, map_add, map_smul, map_smul]
          simp only [Complex.real_smul]
          rfl
        have hsec : Polygon.InOpenCCWSector (u i) (u j) (u k) := by
          rw [huk_eq]
          exact Polygon.inOpenCCWSector_of_pos_comb him_uv ha_pos hb_pos
        have hlt := (Polygon.inOpenCCWSector_iff.mp hsec).2.2
        exact absurd hlt (not_lt.mpr (le_of_lt (hccw_adj_lt i k hki hkj)))
  exact ⟨m, poly, hconv_poly, hhull, hrange, hm_ncard⟩

end ConvexBody

namespace Polygon

namespace IsStrictlyPosConvex

/-- The complex image of a strictly positively convex planar polygon is positively oriented. -/
theorem isPositivelyOriented_map_planeToComplexL2 {m : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (hconv : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation) :
    (poly.map EuclideanGeometry.planeToComplexL2).IsPositivelyOriented := by
  have hm3 : 3 ≤ m := hconv.three_le
  have hne : NeZero m := ⟨by omega⟩
  have hS : poly.IsSimple ℝ := hconv.isSimple
  have hSC : (poly.map planeToComplexL2).IsSimple ℝ := hS.map_planeToComplexL2
  rw [hSC.isPositivelyOriented_iff_jordanSign_eq_one]
  have harea_pos : 0 < poly.signedArea stdPlaneOrientation := hconv.signedArea_pos
  have hvol_eq : MeasureTheory.volume.real poly.enclosedRegion =
      poly.signedArea stdPlaneOrientation := by
    rw [hS.measureReal_enclosedRegion_eq_abs_signedArea, abs_of_pos harea_pos]
  have hjs_mul := hS.signedArea_eq_jordanSign_mul_measureReal_enclosedRegion
  rw [hvol_eq] at hjs_mul
  have hreal_eq :
      (TauCeti.Contour.jordanSign (poly.map planeToComplexL2).boundaryParam 0 m : ℝ) = 1 := by
    have hmul :
        (TauCeti.Contour.jordanSign (poly.map planeToComplexL2).boundaryParam 0 m : ℝ) *
          poly.signedArea stdPlaneOrientation =
        1 * poly.signedArea stdPlaneOrientation := by
      linarith
    exact mul_right_cancel₀ harea_pos.ne' hmul
  exact Int.cast_eq_one.mp hreal_eq

/-- Every interior angle of a strictly positively convex planar polygon lies strictly in
`(0, π)`. -/
theorem interiorAngle_mem_Ioo_pi {m : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (hconv : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation) (i : Fin m) :
    0 < (poly.map EuclideanGeometry.planeToComplexL2).interiorAngle i ∧
    (poly.map EuclideanGeometry.planeToComplexL2).interiorAngle i < Real.pi := by
  have hm3 : 3 ≤ m := hconv.three_le
  set j := (finRotate m).symm i
  have hji : j ≠ i := finRotate_symm_ne_self_of_three_le hm3 i
  have hj_rot : j ≠ finRotate m i := finRotate_symm_ne_finRotate_of_three_le hm3 i
  have hopen := (Polygon.isStrictlyPosConvex_iff.mp hconv).2 i j hji hj_rot
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub] at hopen
  have hedge_ne : poly (finRotate m i) - poly i ≠ 0 := by
    intro h0
    rw [h0, map_zero, LinearMap.zero_apply] at hopen
    exact lt_irrefl 0 hopen
  have him_pos :
      0 < (planeToComplexL2 (poly j - poly i) /
        planeToComplexL2 (poly (finRotate m i) - poly i)).im :=
    (im_div_planeToComplexL2_pos_iff hedge_ne).mpr hopen
  have hout : (poly.map planeToComplexL2).outVec i =
      planeToComplexL2 (poly (finRotate m i) - poly i) := by
    rw [Polygon.outVec_def, Polygon.map_apply, Polygon.map_apply, map_sub]
  have hin : (poly.map planeToComplexL2).inVec i =
      planeToComplexL2 (poly j - poly i) := by
    rw [Polygon.inVec_def, Polygon.map_apply, Polygon.map_apply, map_sub]
  rw [Polygon.interiorAngle_def, hout, hin, Polygon.ccwAngle_mem_Ioo_pi_iff]
  exact him_pos

/-- The sum of double-cone vertex curvatures `∑ i, (2π - 2θᵢ)` of a strictly positively convex
planar polygon equals `4π`. -/
theorem sum_double_curvature_eq_four_pi {m : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (hconv : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation) :
    ∑ i : Fin m, (2 * Real.pi -
      2 * (poly.map EuclideanGeometry.planeToComplexL2).interiorAngle i) = 4 * Real.pi := by
  have hpos := hconv.isPositivelyOriented_map_planeToComplexL2
  have hsum := hpos.sum_interiorAngle_eq
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, hsum]
  ring

/-- Near each vertex `poly i`, the convex hull `poly.hull ℝ` coincides with the closed circular
sector of angular opening `θᵢ` anchored at the outgoing edge direction. -/
theorem exists_vertex_local_wedge {m : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (hconv : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation) (i : Fin m) :
    let θ := (poly.map EuclideanGeometry.planeToComplexL2).interiorAngle i
    let ψ₀ := (EuclideanGeometry.planeToComplexL2 (poly (finRotate m i) - poly i)).arg
    ∃ R : ℝ, 0 < R ∧
      poly.hull ℝ ∩ Metric.closedBall (poly i) R =
        {x ∈ Metric.closedBall (poly i) R |
          x = poly i ∨ ∃ (ρ φ : ℝ), 0 < ρ ∧ φ ∈ Set.Icc 0 θ ∧
            x = poly i + ρ • WithLp.toLp 2 ![Real.cos (ψ₀ + φ), Real.sin (ψ₀ + φ)]} := by
  dsimp only
  have hm3 : 3 ≤ m := hconv.three_le
  set θ := (poly.map planeToComplexL2).interiorAngle i
  set u := poly (finRotate m i) - poly i
  set v := poly ((finRotate m).symm i) - poly i
  set ψ₀ := (planeToComplexL2 u).arg
  have hθ_Ioo : 0 < θ ∧ θ < Real.pi := hconv.interiorAngle_mem_Ioo_pi i
  have hu_ne : u ≠ 0 := by
    have hnd := hconv.isWeaklyPosConvex.hasNondegenerateEdges i
    exact sub_ne_zero.mpr hnd.symm
  have hv_ne : v ≠ 0 := by
    have hnd := hconv.isWeaklyPosConvex.hasNondegenerateEdges ((finRotate m).symm i)
    rw [Equiv.apply_symm_apply] at hnd
    exact sub_ne_zero.mpr hnd
  -- Finite intersection of the non-incident open edge half-planes is open and contains `poly i`.
  let S : Finset (Fin m) :=
    Finset.univ.filter fun j ↦ j ≠ i ∧ j ≠ (finRotate m).symm i
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    ⋂ j ∈ S, poly.openEdgeHalfPlane stdPlaneOrientation j
  have hU_open : IsOpen U :=
    isOpen_biInter_finset fun j _ ↦ Polygon.isOpen_openEdgeHalfPlane stdPlaneOrientation poly j
  have hpi_U : poly i ∈ U := by
    simp only [U, Set.mem_iInter]
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨_, hji, hj_prev⟩
    have hij : i ≠ j := hji.symm
    have hi_rot : i ≠ finRotate m j := by
      intro h
      exact hj_prev ((Equiv.symm_apply_eq (finRotate m)).mpr h).symm
    exact (Polygon.isStrictlyPosConvex_iff.mp hconv).2 j i hij hi_rot
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open (poly i) hpi_U
  refine ⟨r / 2, half_pos hr, ?_⟩
  -- Express `v` in polar coordinates relative to `u`
  have hout : (poly.map planeToComplexL2).outVec i = planeToComplexL2 u := by
    rw [Polygon.outVec_def, Polygon.map_apply, Polygon.map_apply, map_sub]
  have hin : (poly.map planeToComplexL2).inVec i = planeToComplexL2 v := by
    rw [Polygon.inVec_def, Polygon.map_apply, Polygon.map_apply, map_sub]
  have hθ_eq : θ = Polygon.ccwAngle (planeToComplexL2 u) (planeToComplexL2 v) := by
    rw [show θ = (poly.map planeToComplexL2).interiorAngle i from rfl,
      Polygon.interiorAngle_def, hout, hin]
  have hv_polar : v = ‖v‖ • unitDir (ψ₀ + θ) := by
    rw [hθ_eq]
    exact eq_norm_smul_unitDir_ccwAngle hu_ne hv_ne
  -- Area form with `edgeVec ((finRotate m).symm i) = -v`
  have harea_in : ∀ (ρ φ : ℝ),
      stdPlaneOrientation.areaForm (-v) (ρ • unitDir (ψ₀ + φ)) =
        ‖v‖ * ρ * Real.sin (θ - φ) := by
    intro ρ φ
    have hv0 : v 0 = ‖v‖ * Real.cos (ψ₀ + θ) := by
      conv_lhs => rw [hv_polar]
      simp [unitDir]
    have hv1 : v 1 = ‖v‖ * Real.sin (ψ₀ + θ) := by
      conv_lhs => rw [hv_polar]
      simp [unitDir]
    rw [stdPlaneOrientation_areaForm_apply]
    have hnv0 : (-v) 0 = -(‖v‖ * Real.cos (ψ₀ + θ)) := by simp [hv0]
    have hnv1 : (-v) 1 = -(‖v‖ * Real.sin (ψ₀ + θ)) := by simp [hv1]
    have hw0 : (ρ • unitDir (ψ₀ + φ)) 0 = ρ * Real.cos (ψ₀ + φ) := by simp [unitDir]
    have hw1 : (ρ • unitDir (ψ₀ + φ)) 1 = ρ * Real.sin (ψ₀ + φ) := by simp [unitDir]
    rw [hnv0, hnv1, hw0, hw1]
    have htrig : Real.sin (θ - φ) =
        Real.sin (ψ₀ + θ) * Real.cos (ψ₀ + φ) - Real.cos (ψ₀ + θ) * Real.sin (ψ₀ + φ) := by
      rw [show θ - φ = (ψ₀ + θ) - (ψ₀ + φ) by ring, Real.sin_sub]
    rw [htrig]
    ring
  have hprev_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
      stdPlaneOrientation.areaForm (poly.edgeVec ((finRotate m).symm i))
        (x -ᵥ poly ((finRotate m).symm i)) =
      stdPlaneOrientation.areaForm (-v) (x - poly i) := by
    intro x
    have hedge_prev : poly.edgeVec ((finRotate m).symm i) = -v := by
      rw [Polygon.edgeVec_def, Equiv.apply_symm_apply, vsub_eq_sub]
      dsimp [v]; abel
    have hx_sub : x -ᵥ poly ((finRotate m).symm i) = (x - poly i) - v := by
      rw [vsub_eq_sub]; dsimp [v]; abel
    rw [hedge_prev, hx_sub, map_sub]
    have hself : stdPlaneOrientation.areaForm (-v) v = 0 := by
      rw [map_neg, LinearMap.neg_apply, stdPlaneOrientation.areaForm_apply_self, neg_zero]
    rw [hself, sub_zero]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx_hull, hx_ball⟩
    refine ⟨hx_ball, ?_⟩
    by_cases hxi : x = poly i
    · exact Or.inl hxi
    · right
      rw [hconv.hull_eq_iInter_closedEdgeHalfPlane, Set.mem_iInter] at hx_hull
      have h1 : 0 ≤ stdPlaneOrientation.areaForm u (x - poly i) := by
        have hi := hx_hull i
        rw [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub,
          vsub_eq_sub] at hi
        exact hi
      have h2 : 0 ≤ stdPlaneOrientation.areaForm (-v) (x - poly i) := by
        have hp := hx_hull ((finRotate m).symm i)
        rw [Polygon.mem_closedEdgeHalfPlane_iff, hprev_eq] at hp
        exact hp
      have hxw_ne : x - poly i ≠ 0 := sub_ne_zero.mpr hxi
      set α := Polygon.ccwAngle (planeToComplexL2 u) (planeToComplexL2 (x - poly i))
      have hx_rep : x = poly i + ‖x - poly i‖ • unitDir (ψ₀ + α) := by
        have hrep := eq_norm_smul_unitDir_ccwAngle hu_ne hxw_ne
        calc
          x = poly i + (x - poly i) := (add_sub_cancel (poly i) x).symm
          _ = poly i + ‖x - poly i‖ • unitDir (ψ₀ + α) := by rw [← hrep]
      have hα_nonneg : 0 ≤ α := Polygon.ccwAngle_nonneg _ _
      have hα_le_pi : α ≤ Real.pi := by
        by_contra hgt
        push Not at hgt
        have him_neg := (Polygon.pi_lt_ccwAngle_iff (planeToComplexL2 u)
          (planeToComplexL2 (x - poly i))).mp hgt
        have hneg := (im_div_planeToComplexL2_neg_iff hu_ne).mp him_neg
        linarith
      have hsin_nonneg : 0 ≤ Real.sin (θ - α) := by
        have h2' : 0 ≤ ‖v‖ * ‖x - poly i‖ * Real.sin (θ - α) := by
          have hsub : x - poly i = ‖x - poly i‖ • unitDir (ψ₀ + α) :=
            eq_norm_smul_unitDir_ccwAngle hu_ne hxw_ne
          rw [hsub, harea_in] at h2
          exact h2
        have hpos : 0 < ‖v‖ * ‖x - poly i‖ :=
          mul_pos (norm_pos_iff.mpr hv_ne) (norm_pos_iff.mpr hxw_ne)
        exact nonneg_of_mul_nonneg_right h2' hpos
      have hα_le_θ : α ≤ θ := by
        by_contra hgt
        push Not at hgt
        have hneg_sin : Real.sin (θ - α) < 0 := by
          have h0 : 0 < α - θ := by linarith
          have hpi : α - θ < Real.pi := by linarith [hθ_Ioo.1, hα_le_pi]
          have hsin_pos : 0 < Real.sin (α - θ) := Real.sin_pos_of_pos_of_lt_pi h0 hpi
          rw [show θ - α = -(α - θ) by ring, Real.sin_neg]
          linarith
        linarith
      exact ⟨‖x - poly i‖, α, norm_pos_iff.mpr hxw_ne, ⟨hα_nonneg, hα_le_θ⟩, hx_rep⟩
  · rintro ⟨hx_ball, hcases⟩
    refine ⟨?_, hx_ball⟩
    rw [hconv.hull_eq_iInter_closedEdgeHalfPlane, Set.mem_iInter]
    intro j
    by_cases hji : j = i
    · subst hji
      rw [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub]
      rcases hcases with rfl | ⟨ρ, φ, hρ, ⟨hφ0, hφθ⟩, rfl⟩
      · simp
      · rw [add_sub_cancel_left]
        change 0 ≤ stdPlaneOrientation.areaForm u (ρ • unitDir (ψ₀ + φ))
        rw [areaForm_unitDir_shift]
        exact mul_nonneg (mul_nonneg (norm_nonneg u) hρ.le)
          (Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (le_trans hφθ hθ_Ioo.2.le))
    · by_cases hj_prev : j = (finRotate m).symm i
      · subst hj_prev
        rw [Polygon.mem_closedEdgeHalfPlane_iff, hprev_eq]
        rcases hcases with rfl | ⟨ρ, φ, hρ, ⟨hφ0, hφθ⟩, rfl⟩
        · simp
        · rw [add_sub_cancel_left]
          change 0 ≤ stdPlaneOrientation.areaForm (-v) (ρ • unitDir (ψ₀ + φ))
          rw [harea_in]
          exact mul_nonneg (mul_nonneg (norm_nonneg v) hρ.le)
            (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hθ_Ioo.2]))
      · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji, hj_prev⟩
        have hx_openBall : x ∈ Metric.ball (poly i) r :=
          Metric.closedBall_subset_ball (half_lt_self hr) hx_ball
        have hx_U : x ∈ U := hball hx_openBall
        have hx_open := (Set.mem_iInter₂.mp hx_U) j hjS
        exact Polygon.openEdgeHalfPlane_subset_closedEdgeHalfPlane
          stdPlaneOrientation poly j hx_open

/-- Near each open-edge point `p ∈ openSegment ℝ (poly i) (poly (finRotate m i))`, the convex hull
`poly.hull ℝ` coincides with the closed half-disk anchored at the outgoing edge direction. -/
theorem exists_openEdge_local_halfDisk {m : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (hconv : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation)
    (i : Fin m) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ openSegment ℝ (poly i) (poly (finRotate m i))) :
    let ψ₀ := (EuclideanGeometry.planeToComplexL2 (poly (finRotate m i) - poly i)).arg
    ∃ R : ℝ, 0 < R ∧
      poly.hull ℝ ∩ Metric.closedBall p R =
        {x ∈ Metric.closedBall p R |
          x = p ∨ ∃ (ρ φ : ℝ), 0 < ρ ∧ φ ∈ Set.Icc 0 Real.pi ∧
            x = p + ρ • WithLp.toLp 2 ![Real.cos (ψ₀ + φ), Real.sin (ψ₀ + φ)]} := by
  dsimp only
  have hm3 : 3 ≤ m := hconv.three_le
  set u := poly (finRotate m i) - poly i
  set ψ₀ := (planeToComplexL2 u).arg
  have hu_ne : u ≠ 0 := by
    have hnd := hconv.isWeaklyPosConvex.hasNondegenerateEdges i
    exact sub_ne_zero.mpr hnd.symm
  rcases hp with ⟨a, b, ha, hb, hab, hcomb⟩
  -- For every `j ≠ i`, `p ∈ openEdgeHalfPlane j`.
  let S : Finset (Fin m) := Finset.univ.filter fun j ↦ j ≠ i
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    ⋂ j ∈ S, poly.openEdgeHalfPlane stdPlaneOrientation j
  have hU_open : IsOpen U :=
    isOpen_biInter_finset fun j _ ↦ Polygon.isOpen_openEdgeHalfPlane stdPlaneOrientation poly j
  have hp_U : p ∈ U := by
    simp only [U, Set.mem_iInter]
    intro j hj
    have hji : j ≠ i := (Finset.mem_filter.mp hj).2
    rw [Polygon.mem_openEdgeHalfPlane_iff, vsub_eq_sub]
    have hlin : p - poly j = a • (poly i - poly j) + b • (poly (finRotate m i) - poly j) := by
      rw [← hcomb, smul_sub, smul_sub]
      have h1 : (a + b) • poly j = poly j := by rw [hab, one_smul]
      rw [add_smul] at h1
      calc
        a • poly i + b • poly (finRotate m i) - poly j
            = a • poly i + b • poly (finRotate m i) - (a • poly j + b • poly j) := by rw [h1]
        _ = (a • poly i - a • poly j) + (b • poly (finRotate m i) - b • poly j) := by abel
    rw [hlin, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hweak := hconv.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane
    have h1_nonneg : 0 ≤ stdPlaneOrientation.areaForm (poly.edgeVec j) (poly i - poly j) := by
      simpa [Polygon.mem_closedEdgeHalfPlane_iff, vsub_eq_sub] using hweak j i
    have h2_nonneg :
        0 ≤ stdPlaneOrientation.areaForm (poly.edgeVec j) (poly (finRotate m i) - poly j) := by
      simpa [Polygon.mem_closedEdgeHalfPlane_iff, vsub_eq_sub] using hweak j (finRotate m i)
    by_cases hi_rot : i = finRotate m j
    · have hrot_ne_j : finRotate m i ≠ j := by
        rw [hi_rot]
        intro h
        exact finRotate_symm_ne_finRotate_of_three_le hm3 (finRotate m j)
          (by rw [Equiv.symm_apply_apply, h])
      have hrot_ne_rot : finRotate m i ≠ finRotate m j := by
        rw [← hi_rot]
        exact finRotate_ne_self_of_three_le hm3 i
      have h2_pos :
          0 < stdPlaneOrientation.areaForm (poly.edgeVec j) (poly (finRotate m i) - poly j) := by
        have h := (Polygon.isStrictlyPosConvex_iff.mp hconv).2 j (finRotate m i) hrot_ne_j
          hrot_ne_rot
        simpa [Polygon.mem_openEdgeHalfPlane_iff, vsub_eq_sub] using h
      linarith [mul_nonneg ha.le h1_nonneg, mul_pos hb h2_pos]
    · have h1_pos : 0 < stdPlaneOrientation.areaForm (poly.edgeVec j) (poly i - poly j) := by
        have h := (Polygon.isStrictlyPosConvex_iff.mp hconv).2 j i hji.symm hi_rot
        simpa [Polygon.mem_openEdgeHalfPlane_iff, vsub_eq_sub] using h
      linarith [mul_pos ha h1_pos, mul_nonneg hb.le h2_nonneg]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open p hp_U
  refine ⟨r / 2, half_pos hr, ?_⟩
  -- Shift edge-`i` half-plane origin from `poly i` to `p`
  have hshift_i : ∀ x : EuclideanSpace ℝ (Fin 2),
      stdPlaneOrientation.areaForm u (x - poly i) =
        stdPlaneOrientation.areaForm u (x - p) := by
    intro x
    have hp_sub : p - poly i = b • u := by
      have ha1 : a = 1 - b := by linarith
      rw [← hcomb, ha1, sub_smul, one_smul]
      dsimp [u]
      rw [smul_sub]
      abel
    have hx_eq : x - poly i = (x - p) + b • u := by
      rw [← hp_sub]; abel
    rw [hx_eq, map_add, map_smul, stdPlaneOrientation.areaForm_apply_self, smul_zero, add_zero]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx_hull, hx_ball⟩
    refine ⟨hx_ball, ?_⟩
    by_cases hxp : x = p
    · exact Or.inl hxp
    · right
      rw [hconv.hull_eq_iInter_closedEdgeHalfPlane, Set.mem_iInter] at hx_hull
      have h1 : 0 ≤ stdPlaneOrientation.areaForm u (x - p) := by
        have hi := hx_hull i
        rw [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub,
          hshift_i] at hi
        exact hi
      have hxp_ne : x - p ≠ 0 := sub_ne_zero.mpr hxp
      set α := Polygon.ccwAngle (planeToComplexL2 u) (planeToComplexL2 (x - p))
      have hx_rep : x = p + ‖x - p‖ • unitDir (ψ₀ + α) := by
        have hrep := eq_norm_smul_unitDir_ccwAngle hu_ne hxp_ne
        calc
          x = p + (x - p) := (add_sub_cancel p x).symm
          _ = p + ‖x - p‖ • unitDir (ψ₀ + α) := by rw [← hrep]
      have hα_nonneg : 0 ≤ α := Polygon.ccwAngle_nonneg _ _
      have hα_le_pi : α ≤ Real.pi := by
        by_contra hgt
        push Not at hgt
        have him_neg := (Polygon.pi_lt_ccwAngle_iff (planeToComplexL2 u)
          (planeToComplexL2 (x - p))).mp hgt
        have hneg := (im_div_planeToComplexL2_neg_iff hu_ne).mp him_neg
        linarith
      exact ⟨‖x - p‖, α, norm_pos_iff.mpr hxp_ne, ⟨hα_nonneg, hα_le_pi⟩, hx_rep⟩
  · rintro ⟨hx_ball, hcases⟩
    refine ⟨?_, hx_ball⟩
    rw [hconv.hull_eq_iInter_closedEdgeHalfPlane, Set.mem_iInter]
    intro j
    by_cases hji : j = i
    · subst hji
      rw [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub,
        hshift_i]
      rcases hcases with rfl | ⟨ρ, φ, hρ, ⟨hφ0, hφpi⟩, rfl⟩
      · simp
      · rw [add_sub_cancel_left]
        change 0 ≤ stdPlaneOrientation.areaForm u (ρ • unitDir (ψ₀ + φ))
        rw [areaForm_unitDir_shift]
        exact mul_nonneg (mul_nonneg (norm_nonneg u) hρ.le)
          (Real.sin_nonneg_of_nonneg_of_le_pi hφ0 hφpi)
    · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji⟩
      have hx_openBall : x ∈ Metric.ball p r :=
        Metric.closedBall_subset_ball (half_lt_self hr) hx_ball
      have hx_U : x ∈ U := hball hx_openBall
      have hx_open := (Set.mem_iInter₂.mp hx_U) j hjS
      exact Polygon.openEdgeHalfPlane_subset_closedEdgeHalfPlane stdPlaneOrientation poly j hx_open

/-- A point lies on the frontier of `poly.hull ℝ` if and only if it is a vertex of `poly` or lies
on an open edge `openSegment ℝ (poly i) (poly (finRotate m i))`. -/
theorem mem_frontier_hull_iff_vertex_or_openEdge {m : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (hconv : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation)
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ frontier (poly.hull ℝ) ↔
      (∃ i : Fin m, p = poly i) ∨
      (∃ i : Fin m, p ∈ openSegment ℝ (poly i) (poly (finRotate m i))) := by
  rw [hconv.frontier_hull_eq_boundary, Polygon.mem_boundary_iff]
  constructor
  · rintro ⟨i, t, ⟨ht0, ht1⟩, hpt⟩
    rcases eq_or_lt_of_le ht0 with rfl | ht0_pos
    · left
      refine ⟨i, ?_⟩
      simpa [Polygon.edgePath] using hpt.symm
    · rcases eq_or_lt_of_le ht1 with rfl | ht1_lt
      · left
        refine ⟨finRotate m i, ?_⟩
        simpa [Polygon.edgePath] using hpt.symm
      · right
        refine ⟨i, 1 - t, t, by linarith, ht0_pos, by ring, ?_⟩
        simpa [Polygon.edgePath, AffineMap.lineMap_apply_module] using hpt
  · rintro (⟨i, rfl⟩ | ⟨i, a, b, ha, hb, hab, hcomb⟩)
    · exact ⟨i, 0, ⟨le_rfl, zero_le_one⟩, by simp [Polygon.edgePath]⟩
    · refine ⟨i, b, ⟨hb.le, by linarith⟩, ?_⟩
      have ha1 : a = 1 - b := by linarith
      simpa [Polygon.edgePath, AffineMap.lineMap_apply_module, ha1] using hcomb

end IsStrictlyPosConvex

end Polygon
